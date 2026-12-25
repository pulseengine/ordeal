//! Verus VC ingestion: lift `by (bit_vector)` obligations out of a Verus SMT
//! log so the obligation **Verus actually checked** is discharged with a
//! re-checkable certificate (TR-023 / FEAT-009, issue #65).
//!
//! # Why this exists
//!
//! A consumer like gale discharges its `by (bit_vector)` leaves through Verus →
//! **unchecked Z3**, and cites "Verus SMT/Z3" as ASIL-D evidence. The obvious
//! workaround — hand-transcribing each lemma into an `.smt2` file — makes the
//! certificate prove *the transcription*, not the obligation. Across ~64 leaves
//! that transcription gap is the whole risk. Reading Verus's own emitted query
//! closes it: the bytes checked here are the bytes Verus sent to Z3.
//!
//! # What Verus emits
//!
//! With `--log-all` (or `--log smt`), Verus writes one file per **spun-off**
//! query, and says *why* it spun it off:
//!
//! ```text
//! ;; MODULE 'root module'
//! ;; cpu_mask.rs:179:9: 179:15 (#0)
//! ;; query spun off because: bitvector      <-- the discriminator
//! ...prelude (Fuel, Poly, ~85 quantified vstd axioms)...
//! ;; cpu_mask.rs:179:9: 179:15 (#0)
//! (set-option :tactic.default_tactic sat)   <-- Z3 switched to bit-blasting
//! (set-option :smt.ematching false)         <-- so the prelude goes inert
//! (declare-const cpu_id! (_ BitVec 32))
//! (assert (bvult cpu_id! ((_ zero_extend 26) (_ bv32 6))))
//! (declare-const %%location_label%%0 Bool)
//! (assert (not (=> %%location_label%%0 ...)))
//! (check-sat)
//! ```
//!
//! The bit-blast block references only its own constants; the prelude's
//! quantifiers are inert for it (`ematching` is off). Notably it contains **no
//! `let` and no `define-fun`** — measured against verus 0.2026.02.15.61aa1bf,
//! the release `rules_verus` pins.
//!
//! # Why slicing is sound
//!
//! [`extract`] takes a **contiguous tail** of the query, so the assertions it
//! keeps are a *subset* of the ones Verus sent. Dropping assertions only makes
//! `UNSAT` **harder** to reach (fewer constraints ⇒ more models), so:
//!
//! > a sliced query that is UNSAT ⇒ the obligation Verus posed holds.
//!
//! A mis-slice can therefore lose a proof (reporting `Sat`/`Unknown`, which a
//! caller must treat conservatively) but can never manufacture one. Any symbol
//! the goal needs but the slice dropped surfaces as an undeclared-symbol parse
//! error rather than a silently different problem, and a log whose dropped part
//! gives a name of the block another meaning is refused.

use crate::smtlib::{INDEXED_OPERATORS, introduced_names, layout};
use std::fmt;

/// Verus's own marker for a query it split out for bit-vector reasoning.
/// Semantic, and emitted by Verus itself — not a guess about Z3 tactics.
const BITVECTOR_MARKER: &str = ";; query spun off because: bitvector";

/// Verus switches Z3 into bit-blasting mode immediately before the block.
const BITBLAST_MARKER: &str = "tactic.default_tactic sat";

/// The option [`BITBLAST_MARKER`] sets, as SMT-LIB spells it.
const BITBLAST_OPTION: &str = ":tactic.default_tactic";

/// Why a Verus log could not be turned into a QF_BV obligation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum VerusError {
    /// The log is not a `by (bit_vector)` query (no spin-off marker). The
    /// caller is pointed at a prelude dump (`root.smt2`) or an ordinary
    /// query, whose full encoding is quantified and outside the fragment.
    NotBitVector,
    /// The spin-off marker is present, but the log does not hold exactly one
    /// bit-blast block: none, so the file's shape is not the one this reader
    /// was built against, or several, so it holds more than one obligation.
    NoBitBlastBlock,
    /// The log does not hold exactly one `(check-sat)` that ends the block:
    /// none, or several, so it holds more than one obligation.
    NoCheckSat,
}

impl fmt::Display for VerusError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            VerusError::NotBitVector => write!(
                f,
                "not a `by (bit_vector)` query: no `{BITVECTOR_MARKER}` marker \
                 (a Verus prelude dump such as root.smt2, or an ordinary \
                 quantified query, is outside the QF_BV fragment)"
            ),
            VerusError::NoBitBlastBlock => write!(
                f,
                "bitvector query does not have exactly one `{BITBLAST_MARKER}` block: \
                 unexpected Verus log shape, more than one obligation in one log, text that \
                 is not SMT-LIB 2.6, or a prelude that gives a name of the block another meaning"
            ),
            VerusError::NoCheckSat => write!(
                f,
                "bitvector block does not have exactly one `(check-sat)`: \
                 none, or more than one obligation in one log"
            ),
        }
    }
}

impl std::error::Error for VerusError {}

/// One `by (bit_vector)` obligation lifted from a Verus log.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BvObligation {
    /// The source location Verus recorded (e.g. `cpu_mask.rs:179:9: 179:15`),
    /// so a verdict or certificate can be attributed to the lemma it proves.
    pub location: Option<String>,
    /// A self-contained QF_BV script ready for [`crate::smtlib::solve_str`].
    pub script: String,
}

/// Lift the `by (bit_vector)` obligation out of one Verus query log.
///
/// Returns [`VerusError::NotBitVector`] unless Verus itself marked the query as
/// spun off for bitvector reasoning — this reader never *assumes* a log is
/// QF_BV, because the surrounding Verus encoding is quantified and would be
/// silently wrong to treat as the fragment.
///
/// A log with more than one bit-blast block is refused with
/// [`VerusError::NoBitBlastBlock`], and one with more than one `(check-sat)`
/// with [`VerusError::NoCheckSat`]: one result cannot speak for several
/// obligations, and Verus writes one file per obligation.
pub fn extract(log: &str) -> Result<BvObligation, VerusError> {
    if !is_bitvector_query(log) {
        return Err(VerusError::NotBitVector);
    }
    // The reader's own rules decide what a command is and what is text, so
    // a string or a quoted symbol that holds a whole block is still text.
    let layout = layout(log).map_err(|_| VerusError::NoBitBlastBlock)?;
    let mut comments = layout
        .comments
        .iter()
        .map(|c| (c.end, log[c.clone()].trim()));
    if !comments
        .clone()
        .any(|(_, c)| c.starts_with(BITVECTOR_MARKER))
    {
        return Err(VerusError::NotBitVector);
    }

    // Verus emits the prelude first, then reconfigures Z3 immediately before
    // the goal. One block, one check.
    let commands = &layout.commands;
    let only = |is: &dyn Fn(&[String; 3]) -> bool| {
        let mut hits = (0..commands.len()).filter(|&i| is(&commands[i].0));
        hits.next().filter(|_| hits.next().is_none())
    };
    let start = only(&|w| w[0] == "set-option" && w[1] == BITBLAST_OPTION && w[2] == "sat")
        .ok_or(VerusError::NoBitBlastBlock)?;
    let end = only(&|w| w[0].starts_with("check-sat"))
        .filter(|&i| i > start && commands[i].0[0] == "check-sat")
        .ok_or(VerusError::NoCheckSat)?;

    // The prelude is left out, so it must not say what the block means: a
    // name it introduces is neither declared again in the block nor one of
    // the indexed operators.
    let names = |part: &[([String; 3], std::ops::Range<usize>)]| {
        let names = part
            .iter()
            .map(|(_, at)| introduced_names(&log[at.clone()]));
        names.collect::<Result<Vec<_>, _>>().map(|n| n.concat())
    };
    let own = names(&commands[start..end]).map_err(|_| VerusError::NoBitBlastBlock)?;
    let prelude = names(&commands[..start]).map_err(|_| VerusError::NoBitBlastBlock)?;
    if prelude
        .iter()
        .any(|n| own.contains(n) || INDEXED_OPERATORS.contains(&n.as_str()))
    {
        return Err(VerusError::NoBitBlastBlock);
    }

    // The nearest preceding `;; <file>:<line>:<col>` comment names the lemma.
    let location = comments
        .rfind(|(end, c)| {
            *end <= commands[start].1.start && c.starts_with(";; ") && c.contains(".rs:")
        })
        .map(|(_, c)| c.trim_start_matches(";; ").to_string());

    // Keep the block's commands verbatim minus `get-info` (statistics)
    // and `set-option`. The block is read as the standard defines it: Z3's
    // `rewriter.hi_div0 false`, which leaves division by zero open, is not
    // followed.
    let mut out = String::from("(set-logic QF_BV)\n");
    for (words, at) in &commands[start..=end] {
        if !matches!(words[0].as_str(), "set-option" | "get-info") {
            out.push_str(&log[at.clone()]);
            out.push('\n');
        }
    }
    Ok(BvObligation {
        location,
        script: out,
    })
}

/// Whether a log is a `by (bit_vector)` query at all — lets a caller skip the
/// prelude dumps in a `--log-all` directory without treating them as errors.
pub fn is_bitvector_query(log: &str) -> bool {
    log.contains(BITVECTOR_MARKER)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// gale's OWN `cpu_mask.rs` obligation, as logged by verus
    /// 0.2026.02.15.61aa1bf (the release `rules_verus` pins, sha256-identical
    /// to the binary gale verifies with) during a real verification of gale's
    /// crate — 1159 verified, 0 errors. Not a reproduction: this is the query
    /// gale's ASIL-D evidence currently rests on, sent to unchecked Z3.
    const REAL_LOG: &str = include_str!("../tests/fixtures/verus_gale_cpu_mask_raw.smt2");

    /// gale's `mpu.rs:98` `is_power_of_two` obligation — a BICONDITIONAL, so
    /// it carries the boolean `=` (`<==>`) idiom, and 240 prelude quantifiers
    /// for the slicer to keep out.
    const REAL_MPU_LOG: &str = include_str!("../tests/fixtures/verus_gale_mpu_pow2_raw.smt2");

    // rivet: verifies VER-113
    #[test]
    fn extracts_the_bitvector_block_from_a_real_verus_log() {
        let o = extract(REAL_LOG).expect("real Verus log must yield an obligation");
        assert!(
            o.script.starts_with("(set-logic QF_BV)"),
            "slice must be a standalone QF_BV script"
        );
        assert!(
            o.script.contains("(check-sat)"),
            "slice must end in check-sat"
        );
        assert!(
            o.script.contains("%%location_label%%0"),
            "slice must carry the real goal, got: {}",
            &o.script[..200.min(o.script.len())]
        );
    }

    /// The slice must NOT drag in the prelude: ~85 quantified vstd axioms sit
    /// above the block, and a `forall` would put the query outside the closed
    /// fragment (the reader would reject it, so this failing means the
    /// boundary is wrong, not that the solver is).
    #[test]
    fn slice_excludes_the_quantified_prelude() {
        let o = extract(REAL_LOG).unwrap();
        assert!(
            REAL_LOG.contains("forall"),
            "fixture should contain the prelude's quantifiers"
        );
        assert!(
            !o.script.contains("forall"),
            "the slice must not contain quantifiers"
        );
        assert!(
            !o.script.contains("declare-datatypes") && !o.script.contains("declare-sort"),
            "the slice must not contain the prelude's sorts/datatypes"
        );
    }

    /// Solver configuration carries no semantics and must not reach the reader.
    #[test]
    fn slice_drops_solver_configuration() {
        let o = extract(REAL_LOG).unwrap();
        assert!(!o.script.contains("set-option"));
        assert!(!o.script.contains("get-info"));
    }

    #[test]
    fn reports_the_source_location() {
        let o = extract(REAL_LOG).unwrap();
        let loc = o.location.expect("Verus records a source location");
        assert!(
            loc.contains(".rs:"),
            "expected a file:line location, got {loc}"
        );
    }

    /// A prelude dump (`root.smt2`) or an ordinary query is quantified and is
    /// NOT QF_BV. Refusing it is the point: silently slicing one would hand
    /// the solver a problem it cannot faithfully model.
    #[test]
    fn refuses_a_log_that_is_not_a_bitvector_query() {
        let ordinary = "(declare-const x Int)\n(assert (forall ((y Int)) (> y 0)))\n(check-sat)\n";
        assert_eq!(extract(ordinary), Err(VerusError::NotBitVector));
        assert!(!is_bitvector_query(ordinary));
        assert!(is_bitvector_query(REAL_LOG));
    }

    #[test]
    fn marked_but_malformed_logs_error_rather_than_guess() {
        let no_block = format!("{BITVECTOR_MARKER}\n(assert true)\n(check-sat)\n");
        assert_eq!(extract(&no_block), Err(VerusError::NoBitBlastBlock));

        let no_check = format!("{BITVECTOR_MARKER}\n(set-option :{BITBLAST_MARKER})\n(assert x)\n");
        assert_eq!(extract(&no_check), Err(VerusError::NoCheckSat));
    }

    /// gale's `mpu.rs:98` biconditional — the `<==>` idiom, which Verus emits
    /// as `=` over BOOLEAN operands. This is the obligation that exposed the
    /// gap: before boolean `=` was supported the reader died with
    /// `unsupported: bitvector operator 'and'`.
    /// Commands are what SMT-LIB says they are, not lines that look like
    /// them. Each of these logs answered wrongly before v0.39.3.
    // rivet: verifies VER-113
    #[test]
    fn text_that_only_looks_like_a_command_is_not_one() {
        let block = format!("\n(set-option :{BITBLAST_MARKER})\n(assert false)\n(check-sat)\n");
        // The whole block stands in a string, a quoted symbol or after `exit`.
        for (before, after) in [
            ("(set-info :note \"", "\")\n"),
            ("(set-info :note |", "|)\n"),
            ("(exit)", ""),
        ] {
            for end in ["", "( check-sat )\n"] {
                let log = format!("{BITVECTOR_MARKER}\n{before}{block}{after}{end}");
                assert!(extract(&log).is_err(), "{log}");
            }
        }
        // A quoted command name and a check with arguments are not SMT-LIB.
        for odd in ["(|exit|)", "(|check-sat|)", "()", "(set-info :a 1 #||)"] {
            let log = format!("{BITVECTOR_MARKER}\n{odd}{block}");
            assert!(extract(&log).is_err(), "{log}");
        }
        let log = format!("{BITVECTOR_MARKER}{block}").replace("(check-sat)", "(check-sat p)");
        assert!(extract(&log).is_err(), "{log}");
        // The spin-off marker counts only as a comment.
        let log = format!("; root\n(set-info :note \"\n{BITVECTOR_MARKER}\n\"){block}");
        assert_eq!(extract(&log), Err(VerusError::NotBitVector));
        // Two checks, however they are written.
        let log = format!("{BITVECTOR_MARKER}{block}( check-sat )\n");
        assert_eq!(extract(&log), Err(VerusError::NoCheckSat));
    }

    /// What is left out must not change what is kept: Z3 takes a prelude's
    /// `zero_extend` for the one the block means.
    // rivet: verifies VER-113
    #[test]
    fn a_prelude_that_renames_what_the_block_uses_is_refused() {
        let block = format!(
            "(set-option :{BITBLAST_MARKER})(declare-const x (_ BitVec 8))(declare-const is-y Bool)\n\
             (assert (distinct ((_ zero_extend 8) x) ((_ zero_extend 8) x)))(check-sat)"
        );
        let with = |prelude: &str| extract(&format!("{BITVECTOR_MARKER}\n{prelude}{block}"));
        for bad in [
            "(declare-fun zero_extend ((_ BitVec 8)) (_ BitVec 16))",
            "(define-fun |extract| ((a (_ BitVec 8))) (_ BitVec 8) a)",
            "(declare-datatypes ((D 0)) (((rotate_left (f Int)))))",
            "(declare-const x (_ BitVec 4))",
            "(declare-datatypes ((D 0)) (((mk (x Int)))))",
            "(declare-datatype D ((y)))", // Z3 adds `is-y`
            "(assert (! true :named x))",
            "(assert (forall ((i Int)) (or (! (= i 0) :named |x|) true)))",
        ] {
            assert_eq!(with(bad), Err(VerusError::NoBitBlastBlock), "{bad}");
        }
        // Other names, and the operators used as such, are fine.
        for good in [
            "(declare-fun y ((_ BitVec 8)) (_ BitVec 16))",
            "(define-fun f ((a (_ BitVec 8))) (_ BitVec 4) ((_ extract 3 0) a))",
            "(assert (= ((_ zero_extend 8) #x01) #x0001))",
            "(assert (! (= x 1) :qid x :named other))",
        ] {
            assert!(with(good).is_ok(), "{good}");
        }
    }

    // rivet: verifies VER-113
    #[test]
    fn a_command_is_kept_whatever_shares_its_line() {
        let log = format!(
            "{BITVECTOR_MARKER}\n(set-option :{BITBLAST_MARKER})(assert (= #b0 #b1))\n\
             (set-option\n :rlimit 0) (assert (= #b1 #b1)) (get-info :version)\n( check-sat )"
        );
        let o = extract(&log).expect("one block, one check");
        assert_eq!(
            o.script,
            "(set-logic QF_BV)\n(assert (= #b0 #b1))\n(assert (= #b1 #b1))\n( check-sat )\n"
        );
    }

    // rivet: verifies VER-113
    #[test]
    fn gale_mpu_biconditional_discharges() {
        let o = extract(REAL_MPU_LOG).expect("gale's mpu obligation must lift");
        assert!(
            !o.script.contains("forall"),
            "240 prelude quantifiers must stay out of the slice"
        );
        let outcome = crate::smtlib::solve_str(&o.script).expect("slice must parse");
        match outcome.result.expect("has check-sat") {
            crate::CheckResult::Unsat(cert) => {
                cert.recheck().expect("certificate must re-check");
            }
            other => panic!("gale mpu.rs:98 is_power_of_two must be UNSAT, got {other:?}"),
        }
    }

    /// End-to-end: the lifted obligation discharges to a checker-validated
    /// UNSAT. This is #65's whole claim — the obligation Verus checked, now
    /// backed by a certificate anyone can re-validate.
    #[test]
    fn lifted_obligation_discharges_with_a_recheckable_certificate() {
        let o = extract(REAL_LOG).unwrap();
        let outcome = crate::smtlib::solve_str(&o.script).expect("slice must parse");
        match outcome.result.expect("script has a check-sat") {
            crate::CheckResult::Unsat(cert) => {
                cert.recheck().expect("certificate must re-check");
            }
            other => panic!("gale's cpu_mask obligation must be UNSAT, got {other:?}"),
        }
    }
}
