// rivet: verifies VER-022
// rivet: verifies VER-105
//! `ordeal verus` on a log that holds more than one obligation (TR-023).
//!
//! The pinned Verus writes one file per obligation. A log with two must be
//! refused: reading only one of them would report success for a file whose
//! other obligation is false.

use std::process::Command;

const HEADER: &str = ";; query spun off because: bitvector\n";
const FALSE_OBLIGATION: &str = "\
;; a.rs:1:1: 1:9 (#0)
(set-option :tactic.default_tactic sat)
(declare-const x! (_ BitVec 8))
(assert (not (= x! (_ bv0 8))))
(check-sat)
";
const TRUE_OBLIGATION: &str = "\
;; a.rs:2:1: 2:9 (#0)
(set-option :tactic.default_tactic sat)
(declare-const y! (_ BitVec 8))
(assert (not (= y! y!)))
(check-sat)
";

/// Runs `ordeal verus` on `log`; returns the exit code and all output.
fn run(name: &str, log: &str) -> (Option<i32>, String) {
    let dir = std::env::temp_dir().join(format!("ordeal-verus-multi-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join(format!("{name}.smt2"));
    std::fs::write(&file, log).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_ordeal"))
        .arg("verus")
        .arg(&file)
        .output()
        .unwrap();
    std::fs::remove_file(&file).unwrap();
    let text =
        String::from_utf8_lossy(&out.stdout).into_owned() + &String::from_utf8_lossy(&out.stderr);
    (out.status.code(), text)
}

/// Controls: alone, each obligation gets its own correct answer.
#[test]
fn a_single_obligation_is_decided() {
    let (code, text) = run("false", &format!("{HEADER}{FALSE_OBLIGATION}"));
    assert_eq!(code, Some(1), "{text}");
    assert!(text.contains("does NOT hold"), "{text}");
    let (code, text) = run("true", &format!("{HEADER}{TRUE_OBLIGATION}"));
    assert_eq!(code, Some(0), "{text}");
    assert!(text.contains("1 discharged, 0 failed"), "{text}");
}

#[test]
fn a_log_with_two_obligations_is_refused_in_either_order() {
    for (name, log) in [
        (
            "false-true",
            format!("{HEADER}{FALSE_OBLIGATION}{TRUE_OBLIGATION}"),
        ),
        (
            "true-false",
            format!("{HEADER}{TRUE_OBLIGATION}{FALSE_OBLIGATION}"),
        ),
        // The second goal reuses the first one's bit-blast mode.
        (
            "one-marker",
            format!(
                "{HEADER}{TRUE_OBLIGATION}{}",
                FALSE_OBLIGATION.replace("(set-option :tactic.default_tactic sat)\n", "")
            ),
        ),
    ] {
        let (code, text) = run(name, &log);
        assert_eq!(code, Some(1), "{name}: {text}");
        assert!(text.contains("more than one obligation"), "{name}: {text}");
        assert!(text.contains("0 discharged, 1 failed"), "{name}: {text}");
    }
}
