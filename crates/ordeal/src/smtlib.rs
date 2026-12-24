//! A minimal **QF_BV** SMT-LIB2 front end (FEAT-006 / loom field-report #34).
//!
//! The production interface to `ordeal` is the Rust API (`Solver` / `BvTerm` /
//! `BoolTerm`): loom and synth embed the crate in-process. This module adds a
//! small textual reader on top of that API so the solver can be driven
//! standalone — for ad-hoc queries, regression corpora, and a differential
//! harness against Z3 — without a parser-crate dependency (the default build
//! stays dependency-free and `wasm32-wasip2`-clean; this module is pure `std`
//! and does no I/O — the CLI in `main.rs` owns stdin/files/exit codes).
//!
//! # Supported subset
//!
//! This is a **QF_BV-only** reader. Anything outside the subset is reported as
//! [`SmtError::Unsupported`] rather than silently mis-handled — the solver is
//! certificate-checked and must never guess at a construct it did not model.
//!
//! - **Commands:** `set-logic` (accepted/ignored), `declare-const` /
//!   `declare-fun name () S` with `S` a `(_ BitVec N)` or `Bool`, `assert`,
//!   `check-sat`, `get-model`, `get-value` (accepted, prints the model),
//!   `exit`; `set-info` / `set-option` are ignored.
//! - **Symbols:** a symbol is named by its content (SMT-LIB 2.6 §3.1, #281
//!   E2): `|x|` and `x` are one symbol when `x` is a simple symbol, and a
//!   quoted symbol whose content is not one (`|a b|`, `||`, `|0v|`) is the
//!   name `a b`, `` (empty), `0v`, which no bare token denotes (a bare
//!   `0v` is not a symbol and is refused). A quoted symbol is never a
//!   literal, keyword, operator or reserved word (`|let|` is the symbol
//!   `let`; declaring it is still refused, #315). A quoted symbol holding
//!   `\` or a control character other than tab, newline and carriage
//!   return is refused (§3.1 excludes them). A `Bool` name is
//!   never a bitvector, and redeclaring a name at another sort is an error;
//!   an identical redeclaration is tolerated (concatenated logs, #139), the
//!   one place a script that changes the query is read more laxly than
//!   SMT-LIB (#294); the terms of `get-value` are not read at all.
//! - **Literals:** `(_ bvN W)`, `#xHEX`, `#bBIN` → [`BvTerm::Const`]; a
//!   declared name → [`BvTerm::Var`].
//! - **Bitvector ops:** `bvadd bvmul bvand bvor bvxor` (n-ary,
//!   left-folded) and `concat` (n-ary); `bvsub bvudiv bvurem bvshl bvlshr
//!   bvashr` (binary); `bvnot bvneg` (unary) and `bvsdiv bvsrem` (binary) — their
//!   own [`BvTerm`] constructs with proven rules since #192 phase 5 (the
//!   default `check` path rewrites them into the core first,
//!   [`crate::lowering::expand_bv`], so its certificates are unchanged);
//!   `((_ extract hi lo) x)`, `((_ zero_extend k) x)`,
//!   `((_ sign_extend k) x)`, `((_ rotate_left k) x)`,
//!   `((_ rotate_right k) x)`, and `(ite c a b)` → [`BvTerm::Ite`].
//! - **Predicates:** `= distinct bvult bvule bvugt bvuge bvslt bvsle bvsgt
//!   bvsge` and the boolean connectives `not and or` (n-ary `and`/`or`).
//!   `distinct` and `ite` are also read at sort `Bool` (#312), desugared to
//!   those connectives.
//! - **Strings:** `"..."` is one token, `""` an escaped quote (#311).
//! - **Widths:** a width outside 1..=128 (declared, literal, indexed, an
//!   `extend` or `concat` result) answers `unknown` (#313); a declared name
//!   may not be a reserved word or theory symbol (#315).
//!
//! # The rotate-amount mismatch
//!
//! SMT-LIB's `rotate_left` / `rotate_right` take a **constant** rotate amount
//! `k` baked into the operator symbol, but the closed core's [`BvTerm::Rotr`]
//! / [`BvTerm::Rotl`] rotate by a **term** amount. We bridge this by
//! materializing `k` (reduced mod the width) as a same-width
//! [`BvTerm::Const`]: `((_ rotate_right k) x)` becomes `Rotr(x, Const{k,
//! width(x)})` and `((_ rotate_left k) x)` becomes `Rotl(x, Const{k,
//! width(x)})`. `Rotl` has its own proven rule since #192 phase 5
//! (`blast_rotl_bitvec`, every width); the default `check` path rewrites it
//! as [`crate::lowering::rewrite_rotl`] — `Rotr(x, 0 - k)` at a power-of-two
//! width and `Rotr(x, (w - k mod w) mod w)` otherwise — exact at EVERY width
//! since #182 (the `0 - k` identity is false at non-power-of-two widths;
//! `lowering::bvrotl_exact_at_every_width` checks both exhaustively at
//! widths 1..=10).

use crate::eval::bv_sort;
use crate::{BoolTerm, BvTerm, CheckResult, Solver, Sort};
use std::collections::{HashMap, HashSet};
use std::ops::Range;

// ─── Negative-control mutation hooks (#281 E0, test-only) ────────────────────
//
// The Z3 parser differential (`oracle::front`, TR-087) must be able to go red.
// Each [`Mutation`] is a deliberate mistranslation of one desugaring, armed
// per thread by that differential's negative-control tests and disarmed
// after. The arming switch exists only in `cfg(all(test, feature = "oracle"))`
// builds; everywhere else [`mutated`] is the constant `false`, so no
// production build can carry an armed mutation.

/// A deliberate reader mistranslation, for the differential's negative
/// controls only.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Mutation {
    /// `bvslt` read as `Ult`.
    SltAsUlt,
    /// `rotate_left k` without reducing `k` mod the width.
    RotlNoMod,
    /// A chained bitvector `=` that drops its last pair.
    ChainEqDropLast,
    /// `=>` left-associated instead of right-associated.
    ImpliesLeftAssoc,
    /// The reader before v0.39.2: a word runs on over a quote or a bar
    /// instead of ending there, and neither words nor command shapes are
    /// checked.
    WordKeepsQuote,
}

#[cfg(all(test, feature = "oracle"))]
pub(crate) mod mutation {
    use super::Mutation;
    use std::cell::Cell;

    thread_local! {
        static ARMED: Cell<Option<Mutation>> = const { Cell::new(None) };
    }

    /// Arm `m` on this thread (the reader then mistranslates on purpose).
    pub(crate) fn arm(m: Mutation) {
        ARMED.with(|a| a.set(Some(m)));
    }

    /// Disarm every mutation on this thread.
    pub(crate) fn disarm() {
        ARMED.with(|a| a.set(None));
    }

    pub(super) fn armed(m: Mutation) -> bool {
        ARMED.with(|a| a.get() == Some(m))
    }
}

/// Whether `m` is armed on this thread: always `false` outside the oracle
/// feature's unit tests.
#[inline(always)]
fn mutated(m: Mutation) -> bool {
    #[cfg(all(test, feature = "oracle"))]
    {
        mutation::armed(m)
    }
    #[cfg(not(all(test, feature = "oracle")))]
    {
        let _ = m;
        false
    }
}

/// Why reading or solving an SMT-LIB2 script failed.
///
/// The CLI maps every variant to a non-zero exit; the solver never proceeds on
/// a construct it could not faithfully translate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SmtError {
    /// The s-expression syntax was malformed (unbalanced parens, empty
    /// command, unknown symbol, bad literal, …).
    Parse(String),
    /// A well-formed construct outside the supported QF_BV subset.
    Unsupported(String),
    /// A construct the reader accepted but the solver rejected as ill-formed
    /// (e.g. an operand-width mismatch surfaced while sizing a term).
    Solver(String),
    /// A bit-width outside 1..=128 met while reading (a literal, an indexed
    /// width, an `extend`/`concat` result). Internal: the reader turns it
    /// into an `Unknown` verdict (the README contract, #313) and no public
    /// entry point returns it.
    TooWide(String),
}

impl std::fmt::Display for SmtError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            SmtError::Parse(m) => write!(f, "parse error: {m}"),
            SmtError::Unsupported(m) => write!(f, "unsupported: {m}"),
            SmtError::Solver(m) => write!(f, "solver error: {m}"),
            SmtError::TooWide(m) => write!(f, "unsupported width: {m}"),
        }
    }
}

impl std::error::Error for SmtError {}

/// The result of reading and solving a script.
#[derive(Clone, Debug)]
pub struct Outcome {
    /// The verdict of the script's one `check-sat`, or `None` if the script had none.
    pub result: Option<CheckResult>,
    /// Declared bitvector variables, in declaration order (name, width). Used
    /// to print a full model on `sat`.
    pub declared: Vec<(String, u32)>,
}

// ─── S-expression front end ──────────────────────────────────────────────────

/// A parsed s-expression: a bare atom (a simple symbol, a literal, a
/// keyword or a reserved word), a quoted symbol that is not a simple
/// symbol, or a nested list.
enum Sexp {
    /// A bare token, or a `|…|` whose content is a simple symbol (SMT-LIB
    /// 2.6 §3.1: `|x|` and `x` are one symbol, so the bars are dropped).
    Atom(String),
    /// A `|…|` quoted symbol whose content is NOT a simple symbol (`|a b|`,
    /// `||`, `|0v|`, `|let|`), held as its content (#281 E2). It is always
    /// a symbol: never a literal, a keyword, a reserved word or an
    /// operator, and no bare token denotes it.
    Quoted(String),
    List(Vec<Sexp>),
}

/// Borrow a bare atom's text, if `s` is one. A quoted symbol is not an
/// atom here, so it never matches a keyword, operator or literal.
fn as_atom(s: &Sexp) -> Option<&str> {
    match s {
        Sexp::Atom(a) => Some(a.as_str()),
        Sexp::Quoted(_) | Sexp::List(_) => None,
    }
}

/// The SMT-LIB 2.6 §3.1 reserved words: the eight general ones, the five
/// placeholders of the syntax, and every command name. None of them is a
/// symbol; `|w|` is the symbol whose content is `w`, distinct from `w`.
const RESERVED_WORDS: &[&str] = &[
    "!",
    "_",
    "as",
    "BINARY",
    "DECIMAL",
    "exists",
    "HEXADECIMAL",
    "forall",
    "let",
    "match",
    "NUMERAL",
    "par",
    "STRING",
    // command names (§3.1: "each command name … is also a reserved word")
    "assert",
    "check-sat",
    "check-sat-assuming",
    "declare-const",
    "declare-datatype",
    "declare-datatypes",
    "declare-fun",
    "declare-sort",
    "define-fun",
    "define-fun-rec",
    "define-funs-rec",
    "define-sort",
    "echo",
    "exit",
    "get-assertions",
    "get-assignment",
    "get-info",
    "get-model",
    "get-option",
    "get-proof",
    "get-unsat-assumptions",
    "get-unsat-core",
    "get-value",
    "pop",
    "push",
    "reset",
    "reset-assertions",
    "set-info",
    "set-logic",
    "set-option",
];

/// A character of a simple symbol (SMT-LIB 2.6 section 3.1).
fn is_simple_char(c: char) -> bool {
    c.is_ascii_alphanumeric() || "~!@$%^&*_-+=<>.?/".contains(c)
}

/// Whether `s` is an SMT-LIB 2.6 §3.1 simple symbol: a non-empty sequence
/// of letters, digits and `~ ! @ $ % ^ & * _ - + = < > . ? /` that does not
/// start with a digit and is not a reserved word.
pub fn is_simple_symbol(s: &str) -> bool {
    s.chars().next().is_some_and(|c| !c.is_ascii_digit())
        && s.chars().all(is_simple_char)
        && !RESERVED_WORDS.contains(&s)
}

/// How `name` (a symbol's content, as the reader stores it) is written in
/// SMT-LIB: bare when it is a simple symbol, else quoted as `|name|`. The
/// reader never stores a name containing `|` or `\` (§3.1 excludes both
/// from a quoted symbol), so the result reads back as `name`.
pub fn symbol_text(name: &str) -> String {
    if is_simple_symbol(name) {
        name.to_string()
    } else {
        format!("|{name}|")
    }
}

/// The symbol `s` denotes, by its content (SMT-LIB 2.6 §3.1): a bare
/// simple symbol is itself, a quoted symbol is its content. A bare token
/// that is not a simple symbol (a literal, a numeral, a keyword, a
/// reserved word, or text like `0v` that SMT-LIB does not lex as one
/// symbol) denotes none, so it can never reach a quoted symbol's name.
fn symbol(s: &Sexp) -> Option<&str> {
    match s {
        Sexp::Atom(a) if is_simple_symbol(a) => Some(a.as_str()),
        Sexp::Quoted(c) => Some(c.as_str()),
        Sexp::Atom(_) | Sexp::List(_) => None,
    }
}

/// One lexical token.
enum Tok {
    Open,
    Close,
    /// A bare atom, a string literal (quotes kept), or the content of a
    /// `|…|` that is a simple symbol.
    Atom(String),
    /// The content of a `|…|` that is not a simple symbol.
    Quoted(String),
}

/// The token of a `|…|` quoted symbol with content `inner` (#294, #281
/// E2): its bare spelling when `inner` is a simple symbol (`|x|` is `x`),
/// else the content itself as a quoted symbol.
fn quoted_token(inner: String) -> Tok {
    if is_simple_symbol(&inner) {
        Tok::Atom(inner)
    } else {
        Tok::Quoted(inner)
    }
}

/// The characters SMT-LIB 2.6 section 3.1 calls white space.
fn is_smt_space(c: char) -> bool {
    matches!(c, ' ' | '\t' | '\n' | '\r')
}

/// Whether `w` is a word SMT-LIB has: a simple symbol, reserved word or
/// number, a keyword (`:` and a simple symbol), or a `#x…`/`#b…` literal.
fn is_word(w: &str) -> bool {
    if let Some(hex) = w.strip_prefix("#x") {
        !hex.is_empty() && hex.chars().all(|c| c.is_ascii_hexdigit())
    } else if let Some(bin) = w.strip_prefix("#b") {
        !bin.is_empty() && bin.chars().all(|c| matches!(c, '0' | '1'))
    } else {
        let name = w.strip_prefix(':').unwrap_or(w);
        !name.is_empty() && name.chars().all(is_simple_char)
    }
}

/// Whether a command that ordeal reads past, or that takes no argument, has
/// the shape SMT-LIB gives it: `len` counts its head, `arg` is its first
/// argument if that is a bare word. A script of another shape is not read
/// the same way by every reader (Z3 takes arguments of `check-sat` as
/// assumptions), so it is refused. Commands not listed here are `true`.
fn has_smt_shape(cmd: &str, len: usize, arg: Option<&str>) -> bool {
    let keyword = arg.is_some_and(|a| a.starts_with(':'));
    match cmd {
        "check-sat" | "get-model" | "exit" => len == 1,
        "set-logic" | "get-value" => len == 2,
        "get-info" => len == 2 && keyword,
        "set-info" | "set-option" => (2..=3).contains(&len) && keyword,
        _ => true,
    }
}

/// Split raw source into tokens: `(`, `)`, `|quoted|` symbols, `"string"`
/// literals, and bare atoms. Whitespace separates; `;` starts a line
/// comment (outside a string or a quoted symbol).
///
/// Where a word ends decides what is a command and what is text, so the
/// reader does not guess: a word ends at the first character that cannot be
/// part of one, and a character SMT-LIB has no use for there is an error.
fn tokenize(src: &str) -> Result<Vec<Tok>, SmtError> {
    Ok(lex(src)?.into_iter().filter_map(|(tok, _)| tok).collect())
}

/// The characters of a text, with a look at the next one and the position.
struct Cursor<'a> {
    len: usize,
    rest: std::str::Chars<'a>,
}

impl Cursor<'_> {
    fn peek(&self) -> Option<char> {
        self.rest.clone().next()
    }

    fn next(&mut self) -> Option<char> {
        self.rest.next()
    }

    /// The byte offset of the next character.
    fn at(&self) -> usize {
        self.len - self.rest.as_str().len()
    }
}

/// A token, or `None` for a line comment, and where it stands (bytes).
type Piece = (Option<Tok>, Range<usize>);

/// [`tokenize`], keeping the comments and the positions.
fn lex(src: &str) -> Result<Vec<Piece>, SmtError> {
    let mut pieces = Vec::new();
    let mut chars = Cursor {
        len: src.len(),
        rest: src.chars(),
    };
    while let Some(c) = chars.peek() {
        let start = chars.at();
        let piece = match c {
            c if is_smt_space(c) => {
                chars.next();
                continue;
            }
            ';' => {
                // Line comment: consume through the newline. The standard also
                // ends a line at a lone carriage return, some readers do not.
                while let Some(c) = chars.next() {
                    if c == '\n' {
                        break;
                    }
                    if c == '\r' && !matches!(chars.peek(), None | Some('\n')) {
                        return Err(SmtError::Parse(
                            "a carriage return inside a comment: it may or may not end the line"
                                .into(),
                        ));
                    }
                }
                None
            }
            '(' => {
                chars.next();
                Some(Tok::Open)
            }
            ')' => {
                chars.next();
                Some(Tok::Close)
            }
            '"' => {
                // An SMT-LIB string literal (§3.1, #311): one token up to the
                // closing quote, `""` being an escaped quote. `(`, `)`, `;`
                // and whitespace inside it are not structure or a comment.
                // The token keeps its quotes, so it can never be read as a
                // symbol or a literal of the term language.
                chars.next();
                let mut s = String::from("\"");
                loop {
                    match chars.next() {
                        None => {
                            return Err(SmtError::Parse("unterminated string literal".into()));
                        }
                        Some('"') => {
                            s.push('"');
                            if chars.peek() == Some('"') {
                                chars.next();
                                s.push('"');
                            } else {
                                break;
                            }
                        }
                        Some(c) => s.push(c),
                    }
                }
                Some(Tok::Atom(s))
            }
            '|' => {
                // A `|...|` quoted symbol (SMT-LIB 2.6 §3.1): whitespace and
                // printable characters other than `|` and `\` between two
                // bars. The symbol is its CONTENT (#281 E2): `|x|` and `x`
                // are one symbol, and a content that is not a simple symbol
                // (`|a b|`) is a symbol no bare token can spell.
                chars.next();
                let mut inner = String::new();
                loop {
                    match chars.next() {
                        None => {
                            return Err(SmtError::Parse("unterminated quoted symbol".into()));
                        }
                        Some('|') => break,
                        Some('\\') => {
                            return Err(SmtError::Parse(
                                "a quoted symbol may not contain '\\' (SMT-LIB 2.6 section 3.1)"
                                    .into(),
                            ));
                        }
                        Some(c)
                            if ((c as u32) < 0x20 && !matches!(c, '\t' | '\n' | '\r'))
                                || c == '\u{7f}' =>
                        {
                            return Err(SmtError::Parse(format!(
                                "a quoted symbol may not contain the control character U+{:04X}",
                                c as u32
                            )));
                        }
                        Some(c) => inner.push(c),
                    }
                }
                Some(quoted_token(inner))
            }
            c if is_simple_char(c) || matches!(c, ':' | '#') => {
                let mut s = String::new();
                while let Some(c) = chars.peek() {
                    // `:` and `#` only start a word; inside one they make it
                    // a word SMT-LIB does not have, refused below.
                    if !(is_simple_char(c) || matches!(c, ':' | '#'))
                        && !(matches!(c, '"' | '|') && mutated(Mutation::WordKeepsQuote))
                    {
                        break;
                    }
                    s.push(c);
                    chars.next();
                }
                if !is_word(&s) && !mutated(Mutation::WordKeepsQuote) {
                    return Err(SmtError::Parse(format!("'{s}' is not a word of SMT-LIB")));
                }
                Some(Tok::Atom(s))
            }
            c => {
                return Err(SmtError::Parse(format!(
                    "unexpected character U+{:04X}",
                    c as u32
                )));
            }
        };
        pieces.push((piece, start..chars.at()));
    }
    Ok(pieces)
}

/// The shape of a script, for a caller that picks commands out of it.
pub(crate) struct Layout {
    /// Every line comment, `;` included.
    pub(crate) comments: Vec<Range<usize>>,
    /// Every command up to the first `exit`: its first three words (a list
    /// or a quoted symbol among them is an empty word) and where it stands.
    pub(crate) commands: Vec<([String; 3], Range<usize>)>,
}

/// Find the comments and the commands of `src` by the reader's own rules.
pub(crate) fn layout(src: &str) -> Result<Layout, SmtError> {
    let mut out = Layout {
        comments: Vec::new(),
        commands: Vec::new(),
    };
    let (mut depth, mut item, mut start) = (0usize, 0usize, 0usize);
    let mut words: [String; 3] = Default::default();
    for (tok, at) in lex(src)? {
        let Some(tok) = tok else {
            out.comments.push(at);
            continue;
        };
        match tok {
            Tok::Open => {
                if depth == 0 {
                    (item, start) = (0, at.start);
                }
                item += usize::from(depth == 1);
                depth += 1;
            }
            Tok::Close if depth == 0 => {
                return Err(SmtError::Parse("unexpected ')'".into()));
            }
            Tok::Close => {
                depth -= 1;
                if depth == 0 {
                    let words = std::mem::take(&mut words);
                    // A quoted name or a list is no command, although some
                    // readers run `(|exit|)`.
                    if !RESERVED_WORDS.contains(&words[0].as_str())
                        || !has_smt_shape(&words[0], item, Some(&words[1]))
                    {
                        return Err(SmtError::Parse("not an SMT-LIB command".into()));
                    }
                    if words[0] == "exit" {
                        return Ok(out);
                    }
                    out.commands.push((words, start..at.end));
                }
            }
            Tok::Atom(_) | Tok::Quoted(_) if depth == 0 => {
                return Err(SmtError::Parse("a word outside every command".into()));
            }
            Tok::Atom(a) if depth == 1 => {
                if let Some(w) = words.get_mut(item) {
                    *w = a;
                }
                item += 1;
            }
            Tok::Quoted(_) if depth == 1 => item += 1,
            Tok::Atom(_) | Tok::Quoted(_) => {}
        }
    }
    if depth > 0 {
        return Err(SmtError::Parse("unclosed '('".into()));
    }
    Ok(out)
}

/// The operators the reader takes with an index, `((_ zero_extend 8) x)`.
/// Z3 lets a script give these names another meaning.
pub(crate) const INDEXED_OPERATORS: &[&str] = &[
    "extract",
    "zero_extend",
    "sign_extend",
    "rotate_left",
    "rotate_right",
    "repeat",
];

/// The names a command may introduce, without the bars of a quoted one: what
/// a `declare-…` or `define-…` declares, and every `:named` term. For the
/// commands that declare several names it is every word in them: too many,
/// never too few.
pub(crate) fn introduced_names(command: &str) -> Result<Vec<String>, SmtError> {
    let words: Vec<(String, bool)> = tokenize(command)?
        .into_iter()
        .filter_map(|t| match t {
            Tok::Atom(w) => Some((w, false)),
            Tok::Quoted(w) => Some((w, true)),
            Tok::Open | Tok::Close => None,
        })
        .collect();
    let head = words.first().map_or("", |(w, _)| w.as_str());
    let declared = match head {
        "declare-const" | "declare-fun" | "declare-sort" | "define-const" | "define-fun"
        | "define-fun-rec" | "define-sort" => 1,
        h if h.starts_with("declare-") || h.starts_with("define-") => words.len(),
        _ => 0,
    };
    let named = words
        .windows(2)
        .filter(|w| w[0] == (":named".to_string(), false))
        .map(|w| w[1].0.clone());
    // Z3 gives every constructor `c` of a datatype a tester `is-c`.
    let testers = words
        .iter()
        .filter(|_| head.starts_with("declare-datatype"))
        .map(|(w, _)| format!("is-{w}"));
    Ok(words
        .iter()
        .skip(1)
        .take(declared)
        .map(|(w, _)| w.clone())
        .chain(testers)
        .chain(named)
        .collect())
}

/// Parse a whole token stream into the sequence of top-level s-expressions
/// (one per command).
fn parse_sexps(toks: &[Tok]) -> Result<Vec<Sexp>, SmtError> {
    let mut pos = 0;
    let mut out = Vec::new();
    while pos < toks.len() {
        let (s, next) = parse_one(toks, pos)?;
        out.push(s);
        pos = next;
    }
    Ok(out)
}

/// Parse a single s-expression starting at `pos`, returning it and the index
/// just past it.
fn parse_one(toks: &[Tok], pos: usize) -> Result<(Sexp, usize), SmtError> {
    let tok = toks
        .get(pos)
        .ok_or_else(|| SmtError::Parse("unexpected end of input".into()))?;
    match tok {
        Tok::Open => {
            let mut items = Vec::new();
            let mut p = pos + 1;
            loop {
                match toks.get(p) {
                    None => return Err(SmtError::Parse("unclosed '('".into())),
                    Some(Tok::Close) => return Ok((Sexp::List(items), p + 1)),
                    Some(_) => {
                        let (s, next) = parse_one(toks, p)?;
                        items.push(s);
                        p = next;
                    }
                }
            }
        }
        Tok::Close => Err(SmtError::Parse("unexpected ')'".into())),
        Tok::Atom(a) => Ok((Sexp::Atom(a.clone()), pos + 1)),
        Tok::Quoted(q) => Ok((Sexp::Quoted(q.clone()), pos + 1)),
    }
}

// ─── Interpretation ──────────────────────────────────────────────────────────

/// Reader state: the declared variables (name → bit width) accumulated so far.
struct Ctx {
    decls: HashMap<String, u32>,
    /// Names declared with the `Bool` sort (TR-029).
    ///
    /// The core has no boolean variable — [`BoolTerm`] is built from
    /// comparisons, so there is nothing to bind a free `Bool` to. A `Bool`
    /// declaration therefore becomes a **BV1 variable**, and a use of that
    /// name in boolean position becomes `name = #b1`. This mirrors how the
    /// reader already encodes the `true`/`false` literals (as trivial
    /// equalities) and keeps the fragment closed: no new operation, no
    /// `term.rs` change.
    ///
    /// Verus emits exactly this shape for every `by (bit_vector)` obligation
    /// — `(declare-const %%location_label%%0 Bool)` guarding the goal.
    bool_decls: HashSet<String>,
}

impl Ctx {
    /// Compute a term's bit width via the crate's sort-checker, mapping a
    /// sort error to [`SmtError::Solver`]. Used where a rule needs the width
    /// (the rotate-amount constant, the lowering helpers).
    fn width_of(t: &BvTerm) -> Result<u32, SmtError> {
        bv_sort(t).map(|s| s.width).map_err(|e| match e {
            crate::eval::EvalError::UnsupportedWidth(w) if w > 128 => {
                SmtError::TooWide(format!("a {w}-bit term"))
            }
            e => SmtError::Solver(format!("ill-sorted subterm: {e:?}")),
        })
    }

    /// Whether an s-expression is boolean-shaped, so `=` can tell `iff` from
    /// bitvector equality. Structural on purpose: the core has no boolean
    /// sort to consult, and a `Bool`-declared name is the only atom that can
    /// be a boolean leaf.
    fn is_bool_sexp(&self, s: &Sexp) -> bool {
        match s {
            Sexp::Atom(a) if a == "true" || a == "false" => true,
            Sexp::Atom(_) | Sexp::Quoted(_) => {
                symbol(s).is_some_and(|name| self.bool_decls.contains(name))
            }
            // `(ite c p q)` is Bool when its branches are (#312).
            Sexp::List(items) if items.first().and_then(as_atom) == Some("ite") => {
                items.get(2).is_some_and(|b| self.is_bool_sexp(b))
            }
            Sexp::List(items) => matches!(
                items.first().and_then(as_atom),
                Some(
                    "and"
                        | "or"
                        | "not"
                        | "=>"
                        | "="
                        | "distinct"
                        | "bvult"
                        | "bvule"
                        | "bvugt"
                        | "bvuge"
                        | "bvslt"
                        | "bvsle"
                        | "bvsgt"
                        | "bvsge"
                )
            ),
        }
    }

    /// Parse a bitvector-sorted term.
    fn parse_bv(&self, s: &Sexp) -> Result<BvTerm, SmtError> {
        match s {
            Sexp::Atom(a) => self.parse_bv_atom(a),
            Sexp::Quoted(name) => self.parse_bv_name(name),
            Sexp::List(items) => {
                let head = items
                    .first()
                    .ok_or_else(|| SmtError::Parse("empty term list".into()))?;
                match head {
                    // `(_ bvN W)` indexed constant.
                    Sexp::Atom(a) if a == "_" => parse_indexed_const(items),
                    // `((_ op ...) args...)` indexed operator application.
                    Sexp::List(_) => self.parse_indexed_app(items),
                    // `(op args...)` ordinary operator.
                    Sexp::Atom(op) => self.parse_bv_op(op, &items[1..]),
                    // A quoted symbol is never an operator (#281 E2).
                    Sexp::Quoted(q) => Err(SmtError::Unsupported(format!(
                        "operator '{}'",
                        symbol_text(q)
                    ))),
                }
            }
        }
    }

    /// Parse an atomic bitvector term: a `#x`/`#b` literal or a declared name.
    fn parse_bv_atom(&self, a: &str) -> Result<BvTerm, SmtError> {
        if let Some(hex) = a.strip_prefix("#x") {
            if hex.is_empty() || !hex.chars().all(|c| c.is_ascii_hexdigit()) {
                return Err(SmtError::Parse(format!("bad hex literal '{a}'")));
            }
            if hex.len() > 32 {
                return Err(SmtError::TooWide(format!(
                    "a {}-bit hex literal",
                    hex.len() * 4
                )));
            }
            let width = (hex.len() as u32) * 4;
            let value = u128::from_str_radix(hex, 16)
                .map_err(|_| SmtError::Parse(format!("bad hex literal '{a}'")))?;
            return Ok(const_bv(value, width));
        }
        if let Some(bin) = a.strip_prefix("#b") {
            if bin.is_empty() || !bin.chars().all(|c| c == '0' || c == '1') {
                return Err(SmtError::Parse(format!("bad binary literal '{a}'")));
            }
            if bin.len() > 128 {
                return Err(SmtError::TooWide(format!(
                    "a {}-bit binary literal",
                    bin.len()
                )));
            }
            let width = bin.len() as u32;
            let value = u128::from_str_radix(bin, 2)
                .map_err(|_| SmtError::Parse(format!("bad binary literal '{a}'")))?;
            return Ok(const_bv(value, width));
        }
        // A bare token that is not a simple symbol (`0v`, `a,b`) denotes no
        // symbol, so it never reaches a quoted name (`|0v|`, #281 E2).
        if !is_simple_symbol(a) {
            return Err(SmtError::Parse(format!("unknown symbol '{a}'")));
        }
        self.parse_bv_name(a)
    }

    /// A declared bitvector name, by the symbol's content (#281 E2).
    fn parse_bv_name(&self, name: &str) -> Result<BvTerm, SmtError> {
        if self.bool_decls.contains(name) {
            // A `Bool` is not a bitvector (Z3: "Sorts (_ BitVec 1) and Bool
            // are incompatible"), even though it is held as a BV1 (#294).
            return Err(SmtError::Parse(format!(
                "sort mismatch: Bool '{}' used as a bitvector",
                symbol_text(name)
            )));
        }
        match self.decls.get(name) {
            Some(&width) => Ok(BvTerm::Var {
                name: name.to_string(),
                sort: Sort::new(width),
            }),
            None => Err(SmtError::Parse(format!(
                "unknown symbol '{}'",
                symbol_text(name)
            ))),
        }
    }

    /// Parse an ordinary (non-indexed) bitvector operator application.
    fn parse_bv_op(&self, op: &str, args: &[Sexp]) -> Result<BvTerm, SmtError> {
        match op {
            // n-ary, left-associative core ops (as Z3 reads them).
            "bvadd" => self.fold_bv(op, args, |a, b| BvTerm::Add(Box::new(a), Box::new(b))),
            // `bvsub` is BINARY in SMT-LIB's QF_BV ("(bvsub s t) abbreviates
            // (bvadd s (bvneg t))") and in Z3 ("declared arity mismatches
            // supplied arity"); reading it n-ary made `(bvsub x)` mean `x`
            // (found by the parser differential, TR-087).
            "bvsub" => {
                let (a, b) = self.two_bv(op, args)?;
                Ok(BvTerm::Sub(Box::new(a), Box::new(b)))
            }
            "bvmul" => self.fold_bv(op, args, |a, b| BvTerm::Mul(Box::new(a), Box::new(b))),
            "bvand" => self.fold_bv(op, args, |a, b| BvTerm::And(Box::new(a), Box::new(b))),
            "bvor" => self.fold_bv(op, args, |a, b| BvTerm::Or(Box::new(a), Box::new(b))),
            "bvxor" => self.fold_bv(op, args, |a, b| BvTerm::Xor(Box::new(a), Box::new(b))),
            "concat" => {
                let t = self.fold_bv(op, args, |a, b| BvTerm::Concat(Box::new(a), Box::new(b)))?;
                // An intermediate width above 128 answers `unknown` (#313).
                Self::width_of(&t)?;
                Ok(t)
            }

            // Binary core ops.
            "bvudiv" => {
                let (a, b) = self.two_bv(op, args)?;
                Ok(BvTerm::Udiv(Box::new(a), Box::new(b)))
            }
            "bvshl" => {
                let (a, b) = self.two_bv(op, args)?;
                Ok(BvTerm::Shl(Box::new(a), Box::new(b)))
            }
            "bvlshr" => {
                let (a, b) = self.two_bv(op, args)?;
                Ok(BvTerm::Lshr(Box::new(a), Box::new(b)))
            }
            "bvashr" => {
                let (a, b) = self.two_bv(op, args)?;
                Ok(BvTerm::Ashr(Box::new(a), Box::new(b)))
            }

            // The formerly derived ops (#192 phase 5): constructs of the
            // closed fragment with proven rules since v0.28.0. The default
            // `check` path rewrites them into the core before the DAG
            // (`lowering::expand_*`, byte-identical certificates);
            // `--with-query` lowers them as nodes.
            "bvnot" => {
                let x = self.one_bv(op, args)?;
                Ok(BvTerm::Not(Box::new(x)))
            }
            "bvneg" => {
                let x = self.one_bv(op, args)?;
                Ok(BvTerm::Neg(Box::new(x)))
            }
            "bvurem" => {
                let (a, b) = self.two_bv(op, args)?;
                Ok(BvTerm::Urem(Box::new(a), Box::new(b)))
            }
            "bvsdiv" => {
                let (a, b) = self.two_bv(op, args)?;
                Ok(BvTerm::Sdiv(Box::new(a), Box::new(b)))
            }
            "bvsrem" => {
                let (a, b) = self.two_bv(op, args)?;
                Ok(BvTerm::Srem(Box::new(a), Box::new(b)))
            }

            // The bool→BV bridge.
            "ite" => {
                if args.len() != 3 {
                    return Err(SmtError::Parse(format!(
                        "ite takes 3 args, got {}",
                        args.len()
                    )));
                }
                let cond = self.parse_bool(&args[0])?;
                let then_ = self.parse_bv(&args[1])?;
                let else_ = self.parse_bv(&args[2])?;
                Ok(BvTerm::Ite {
                    cond: Box::new(cond),
                    then_: Box::new(then_),
                    else_: Box::new(else_),
                })
            }

            other => Err(SmtError::Unsupported(format!(
                "bitvector operator '{other}'"
            ))),
        }
    }

    /// Parse an indexed operator application `((_ op ...) args...)`.
    fn parse_indexed_app(&self, items: &[Sexp]) -> Result<BvTerm, SmtError> {
        let Sexp::List(op) = &items[0] else {
            return Err(SmtError::Parse("expected indexed operator".into()));
        };
        // op = [_ , name, index, ...]
        if op.first().and_then(as_atom) != Some("_") {
            return Err(SmtError::Unsupported("non-'_' indexed operator".into()));
        }
        let name = op
            .get(1)
            .and_then(as_atom)
            .ok_or_else(|| SmtError::Parse("missing indexed operator name".into()))?;
        let idx = |n: usize| -> Result<u32, SmtError> {
            op.get(n)
                .and_then(as_atom)
                .and_then(numeral::<u32>)
                .ok_or_else(|| SmtError::Parse(format!("bad index {n} on '{name}'")))
        };
        let arg = |this: &Self| -> Result<BvTerm, SmtError> {
            if items.len() != 2 {
                return Err(SmtError::Parse(format!("'{name}' takes 1 argument")));
            }
            this.parse_bv(&items[1])
        };
        // Exactly the operator's own indices: a surplus index used to be
        // ignored (`((_ zero_extend 1 2) x)`; Z3: "invalid zero_extend
        // application"; found by the parser differential, TR-087).
        let want = if name == "extract" { 2 } else { 1 };
        if matches!(
            name,
            "extract" | "zero_extend" | "sign_extend" | "rotate_left" | "rotate_right"
        ) && op.len() != 2 + want
        {
            return Err(SmtError::Parse(format!(
                "'{name}' takes {want} index(es), got {}",
                op.len().saturating_sub(2)
            )));
        }
        match name {
            "extract" => {
                let (hi, lo) = (idx(2)?, idx(3)?);
                let x = arg(self)?;
                // SMT-LIB: `w > hi >= lo` (Z3: "invalid extract
                // application"). The solver already answered `unknown` on
                // such a term; the reader now refuses it (TR-087).
                let w = Self::width_of(&x)?;
                if lo > hi || hi >= w {
                    return Err(SmtError::Parse(format!(
                        "extract {hi} {lo} of a {w}-bit term"
                    )));
                }
                Ok(BvTerm::Extract {
                    hi,
                    lo,
                    arg: Box::new(x),
                })
            }
            "zero_extend" | "sign_extend" => {
                // The count may exceed u32 (saturated); the result width
                // is checked here, in u64, before any `width + by`
                // addition — above 128 it answers `unknown` (#313).
                let by = op
                    .get(2)
                    .and_then(as_atom)
                    .and_then(width_numeral)
                    .ok_or_else(|| SmtError::Parse(format!("bad index 2 on '{name}'")))?;
                let x = arg(self)?;
                let w = Self::width_of(&x)?;
                if u64::from(w) + u64::from(by) > 128 {
                    return Err(SmtError::TooWide(format!(
                        "'{name} {by}' of a {w}-bit term"
                    )));
                }
                let arg = Box::new(x);
                Ok(if name == "zero_extend" {
                    BvTerm::ZeroExt { by, arg }
                } else {
                    BvTerm::SignExt { by, arg }
                })
            }
            "rotate_right" => {
                // SMT-LIB's amount is a CONSTANT k; the core Rotr rotates by a
                // term, so materialize it as a same-width constant — reduced
                // mod w FIRST: a k >= 2^w would otherwise be truncated to
                // k mod 2^w, which differs from k mod w at non-power-of-two
                // widths (fixed 0.22.1).
                let k = idx(2)?;
                let x = arg(self)?;
                let w = Self::width_of(&x)?;
                let k = (k as u128) % w as u128;
                Ok(BvTerm::Rotr(Box::new(x), Box::new(const_bv(k, w))))
            }
            "rotate_left" => {
                // rotate_left k: reduce k mod w (see rotate_right), then the
                // `Rotl` construct (#192 phase 5; proven rule `blast_rotl`,
                // exact at every width — the default path rewrites it as
                // `lowering::rewrite_rotl`, which is exact at every width
                // too).
                let k = idx(2)?;
                let x = arg(self)?;
                let w = Self::width_of(&x)?;
                let k = if mutated(Mutation::RotlNoMod) {
                    k as u128
                } else {
                    (k as u128) % w as u128
                };
                Ok(BvTerm::Rotl(Box::new(x), Box::new(const_bv(k, w))))
            }
            other => Err(SmtError::Unsupported(format!("indexed operator '{other}'"))),
        }
    }

    /// Parse a boolean-sorted term (a predicate or a connective).
    fn parse_bool(&self, s: &Sexp) -> Result<BoolTerm, SmtError> {
        match s {
            // No boolean literal exists in the core; encode via a trivial
            // equality so `true`/`false` still round-trip.
            Sexp::Atom(a) if a == "true" => Ok(BoolTerm::Eq(
                Box::new(const_bv(0, 1)),
                Box::new(const_bv(0, 1)),
            )),
            Sexp::Atom(a) if a == "false" => Ok(BoolTerm::Eq(
                Box::new(const_bv(0, 1)),
                Box::new(const_bv(1, 1)),
            )),
            // A `Bool`-declared name reads as `name = #b1` (see
            // `Ctx::bool_decls`). Verus guards every by(bit_vector) goal
            // with `(declare-const %%location_label%%N Bool)`. The name is
            // the symbol's content, so `|p|`, `p` and `|a b|` all resolve.
            Sexp::Atom(_) | Sexp::Quoted(_)
                if symbol(s).is_some_and(|name| self.bool_decls.contains(name)) =>
            {
                let name = symbol(s).unwrap_or_default();
                Ok(BoolTerm::Eq(
                    Box::new(BvTerm::Var {
                        name: name.to_string(),
                        sort: Sort::new(1),
                    }),
                    Box::new(const_bv(1, 1)),
                ))
            }
            Sexp::Atom(other) => Err(SmtError::Unsupported(format!("boolean atom '{other}'"))),
            Sexp::Quoted(other) => Err(SmtError::Unsupported(format!(
                "boolean atom '{}'",
                symbol_text(other)
            ))),
            Sexp::List(items) => {
                let op = items
                    .first()
                    .and_then(as_atom)
                    .ok_or_else(|| SmtError::Parse("bad predicate".into()))?;
                let args = &items[1..];
                match op {
                    // SMT-LIB `=` is polymorphic. On bitvectors it is the
                    // core's Eq; on BOOLEANS it is `iff`, which is how Verus
                    // encodes `<==>` — and gale's mpu.rs power-of-two lemma is
                    // a biconditional, so this is not a corner case.
                    "=" if args.iter().all(|a| self.is_bool_sexp(a)) => {
                        if args.len() < 2 {
                            return Err(SmtError::Parse("'=' needs two arguments".into()));
                        }
                        let terms = args
                            .iter()
                            .map(|a| self.parse_bool(a))
                            .collect::<Result<Vec<_>, _>>()?;
                        // Chain, as SMT-LIB does: (= a b c) == (and (= a b) (= b c)).
                        let mut acc: Option<BoolTerm> = None;
                        for w in terms.windows(2) {
                            let e = iff(&w[0], &w[1]);
                            acc = Some(match acc {
                                None => e,
                                Some(p) => BoolTerm::And(Box::new(p), Box::new(e)),
                            });
                        }
                        Ok(acc.expect("len >= 2"))
                    }
                    "=" => self.chain_eq(args),
                    // SMT-LIB `=>` is n-ary and RIGHT-associative:
                    // (=> a b c) == (=> a (=> b c)). Expressed with the core's
                    // existing Not/Or — no new operation enters the fragment.
                    "=>" => {
                        // At least two: `(=> p)` is not SMT-LIB (Z3: "Wrong
                        // number of arguments (1)"); it used to read as `p`
                        // (found by the parser differential, TR-087).
                        if args.len() < 2 {
                            return Err(SmtError::Parse("'=>' needs at least 2 arguments".into()));
                        }
                        let mut terms = args
                            .iter()
                            .map(|a| self.parse_bool(a))
                            .collect::<Result<Vec<_>, _>>()?;
                        if mutated(Mutation::ImpliesLeftAssoc) {
                            let mut it = terms.into_iter();
                            let mut acc = it.next().expect("non-empty");
                            for q in it {
                                acc = BoolTerm::Or(
                                    Box::new(BoolTerm::Not(Box::new(acc))),
                                    Box::new(q),
                                );
                            }
                            return Ok(acc);
                        }
                        let mut acc = terms.pop().expect("non-empty");
                        while let Some(p) = terms.pop() {
                            acc = BoolTerm::Or(Box::new(BoolTerm::Not(Box::new(p))), Box::new(acc));
                        }
                        Ok(acc)
                    }
                    "distinct" => self.all_distinct(args),
                    // `ite` at sort Bool (#312): `(or (and c p) (and (not c)
                    // q))`, built from the core's connectives — no new
                    // operation. A non-Bool branch is refused by
                    // `parse_bool` itself (mixed sorts stay an error).
                    "ite" => {
                        if args.len() != 3 {
                            return Err(SmtError::Parse(format!(
                                "ite takes 3 args, got {}",
                                args.len()
                            )));
                        }
                        let c = self.parse_bool(&args[0])?;
                        let p = self.parse_bool(&args[1])?;
                        let q = self.parse_bool(&args[2])?;
                        Ok(BoolTerm::Or(
                            Box::new(BoolTerm::And(Box::new(c.clone()), Box::new(p))),
                            Box::new(BoolTerm::And(
                                Box::new(BoolTerm::Not(Box::new(c))),
                                Box::new(q),
                            )),
                        ))
                    }
                    "bvult" => self.cmp(args, BoolTerm::Ult),
                    "bvule" => self.cmp(args, BoolTerm::Ule),
                    "bvugt" => self.cmp(args, BoolTerm::Ugt),
                    "bvuge" => self.cmp(args, BoolTerm::Uge),
                    "bvslt" if mutated(Mutation::SltAsUlt) => self.cmp(args, BoolTerm::Ult),
                    "bvslt" => self.cmp(args, BoolTerm::Slt),
                    "bvsle" => self.cmp(args, BoolTerm::Sle),
                    "bvsgt" => self.cmp(args, BoolTerm::Sgt),
                    "bvsge" => self.cmp(args, BoolTerm::Sge),
                    "not" => {
                        if args.len() != 1 {
                            return Err(SmtError::Parse("not takes 1 arg".into()));
                        }
                        Ok(BoolTerm::Not(Box::new(self.parse_bool(&args[0])?)))
                    }
                    "and" => {
                        self.fold_bool("and", args, |a, b| BoolTerm::And(Box::new(a), Box::new(b)))
                    }
                    "or" => {
                        self.fold_bool("or", args, |a, b| BoolTerm::Or(Box::new(a), Box::new(b)))
                    }
                    other => Err(SmtError::Unsupported(format!("predicate '{other}'"))),
                }
            }
        }
    }

    /// `(= a b c ...)` → conjunction of consecutive equalities.
    fn chain_eq(&self, args: &[Sexp]) -> Result<BoolTerm, SmtError> {
        let bvs = self.parse_bv_list(args)?;
        if bvs.len() < 2 {
            return Err(SmtError::Parse("'=' needs at least 2 arguments".into()));
        }
        let eq = |a: &BvTerm, b: &BvTerm| BoolTerm::Eq(Box::new(a.clone()), Box::new(b.clone()));
        let mut acc = eq(&bvs[0], &bvs[1]);
        let pairs = if mutated(Mutation::ChainEqDropLast) {
            bvs.len().saturating_sub(2).max(1)
        } else {
            bvs.len() - 1
        };
        for pair in bvs.windows(2).take(pairs).skip(1) {
            acc = BoolTerm::And(Box::new(acc), Box::new(eq(&pair[0], &pair[1])));
        }
        Ok(acc)
    }

    /// `(distinct a b c ...)` → conjunction of all pairwise disequalities.
    fn all_distinct(&self, args: &[Sexp]) -> Result<BoolTerm, SmtError> {
        // `distinct` is polymorphic: over Bool it is the pairwise
        // conjunction of `(not (= bi bj))` (#312).
        if !args.is_empty() && args.iter().all(|a| self.is_bool_sexp(a)) {
            if args.len() < 2 {
                return Err(SmtError::Parse(
                    "'distinct' needs at least 2 arguments".into(),
                ));
            }
            let bs = args
                .iter()
                .map(|a| self.parse_bool(a))
                .collect::<Result<Vec<_>, _>>()?;
            let mut acc: Option<BoolTerm> = None;
            for i in 0..bs.len() {
                for j in (i + 1)..bs.len() {
                    let ne = BoolTerm::Not(Box::new(iff(&bs[i], &bs[j])));
                    acc = Some(match acc {
                        None => ne,
                        Some(prev) => BoolTerm::And(Box::new(prev), Box::new(ne)),
                    });
                }
            }
            return Ok(acc.expect("len >= 2 guarantees at least one pair"));
        }
        let bvs = self.parse_bv_list(args)?;
        if bvs.len() < 2 {
            return Err(SmtError::Parse(
                "'distinct' needs at least 2 arguments".into(),
            ));
        }
        let mut acc: Option<BoolTerm> = None;
        for i in 0..bvs.len() {
            for j in (i + 1)..bvs.len() {
                let ne = BoolTerm::Ne(Box::new(bvs[i].clone()), Box::new(bvs[j].clone()));
                acc = Some(match acc {
                    None => ne,
                    Some(prev) => BoolTerm::And(Box::new(prev), Box::new(ne)),
                });
            }
        }
        Ok(acc.expect("len >= 2 guarantees at least one pair"))
    }

    /// A binary bitvector comparison predicate.
    fn cmp(
        &self,
        args: &[Sexp],
        f: impl Fn(Box<BvTerm>, Box<BvTerm>) -> BoolTerm,
    ) -> Result<BoolTerm, SmtError> {
        let (a, b) = self.two_bv("comparison", args)?;
        Ok(f(Box::new(a), Box::new(b)))
    }

    /// Parse every argument as a bitvector term.
    fn parse_bv_list(&self, args: &[Sexp]) -> Result<Vec<BvTerm>, SmtError> {
        args.iter().map(|a| self.parse_bv(a)).collect()
    }

    /// Fold `>=1` bitvector arguments left-associatively with `f`.
    fn fold_bv(
        &self,
        op: &str,
        args: &[Sexp],
        f: impl Fn(BvTerm, BvTerm) -> BvTerm,
    ) -> Result<BvTerm, SmtError> {
        let mut it = self.parse_bv_list(args)?.into_iter();
        let mut acc = it
            .next()
            .ok_or_else(|| SmtError::Parse(format!("'{op}' needs at least 1 argument")))?;
        for next in it {
            acc = f(acc, next);
        }
        Ok(acc)
    }

    /// Fold `>=1` boolean arguments left-associatively with `f`.
    fn fold_bool(
        &self,
        op: &str,
        args: &[Sexp],
        f: impl Fn(BoolTerm, BoolTerm) -> BoolTerm,
    ) -> Result<BoolTerm, SmtError> {
        let mut acc: Option<BoolTerm> = None;
        for a in args {
            let t = self.parse_bool(a)?;
            acc = Some(match acc {
                None => t,
                Some(prev) => f(prev, t),
            });
        }
        acc.ok_or_else(|| SmtError::Parse(format!("'{op}' needs at least 1 argument")))
    }

    /// Parse exactly one bitvector argument.
    fn one_bv(&self, op: &str, args: &[Sexp]) -> Result<BvTerm, SmtError> {
        if args.len() != 1 {
            return Err(SmtError::Parse(format!(
                "'{op}' takes 1 argument, got {}",
                args.len()
            )));
        }
        self.parse_bv(&args[0])
    }

    /// Parse exactly two bitvector arguments.
    fn two_bv(&self, op: &str, args: &[Sexp]) -> Result<(BvTerm, BvTerm), SmtError> {
        if args.len() != 2 {
            return Err(SmtError::Parse(format!(
                "'{op}' takes 2 arguments, got {}",
                args.len()
            )));
        }
        Ok((self.parse_bv(&args[0])?, self.parse_bv(&args[1])?))
    }
}

/// Build a `width`-bit constant.
fn const_bv(value: u128, width: u32) -> BvTerm {
    BvTerm::Const {
        value,
        sort: Sort::new(width),
    }
}

/// Parse a `(_ bvN W)` indexed constant.
fn parse_indexed_const(items: &[Sexp]) -> Result<BvTerm, SmtError> {
    // items = [_ , bvN, W], exactly: `(_ bv1 8 9)` used to ignore the `9`
    // (Z3: "invalid bit-vector constant"; TR-087).
    if items.len() != 3 {
        return Err(SmtError::Parse("'(_ bvN W)' takes exactly N and W".into()));
    }
    let name = items
        .get(1)
        .and_then(as_atom)
        .ok_or_else(|| SmtError::Parse("bad '(_ bvN W)' constant".into()))?;
    let digits = name
        .strip_prefix("bv")
        .ok_or_else(|| SmtError::Unsupported(format!("indexed identifier '(_ {name} ...)'")))?;
    if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
        return Err(SmtError::Parse(format!("bad bitvector constant '{name}'")));
    }
    let width = items
        .get(2)
        .and_then(as_atom)
        .and_then(width_numeral)
        .ok_or_else(|| SmtError::Parse("missing width in '(_ bvN W)'".into()))?;
    if width == 0 {
        return Err(SmtError::Parse(
            "'(_ bvN 0)': a bitvector width is at least 1".into(),
        ));
    }
    if width > 128 {
        return Err(SmtError::TooWide(format!("'(_ {name} {width})'")));
    }
    let value = numeral::<u128>(digits)
        .ok_or_else(|| SmtError::Parse(format!("bad bitvector constant '{name}'")))?;
    Ok(const_bv(value, width))
}

/// An SMT-LIB numeral: ASCII digits only. Rust's `parse` also takes a
/// leading `+` (`bv+5`), which SMT-LIB and Z3 do not (TR-087).
fn numeral<T: std::str::FromStr>(s: &str) -> Option<T> {
    if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    s.parse().ok()
}

/// A width numeral: ASCII digits, saturating at `u32::MAX` so that an absurd
/// width is still "a width above 128" (`unknown`, #313) and not a parse error.
fn width_numeral(s: &str) -> Option<u32> {
    if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    Some(s.parse().unwrap_or(u32::MAX))
}

/// Parse a `(_ BitVec N)` sort, returning its width.
fn parse_sort(s: &Sexp) -> Result<u32, SmtError> {
    if let Sexp::List(items) = s
        && items.len() == 3
        && as_atom(&items[0]) == Some("_")
        && as_atom(&items[1]) == Some("BitVec")
    {
        // A width is at least 1 (Z3: "bit-vector size must be greater than
        // zero"); `(_ BitVec 0)` used to be accepted (TR-087).
        return as_atom(&items[2])
            .and_then(width_numeral)
            .filter(|&w| w > 0)
            .ok_or_else(|| SmtError::Parse("bad BitVec width".into()));
    }
    // `Bool` is admitted as a 1-bit variable (see `Ctx::bool_decls`): the core
    // has no boolean variable, so a `Bool` declaration becomes a BV1 whose
    // boolean reading is `name = #b1`. Verus guards every `by (bit_vector)`
    // goal with one, so refusing it would reject the real VCs outright.
    if as_atom(s) == Some("Bool") {
        return Ok(1);
    }
    Err(SmtError::Unsupported("non-BitVec sort".into()))
}

/// Read an SMT-LIB2 QF_BV script, execute its commands, and return the
/// [`Outcome`] (the `check-sat` verdict plus the declared variables).
///
/// This performs no I/O: it takes the whole script as a string and is safe to
/// call on any target (the CLI wraps it with stdin/file reading and exit
/// codes). Any construct outside the supported subset yields an [`SmtError`].
pub fn solve_str(input: &str) -> Result<Outcome, SmtError> {
    let (result, declared) = run_script(input, |solver| solver.check())?;
    Ok(Outcome { result, declared })
}

/// The witness-carrying twin of [`solve_str`] (TR-038): identical reader,
/// but `check-sat` runs [`Solver::check_with_witness`], so a `Sat` comes
/// back with an independently re-checkable [`crate::witness::SatCertificate`].
/// The CLI runs this (both verdict directions are evidence at the command
/// line, #162 / TR-045) and the fuzz oracle uses it to demand that every
/// fuzz-found verdict — both directions — re-checks through the trusted crate.
pub fn solve_str_with_witness(input: &str) -> Result<WitnessOutcome, SmtError> {
    run_script(input, |solver| solver.check_with_witness())
}

/// The query-carrying twin of [`solve_str_with_witness`] (#192 phase 4):
/// `check-sat` runs [`Solver::check_with_query`], so an `Unsat` comes back
/// as a [`crate::query::QueryCertificate`] (the certificate plus the
/// lowered query the trusted crate re-checked). The CLI runs this under
/// `--with-query`.
pub fn solve_str_with_query(input: &str) -> Result<QueryOutcome, SmtError> {
    run_script(input, |solver| solver.check_with_query())
}

/// [`solve_str_with_query`]'s result: the last `check-sat`'s query-carrying
/// verdict (if any) plus the declared variables.
pub type QueryOutcome = (Option<crate::query::QueryCheckResult>, Vec<(String, u32)>);

/// The term-carrying twin of [`solve_str_with_query`] (#192 phase 7):
/// `check-sat` runs [`Solver::check_with_term`], so a decided verdict
/// comes back with the query AND the term it was lowered from, both
/// re-checked by the trusted crate. The CLI runs this under `--with-term`.
pub fn solve_str_with_term(input: &str) -> Result<TermOutcome, SmtError> {
    run_script(input, |solver| solver.check_with_term())
}

/// [`solve_str_with_term`]'s result: the last `check-sat`'s term-carrying
/// verdict (if any) plus the declared variables.
pub type TermOutcome = (Option<crate::query::TermCheckResult>, Vec<(String, u32)>);

/// The assertions active at the script's last `check-sat`, plus the declared
/// variables, without solving. Same reader as [`solve_str`]. The fuzz target
/// uses this to brute-force small queries through the evaluator, an oracle
/// independent of the bit-blaster that can see encoding bugs (#187, #182).
#[allow(clippy::type_complexity)] // (assertions, declarations); an alias obscures more than it helps
pub fn assertions_at_check_sat(
    input: &str,
) -> Result<(Option<Vec<crate::term::BoolTerm>>, Vec<(String, u32)>), SmtError> {
    run_script(input, |solver| solver.assertions().to_vec())
}

/// [`solve_str_with_witness`]'s result: the last `check-sat`'s
/// witness-carrying verdict (if any) plus the declared variables.
pub type WitnessOutcome = (
    Option<crate::witness::WitnessCheckResult>,
    Vec<(String, u32)>,
);

/// Record `name`'s sort as `Bool` or bitvector, refusing a redeclaration at
/// the other sort: `Bool` and `(_ BitVec 1)` are both held at width 1, so
/// the width check alone cannot tell them apart (#294).
fn declare_sort(ctx: &mut Ctx, name: &str, is_bool: bool) -> Result<(), SmtError> {
    if ctx.decls.contains_key(name) && ctx.bool_decls.contains(name) != is_bool {
        return Err(SmtError::Solver(format!(
            "redeclaration of '{name}' at another sort ({} after {})",
            if is_bool { "Bool" } else { "a bitvector" },
            if is_bool { "a bitvector" } else { "Bool" }
        )));
    }
    if is_bool {
        ctx.bool_decls.insert(name.to_string());
    }
    Ok(())
}

/// Shared reader loop: parse and execute the script, running `check` at
/// each `check-sat`. Returns the last check's result and the declarations.
#[allow(clippy::type_complexity)] // (last-verdict, declarations) pair; a generic alias obscures more than it helps
fn run_script<R>(
    input: &str,
    check: impl Fn(&Solver) -> R,
) -> Result<(Option<R>, Vec<(String, u32)>), SmtError> {
    run_script_full(input, check).map(|r| (r.result, r.declared))
}

/// Everything one reader run produced: [`run_script`]'s pair plus the
/// assertions of the whole script (through `exit` or the end) and the
/// `Bool`-declared names.
struct ScriptRun<R> {
    result: Option<R>,
    declared: Vec<(String, u32)>,
    assertions: Vec<BoolTerm>,
    bool_names: Vec<String>,
    too_wide: bool,
}

/// What the reader made of a whole script, without solving (#281 E0): the
/// input of the Z3 parser differential (`oracle::front`, TR-087). Untrusted
/// and read-only — no verdict path consumes it.
#[derive(Clone, Debug)]
pub struct ScriptReading {
    /// Every asserted term, one per `assert` command, in script order, up to
    /// `exit` or the end of the script (not only up to a `check-sat`).
    pub assertions: Vec<BoolTerm>,
    /// Every declaration as read, in order, repeats included (an identical
    /// redeclaration appears twice, #139).
    pub declared: Vec<(String, u32)>,
    /// The `Bool`-declared names: each is held as a BV1 variable of the same
    /// name, read as `name = #b1` in boolean position (`Ctx::bool_decls`).
    pub bool_names: Vec<String>,
    /// Some assertion held a bit-width outside 1..=128 that the reader does
    /// not model (#313). The solver answers `unknown` on such a script; the
    /// assertion is read as an ill-sorted placeholder, so the tree is not a
    /// reading of the text and a differential must not compare it.
    pub too_wide: bool,
}

/// Read a whole script with the same reader as [`solve_str`] and return what
/// it made of it, without solving. See [`ScriptReading`].
pub fn read_script(input: &str) -> Result<ScriptReading, SmtError> {
    let r = run_script_full(input, |_| ())?;
    Ok(ScriptReading {
        assertions: r.assertions,
        declared: r.declared,
        bool_names: r.bool_names,
        too_wide: r.too_wide,
    })
}

/// The reader loop behind [`run_script`] and [`read_script`].
fn run_script_full<R>(input: &str, check: impl Fn(&Solver) -> R) -> Result<ScriptRun<R>, SmtError> {
    let toks = tokenize(input)?;
    let sexps = parse_sexps(&toks)?;

    // ordeal answers one query per script (#321): a second `check-sat`
    // (before `exit`) would get no answer of its own, so the script is
    // refused before anything is solved, instead of answering only the last.
    let check_sats = sexps
        .iter()
        .map(|s| match s {
            Sexp::List(items) => items.first().and_then(as_atom),
            _ => None,
        })
        .take_while(|head| *head != Some("exit"))
        .filter(|head| *head == Some("check-sat"))
        .count();
    if check_sats > 1 {
        return Err(SmtError::Unsupported(format!(
            "more than one check-sat ({check_sats}); ordeal reads one query per script"
        )));
    }

    let mut ctx = Ctx {
        decls: HashMap::new(),
        bool_decls: HashSet::new(),
    };
    let mut declared: Vec<(String, u32)> = Vec::new();
    let mut solver = Solver::new();
    let mut result: Option<R> = None;
    let mut too_wide = false;

    for s in &sexps {
        let items = match s {
            Sexp::List(items) if !items.is_empty() => items,
            _ => return Err(SmtError::Parse("expected a command list".into())),
        };
        let cmd = as_atom(&items[0]).ok_or_else(|| SmtError::Parse("bad command head".into()))?;
        if !has_smt_shape(cmd, items.len(), items.get(1).and_then(as_atom))
            && !mutated(Mutation::WordKeepsQuote)
        {
            return Err(SmtError::Parse(format!(
                "'{cmd}' does not have the arguments SMT-LIB gives it"
            )));
        }
        match cmd {
            // Accepted / ignored preamble.
            "set-logic" | "set-info" | "set-option" => {}

            "declare-const" => {
                // (declare-const name (_ BitVec N))  |  (declare-const name Bool)
                // Exactly three items — trailing garbage is a malformed
                // declaration, not ignorable (fuzz-found, #139).
                if items.len() != 3 {
                    return Err(SmtError::Solver(format!(
                        "declare-const takes exactly a name and a sort, got {} items",
                        items.len()
                    )));
                }
                let name = decl_name(items, 1)?;
                let sort = item(items, 2, "declare-const")?;
                let width = parse_sort(sort)?;
                // SMT-LIB forbids redeclaration. Tolerate the byte-identical
                // width (idempotent, appears in concatenated logs) but a
                // DIFFERENT width would let one name denote two widths and
                // previously drove a blaster panic (fuzz-found, #139).
                if let Some(&prev) = ctx.decls.get(&name)
                    && prev != width
                {
                    return Err(SmtError::Solver(format!(
                        "redeclaration of '{name}' at width {width} (previously {prev})"
                    )));
                }
                declare_sort(&mut ctx, &name, as_atom(sort) == Some("Bool"))?;
                ctx.decls.insert(name.clone(), width);
                declared.push((name, width));
            }
            "declare-fun" => {
                // (declare-fun name () (_ BitVec N)) — only nullary funcs,
                // exactly four items (same strictness as declare-const).
                if items.len() != 4 {
                    return Err(SmtError::Solver(format!(
                        "declare-fun takes exactly a name, parameter list and sort, got {} items",
                        items.len()
                    )));
                }
                let name = decl_name(items, 1)?;
                match item(items, 2, "declare-fun")? {
                    Sexp::List(p) if p.is_empty() => {}
                    _ => {
                        return Err(SmtError::Unsupported(
                            "declare-fun with parameters (uninterpreted function)".into(),
                        ));
                    }
                }
                let sort = item(items, 3, "declare-fun")?;
                let width = parse_sort(sort)?;
                if let Some(&prev) = ctx.decls.get(&name)
                    && prev != width
                {
                    return Err(SmtError::Solver(format!(
                        "redeclaration of '{name}' at width {width} (previously {prev})"
                    )));
                }
                declare_sort(&mut ctx, &name, as_atom(sort) == Some("Bool"))?;
                ctx.decls.insert(name.clone(), width);
                declared.push((name, width));
            }
            "assert" => {
                // Exactly one term: `(assert true false)` used to drop the
                // `false` (Z3: "invalid assert command, ')' expected";
                // found by the parser differential, TR-087).
                if items.len() != 2 {
                    return Err(SmtError::Parse(format!(
                        "assert takes exactly one term, got {}",
                        items.len() - 1
                    )));
                }
                match ctx.parse_bool(item(items, 1, "assert")?) {
                    Ok(term) => solver.assert(term),
                    // A width outside 1..=128 (#313): the README contract is
                    // `unknown`. The assertion cannot be built, so a term the
                    // solver itself answers `Unknown` on (a variable above
                    // the width cap, the declared-129-bit path) stands in:
                    // the verdict degrades to `Unknown` through the same
                    // gate, never to a decided answer about a query the
                    // reader did not build.
                    Err(SmtError::TooWide(_)) => {
                        too_wide = true;
                        let v = BvTerm::Var {
                            name: "|too wide|".into(),
                            sort: Sort::new(129),
                        };
                        solver.assert(BoolTerm::Eq(Box::new(v.clone()), Box::new(v)));
                    }
                    Err(e) => return Err(e),
                }
            }
            "check-sat" => {
                result = Some(check(&solver));
            }
            // Model queries: accepted; the CLI prints the model on `sat`.
            "get-model" | "get-value" => {}
            "exit" => break,

            // Everything else is out of scope — never silently ignored.
            "push" | "pop" | "reset" | "reset-assertions" | "get-assertions" | "get-unsat-core"
            | "get-proof" => {
                return Err(SmtError::Unsupported(format!("command '{cmd}'")));
            }
            other => return Err(SmtError::Unsupported(format!("command '{other}'"))),
        }
    }

    let mut bool_names: Vec<String> = ctx.bool_decls.into_iter().collect();
    bool_names.sort();
    Ok(ScriptRun {
        result,
        declared,
        assertions: solver.assertions().to_vec(),
        bool_names,
        too_wide,
    })
}

/// Fetch command argument `n`, or a parse error naming the command.
fn item<'a>(items: &'a [Sexp], n: usize, cmd: &str) -> Result<&'a Sexp, SmtError> {
    items
        .get(n)
        .ok_or_else(|| SmtError::Parse(format!("'{cmd}' is missing an argument")))
}

/// Every symbol a declaration may not take (#315): the reserved words and
/// command names of SMT-LIB 2.6 §3.1, the symbols of Core and
/// FixedSizeBitVectors (and the QF_BV extensions), the logic and sort names,
/// SMT-LIB 2.7's additions, and common solver builtins. Matched after
/// unquoting, because `|w|` and `w` are one symbol. Reference: the echo
/// printer's list (`ordeal-lrat`, `reservedWords`), mirrored here by hand —
/// the reader does not depend on that crate.
const RESERVED_SYMBOLS: &[&str] = &[
    // reserved words
    "!",
    "_",
    "as",
    "BINARY",
    "DECIMAL",
    "exists",
    "HEXADECIMAL",
    "forall",
    "let",
    "match",
    "NUMERAL",
    "par",
    "STRING",
    // command names
    "assert",
    "check-sat",
    "check-sat-assuming",
    "declare-const",
    "declare-datatype",
    "declare-datatypes",
    "declare-fun",
    "declare-sort",
    "define-fun",
    "define-fun-rec",
    "define-funs-rec",
    "define-sort",
    "echo",
    "exit",
    "get-assertions",
    "get-assignment",
    "get-info",
    "get-model",
    "get-option",
    "get-proof",
    "get-unsat-assumptions",
    "get-unsat-core",
    "get-value",
    "pop",
    "push",
    "reset",
    "reset-assertions",
    "set-info",
    "set-logic",
    "set-option",
    // Core, logic and sort names
    "Bool",
    "true",
    "false",
    "not",
    "=>",
    "and",
    "or",
    "xor",
    "=",
    "distinct",
    "ite",
    "QF_BV",
    "QF_ABV",
    "QF_AUFBV",
    "Array",
    "select",
    "store",
    "BitVec",
    // FixedSizeBitVectors and QF_BV extensions
    "concat",
    "extract",
    "repeat",
    "zero_extend",
    "sign_extend",
    "rotate_left",
    "rotate_right",
    "bvnot",
    "bvneg",
    "bvand",
    "bvor",
    "bvxor",
    "bvnand",
    "bvnor",
    "bvxnor",
    "bvcomp",
    "bvadd",
    "bvsub",
    "bvmul",
    "bvudiv",
    "bvurem",
    "bvsdiv",
    "bvsrem",
    "bvsmod",
    "bvshl",
    "bvlshr",
    "bvashr",
    "bvult",
    "bvule",
    "bvugt",
    "bvuge",
    "bvslt",
    "bvsle",
    "bvsgt",
    "bvsge",
    // SMT-LIB 2.7 and solver builtins
    "bvnego",
    "bvuaddo",
    "bvsaddo",
    "bvumulo",
    "bvsmulo",
    "bvusubo",
    "bvssubo",
    "bvsdivo",
    "lambda",
    "define-const",
    "bvredor",
    "bvredand",
    "bv2int",
    "int2bv",
    "bv2nat",
    "nat2bv",
];

/// Read a declaration's name: a symbol, held as its content (`x`, `|x|`
/// and `|a b|` are the names `x`, `x` and `a b`; #281 E2). A reserved word
/// or theory symbol, bare or quoted, is refused (#315), and so is a bare
/// token that is not a simple symbol (`0v`, `#x01`: SMT-LIB does not lex
/// them as one symbol, and only `|0v|` names the symbol `0v`).
fn decl_name(items: &[Sexp], n: usize) -> Result<String, SmtError> {
    let it = item(items, n, "declaration")?;
    let reserved = |w: &str| {
        SmtError::Parse(format!(
            "'{w}' is a reserved word or theory symbol and cannot be declared"
        ))
    };
    let name = match (symbol(it), as_atom(it)) {
        (Some(name), _) => name,
        (None, Some(a)) if RESERVED_SYMBOLS.contains(&a) => return Err(reserved(a)),
        (None, _) => {
            return Err(SmtError::Parse("declaration name must be a symbol".into()));
        }
    };
    if RESERVED_SYMBOLS.contains(&name) {
        return Err(reserved(name));
    }
    Ok(name.to_string())
}

/// `a <-> b`, expressed with the core's Not/Or/And — no new operation.
/// Mirrors `trap::iff`; SMT-LIB spells it `=` over Bool, Verus spells it `<==>`.
fn iff(a: &BoolTerm, b: &BoolTerm) -> BoolTerm {
    BoolTerm::And(
        Box::new(BoolTerm::Or(
            Box::new(BoolTerm::Not(Box::new(a.clone()))),
            Box::new(b.clone()),
        )),
        Box::new(BoolTerm::Or(
            Box::new(BoolTerm::Not(Box::new(b.clone()))),
            Box::new(a.clone()),
        )),
    )
}

#[cfg(test)]
mod tests {

    // fuzz-found (#139): a redeclared name at a different width let one
    // variable denote two widths and drove a blaster width-assert panic.
    // Both parser-level rejections are pinned here; the API-level guard
    // lives in solver::tests::inconsistent_var_widths_are_unknown.
    #[test]
    fn redeclaration_at_a_different_width_is_an_error() {
        let s = "(set-logic QF_BV)\n(declare-const a (_ BitVec 32))\n(declare-const a (_ BitVec 8))\n(assert (= (bvudiv a #x01) a))\n(check-sat)\n";
        assert!(super::solve_str(s).is_err());
        // Byte-identical redeclaration stays tolerated (concatenated logs).
        let ok = "(set-logic QF_BV)\n(declare-const a (_ BitVec 8))\n(declare-const a (_ BitVec 8))\n(assert (= a #x00))\n(check-sat)\n";
        assert!(super::solve_str(ok).is_ok());
    }

    // rivet: verifies VER-049
    /// Soundness regression (0.22.1): satisfiable shift/rotate queries at
    /// NON-power-of-two widths. Each pins the operands to concrete values, so
    /// `sat` is certain; 0.22.0 release builds answered `unsat` (with a valid
    /// certificate for a wrongly encoded CNF).
    #[test]
    fn non_power_of_two_shifts_and_rotates_are_not_falsely_unsat() {
        let cases = [
            // width 3: 1 << 1 = 2
            "(declare-const y (_ BitVec 3))(assert (= y #b001))(assert (distinct (bvshl y #b001) #b000))(check-sat)",
            // width 24: 0x100 >> 8 = 1
            "(declare-const y (_ BitVec 24))(assert (= y #x000100))(assert (= (bvlshr y #x000008) #x000001))(check-sat)",
            // width 6: ashr of a negative value keeps the sign fill
            "(declare-const y (_ BitVec 6))(assert (= y #b100000))(assert (= (bvashr y #b000010) #b111000))(check-sat)",
            // width 6: rotate_right 2 of 1 = 0b010000
            "(declare-const y (_ BitVec 6))(assert (= y #b000001))(assert (= ((_ rotate_right 2) y) #b010000))(check-sat)",
            // width 6: rotate_left 1 of 0b100000 wraps to 1
            "(declare-const y (_ BitVec 6))(assert (= y #b100000))(assert (= ((_ rotate_left 1) y) #b000001))(check-sat)",
            // width 5: rotate_right by k >= 2^w is k mod w (9 mod 5 = 4)
            "(declare-const y (_ BitVec 5))(assert (= y #b00001))(assert (= ((_ rotate_right 9) y) #b00010))(check-sat)",
        ];
        for src in cases {
            assert!(
                matches!(verdict(src), CheckResult::Sat(_)),
                "expected sat: {src}"
            );
        }
    }

    /// The other direction: valid identities at non-power-of-two widths stay
    /// certified UNSAT after the fix (rotl undoes rotr for a VARIABLE amount;
    /// a shift by exactly the width is zero).
    #[test]
    fn non_power_of_two_identities_stay_certified_unsat() {
        let cases = [
            "(declare-const x (_ BitVec 5))(declare-const b (_ BitVec 5))(assert (distinct ((_ rotate_left 2) ((_ rotate_right 2) x)) x))(check-sat)",
            "(declare-const x (_ BitVec 12))(assert (distinct (bvshl x #x00c) #x000))(check-sat)",
            "(declare-const x (_ BitVec 7))(declare-const b (_ BitVec 7))(assert (bvult b #b0000111))(assert (distinct (bvlshr (bvshl x b) b) (bvand x (bvlshr #b1111111 b))))(check-sat)",
        ];
        for src in cases {
            match verdict(src) {
                CheckResult::Unsat(cert) => cert.recheck().expect("certificate re-checks"),
                other => panic!("expected certified unsat for {src}, got {other:?}"),
            }
        }
    }

    #[test]
    fn declare_const_with_trailing_garbage_is_an_error() {
        let s = "(set-logic QF_BV)\n(declare-const b (_ BitVec 32) junk)\n(assert (= b #x00000000))\n(check-sat)\n";
        assert!(super::solve_str(s).is_err());
    }
    // ── TR-029: the Verus VC dialect (issue #65) ─────────────────────────
    //
    // Verus emits `(declare-const %%location_label%%N Bool)` + `(=> label goal)`
    // around EVERY `by (bit_vector)` obligation. Without both, its VCs are
    // rejected outright — which is the whole gap between "gale hand-transcribes
    // 64 obligations" and "the obligation Verus actually checked is discharged
    // with a re-checkable certificate".

    #[test]
    fn bool_declared_const_reads_as_bv1_equality() {
        // The core has no boolean variable, so a Bool decl becomes BV1 and its
        // boolean use is `name = #b1`. Satisfiable: pick label = 1.
        let src = "(set-logic QF_BV)(declare-const p Bool)(assert p)(check-sat)";
        match solve_str(src).unwrap().result.unwrap() {
            CheckResult::Sat(_) => {}
            other => panic!("a free Bool must be satisfiable, got {other:?}"),
        }
    }

    #[test]
    fn bool_const_is_falsifiable_too() {
        // Not vacuous: `p AND NOT p` must be UNSAT.
        let src = "(set-logic QF_BV)(declare-const p Bool)(assert p)(assert (not p))(check-sat)";
        match solve_str(src).unwrap().result.unwrap() {
            CheckResult::Unsat(_) => {}
            other => panic!("p AND NOT p must be UNSAT, got {other:?}"),
        }
    }

    #[test]
    fn implication_is_right_associative() {
        // (=> a b c) == (=> a (=> b c)). With a=1, b=1, c=0 the formula is
        // false, so asserting it alongside those values must be UNSAT.
        let src = "(set-logic QF_BV)\
                   (declare-const a Bool)(declare-const b Bool)(declare-const c Bool)\
                   (assert a)(assert b)(assert (not c))(assert (=> a b c))(check-sat)";
        match solve_str(src).unwrap().result.unwrap() {
            CheckResult::Unsat(_) => {}
            other => panic!("(=> a b c) with a,b true and c false must be UNSAT, got {other:?}"),
        }
        // And it is satisfiable when the chain is respected.
        let ok = "(set-logic QF_BV)\
                  (declare-const a Bool)(declare-const b Bool)(declare-const c Bool)\
                  (assert (=> a b c))(check-sat)";
        match solve_str(ok).unwrap().result.unwrap() {
            CheckResult::Sat(_) => {}
            other => panic!("(=> a b c) alone must be satisfiable, got {other:?}"),
        }
    }

    /// THE #65 test: a REAL Verus VC, emitted by verus 0.2026.02.15.61aa1bf
    /// (sha256-identical to the toolchain rules_verus pins, i.e. the exact
    /// binary gale verifies with) for gale's `cpu_mask.rs:179` obligation.
    ///
    /// This is not a hand-written approximation of the dialect — it is the
    /// bit-blast sub-query Verus itself sent to Z3, and it must discharge to a
    /// checker-validated UNSAT. gale's hand-transcription of the same lemma
    /// (`proofs/ordeal-bv/cpu_mask_pot.smt2`) also returns unsat, which is the
    /// cross-check that the automated path agrees with the human one.
    #[test]
    fn real_verus_by_bit_vector_vc_discharges() {
        let src = include_str!("../tests/fixtures/verus_gale_cpu_mask_slice.smt2");
        match solve_str(src).unwrap().result.unwrap() {
            CheckResult::Unsat(cert) => {
                cert.recheck()
                    .expect("Verus's own VC must yield a re-checkable certificate");
            }
            other => panic!("Verus's cpu_mask by(bit_vector) VC must be UNSAT, got {other:?}"),
        }
    }

    use super::*;
    use crate::Model;

    /// Solve a script and return its verdict, panicking on any reader error.
    fn verdict(src: &str) -> CheckResult {
        solve_str(src)
            .unwrap_or_else(|e| panic!("reader error: {e}"))
            .result
            .expect("script had a (check-sat)")
    }

    /// Look a variable's model value up by name.
    fn model_of(m: &Model, name: &str) -> Option<u128> {
        m.assignments
            .iter()
            .find(|(k, _)| k == name)
            .map(|(_, v)| *v)
    }

    #[test]
    fn add_zero_identity_negation_is_unsat() {
        // x + 0 == x always holds, so its negation is UNSAT.
        let src = "
            (set-logic QF_BV)
            (declare-const x (_ BitVec 8))
            (assert (not (= (bvadd x #x00) x)))
            (check-sat)";
        assert!(matches!(verdict(src), CheckResult::Unsat(_)));
    }

    #[test]
    fn equality_to_constant_is_sat_with_model() {
        let src = "
            (declare-const x (_ BitVec 32))
            (assert (= x #x0000002a))
            (check-sat)
            (get-model)";
        let out = solve_str(src).unwrap();
        assert_eq!(out.declared, vec![("x".to_string(), 32)]);
        match out.result {
            Some(CheckResult::Sat(m)) => assert_eq!(model_of(&m, "x"), Some(0x2a)),
            other => panic!("expected sat with x=0x2a, got {other:?}"),
        }
    }

    #[test]
    fn udiv_by_zero_equivalence_is_unsat() {
        // bvudiv by zero is all-ones for every x, so `x udiv 0 == 0xff` is
        // valid and its negation UNSAT.
        let src = "
            (declare-const x (_ BitVec 8))
            (assert (not (= (bvudiv x #x00) #xff)))
            (check-sat)";
        assert!(matches!(verdict(src), CheckResult::Unsat(_)));
    }

    #[test]
    fn signed_and_unsigned_compare_disagree() {
        // 0x80 is unsigned 128 (> 0x7f) but signed -128 (< 0x7f): a witness
        // that bvult and bvslt disagree.
        let src = "
            (declare-const x (_ BitVec 8))
            (assert (bvult #x7f x))
            (assert (bvslt x #x7f))
            (check-sat)
            (get-value (x))";
        match verdict(src) {
            CheckResult::Sat(m) => assert_eq!(model_of(&m, "x"), Some(0x80)),
            other => panic!("expected sat with x=0x80, got {other:?}"),
        }
    }

    #[test]
    fn ite_selects_branch() {
        // (ite (x < 10) 1 0) == 1  is satisfiable exactly when x < 10.
        let src = "
            (declare-const x (_ BitVec 8))
            (assert (= (ite (bvult x #x0a) #x01 #x00) #x01))
            (check-sat)";
        match verdict(src) {
            CheckResult::Sat(m) => assert!(model_of(&m, "x").unwrap() < 0x0a),
            other => panic!("expected sat, got {other:?}"),
        }
    }

    #[test]
    fn bvsdiv_signed_division() {
        // -2 / 2 == -1  (0xfe sdiv 0x02 == 0xff over 8 bits).
        let src = "
            (declare-const x (_ BitVec 8))
            (assert (= x #xfe))
            (assert (= (bvsdiv x #x02) #xff))
            (check-sat)";
        match verdict(src) {
            CheckResult::Sat(m) => assert_eq!(model_of(&m, "x"), Some(0xfe)),
            other => panic!("expected sat, got {other:?}"),
        }
    }

    #[test]
    fn rotate_left_constant_amount() {
        // rotate_left 1 of 0b1000_0001 (0x81) == 0b0000_0011 (0x03).
        let src = "
            (declare-const x (_ BitVec 8))
            (assert (= ((_ rotate_left 1) #x81) x))
            (check-sat)
            (get-model)";
        match verdict(src) {
            CheckResult::Sat(m) => assert_eq!(model_of(&m, "x"), Some(0x03)),
            other => panic!("expected sat with x=0x03, got {other:?}"),
        }
    }

    #[test]
    fn rotate_right_constant_amount() {
        // rotate_right 1 of 0x81 (1000_0001) == 1100_0000 (0xc0).
        let src = "
            (declare-const x (_ BitVec 8))
            (assert (= ((_ rotate_right 1) #x81) x))
            (check-sat)";
        match verdict(src) {
            CheckResult::Sat(m) => assert_eq!(model_of(&m, "x"), Some(0xc0)),
            other => panic!("expected sat with x=0xc0, got {other:?}"),
        }
    }

    #[test]
    fn zero_extend_and_concat() {
        // zero_extend 8 of 0xff (8-bit) == 0x00ff (16-bit).
        let src = "
            (declare-const x (_ BitVec 8))
            (assert (= x #xff))
            (assert (= ((_ zero_extend 8) x) #x00ff))
            (check-sat)";
        assert!(matches!(verdict(src), CheckResult::Sat(_)));
    }

    #[test]
    fn declare_fun_nullary_is_accepted() {
        let src = "
            (declare-fun y () (_ BitVec 16))
            (assert (= y #x00ff))
            (check-sat)
            (get-model)";
        match verdict(src) {
            CheckResult::Sat(m) => assert_eq!(model_of(&m, "y"), Some(0xff)),
            other => panic!("expected sat, got {other:?}"),
        }
    }

    #[test]
    fn unsupported_operator_is_rejected() {
        let src = "
            (declare-const x (_ BitVec 8))
            (assert (= (bvfoo x x) #x00))
            (check-sat)";
        assert!(matches!(solve_str(src), Err(SmtError::Unsupported(_))));
    }

    // rivet: verifies VER-094
    #[test]
    fn a_second_check_sat_is_refused_not_answered_once() {
        // #321's script: Z3 answers sat then unsat; ordeal used to print one
        // unsat for both. Now the whole script is refused before solving.
        let two = "(set-logic QF_BV)(declare-fun x () (_ BitVec 4))
            (assert (= x #x1))(check-sat)(assert (= x #x2))(check-sat)";
        match solve_str(two) {
            Err(SmtError::Unsupported(m)) => {
                assert!(m.contains("more than one check-sat"), "{m}")
            }
            other => panic!("expected the refusal, got {other:?}"),
        }
        assert!(matches!(read_script(two), Err(SmtError::Unsupported(_))));
        // One check-sat answers as before; a check-sat after `exit` is
        // never read, so it does not count.
        let one = "(declare-fun x () (_ BitVec 4))(assert (= x #x1))(check-sat)";
        assert!(matches!(
            solve_str(one).map(|o| o.result),
            Ok(Some(CheckResult::Sat(_)))
        ));
        let after_exit =
            "(declare-fun x () (_ BitVec 4))(assert (= x #x1))(check-sat)(exit)(check-sat)";
        assert!(matches!(
            solve_str(after_exit).map(|o| o.result),
            Ok(Some(CheckResult::Sat(_)))
        ));
    }

    #[test]
    fn unsupported_command_is_rejected() {
        let src = "(push 1)(check-sat)";
        assert!(matches!(solve_str(src), Err(SmtError::Unsupported(_))));
    }

    #[test]
    fn parse_error_on_unbalanced_parens() {
        let src = "(declare-const x (_ BitVec 8)) (assert (= x #x00)";
        assert!(matches!(solve_str(src), Err(SmtError::Parse(_))));
    }

    #[test]
    fn unknown_symbol_is_a_parse_error() {
        // `y` is never declared.
        let src = "
            (declare-const x (_ BitVec 8))
            (assert (= x y))
            (check-sat)";
        assert!(matches!(solve_str(src), Err(SmtError::Parse(_))));
    }

    // #294: the reader against SMT-LIB 2.6 (found by the #281 design note,
    // reproduced against Z3). Each row pins the SMT-LIB-correct outcome.
    fn verdict_of(src: &str) -> Result<Option<CheckResult>, SmtError> {
        solve_str(src).map(|o| o.result)
    }

    // rivet: verifies VER-086
    #[test]
    fn quoted_and_bare_spellings_are_one_symbol() {
        // `|x|` and `x` are the same symbol (SMT-LIB 2.6 §3.1): x = 1 and
        // x = 2 together are unsat, whichever spelling each assert uses.
        let src = "(set-logic QF_BV)(declare-const x (_ BitVec 8))(assert (= |x| #x01))(assert (= x #x02))(check-sat)";
        assert!(
            matches!(verdict_of(src), Ok(Some(CheckResult::Unsat(_)))),
            "{:?}",
            verdict_of(src).map(|r| r.map(|_| ()))
        );
        let src = "(set-logic QF_BV)(declare-const |y| (_ BitVec 8))(assert (= y #x01))(check-sat)";
        assert!(matches!(verdict_of(src), Ok(Some(CheckResult::Sat(_)))));
        // The canonical (bare) name is what the model reports.
        let o = solve_str(src).expect("solves");
        assert_eq!(o.declared, vec![("y".to_string(), 8)]);
    }

    // rivet: verifies VER-086
    #[test]
    fn a_quoted_symbol_that_is_not_simple_stays_a_symbol() {
        // `|#x01|` is a symbol, never the literal #x01; `|a b|` is one name.
        let src = "(set-logic QF_BV)(declare-const |#x01| (_ BitVec 8))(assert (distinct |#x01| #x01))(check-sat)";
        assert!(matches!(verdict_of(src), Ok(Some(CheckResult::Sat(_)))));
        let src = "(set-logic QF_BV)(declare-const |a b| (_ BitVec 8))(assert (= |a b| #x07))(assert (distinct |a b| #x07))(check-sat)";
        assert!(matches!(verdict_of(src), Ok(Some(CheckResult::Unsat(_)))));
        // An unknown quoted symbol is still refused.
        let src = "(set-logic QF_BV)(declare-const |#x01| (_ BitVec 8))(assert (= |#x02| #x01))(check-sat)";
        assert!(verdict_of(src).is_err());
    }

    // rivet: verifies VER-086
    #[test]
    fn a_bool_is_not_a_bitvector() {
        // Z3: "Sorts (_ BitVec 1) and Bool are incompatible".
        let src = "(set-logic QF_BV)(declare-const b Bool)(declare-const x (_ BitVec 1))(assert (= x b))(check-sat)";
        assert!(verdict_of(src).is_err());
        let src =
            "(set-logic QF_BV)(declare-const b Bool)(assert (= (bvadd b #b1) #b0))(check-sat)";
        assert!(verdict_of(src).is_err());
        // A Bool used as a Bool still works.
        let src = "(set-logic QF_BV)(declare-const b Bool)(assert b)(assert (not b))(check-sat)";
        assert!(matches!(verdict_of(src), Ok(Some(CheckResult::Unsat(_)))));
    }

    // rivet: verifies VER-086
    #[test]
    fn nullary_declare_fun_of_sort_bool_is_a_bool() {
        let src = "(set-logic QF_BV)(declare-fun p () Bool)(assert p)(check-sat)";
        assert!(matches!(verdict_of(src), Ok(Some(CheckResult::Sat(_)))));
        let src = "(set-logic QF_BV)(declare-fun p () Bool)(assert p)(assert (not p))(check-sat)";
        assert!(matches!(verdict_of(src), Ok(Some(CheckResult::Unsat(_)))));
    }

    // rivet: verifies VER-086
    #[test]
    fn redeclaration_at_another_sort_of_the_same_width_is_an_error() {
        // Bool and (_ BitVec 1) share width 1 internally but are different sorts.
        for src in [
            "(set-logic QF_BV)(declare-const b Bool)(declare-const b (_ BitVec 1))(check-sat)",
            "(set-logic QF_BV)(declare-const b (_ BitVec 1))(declare-fun b () Bool)(check-sat)",
        ] {
            assert!(verdict_of(src).is_err(), "{src}");
        }
        // The two spellings of one symbol are one declaration (identical
        // redeclaration stays tolerated, as for concatenated logs, #139).
        let src = "(set-logic QF_BV)(declare-const x (_ BitVec 8))(declare-const |x| (_ BitVec 8))(assert (= x #x01))(assert (= |x| #x02))(check-sat)";
        assert!(matches!(verdict_of(src), Ok(Some(CheckResult::Unsat(_)))));
    }

    // TR-087: scripts the reader accepted and Z3 refuses, found by the Z3
    // parser differential (`oracle::front`). Each is now refused, as SMT-LIB
    // and Z3 do; the valid neighbour of each still reads.
    // rivet: verifies VER-087
    #[test]
    fn scripts_z3_refuses_are_refused() {
        let pre = "(set-logic QF_BV)(declare-const x (_ BitVec 8))(declare-const p Bool)";
        for bad in [
            // bvsub is binary; `(bvsub x)` used to read as `x`.
            "(assert (= (bvsub x) x))",
            "(assert (= (bvsub x x x) x))",
            // `=>` takes at least two arguments; `(=> p)` used to read as `p`.
            "(assert (=> p))",
            // extract needs w > hi >= lo.
            "(assert (= ((_ extract 3 5) x) ((_ extract 3 5) x)))",
            "(assert (= ((_ extract 8 1) x) ((_ extract 8 1) x)))",
            // a bitvector width is at least 1.
            "(declare-const z (_ BitVec 0))",
            "(assert (= ((_ zero_extend 8) (_ bv0 0)) x))",
            // numerals are digits only (Rust's `parse` takes a leading `+`).
            "(assert (= x (_ bv+5 8)))",
            "(declare-const z (_ BitVec +8))",
            "(assert (= ((_ extract +3 0) x) #x0))",
            // no surplus: an assert term, an operator index, a constant part
            // used to be dropped silently.
            "(assert true false)",
            "(assert (= ((_ zero_extend 1 2) x) ((_ zero_extend 1) x)))",
            "(assert (= ((_ extract 3 0 1) x) #x0))",
            "(assert (= ((_ rotate_left 1 1) x) x))",
            "(assert (= (_ bv1 8 9) x))",
        ] {
            let src = format!("{pre}{bad}(check-sat)");
            assert!(verdict_of(&src).is_err(), "{src}");
        }
        for good in [
            "(assert (= (bvsub x #x01) #x00))",
            "(assert (=> p (= x #x01)))",
            "(assert (= ((_ extract 7 4) x) #x1))",
            "(assert (= x (_ bv5 8)))",
            "(assert (= (bvadd x) x))",
        ] {
            let src = format!("{pre}{good}(check-sat)");
            assert!(
                matches!(verdict_of(&src), Ok(Some(CheckResult::Sat(_)))),
                "{src}"
            );
        }
    }

    // ── #311: string literals ────────────────────────────────────────────

    fn is_sat(src: &str) -> bool {
        matches!(verdict_of(src), Ok(Some(CheckResult::Sat(_))))
    }

    // rivet: verifies VER-088
    #[test]
    fn string_literals_are_single_tokens() {
        let body = "(declare-fun x () (_ BitVec 8))(assert (= x #x01))(check-sat)";
        for info in [
            // the two #311 repros
            r#"(set-info :source "a ) b")"#,
            r#"(set-info :notes "a;b")"#,
            // an opening paren, a doubled quote, an empty string
            r#"(set-info :source "a ( b")"#,
            r#"(set-info :source "say ""hi"") now")"#,
            r#"(set-info :source "")"#,
            r#"(set-info :source """")"#,
            // a string is a value of any attribute, and of set-option
            r#"(set-option :regular-output-channel "out;)")"#,
            r#"(set-info :status sat)(set-info :source "x ) ; ( y")"#,
            // a quoted symbol still holds a semicolon and a double quote
            r#"(set-info :source |a ; " b|)"#,
        ] {
            let src = format!("(set-logic QF_BV){info}{body}");
            assert!(is_sat(&src), "{src}: {:?}", verdict_of(&src).err());
        }
        // A comment after a string is still a comment, and a string does not
        // swallow the rest of the script.
        let src = format!("(set-logic QF_BV)(set-info :source \"a\") ; comment )\n{body}");
        assert!(is_sat(&src));
        // The string is data: the script it sits in is read as before.
        let src = "(set-logic QF_BV)(set-info :source \"a ) b\")(declare-fun x () (_ BitVec 8))\
                   (assert (= x #x01))(assert (= x #x02))(check-sat)";
        assert!(matches!(verdict_of(src), Ok(Some(CheckResult::Unsat(_)))));
    }

    // rivet: verifies VER-088
    /// A word ends where a string literal or a quoted symbol starts, with or
    /// without a space. The commands inside are text: reading them as commands
    /// made a satisfiable script `unsat`.
    // rivet: verifies VER-109
    #[test]
    fn a_word_ends_at_a_quote_or_a_bar() {
        for (q, name) in [('"', "string literal"), ('|', "quoted symbol")] {
            let src =
                format!("(set-info :k{q})(assert (= #b0 #b1))(set-info :j{q})\n(check-sat)\n");
            assert!(is_sat(&src), "{name}: {:?}", verdict_of(&src));
        }
        let toks = tokenize("a\"b c\"d|e f|g").unwrap();
        assert_eq!(toks.len(), 5);
    }

    /// Characters outside SMT-LIB 2.6 section 3.1 are refused, not skipped or
    /// joined to a word: another reader may see different words there.
    // rivet: verifies VER-109
    #[test]
    fn a_character_smt_lib_does_not_have_is_a_parse_error() {
        for src in [
            "(assert\u{a0}false)(check-sat)",
            "(assert\u{c}false)(check-sat)",
            "(assert\u{b}false)(check-sat)",
            "(assert\u{2028}false)(check-sat)",
            "(assert false)\u{0}(check-sat)",
            "(assert a'b)(check-sat)",
            "(assert a\\b)(check-sat)",
            "; a carriage return ends this line for some readers\r(assert false)\n(check-sat)",
        ] {
            assert!(
                matches!(verdict_of(src), Err(SmtError::Parse(_))),
                "{src:?}"
            );
        }
        assert!(solve_str("; dos line\r\n(assert true)\r\n\t(check-sat)\r\n").is_ok());
    }

    /// `#` starts a literal and `:` a keyword, nothing else. Z3 reads `#|` as
    /// the start of a comment, so accepting it split the text differently.
    // rivet: verifies VER-109
    #[test]
    fn a_word_that_smt_lib_does_not_have_is_a_parse_error() {
        for src in [
            "(set-info :a 1 #||)(assert false)(set-info :b 1 ||#)(check-sat)",
            "(set-info :a 1 #| | |#)(assert false)(set-info :b 1 #| | |#)(check-sat)",
            "(set-info :a #)(check-sat)",
            "(set-info :a #x)(check-sat)",
            "(set-info :a #b2)(check-sat)",
            "(set-info :a #xfg)(check-sat)",
            "(set-info :a b#x1)(check-sat)",
            "(set-info :a b:c)(check-sat)",
            "(set-info : a)(check-sat)",
            "(set-info :a:b)(check-sat)",
        ] {
            assert!(
                matches!(verdict_of(src), Err(SmtError::Parse(_))),
                "{src:?}"
            );
        }
        assert!(is_sat("(set-info :a #xfF)(set-info :b #b01)(check-sat)"));
    }

    /// A command whose arguments mean nothing to ordeal must still have the
    /// shape SMT-LIB gives it: Z3 takes the arguments of `check-sat` as
    /// assumptions.
    // rivet: verifies VER-109
    #[test]
    fn a_command_of_the_wrong_shape_is_a_parse_error() {
        for src in [
            "(check-sat false)",
            "(assert false)(check-sat (assert true))",
            "(set-info)(check-sat)",
            "(set-info a b)(check-sat)",
            "(set-info :a b (assert false))(check-sat)",
            "(set-option)(check-sat)",
            "(set-logic QF_BV QF_BV)(check-sat)",
            "(check-sat)(get-model a)",
            "(check-sat)(exit 0)",
        ] {
            assert!(
                matches!(verdict_of(src), Err(SmtError::Parse(_))),
                "{src:?}"
            );
        }
        assert!(is_sat(
            "(set-logic QF_BV)(set-info :a)(set-option :b (c d))(check-sat)(get-model)(exit)"
        ));
    }

    #[test]
    fn an_unterminated_string_literal_is_a_parse_error() {
        for src in [
            "(set-logic QF_BV)(set-info :source \"a ) b)(check-sat)",
            "(set-info :source \"never closed",
            // `""` is an escaped quote, so this string is still open
            "(set-info :source \"a\"\")(check-sat)",
        ] {
            assert!(
                matches!(verdict_of(src), Err(SmtError::Parse(m)) if m.contains("unterminated")),
                "{src}"
            );
        }
    }

    // ── #312: Bool distinct and ite ──────────────────────────────────────

    // rivet: verifies VER-089
    #[test]
    fn bool_distinct_and_ite_desugar_to_connectives() {
        let pre = "(set-logic QF_BV)(declare-fun c () Bool)(declare-fun p () Bool)\
                   (declare-fun q () Bool)(declare-fun r () Bool)";
        // The two #312 repros are sat.
        assert!(is_sat(&format!("{pre}(assert (distinct p q))(check-sat)")));
        assert!(is_sat(&format!("{pre}(assert (ite c p q))(check-sat)")));
        let unsat = |body: &str| {
            let src = format!("{pre}{body}(check-sat)");
            matches!(verdict_of(&src), Ok(Some(CheckResult::Unsat(_))))
        };
        // distinct is the negation of = at two arguments ...
        assert!(unsat("(assert (distinct p q))(assert (= p q))"));
        assert!(unsat("(assert (distinct p p))"));
        // ... and pairwise at three: only two values exist.
        assert!(unsat("(assert (distinct p q r))"));
        assert!(is_sat(&format!(
            "{pre}(assert (distinct p q))(assert p)(check-sat)"
        )));
        // ite c p q: c selects p, else q.
        assert!(unsat("(assert (ite c p q))(assert c)(assert (not p))"));
        assert!(unsat(
            "(assert (ite c p q))(assert (not c))(assert (not q))"
        ));
        assert!(unsat("(assert (not (ite c p p)))(assert p)"));
        // a Bool ite is a Bool term: under =, distinct, not, and nested
        assert!(unsat("(assert (distinct (ite c p q) (ite c p q)))"));
        assert!(unsat("(assert (not (= (ite c p q) (ite (not c) q p))))"));
        assert!(unsat(
            "(assert (ite c (ite p q r) r))(assert c)(assert p)(assert (not q))"
        ));
        // distinct over Bool comparisons
        assert!(unsat(
            "(declare-fun x () (_ BitVec 4))(assert (distinct (bvult x x) false))"
        ));
        // the bitvector forms are unchanged
        let bv = "(set-logic QF_BV)(declare-fun x () (_ BitVec 8))(declare-fun y () (_ BitVec 8))";
        for (body, want_unsat) in [
            ("(assert (distinct x y))(assert (= x y))", true),
            ("(assert (distinct x x))", true),
            ("(assert (distinct x y))", false),
            ("(assert (= (ite (= x y) x y) y))", false),
            (
                "(assert (distinct (ite (bvult x y) x y) (ite (bvult x y) x y)))",
                true,
            ),
        ] {
            let src = format!("{bv}{body}(check-sat)");
            let r = verdict_of(&src);
            assert!(
                if want_unsat {
                    matches!(r, Ok(Some(CheckResult::Unsat(_))))
                } else {
                    matches!(r, Ok(Some(CheckResult::Sat(_))))
                },
                "{src}: {r:?}"
            );
        }
    }

    // rivet: verifies VER-089
    #[test]
    fn mixed_sort_distinct_and_ite_are_still_sort_errors() {
        let pre = "(set-logic QF_BV)(declare-fun p () Bool)(declare-fun q () Bool)\
                   (declare-fun x () (_ BitVec 8))";
        for bad in [
            "(assert (distinct p x))",
            "(assert (distinct x p))",
            "(assert (ite p p x))",
            "(assert (ite p x p))",
            "(assert (ite x p q))",
            "(assert (distinct p))",
            "(assert (ite p q))",
            "(assert (= x (ite p p q)))",
            "(assert (= p (ite p x x)))",
        ] {
            let src = format!("{pre}{bad}(check-sat)");
            assert!(verdict_of(&src).is_err(), "{src}");
        }
    }

    // ── #313: widths outside 1..128 ──────────────────────────────────────

    /// Each entry of `solve_str*` that a script can reach, as a verdict name.
    fn verdicts_everywhere(src: &str) -> Vec<String> {
        use crate::query::{QueryCheckResult, TermCheckResult};
        use crate::witness::WitnessCheckResult;
        let name = |r: Result<&str, SmtError>| match r {
            Ok(v) => v.to_string(),
            Err(e) => format!("error: {e}"),
        };
        vec![
            name(solve_str(src).map(|o| match o.result {
                Some(CheckResult::Unknown) => "unknown",
                Some(CheckResult::Sat(_)) => "sat",
                Some(CheckResult::Unsat(_)) => "unsat",
                None => "none",
            })),
            name(solve_str_with_witness(src).map(|(r, _)| match r {
                Some(WitnessCheckResult::Unknown) => "unknown",
                Some(WitnessCheckResult::Sat(_)) => "sat",
                Some(WitnessCheckResult::Unsat(_)) => "unsat",
                None => "none",
            })),
            name(solve_str_with_query(src).map(|(r, _)| match r {
                Some(QueryCheckResult::Unknown) => "unknown",
                Some(QueryCheckResult::Sat(_)) => "sat",
                Some(QueryCheckResult::Unsat(_)) => "unsat",
                None => "none",
            })),
            name(solve_str_with_term(src).map(|(r, _)| match r {
                Some(TermCheckResult::Unknown) => "unknown",
                Some(TermCheckResult::Sat(_)) => "sat",
                Some(TermCheckResult::Unsat(_)) => "unsat",
                None => "none",
            })),
        ]
    }

    // rivet: verifies VER-090
    #[test]
    fn wide_widths_answer_unknown_in_every_form() {
        let hex136 = format!("#x{}1", "0".repeat(33));
        let hex_wide = format!("#x{}", "1".repeat(34));
        let bin129 = format!("#b{}", "1".repeat(129));
        let pre =
            "(set-logic QF_BV)(declare-fun x () (_ BitVec 8))(declare-fun y () (_ BitVec 64))";
        let bodies: Vec<(&str, String)> = vec![
            ("declared 129", "(declare-fun w () (_ BitVec 129))(assert (= w w))".into()),
            ("declared 136", "(declare-fun w () (_ BitVec 136))(assert (= w (_ bv1 136)))".into()),
            ("declared 129 and extracted", "(declare-fun w () (_ BitVec 129))(assert (= ((_ extract 7 0) w) x))".into()),
            ("declared absurd", "(declare-fun w () (_ BitVec 99999999999999))(assert (= w w))".into()),
            ("136-bit hex literal", format!("(declare-fun w () (_ BitVec 136))(assert (= w {hex136}))")),
            ("hex literal under extract (#313 wa)", format!("(assert (= ((_ extract 7 0) {hex_wide}) x))")),
            ("129-bit binary under extract (#313 wc)", format!("(assert (= ((_ extract 7 0) {bin129}) x))")),
            ("(_ bv5 136) under extract (#313 wb)", "(assert (= ((_ extract 7 0) (_ bv5 136)) x))".into()),
            ("(_ bv1 129)", "(declare-fun w () (_ BitVec 129))(assert (= w (_ bv1 129)))".into()),
            ("(_ bvN absurd)", "(assert (= x (_ bv1 99999999999999)))".into()),
            ("(_ bv<huge> 200)", format!("(assert (= x (_ bv{} 200)))", "9".repeat(60))),
            ("zero_extend to 129 (#313 we)", "(assert (= ((_ zero_extend 65) y) (_ bv1 129)))".into()),
            ("zero_extend to 129, nothing else wide", "(assert (= ((_ zero_extend 65) y) ((_ zero_extend 65) y)))".into()),
            ("sign_extend to 200", "(assert (= ((_ sign_extend 192) x) ((_ sign_extend 192) x)))".into()),
            ("sign_extend count beyond u32", "(assert (= ((_ sign_extend 99999999999999) x) x))".into()),
            ("concat to 128+64", "(declare-fun a () (_ BitVec 128))(assert (= ((_ extract 7 0) (concat a y)) x))".into()),
            ("concat to 200", "(declare-fun a () (_ BitVec 100))(assert (= (concat a a) (concat a a)))".into()),
            ("wide under rotate", "(declare-fun w () (_ BitVec 129))(assert (= ((_ rotate_left 3) w) w))".into()),
            ("wide in a later assert", "(assert (= x x))(assert (= ((_ extract 7 0) (_ bv5 136)) x))".into()),
            ("wide beside a refutable assert", "(assert (= x #x01))(assert (= x #x02))(assert (= ((_ extract 7 0) (_ bv5 136)) x))".into()),
        ];
        for (what, body) in &bodies {
            let src = format!("{pre}{body}(check-sat)");
            let v = verdicts_everywhere(&src);
            assert!(
                v.iter().all(|r| r == "unknown"),
                "{what}: every entry point must answer unknown, got {v:?}\n{src}"
            );
        }
        // Widths at the edge of the range are decided, not unknown.
        let at_edge = format!(
            "(set-logic QF_BV)(declare-fun w () (_ BitVec 128))(assert (= w #x{}))(check-sat)",
            "1".repeat(32)
        );
        assert!(is_sat(&at_edge), "128 bits is in range");
        let at_edge = format!(
            "(set-logic QF_BV)(declare-fun w () (_ BitVec 128))\
             (assert (= ((_ zero_extend 0) w) #b{}))(check-sat)",
            "1".repeat(128)
        );
        assert!(is_sat(&at_edge), "a 128-bit binary literal is in range");
    }

    // rivet: verifies VER-090
    #[test]
    fn malformed_widths_stay_parse_errors() {
        let pre = "(set-logic QF_BV)(declare-fun x () (_ BitVec 8))";
        for bad in [
            // a zero width
            "(declare-fun z () (_ BitVec 0))",
            "(assert (= x ((_ zero_extend 0) (_ bv0 0))))",
            // an extract outside the width
            "(assert (= ((_ extract 8 0) x) x))",
            "(assert (= ((_ extract 3 5) x) x))",
            // not numerals
            "(assert (= x (_ bv1 +8)))",
            "(declare-fun z () (_ BitVec 8x))",
            "(declare-fun z () (_ BitVec -8))",
            "(assert (= ((_ zero_extend x) x) x))",
            // malformed hex and binary, short or wide
            "(assert (= x #x))",
            "(assert (= x #b))",
            "(assert (= x #xg1))",
            "(assert (= x #b102))",
            "(assert (= x #x11111111111111111111111111111111111g))",
        ] {
            let src = format!("{pre}{bad}(check-sat)");
            assert!(
                matches!(verdict_of(&src), Err(SmtError::Parse(_))),
                "{src}: {:?}",
                verdict_of(&src).map(|_| ())
            );
        }
    }

    // ── #315: reserved words ─────────────────────────────────────────────

    // rivet: verifies VER-091
    #[test]
    fn reserved_words_cannot_be_declared() {
        // the #315 repro
        let repro = "(set-logic QF_BV)(declare-fun |let| () (_ BitVec 8))\
                     (declare-fun |_| () (_ BitVec 8))(assert (= |let| |_|))(check-sat)";
        assert!(matches!(verdict_of(repro), Err(SmtError::Parse(_))));
        for w in RESERVED_SYMBOLS {
            for spelling in [(*w).to_string(), format!("|{w}|")] {
                for decl in [
                    format!("(declare-fun {spelling} () (_ BitVec 8))"),
                    format!("(declare-const {spelling} (_ BitVec 8))"),
                    format!("(declare-fun {spelling} () Bool)"),
                ] {
                    let src = format!("(set-logic QF_BV){decl}(check-sat)");
                    assert!(
                        matches!(verdict_of(&src), Err(SmtError::Parse(_))),
                        "{src}: {:?}",
                        verdict_of(&src).map(|_| ())
                    );
                }
            }
        }
        // the words the issue names are all on the list
        for w in [
            "let",
            "_",
            "!",
            "as",
            "par",
            "forall",
            "exists",
            "match",
            "NUMERAL",
            "DECIMAL",
            "STRING",
            "BINARY",
            "HEXADECIMAL",
            "assert",
            "check-sat",
            "bvadd",
            "concat",
            "ite",
            "distinct",
            "extract",
        ] {
            assert!(RESERVED_SYMBOLS.contains(&w), "{w}");
        }
    }

    // rivet: verifies VER-091
    #[test]
    fn ordinary_and_non_simple_quoted_names_still_declare() {
        for name in [
            "x",
            "|x|",
            "|a b|",
            "|let x|",
            "|#x01|",
            "lets",
            "let1",
            "_x",
            "bv5",
            "bvadd1",
            "|;|",
            "Bool1",
            "%%location_label%%0",
        ] {
            let src = format!(
                "(set-logic QF_BV)(declare-fun {name} () (_ BitVec 8))(assert (= {name} #x01))(check-sat)"
            );
            assert!(is_sat(&src), "{src}: {:?}", verdict_of(&src).err());
        }
    }

    // ── #281 E2: a quoted symbol is named by its content ────────────────

    fn names_of(src: &str) -> Vec<String> {
        read_script(src)
            .expect("reads")
            .declared
            .into_iter()
            .map(|(n, _)| n)
            .collect()
    }

    fn is_unsat(src: &str) -> bool {
        matches!(verdict_of(src), Ok(Some(CheckResult::Unsat(_))))
    }

    // rivet: verifies VER-097
    #[test]
    fn a_quoted_symbol_is_named_by_its_content() {
        // SMT-LIB 2.6 section 3.1: the bars are not part of the symbol.
        let src = "(declare-const |a b| (_ BitVec 8))(declare-const |0v| (_ BitVec 8))\
                   (declare-const |v#0| (_ BitVec 8))(declare-const |x| (_ BitVec 8))\
                   (declare-const || (_ BitVec 8))(declare-const |a(b);c\"d| (_ BitVec 8))\
                   (declare-const |let| (_ BitVec 8))(check-sat)";
        // `|let|` is the symbol `let`, refused as a declaration (#315)...
        assert!(matches!(verdict_of(src), Err(SmtError::Parse(_))));
        // ...and without it every content is the name, bars dropped.
        let src = src.replace("(declare-const |let| (_ BitVec 8))", "");
        assert_eq!(
            names_of(&src),
            ["a b", "0v", "v#0", "x", "", "a(b);c\"d"].map(String::from)
        );
        // Tab, newline and carriage return are whitespace a quoted symbol
        // may hold; the name keeps them.
        assert_eq!(
            names_of("(declare-const |a\tb\nc| (_ BitVec 8))"),
            ["a\tb\nc"]
        );
        // No name the reader stores contains a bar, so the internal
        // placeholder `|too wide|` cannot be a declared name.
        assert_eq!(
            names_of("(declare-const |too wide| (_ BitVec 8))"),
            ["too wide"]
        );
    }

    // rivet: verifies VER-097
    #[test]
    fn quoted_and_bare_are_one_symbol_only_for_a_simple_content() {
        // `x` and `|x|`: one symbol. Declaring both is a redeclaration
        // (tolerated when identical, #139; an error at another width or
        // sort), and the two spellings are one variable.
        let both = "(declare-const x (_ BitVec 8))(declare-const |x| (_ BitVec 8))\
                    (assert (= x #x01))(assert (= |x| #x02))(check-sat)";
        assert!(is_unsat(both));
        assert_eq!(names_of(both), ["x", "x"]);
        for bad in [
            "(declare-const x (_ BitVec 8))(declare-const |x| (_ BitVec 16))(check-sat)",
            "(declare-const |x| (_ BitVec 1))(declare-const x Bool)(check-sat)",
            "(declare-const |a b| (_ BitVec 8))(declare-const |a b| (_ BitVec 4))(check-sat)",
            "(declare-const |a b| Bool)(declare-const |a b| (_ BitVec 1))(check-sat)",
            "(declare-const || Bool)(declare-fun || () (_ BitVec 1))(check-sat)",
        ] {
            assert!(matches!(verdict_of(bad), Err(SmtError::Solver(_))), "{bad}");
        }
        // `|0v|` is the symbol `0v`; a bare `0v` is not a symbol at all
        // (SMT-LIB does not lex it as one), so it never reaches `|0v|` and
        // cannot be declared.
        let q = "(declare-const |0v| (_ BitVec 8))";
        assert!(verdict_of(&format!("{q}(assert (= 0v #x01))(check-sat)")).is_err());
        assert!(is_sat(&format!("{q}(assert (= |0v| #x01))(check-sat)")));
        for bad in [
            "(declare-const 0v (_ BitVec 8))(check-sat)",
            "(declare-const #x01 (_ BitVec 8))(check-sat)",
            "(declare-const a,b (_ BitVec 8))(check-sat)",
        ] {
            assert!(matches!(verdict_of(bad), Err(SmtError::Parse(_))), "{bad}");
        }
        // `|a b|` is distinct from every bare token and from every other
        // quoted content: two declarations, two variables.
        let two = "(declare-const |a b| (_ BitVec 8))(declare-const |a  b| (_ BitVec 8))\
                   (declare-const ab (_ BitVec 8))(declare-const || (_ BitVec 8))\
                   (assert (= |a b| #x01))(assert (= |a  b| #x02))(assert (= ab #x03))\
                   (assert (= || #x04))(check-sat)";
        assert!(is_sat(two));
        let o = solve_str(two).expect("solves");
        assert_eq!(o.declared.len(), 4);
        // The empty symbol is a symbol: x = 1 and `||` = 2 with `||` = x is
        // unsat only because the two names are distinct variables tied by
        // the assertion.
        let empty = "(declare-const || (_ BitVec 8))(declare-const x (_ BitVec 8))\
                     (assert (= || x))(assert (= x #x01))(assert (= || #x02))(check-sat)";
        assert!(is_unsat(empty));
        // `|true|` is the theory symbol `true` (its content is simple).
        assert!(is_sat("(assert |true|)(check-sat)"));
        assert!(is_unsat("(assert |false|)(check-sat)"));
        // A quoted symbol is never a literal, operator or reserved word.
        let x = "(declare-const x (_ BitVec 8))";
        for bad in [
            format!("{x}(assert (= x |#x01|))(check-sat)"),
            format!("{x}(assert (= x (|a b| x)))(check-sat)"),
            format!("{x}(|assert| (= x #x01))(check-sat)"),
            format!("{x}(assert (= x (|_| bv1 8)))(check-sat)"),
        ] {
            assert!(verdict_of(&bad).is_err(), "{bad}");
        }
    }

    // rivet: verifies VER-097
    #[test]
    fn malformed_quoted_symbols_are_refused() {
        for bad in [
            "(declare-const |a\\b| (_ BitVec 8))(check-sat)",
            "(declare-const |a\u{1}b| (_ BitVec 8))(check-sat)",
            "(declare-const |a\u{7f}b| (_ BitVec 8))(check-sat)",
            "(declare-const |ab (_ BitVec 8))(check-sat)",
        ] {
            assert!(
                matches!(verdict_of(bad), Err(SmtError::Parse(_))),
                "{bad:?}"
            );
        }
    }

    // rivet: verifies VER-097
    #[test]
    fn symbol_text_reads_back_as_the_same_name() {
        for name in [
            "x", "a b", "", "0v", "v#0", "let", "assert", "a(b)", "x;y", "\"s\"", "#x01", "a\tb",
            ":k", "true",
        ] {
            let text = symbol_text(name);
            let src = format!("(declare-const {text} (_ BitVec 8))");
            match verdict_of(&src) {
                // `let` and `assert` are reserved for declarations (#315),
                // but still print quoted.
                Err(SmtError::Parse(_)) if ["let", "assert", "true"].contains(&name) => {
                    assert_eq!(text, format!("|{name}|").replace("|true|", "true"));
                }
                _ => assert_eq!(names_of(&src), [name], "{text}"),
            }
        }
        assert_eq!(symbol_text("x"), "x");
        assert_eq!(symbol_text("a b"), "|a b|");
        assert_eq!(symbol_text(""), "||");
    }

    /// The model the CLI prints names a quoted symbol quoted again.
    // rivet: verifies VER-097
    #[test]
    fn the_model_of_a_quoted_name_is_its_content() {
        let src = "(declare-const |a b| (_ BitVec 8))(assert (= |a b| #x07))(check-sat)";
        let (r, declared) = solve_str_with_witness(src).expect("solves");
        assert_eq!(declared, vec![("a b".to_string(), 8)]);
        match r {
            Some(crate::witness::WitnessCheckResult::Sat(c)) => {
                assert_eq!(c.model.assignments, vec![("a b".to_string(), 7)]);
            }
            other => panic!("{other:?}"),
        }
    }
}
