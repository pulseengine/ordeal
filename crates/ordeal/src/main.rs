//! The `ordeal` CLI.
//!
//! The production interface is the Rust API (loom/synth embed the crate
//! in-process; see TR-010/SYS-006). This binary adds a small **QF_BV
//! SMT-LIB2** front end for standalone testing and a differential harness
//! (loom field-report #34): `ordeal check <file.smt2>` (or `-`/stdin) parses a
//! script, solves it, and prints `sat` / `unsat` / `unknown`. With no
//! arguments it prints the engine-status banner.
//!
//! The parser and solver logic live in [`ordeal::smtlib`] (pure `std`, no
//! I/O, so the library stays `wasm32-wasip2`-clean); this file only owns
//! stdin/file reading, model formatting, and exit codes.

use std::io::Read;

use ordeal::smtlib;
use ordeal::verus;
use ordeal::{CheckResult, QueryCheckResult, QueryDag, WitnessCheckResult};

/// The exit status `main` hands to `std::process::exit`. Deliberately not
/// `std::process::ExitCode`: a Rust 1.100 wasm32-wasip2 `main` that returns
/// `ExitCode::from(2)` reaches the host as exit 1 (wasmtime 51.0.0, measured
/// 2026-11-27), so the shipped component reported a documented exit 2 as 1.
/// `process::exit(2)` arrives as 2. Same API as the std type, so call sites
/// are unchanged.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct ExitCode(u8);

impl ExitCode {
    const SUCCESS: ExitCode = ExitCode(0);
    #[allow(dead_code)]
    const FAILURE: ExitCode = ExitCode(1);
}

impl From<u8> for ExitCode {
    fn from(code: u8) -> Self {
        ExitCode(code)
    }
}

fn main() {
    let code = run_main();
    use std::io::Write as _;
    // process::exit skips std's exit-time flush of buffered stdout.
    let _ = std::io::stdout().flush();
    let _ = std::io::stderr().flush();
    std::process::exit(i32::from(code.0));
}

fn run_main() -> ExitCode {
    let args: Vec<String> = std::env::args().collect();
    match args.get(1).map(String::as_str) {
        None => {
            banner();
            ExitCode::SUCCESS
        }
        Some("check") => run_check(&args[2..]),
        Some("verus") => run_verus(&args[2..]),
        Some("echo-check") => run_echo_check(&args[2..]),
        Some("-h" | "--help") => {
            banner();
            ExitCode::SUCCESS
        }
        // Machine-quotable version (issue #120 / org CLI baseline,
        // pulseengine.eu#167): qualification evidence must cite tool
        // versions without scraping the help banner. Exit 0, one line.
        Some("-V" | "--version" | "version") => {
            println!("ordeal {}", env!("CARGO_PKG_VERSION"));
            ExitCode::SUCCESS
        }
        Some(other) => {
            eprintln!("ordeal: unknown command '{other}'");
            eprintln!(
                "Usage: ordeal check [FILE | -] [--format json] [--with-query | --with-term] [--cert-out PATH [--echo]] [--timeout-ms N]   (reads stdin if FILE is '-' or omitted)"
            );
            eprintln!(
                "       ordeal verus <VERUS-LOG.smt2 | DIR> [--cert-out DIR [--echo]] [--format json]"
            );
            eprintln!(
                "       ordeal echo-check <INPUT.smt2> <BUNDLE.json> [--script-out PATH] [--timeout-ms N] [--format json]"
            );
            ExitCode::from(2)
        }
    }
}

/// Output format for verdicts (issue #132 / TR-037, org CLI-baseline rule 3:
/// gates parse `--format json`, never scrape human output). Errors stay
/// human-readable on stderr in both modes — an error is not a verdict.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Format {
    Text,
    Json,
}

/// Extract `--format <text|json>` from an argument list, returning the
/// remaining positional arguments. `Err` carries the exit code for a
/// malformed or unknown format value.
fn parse_format(args: &[String]) -> Result<(Format, Vec<&str>), ExitCode> {
    let mut format = Format::Text;
    let mut rest: Vec<&str> = Vec::new();
    let mut i = 0;
    while i < args.len() {
        if args[i] == "--format" {
            match args.get(i + 1).map(String::as_str) {
                Some("json") => format = Format::Json,
                Some("text") => format = Format::Text,
                Some(other) => {
                    eprintln!("ordeal: unknown format '{other}' (expected 'json' or 'text')");
                    return Err(ExitCode::from(2));
                }
                None => {
                    eprintln!("ordeal: --format needs a value ('json' or 'text')");
                    return Err(ExitCode::from(2));
                }
            }
            i += 2;
        } else {
            rest.push(args[i].as_str());
            i += 1;
        }
    }
    Ok((format, rest))
}

/// Read a script from the positional FILE (or stdin when `-`/omitted), solve
/// it, and print the verdict in the selected format. Returns the process
/// exit code: 0 on a cleanly decided run (including `unknown`), non-zero on
/// a read/parse/unsupported error.
fn run_check(args: &[String]) -> ExitCode {
    let (format, rest) = match parse_format(args) {
        Ok(pair) => pair,
        Err(code) => return code,
    };
    // `--with-query` (#192 phase 4): the JSON certificate also carries the
    // lowered query (the `ordeal-cert/v2` `query` block), re-checked by the
    // trusted crate before `unsat` is printed. Opt-in: without the flag the
    // output is byte-identical to earlier releases.
    let with_query = rest.contains(&"--with-query");
    // `--with-term` (#192 phase 7): the certificate also carries the term
    // the query was lowered from (the `ordeal-cert/v3` `term` block),
    // re-checked against the query by the trusted crate before a verdict
    // is printed. Opt-in, JSON only, a superset of `--with-query`.
    let with_term = rest.contains(&"--with-term");
    // `--echo` (#281 E2, with `--cert-out`): write `ordeal-cert/v5`, the v3
    // bundle plus the certified echo of its term, re-derived by
    // `ordeal-recheck` with the trusted printer. Without it the bundle is
    // v3, byte-identical to earlier releases.
    let echo = rest.contains(&"--echo");
    // `--cert-out PATH` (#316): write the `ordeal-cert/v3` bundle of the
    // verdict, for `ordeal-recheck`. Not the `--format json` report.
    let mut cert_out: Option<&str> = None;
    // `--timeout-ms N` (#314): a wall-clock bound on the whole solve. When it
    // elapses the verdict is `unknown`, which is always sound; nothing that
    // the trusted crate checks is skipped on any verdict that is printed.
    let mut timeout_ms: Option<u64> = None;
    let mut positional: Vec<&str> = Vec::new();
    let mut i = 0;
    while i < rest.len() {
        match rest[i] {
            "--with-query" | "--with-term" | "--echo" => i += 1,
            "--cert-out" => match rest.get(i + 1) {
                Some(p) => {
                    cert_out = Some(*p);
                    i += 2;
                }
                None => {
                    eprintln!("ordeal: --cert-out needs a file path");
                    return ExitCode::from(2);
                }
            },
            "--timeout-ms" => match rest.get(i + 1).and_then(|v| v.parse::<u64>().ok()) {
                Some(ms) => {
                    timeout_ms = Some(ms);
                    i += 2;
                }
                None => {
                    eprintln!("ordeal: --timeout-ms needs a whole number of milliseconds");
                    return ExitCode::from(2);
                }
            },
            other => {
                positional.push(other);
                i += 1;
            }
        }
    }
    // An unknown flag, or a second file, is a usage error (exit 2) rather than
    // ignored: a misspelled `--timeout-ms` must not run unbounded unnoticed.
    if let Some(bad) = positional.iter().find(|a| a.starts_with('-') && **a != "-") {
        eprintln!("ordeal: unknown option '{bad}' for check");
        return ExitCode::from(2);
    }
    if positional.len() > 1 {
        eprintln!(
            "ordeal: check takes one FILE (or '-'), got {}",
            positional.len()
        );
        return ExitCode::from(2);
    }
    let rest = positional;
    if with_query && format != Format::Json {
        eprintln!("ordeal: --with-query requires --format json");
        return ExitCode::from(2);
    }
    if with_term && format != Format::Json {
        eprintln!("ordeal: --with-term requires --format json");
        return ExitCode::from(2);
    }
    if echo && cert_out.is_none() {
        eprintln!("ordeal: --echo requires --cert-out");
        return ExitCode::from(2);
    }
    let path = rest.first().copied();
    let input = match path {
        None | Some("-") => {
            let mut buf = String::new();
            if let Err(e) = std::io::stdin().read_to_string(&mut buf) {
                eprintln!("ordeal: cannot read stdin: {e}");
                return ExitCode::from(2);
            }
            buf
        }
        Some(file) => match std::fs::read_to_string(file) {
            Ok(s) => s,
            Err(e) => {
                eprintln!("ordeal: cannot read '{file}': {e}");
                return ExitCode::from(2);
            }
        },
    };

    if let Some(out) = cert_out {
        return run_check_with_bundle(input, out, format, with_query, with_term, echo, timeout_ms);
    }
    if with_term {
        // The term-carrying solve (#192 phase 7): a verdict is only ever
        // printed after the trusted crate related the term to the query
        // (`check_term_dag`) and re-checked the proof or the model.
        let Some(solved) = solve_bounded(timeout_ms, move || smtlib::solve_str_with_term(&input))
        else {
            return timed_out(format, false);
        };
        return match solved {
            Ok((result, declared)) => print_term_outcome_json(result.as_ref(), &declared),
            Err(e) => {
                eprintln!("{e}");
                ExitCode::from(2)
            }
        };
    }
    if with_query {
        // The query-carrying solve (#192 phase 4): an `unsat` is only ever
        // printed after the trusted crate re-encoded the query and
        // re-checked the proof against ITS CNF.
        let Some(solved) = solve_bounded(timeout_ms, move || smtlib::solve_str_with_query(&input))
        else {
            return timed_out(format, false);
        };
        return match solved {
            Ok((result, declared)) => print_query_outcome_json(result.as_ref(), &declared),
            Err(e) => {
                eprintln!("{e}");
                ExitCode::from(2)
            }
        };
    }
    // The witness-carrying solve (TR-038): a `sat` is only ever printed
    // after the trusted crate re-checked its witness, and `--format json`
    // carries that witness so the consumer can re-check it too (#162).
    let Some(solved) = solve_bounded(timeout_ms, move || smtlib::solve_str_with_witness(&input))
    else {
        return timed_out(format, false);
    };
    match solved {
        Ok((result, declared)) => match format {
            Format::Text => print_outcome(result.as_ref(), &declared),
            Format::Json => print_outcome_json(result.as_ref(), &declared),
        },
        Err(e) => {
            // Prints `parse error: ...` / `unsupported: ...` / `solver error: ...`.
            eprintln!("{e}");
            ExitCode::from(2)
        }
    }
}

/// Run `solve` under the `--timeout-ms` bound (#314). Without a bound it runs
/// inline, exactly as before the flag existed. With one it runs on a worker
/// thread and `None` means the bound elapsed first; the worker is abandoned
/// (the process exits right after the caller prints `unknown`), so no verdict
/// from it can reach stdout. The worker's stack is sized like a main thread's
/// would be on Linux and macOS, so a deep query does not fail only because a
/// bound was given.
fn solve_bounded<T: Send + 'static>(
    timeout_ms: Option<u64>,
    solve: impl FnOnce() -> T + Send + 'static,
) -> Option<T> {
    let Some(ms) = timeout_ms else {
        return Some(solve());
    };
    let (tx, rx) = std::sync::mpsc::channel();
    let spawned = std::thread::Builder::new()
        .name("ordeal-solve".into())
        .stack_size(64 << 20)
        .spawn(move || {
            let _ = tx.send(solve());
        });
    if let Err(e) = spawned {
        // wasm32-wasip2 has no threads: say so rather than ignore the bound.
        eprintln!("ordeal: --timeout-ms is not available here ({e})");
        std::process::exit(2);
    }
    rx.recv_timeout(std::time::Duration::from_millis(ms)).ok()
}

/// Print `unknown` for a solve the `--timeout-ms` bound stopped, in the
/// shape the selected flags print an `unknown` verdict, then exit at once so
/// the abandoned worker cannot print anything. Under `--cert-out` no file is
/// written and the exit code is 1, as for any other `unknown`.
fn timed_out(format: Format, cert_out: bool) -> ExitCode {
    eprintln!("ordeal: --timeout-ms elapsed; the verdict is unknown");
    match format {
        Format::Text => println!("unknown"),
        Format::Json => println!(
            "{{\"tool\":\"ordeal\",\"version\":\"{}\",\"verdict\":\"unknown\"}}",
            env!("CARGO_PKG_VERSION")
        ),
    }
    use std::io::Write;
    let _ = std::io::stdout().flush();
    std::process::exit(if cert_out { 1 } else { 0 });
}

/// `ordeal check FILE --cert-out PATH` (#316): solve with the term-carrying
/// path (`Solver::check_with_term`, the strongest certificate a plain SMT-LIB
/// query has), write the verdict as an `ordeal-cert/v3` bundle, and print the
/// verdict in the selected format. The bundle is the one
/// `TermCertificate::to_cert_v3` / `TermSatCertificate::to_cert_v3` write,
/// spelled out here without serde (the default build stays dependency-free;
/// a test compares the two byte-for-structure under `cert-bundle`).
///
/// `unknown` (or a script with no `check-sat`) has nothing to certify: the
/// verdict is still printed, no file is written, and the exit code is 1.
fn run_check_with_bundle(
    input: String,
    out: &str,
    format: Format,
    with_query: bool,
    with_term: bool,
    echo: bool,
    timeout_ms: Option<u64>,
) -> ExitCode {
    use ordeal::TermCheckResult;
    let Some(solved) = solve_bounded(timeout_ms, move || smtlib::solve_str_with_term(&input))
    else {
        return timed_out(format, true);
    };
    let (result, declared) = match solved {
        Ok(r) => r,
        Err(e) => {
            eprintln!("{e}");
            return ExitCode::from(2);
        }
    };
    let bundle = match &result {
        Some(TermCheckResult::Unsat(cert)) => {
            Some(unsat_bundle_v3(cert, echo_of(echo, &cert.term)))
        }
        Some(TermCheckResult::Sat(cert)) => Some(sat_bundle_v3(cert, echo_of(echo, &cert.term))),
        Some(TermCheckResult::Unknown) | None => None,
    };
    if let Some(text) = &bundle
        && let Err(e) = std::fs::write(out, text)
    {
        eprintln!("ordeal: cannot write '{out}': {e}");
        return ExitCode::from(2);
    }
    // The verdict, in the shape the same flags print without --cert-out.
    let printed = if with_term {
        print_term_outcome_json(result.as_ref(), &declared)
    } else if with_query {
        let q = result.as_ref().map(|r| match r {
            TermCheckResult::Unsat(c) => QueryCheckResult::Unsat(c.query.clone()),
            TermCheckResult::Sat(c) => QueryCheckResult::Sat(c.query.clone()),
            TermCheckResult::Unknown => QueryCheckResult::Unknown,
        });
        print_query_outcome_json(q.as_ref(), &declared)
    } else {
        let w = result.as_ref().map(|r| match r {
            TermCheckResult::Unsat(c) => WitnessCheckResult::Unsat(c.query.certificate.clone()),
            TermCheckResult::Sat(c) => WitnessCheckResult::Sat(c.query.witness.clone()),
            TermCheckResult::Unknown => WitnessCheckResult::Unknown,
        });
        match format {
            Format::Text => print_outcome(w.as_ref(), &declared),
            Format::Json => print_outcome_json(w.as_ref(), &declared),
        }
    };
    if bundle.is_none() && printed == ExitCode::SUCCESS {
        eprintln!("ordeal: no certificate written to '{out}': the verdict is not decided");
        return ExitCode::from(1);
    }
    printed
}

/// The certified echo of `term` for `--echo` (#281 E2), or `None` without
/// the flag or when the trusted printer refuses the term (a refusal is not
/// a verdict: the bundle is then written as `ordeal-cert/v3`, and stderr
/// says why).
fn echo_of(wanted: bool, term: &ordeal::QueryTerm) -> Option<ordeal::QueryEcho> {
    if !wanted {
        return None;
    }
    match term.echo() {
        Ok(bytes) => ordeal::QueryEcho::from_printed(bytes),
        Err(e) => {
            eprintln!(
                "ordeal: no echo (the printer refuses the term: {e:?}); writing ordeal-cert/v3"
            );
            None
        }
    }
}

/// The `format` and `recheck` fields a bundle with `echo` carries instead
/// of the v3 ones, and its trailing `echo` block (`EchoCertificate::to_cert_v5`).
fn v5_fields(
    echo: Option<&ordeal::QueryEcho>,
) -> (&'static str, &'static str, &'static str, String) {
    match echo {
        None => ("ordeal-cert/v3", "0.31.0", "", String::new()),
        Some(e) => (
            ordeal::echo::V5_FORMAT,
            ordeal::echo::V5_MIN_VERSION,
            ordeal::echo::V5_ECHO_TERM_CMD,
            format!(
                ",\"echo\":{{\"encoding\":\"{}\",\"logic\":\"{}\",\"text\":\"{}\",\"sha256\":\"{}\"}}",
                ordeal::echo::ECHO_ENCODING,
                json_escape(&e.logic),
                json_escape(&e.text),
                e.sha256()
            ),
        ),
    }
}

/// The `ordeal-cert/v3` (or, with an echo, `v5`) envelope's `produced_by`
/// .. `attests` head.
fn bundle_head(format: &str, verdict: &str, kind: &str, claim: &str) -> String {
    let v = env!("CARGO_PKG_VERSION");
    format!(
        "{{\"format\":\"{format}\",\"verdict\":\"{verdict}\",\"produced_by\":{{\"name\":\"ordeal\",\"version\":\"{v}\"}},\"checked_by\":{{\"name\":\"ordeal-lrat\",\"version\":\"{v}\"}},\"attests\":{{\"kind\":\"{}\",\"claim\":\"{}\"}}",
        json_escape(kind),
        json_escape(claim)
    )
}

/// DIMACS clause lines, the text `problem_sha256` covers.
fn dimacs_text(cnf: &[Vec<i32>]) -> String {
    let mut s = String::new();
    for clause in cnf {
        for lit in clause {
            s.push_str(&lit.to_string());
            s.push(' ');
        }
        s.push_str("0\n");
    }
    s
}

/// The `problem` block of a bundle.
fn problem_json(cnf: &[Vec<i32>]) -> String {
    format!(
        "{{\"encoding\":\"dimacs-cnf\",\"num_clauses\":{},\"clauses\":[{}]}}",
        cnf.len(),
        clauses_json(cnf)
    )
}

/// An `ordeal-cert/v3` UNSAT bundle (`TermCertificate::to_cert_v3`), or
/// with `echo` the `ordeal-cert/v5` one (`EchoCertificate::to_cert_v5`).
fn unsat_bundle_v3(cert: &ordeal::TermCertificate, echo: Option<ordeal::QueryEcho>) -> String {
    let c = &cert.query.certificate;
    let problem = dimacs_text(&c.cnf);
    let proof = c.lrat_text().unwrap_or_default();
    let (format, min_version, cmd_tail, echo_block) = v5_fields(echo.as_ref());
    // #314: a query that requests the mux fold needs a v0.38.0 reader too.
    let min_version = cert.query.query.min_reader_version(min_version);
    format!(
        "{},\"problem\":{},\"proof\":{{\"encoding\":\"lrat\",\"body\":\"{}\"}},\"query\":{},\"term\":{},\"recheck\":{{\"tool\":\"ordeal-lrat\",\"min_version\":\"{min_version}\",\"cmd\":\"{}\",\"problem_sha256\":\"{}\",\"proof_sha256\":\"{}\"}}{echo_block}}}\n",
        bundle_head(
            format,
            "unsat",
            "qf_bv_validity",
            "the asserted QF_BV script is unsatisfiable"
        ),
        problem_json(&c.cnf),
        json_escape(proof),
        query_json(&cert.query.query),
        term_json(&cert.term),
        json_escape(&format!(
            "{}{cmd_tail}",
            "ordeal_lrat::check_term_dag(term.nodes, term.bits, term.roots, term.map, \
             query.nodes, query.bits, query.roots) == Ok(()) && \
             ordeal_lrat::check_query(query.nodes, query.bits, query.roots, query.hints, proof.body) \
             == Ok(problem.clauses)"
        )),
        ordeal::sha256::sha256_hex(problem.as_bytes()),
        ordeal::sha256::sha256_hex(proof.as_bytes()),
    )
}

/// An `ordeal-cert/v3` SAT bundle (`TermSatCertificate::to_cert_v3`), or
/// with `echo` the `ordeal-cert/v5` one (`EchoCertificate::to_cert_v5`).
fn sat_bundle_v3(cert: &ordeal::TermSatCertificate, echo: Option<ordeal::QueryEcho>) -> String {
    let (format, min_version, cmd_tail, echo_block) = v5_fields(echo.as_ref());
    // #314: a query that requests the mux fold needs a v0.38.0 reader too.
    let min_version = cert.query.query.min_reader_version(min_version);
    let w = &cert.query.witness;
    let problem = dimacs_text(&w.cnf);
    let assignments: Vec<String> = w
        .model
        .assignments
        .iter()
        .map(|(name, v)| format!("[\"{}\",{v}]", json_escape(name)))
        .collect();
    let bit_map: Vec<String> = w
        .bit_map
        .iter()
        .map(|(name, width, bits)| {
            let lits: Vec<String> = bits.iter().map(ToString::to_string).collect();
            format!(
                "{{\"name\":\"{}\",\"width\":{width},\"bits\":[{}]}}",
                json_escape(name),
                lits.join(",")
            )
        })
        .collect();
    format!(
        "{},\"problem\":{},\"model\":{{\"encoding\":\"assignments\",\"assignments\":[{}]}},\"witness\":{{\"encoding\":\"{}\",\"assignment\":\"{}\",\"bit_map\":[{}],\"assignment_sha256\":\"{}\",\"bit_map_sha256\":\"{}\"}},\"query\":{},\"inputs\":{},\"term\":{},\"recheck\":{{\"tool\":\"ordeal-lrat\",\"min_version\":\"{min_version}\",\"cmd\":\"{}\",\"problem_sha256\":\"{}\"}}{echo_block}}}\n",
        bundle_head(
            format,
            "sat",
            "qf_bv_validity",
            "the asserted QF_BV script is satisfiable (model self-checked)"
        ),
        problem_json(&w.cnf),
        assignments.join(","),
        ordeal::witness::WITNESS_ENCODING,
        w.assignment_bitstring(),
        bit_map.join(","),
        w.assignment_sha256(),
        w.bit_map_sha256(),
        query_json(&cert.query.query),
        inputs_json(&cert.query.inputs),
        term_json(&cert.term),
        json_escape(&format!(
            "{}{cmd_tail}",
            "ordeal_lrat::check_term_dag(term.nodes, term.bits, term.roots, term.map, \
             query.nodes, query.bits, query.roots) == Ok(()) + \
             ordeal_lrat::check_sat(problem, witness.assignment) + \
             ordeal_lrat::check_binding per model binding + \
             ordeal_lrat::check_query_model(query.nodes, query.bits, query.roots, \
             inputs.bits) == Ok(()) + ordeal_lrat::check_input_value(inputs.bits, \
             ordeal_lrat::var_offset(query.nodes, term.map[term.vars[name].node]), \
             width, value) per model binding"
        )),
        ordeal::sha256::sha256_hex(problem.as_bytes()),
    )
}

/// The `query` block (#192 phase 4) as a JSON object body — the same
/// fields, spelling and hash as the `ordeal-cert/v2` bundle's `query`
/// block (`QueryDag::canonical_text` / `sha256`), so rivet's mapping
/// applies to CLI output too.
fn query_json(q: &QueryDag) -> String {
    let nodes: Vec<String> = q
        .nodes
        .iter()
        .map(|n| {
            let (op, args) = ordeal::query::node_op(n);
            let mut items = vec![format!("\"{op}\"")];
            items.extend(args.iter().map(ToString::to_string));
            format!("[{}]", items.join(","))
        })
        .collect();
    let list = |xs: &[usize]| {
        xs.iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>()
            .join(",")
    };
    format!(
        "{{\"encoding\":\"{}\",\"num_nodes\":{},\"nodes\":[{}],\"bits\":\"{}\",\"roots\":[{}],\"hints\":[{}],\"sha256\":\"{}\"}}",
        q.encoding(),
        q.nodes.len(),
        nodes.join(","),
        ordeal::query::bits_string(&q.bits),
        list(&q.roots),
        // `wire_usize`: the mux-fold hint (#314) is `u64::MAX` on every
        // target, as the bundle codec spells it.
        q.hints
            .iter()
            .map(|&x| ordeal::query::wire_usize(x).to_string())
            .collect::<Vec<_>>()
            .join(","),
        q.sha256()
    )
}

/// `--format json --with-query`: [`print_outcome_json`]'s shape, with the
/// `unsat` certificate additionally carrying the `query` block and (since
/// #192 phase 6) the `sat` certificate carrying the `query` block plus
/// the `inputs` block — the DAG's input assignment the trusted
/// `check_query_model` accepted. `unknown` prints exactly as without the
/// flag.
fn print_query_outcome_json(
    result: Option<&QueryCheckResult>,
    declared: &[(String, u32)],
) -> ExitCode {
    match result {
        Some(QueryCheckResult::Unsat(cert)) => {
            let lrat = cert.certificate.lrat_text().unwrap_or_default();
            println!(
                "{{\"tool\":\"ordeal\",\"version\":\"{}\",\"verdict\":\"unsat\",\"certificate\":{{\"clauses\":[{}],\"lrat\":\"{}\",\"query\":{}}}}}",
                env!("CARGO_PKG_VERSION"),
                clauses_json(&cert.certificate.cnf),
                json_escape(lrat),
                query_json(&cert.query)
            );
            ExitCode::SUCCESS
        }
        Some(QueryCheckResult::Sat(cert)) => {
            let head = format!(
                "{{\"tool\":\"ordeal\",\"version\":\"{}\"",
                env!("CARGO_PKG_VERSION")
            );
            let extra = format!(
                ",\"query\":{},\"inputs\":{}",
                query_json(&cert.query),
                inputs_json(&cert.inputs)
            );
            println!("{}", sat_json(&head, &cert.witness, declared, &extra));
            ExitCode::SUCCESS
        }
        Some(QueryCheckResult::Unknown) => {
            print_outcome_json(Some(&WitnessCheckResult::Unknown), declared)
        }
        None => print_outcome_json(None, declared),
    }
}

/// The `term` block (#192 phase 7) as a JSON object body — the same
/// fields, spelling and hash as the `ordeal-cert/v3` bundle's `term`
/// block (`QueryTerm::canonical_text` / `sha256`).
fn term_json(t: &ordeal::QueryTerm) -> String {
    let nodes: Vec<String> = t
        .nodes
        .iter()
        .map(|n| {
            let (op, args) = ordeal::query::node_op(n);
            let mut items = vec![format!("\"{op}\"")];
            items.extend(args.iter().map(ToString::to_string));
            format!("[{}]", items.join(","))
        })
        .collect();
    let list = |xs: &[usize]| {
        xs.iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>()
            .join(",")
    };
    let vars: Vec<String> = t
        .vars
        .iter()
        .map(|(name, width, node)| {
            format!(
                "{{\"name\":\"{}\",\"width\":{},\"node\":{}}}",
                json_escape(name),
                width,
                node
            )
        })
        .collect();
    format!(
        "{{\"encoding\":\"{}\",\"num_nodes\":{},\"nodes\":[{}],\"bits\":\"{}\",\"roots\":[{}],\"vars\":[{}],\"map\":[{}],\"sha256\":\"{}\"}}",
        ordeal::query::TERM_ENCODING,
        t.nodes.len(),
        nodes.join(","),
        ordeal::query::bits_string(&t.bits),
        list(&t.roots),
        vars.join(","),
        // `wire_usize`: the no-image sentinel is `u64::MAX` on every target,
        // as the bundle spells it.
        t.map
            .iter()
            .map(|&x| ordeal::query::wire_usize(x).to_string())
            .collect::<Vec<_>>()
            .join(","),
        t.sha256()
    )
}

/// `--format json --with-term`: [`print_query_outcome_json`]'s shape with
/// the `term` block appended inside `certificate` — after `query` on
/// `unsat`, after `inputs` on `sat`. `unknown` prints exactly as without
/// the flag.
fn print_term_outcome_json(
    result: Option<&ordeal::TermCheckResult>,
    declared: &[(String, u32)],
) -> ExitCode {
    use ordeal::TermCheckResult;
    match result {
        Some(TermCheckResult::Unsat(cert)) => {
            let lrat = cert.query.certificate.lrat_text().unwrap_or_default();
            println!(
                "{{\"tool\":\"ordeal\",\"version\":\"{}\",\"verdict\":\"unsat\",\"certificate\":{{\"clauses\":[{}],\"lrat\":\"{}\",\"query\":{},\"term\":{}}}}}",
                env!("CARGO_PKG_VERSION"),
                clauses_json(&cert.query.certificate.cnf),
                json_escape(lrat),
                query_json(&cert.query.query),
                term_json(&cert.term)
            );
            ExitCode::SUCCESS
        }
        Some(TermCheckResult::Sat(cert)) => {
            let head = format!(
                "{{\"tool\":\"ordeal\",\"version\":\"{}\"",
                env!("CARGO_PKG_VERSION")
            );
            let extra = format!(
                ",\"query\":{},\"inputs\":{},\"term\":{}",
                query_json(&cert.query.query),
                inputs_json(&cert.query.inputs),
                term_json(&cert.term)
            );
            println!("{}", sat_json(&head, &cert.query.witness, declared, &extra));
            ExitCode::SUCCESS
        }
        Some(TermCheckResult::Unknown) => {
            print_outcome_json(Some(&WitnessCheckResult::Unknown), declared)
        }
        None => print_outcome_json(None, declared),
    }
}

/// Minimal JSON string escaping (quotes, backslash, control characters).
/// Hand-rolled on purpose: the default build stays dependency-free, and the
/// values are verdicts, identifiers from the input script, and LRAT text.
fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out
}

/// DIMACS clauses as a JSON array-of-arrays body (no brackets around the
/// whole): `[1,-2],[3]`.
fn clauses_json(cnf: &[Vec<i32>]) -> String {
    cnf.iter()
        .map(|c| {
            let lits: Vec<String> = c.iter().map(ToString::to_string).collect();
            format!("[{}]", lits.join(","))
        })
        .collect::<Vec<_>>()
        .join(",")
}

/// One JSON object on stdout — the structured twin of [`print_outcome`].
/// Both verdict directions carry their FULL re-checkable evidence: on
/// `unsat` the CNF clauses + LRAT text (`ordeal_lrat::check`), on `sat`
/// the CNF clauses + the `witness` block — the complete assignment, the
/// per-variable bit map and both content hashes, byte-identical to the
/// `ordeal-cert/v1` witness the API emits (`ordeal_lrat::check_sat` +
/// `check_binding`). Strictly stronger than a hash: a consumer
/// re-establishes either verdict with zero trust in this process.
fn print_outcome_json(result: Option<&WitnessCheckResult>, declared: &[(String, u32)]) -> ExitCode {
    let Some(result) = result else {
        eprintln!("ordeal: script contained no (check-sat) command");
        return ExitCode::from(2);
    };
    let head = format!(
        "{{\"tool\":\"ordeal\",\"version\":\"{}\"",
        env!("CARGO_PKG_VERSION")
    );
    match result {
        WitnessCheckResult::Sat(cert) => println!("{}", sat_json(&head, cert, declared, "")),
        WitnessCheckResult::Unsat(cert) => {
            let lrat = cert.lrat_text().unwrap_or_default();
            println!(
                "{head},\"verdict\":\"unsat\",\"certificate\":{{\"clauses\":[{}],\"lrat\":\"{}\"}}}}",
                clauses_json(&cert.cnf),
                json_escape(lrat)
            );
        }
        WitnessCheckResult::Unknown => println!("{head},\"verdict\":\"unknown\"}}"),
    }
    ExitCode::SUCCESS
}

/// The `sat` JSON line: the model bindings, then the `certificate` object
/// with the CNF clauses and the `witness` block — and `extra` (empty, or
/// `,"query":…,"inputs":…` under `--with-query`) appended inside
/// `certificate` after the witness, so the shape without the flag is the
/// v0.26.0 one byte for byte.
fn sat_json(
    head: &str,
    cert: &ordeal::witness::SatCertificate,
    declared: &[(String, u32)],
    extra: &str,
) -> String {
    let model = &cert.model;
    let value_of = |name: &str| -> u128 {
        model
            .assignments
            .iter()
            .find(|(k, _)| k == name)
            .map(|(_, v)| *v)
            .unwrap_or(0)
    };
    let bindings: Vec<String> = declared
        .iter()
        .map(|(name, width)| {
            format!(
                "{{\"name\":\"{}\",\"width\":{},\"value\":\"{}\"}}",
                json_escape(name),
                width,
                fmt_bv(*width, value_of(name))
            )
        })
        .collect();
    let bit_map: Vec<String> = cert
        .bit_map
        .iter()
        .map(|(name, width, bits)| {
            let lits: Vec<String> = bits.iter().map(ToString::to_string).collect();
            format!(
                "{{\"name\":\"{}\",\"width\":{},\"bits\":[{}]}}",
                json_escape(name),
                width,
                lits.join(",")
            )
        })
        .collect();
    format!(
        "{head},\"verdict\":\"sat\",\"model\":[{}],\"certificate\":{{\"clauses\":[{}],\"witness\":{{\"encoding\":\"{}\",\"assignment\":\"{}\",\"bit_map\":[{}],\"assignment_sha256\":\"{}\",\"bit_map_sha256\":\"{}\"}}{extra}}}}}",
        bindings.join(","),
        clauses_json(&cert.cnf),
        ordeal::witness::WITNESS_ENCODING,
        cert.assignment_bitstring(),
        bit_map.join(","),
        cert.assignment_sha256(),
        cert.bit_map_sha256()
    )
}

/// The `inputs` block (#192 phase 6) as a JSON object body — the same
/// fields, spelling and hash as the `ordeal-cert/v2` SAT bundle's
/// `inputs` block (`QueryInputs::canonical_text` / `sha256`).
fn inputs_json(inputs: &ordeal::QueryInputs) -> String {
    let vars: Vec<String> = inputs
        .vars
        .iter()
        .map(|(name, width, node)| {
            format!(
                "{{\"name\":\"{}\",\"width\":{},\"node\":{}}}",
                json_escape(name),
                width,
                node
            )
        })
        .collect();
    format!(
        "{{\"encoding\":\"{}\",\"bits\":\"{}\",\"vars\":[{}],\"sha256\":\"{}\"}}",
        ordeal::query::INPUTS_ENCODING,
        ordeal::query::bits_string(&inputs.bits),
        vars.join(","),
        inputs.sha256()
    )
}

/// Print the verdict (and, on `sat`, the model) and return the exit code.
fn print_outcome(result: Option<&WitnessCheckResult>, declared: &[(String, u32)]) -> ExitCode {
    let Some(result) = result else {
        eprintln!("ordeal: script contained no (check-sat) command");
        return ExitCode::from(2);
    };
    match result {
        WitnessCheckResult::Sat(cert) => {
            println!("sat");
            print_model(&cert.model, declared);
            // Note the witness on stderr so stdout stays a clean verdict.
            eprintln!(
                "; sat witness: {} variables re-checked by the trusted crate against {} clauses",
                cert.assignment.len(),
                cert.cnf.len()
            );
        }
        WitnessCheckResult::Unsat(cert) => {
            println!("unsat");
            // Note the certificate on stderr so stdout stays a clean verdict.
            eprintln!(
                "; unsat certificate: {} bytes of checker-validated LRAT",
                cert.lrat.len()
            );
        }
        WitnessCheckResult::Unknown => println!("unknown"),
    }
    ExitCode::SUCCESS
}

/// Print a satisfying model in SMT-LIB style, one binding per line:
/// `((x #x0000002a) (|a b| #b101))`. Every declared variable is shown; one that
/// never reached an assertion is unconstrained and printed as zero.
fn print_model(model: &ordeal::Model, declared: &[(String, u32)]) {
    if declared.is_empty() {
        return;
    }
    let value_of = |name: &str| -> u128 {
        model
            .assignments
            .iter()
            .find(|(k, _)| k == name)
            .map(|(_, v)| *v)
            .unwrap_or(0)
    };
    let n = declared.len();
    for (i, (name, width)) in declared.iter().enumerate() {
        let open = if i == 0 { "(" } else { " " };
        let close = if i + 1 == n { ")" } else { "" };
        // The reader stores a symbol's content (#281 E2): `|a b|` is the
        // name `a b`, printed quoted again so the model reads back.
        println!(
            "{open}({} {}){close}",
            smtlib::symbol_text(name),
            fmt_bv(*width, value_of(name))
        );
    }
}

/// Format a `width`-bit value as an SMT-LIB literal: `#x…` when the width is a
/// multiple of 4, otherwise `#b…` (SMT-LIB only allows hex on nibble-aligned
/// widths).
fn fmt_bv(width: u32, value: u128) -> String {
    let masked = if width >= 128 {
        value
    } else {
        value & ((1u128 << width) - 1)
    };
    if width.is_multiple_of(4) {
        let nibbles = (width / 4) as usize;
        format!("#x{masked:0nibbles$x}")
    } else {
        let mut s = String::from("#b");
        for i in (0..width).rev() {
            s.push(if (masked >> i) & 1 == 1 { '1' } else { '0' });
        }
        s
    }
}

/// Print the engine-status banner (bare `ordeal`, `-h`, `--help`).
fn banner() {
    let version = env!("CARGO_PKG_VERSION");
    println!("ordeal {version}");
    println!("certificate-checked QF_BV SMT solver for the PulseEngine toolchain");
    println!();
    println!("Usage:");
    println!("  ordeal check <file.smt2>   solve a QF_BV SMT-LIB2 script");
    println!("  ordeal check -             solve a script read from stdin");
    println!("  ordeal verus <log | dir>   discharge Verus `by (bit_vector)`");
    println!("                             obligations from a --log-all dump");
    println!("  ordeal echo-check <input.smt2> <bundle.json>");
    println!("                             re-check an ordeal-cert/v5 unsat bundle and");
    println!("                             ask Z3 whether the input implies its certified");
    println!("                             echo (exit 0 implied, 1 not implied or bundle");
    println!("                             rejected, 3 cannot compare); needs a build with");
    println!("                             --features oracle,cert-bundle");
    println!("  --script-out PATH          (echo-check) write the comparison script");
    println!("  ordeal -V | --version      print `ordeal <semver>` and exit");
    println!("  --format json              structured verdict on stdout (check and");
    println!("                             verus); unsat carries the full checkable");
    println!("                             pair (CNF clauses + LRAT text)");
    println!("  --with-query               (check, with --format json) the unsat");
    println!("                             certificate also carries the lowered");
    println!("                             query, re-checked by the trusted crate;");
    println!("                             the sat certificate carries the query");
    println!("                             and the input assignment it satisfies");
    println!("  --cert-out PATH            (check) write the verdict as an ordeal-cert/v3");
    println!("                             bundle that `ordeal-recheck PATH` re-checks.");
    println!("                             The --format json report is NOT a bundle and");
    println!("                             ordeal-recheck rejects it; an unknown verdict");
    println!("                             writes no file and exits 1");
    println!("  --echo                     (with --cert-out) write ordeal-cert/v5: the");
    println!("                             bundle plus the certified echo of the term");
    println!("                             (the query as ordeal read it, as SMT-LIB),");
    println!("                             re-derived by ordeal-recheck; for verus, a");
    println!("                             <name>.cert.json beside each <name>.lrat");
    println!("  --timeout-ms N             (check) give up after N milliseconds and");
    println!("                             answer unknown (always sound); without it");
    println!("                             the solve is unbounded");
    println!("  --with-term                (check, with --format json) as --with-query,");
    println!("                             plus the term the query was lowered from,");
    println!("                             re-checked against the query by the");
    println!("                             trusted crate (ordeal-cert/v3)");
    println!();
    println!("engine: certificate-checked pipeline (bit-blast -> AIG -> Tseitin ->");
    println!("own CDCL core -> LRAT). SAT verdicts carry self-checked models;");
    println!("UNSAT verdicts carry an LRAT certificate validated by the");
    println!("ordeal-lrat checker before being returned — an Unsat the checker");
    println!("did not accept is never reported. The checker's soundness proof");
    println!("(Aeneas -> Lean 4) is discharged and CI-gated against the");
    println!("regenerated model.");
    println!("See ROADMAP.md for where the roadmap lives (the rivet graph).");
}

/// `ordeal echo-check INPUT BUNDLE` (#281 E3, design note §2): re-check an
/// `ordeal-cert/v5` UNSAT bundle, then ask Z3 whether `INPUT` implies the
/// bundle's certified echo. Untrusted, behind `oracle` + `cert-bundle`.
///
/// Exit codes: 0 implied; 1 not implied, or the bundle did not re-check;
/// 2 usage, I/O, a malformed or non-v5 bundle, or a SAT bundle; 3 cannot
/// compare (the script could not be written, Z3 refused or could not
/// decide it).
#[cfg(not(all(feature = "oracle", feature = "cert-bundle")))]
fn run_echo_check(_args: &[String]) -> ExitCode {
    eprintln!(
        "ordeal: echo-check needs a build with --features oracle,cert-bundle \
         (it runs Z3 and reads ordeal-cert/v5 bundles)"
    );
    ExitCode::from(2)
}

#[cfg(all(feature = "oracle", feature = "cert-bundle"))]
fn run_echo_check(args: &[String]) -> ExitCode {
    use ordeal::oracle::echo_check::{self, ECHO_CHECK_TIMEOUT_MS, EchoCheck};
    let (format, rest) = match parse_format(args) {
        Ok(pair) => pair,
        Err(code) => return code,
    };
    let mut paths: Vec<&str> = Vec::new();
    let mut script_out: Option<&str> = None;
    let mut timeout_ms = ECHO_CHECK_TIMEOUT_MS;
    let mut i = 0;
    while i < rest.len() {
        match rest[i] {
            "--script-out" => match rest.get(i + 1) {
                Some(p) => {
                    script_out = Some(p);
                    i += 2;
                }
                None => {
                    eprintln!("ordeal: --script-out needs a path");
                    return ExitCode::from(2);
                }
            },
            "--timeout-ms" => match rest.get(i + 1).and_then(|v| v.parse::<u32>().ok()) {
                Some(n) if n > 0 => {
                    timeout_ms = n;
                    i += 2;
                }
                _ => {
                    eprintln!("ordeal: --timeout-ms needs a positive number of milliseconds");
                    return ExitCode::from(2);
                }
            },
            a if a.starts_with('-') => {
                eprintln!("ordeal: unknown echo-check option '{a}'");
                return ExitCode::from(2);
            }
            a => {
                paths.push(a);
                i += 1;
            }
        }
    }
    let [input_path, bundle_path] = paths[..] else {
        eprintln!(
            "Usage: ordeal echo-check <INPUT.smt2> <BUNDLE.json> [--script-out PATH] [--timeout-ms N] [--format json]"
        );
        return ExitCode::from(2);
    };
    let read = |p: &str| {
        std::fs::read_to_string(p).map_err(|e| {
            eprintln!("ordeal: cannot read '{p}': {e}");
            ExitCode::from(2)
        })
    };
    let input = match read(input_path) {
        Ok(s) => s,
        Err(c) => return c,
    };
    let json = match read(bundle_path) {
        Ok(s) => s,
        Err(c) => return c,
    };
    let report = |result: &str, detail: &str, code: u8| {
        match format {
            Format::Json => println!(
                "{{\"command\":\"echo-check\",\"result\":\"{result}\",\"detail\":\"{}\"}}",
                json_escape(detail)
            ),
            Format::Text => {
                println!("{result}");
                if !detail.is_empty() {
                    println!("{detail}");
                }
            }
        }
        ExitCode::from(code)
    };
    let bundle = match ordeal::EchoCertificate::from_cert_v5(&json) {
        Ok(b) => b,
        Err(e) => {
            eprintln!("ordeal: '{bundle_path}' is not a readable ordeal-cert/v5 bundle: {e}");
            return ExitCode::from(2);
        }
    };
    if bundle.certificate.subject.verdict() != "unsat" {
        eprintln!(
            "ordeal: '{bundle_path}' is a sat bundle: check its model against your input; \
             echo-check compares the echo of an unsat bundle"
        );
        return ExitCode::from(2);
    }
    if let Err(e) = bundle.recheck() {
        return report(
            "bundle-rejected",
            &format!("the bundle did not re-check: {e}"),
            1,
        );
    }
    let cmp = match echo_check::comparison_script(&input, &bundle.certificate.echo.text) {
        Ok(c) => c,
        Err(e) => return report("cannot-compare", &e.to_string(), 3),
    };
    if let Some(out) = script_out
        && let Err(e) = std::fs::write(out, &cmp.script)
    {
        eprintln!("ordeal: cannot write '{out}': {e}");
        return ExitCode::from(2);
    }
    match echo_check::run(&cmp.script, timeout_ms) {
        EchoCheck::Implied => report(
            "implied",
            &format!(
                "the bundle re-checked and Z3 finds that the input implies its certified echo \
                 ({} assertion(s), {} link(s)): the certified unsat holds for the input",
                cmp.echo_asserts, cmp.links
            ),
            0,
        ),
        EchoCheck::NotImplied(model) => report(
            "not-implied",
            &format!(
                "the input does not imply the certified echo; the certificate is not about \
                 this input. Z3's model: {}",
                model.replace('\n', " ")
            ),
            1,
        ),
        EchoCheck::Unknown(why) => report("cannot-compare", &why, 3),
    }
}

/// `ordeal verus <log|dir> [--cert-out DIR]` — discharge the `by (bit_vector)`
/// obligations Verus emitted (TR-023, issue #65).
///
/// Point it at a `--log-all` file or directory. Prelude dumps (`root.smt2`) and
/// ordinary quantified queries are **skipped, not failed**: only queries Verus
/// itself marked as spun off for bitvector reasoning are in the QF_BV fragment.
///
/// Exit code is non-zero if any obligation fails to discharge, so this can gate
/// a build: `unsat` means the obligation holds and the certificate re-checked.
fn run_verus(args: &[String]) -> ExitCode {
    let (format, rest) = match parse_format(args) {
        Ok(pair) => pair,
        Err(code) => return code,
    };
    let mut path: Option<&str> = None;
    let mut cert_out: Option<&str> = None;
    // `--echo` (#281 E2, with `--cert-out`): solve each obligation on the
    // term-carrying path and write `<name>.cert.json` beside `<name>.lrat`:
    // an `ordeal-cert/v5` bundle whose echo is the obligation as ordeal
    // read it (v3 if the printer refuses), for `ordeal-recheck`.
    let mut echo = false;
    let mut i = 0;
    while i < rest.len() {
        match rest[i] {
            "--echo" => {
                echo = true;
                i += 1;
            }
            "--cert-out" => match rest.get(i + 1) {
                Some(d) => {
                    cert_out = Some(*d);
                    i += 2;
                }
                None => {
                    eprintln!("ordeal: --cert-out needs a directory");
                    return ExitCode::from(2);
                }
            },
            other => {
                path = Some(other);
                i += 1;
            }
        }
    }
    let Some(path) = path else {
        eprintln!(
            "Usage: ordeal verus <VERUS-LOG.smt2 | DIR> [--cert-out DIR [--echo]] [--format json]"
        );
        return ExitCode::from(2);
    };
    if echo && cert_out.is_none() {
        eprintln!("ordeal: --echo requires --cert-out");
        return ExitCode::from(2);
    }
    // Per-obligation records for --format json: (name, verdict, lrat_bytes).
    let mut records: Vec<(String, &'static str, usize)> = Vec::new();
    let text = format == Format::Text;

    let mut files: Vec<std::path::PathBuf> = Vec::new();
    let p = std::path::Path::new(path);
    if p.is_dir() {
        match std::fs::read_dir(p) {
            Ok(rd) => {
                for e in rd.flatten() {
                    let f = e.path();
                    if f.extension().and_then(|x| x.to_str()) == Some("smt2") {
                        files.push(f);
                    }
                }
            }
            Err(e) => {
                eprintln!("ordeal: cannot read directory '{path}': {e}");
                return ExitCode::from(2);
            }
        }
        files.sort();
    } else {
        files.push(p.to_path_buf());
    }

    if let Some(dir) = cert_out
        && let Err(e) = std::fs::create_dir_all(dir)
    {
        eprintln!("ordeal: cannot create '{dir}': {e}");
        return ExitCode::from(2);
    }

    let (mut discharged, mut skipped, mut failed) = (0usize, 0usize, 0usize);
    for f in &files {
        let log = match std::fs::read_to_string(f) {
            Ok(s) => s,
            Err(e) => {
                eprintln!("ordeal: cannot read '{}': {e}", f.display());
                failed += 1;
                continue;
            }
        };
        if !verus::is_bitvector_query(&log) {
            skipped += 1;
            continue;
        }
        let ob = match verus::extract(&log) {
            Ok(o) => o,
            Err(e) => {
                eprintln!("{}: {e}", f.display());
                failed += 1;
                continue;
            }
        };
        let who = ob
            .location
            .clone()
            .unwrap_or_else(|| f.display().to_string());
        // With `--echo`, the term-carrying solve: its bundle (v5 with the
        // echo, or v3) is written beside the `.lrat`, whose bytes are the
        // term certificate's proof.
        let (solved, bundle) = if echo {
            match smtlib::solve_str_with_term(&ob.script) {
                Ok((r, _)) => {
                    let bundle = match &r {
                        Some(ordeal::TermCheckResult::Unsat(c)) => {
                            Some(unsat_bundle_v3(c, echo_of(true, &c.term)))
                        }
                        _ => None,
                    };
                    let r = r.map(|t| match t {
                        ordeal::TermCheckResult::Unsat(c) => {
                            CheckResult::Unsat(c.query.certificate)
                        }
                        ordeal::TermCheckResult::Sat(c) => CheckResult::Sat(c.query.witness.model),
                        ordeal::TermCheckResult::Unknown => CheckResult::Unknown,
                    });
                    (Ok(r), bundle)
                }
                Err(e) => (Err(e), None),
            }
        } else {
            (smtlib::solve_str(&ob.script).map(|o| o.result), None)
        };
        match solved {
            Ok(result) => match result {
                Some(CheckResult::Unsat(cert)) => {
                    // The verdict is only worth as much as the re-check.
                    if let Err(e) = cert.recheck() {
                        if text {
                            println!("FAIL {who}: certificate did not re-check: {e}");
                        }
                        records.push((who.clone(), "recheck-failed", 0));
                        failed += 1;
                        continue;
                    }
                    if text {
                        println!("unsat  {who}  ({} bytes of checked LRAT)", cert.lrat.len());
                    }
                    records.push((who.clone(), "unsat", cert.lrat.len()));
                    discharged += 1;
                    if let Some(dir) = cert_out {
                        let name = f
                            .file_stem()
                            .and_then(|s| s.to_str())
                            .unwrap_or("obligation");
                        let out = std::path::Path::new(dir).join(format!("{name}.lrat"));
                        if let Err(e) = std::fs::write(&out, &cert.lrat) {
                            eprintln!("ordeal: cannot write '{}': {e}", out.display());
                            failed += 1;
                        }
                        if let Some(text) = &bundle {
                            let out = std::path::Path::new(dir).join(format!("{name}.cert.json"));
                            if let Err(e) = std::fs::write(&out, text) {
                                eprintln!("ordeal: cannot write '{}': {e}", out.display());
                                failed += 1;
                            }
                        }
                    }
                }
                // Verus posed the obligation as `premises AND NOT goal`, so a
                // model means that the block alone does not show the lemma.
                Some(CheckResult::Sat(_)) => {
                    if text {
                        println!(
                            "SAT    {who}  — obligation NOT proved (its bit-vector block has a counterexample)"
                        );
                    }
                    records.push((who.clone(), "sat", 0));
                    failed += 1;
                }
                Some(CheckResult::Unknown) => {
                    if text {
                        println!("unknown {who} — undecided; treat conservatively");
                    }
                    records.push((who.clone(), "unknown", 0));
                    failed += 1;
                }
                None => {
                    if text {
                        println!("FAIL   {who}: no (check-sat) in the sliced obligation");
                    }
                    records.push((who.clone(), "error", 0));
                    failed += 1;
                }
            },
            Err(e) => {
                if text {
                    println!("FAIL   {who}: {e}");
                }
                records.push((who.clone(), "error", 0));
                failed += 1;
            }
        }
    }

    if text {
        println!(
            "\n{discharged} discharged, {failed} failed, {skipped} skipped (not bitvector queries)"
        );
    } else {
        let obligations: Vec<String> = records
            .iter()
            .map(|(name, verdict, lrat_bytes)| {
                format!(
                    "{{\"name\":\"{}\",\"verdict\":\"{verdict}\",\"lrat_bytes\":{lrat_bytes}}}",
                    json_escape(name)
                )
            })
            .collect();
        println!(
            "{{\"tool\":\"ordeal\",\"version\":\"{}\",\"discharged\":{discharged},\"failed\":{failed},\"skipped\":{skipped},\"obligations\":[{}]}}",
            env!("CARGO_PKG_VERSION"),
            obligations.join(",")
        );
    }
    if failed > 0 || discharged == 0 {
        ExitCode::from(1)
    } else {
        ExitCode::SUCCESS
    }
}
