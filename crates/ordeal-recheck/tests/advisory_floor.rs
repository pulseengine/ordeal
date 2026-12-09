// rivet: verifies VER-101
//! The shipped lockfile stays at or above each security floor (TR-101).
//!
//! Each floor is the first patched version of a RustSec advisory that the
//! locked closure once matched. A lockfile change that drops a crate below
//! its floor fails here, before cargo-deny's next database refresh would
//! notice. The floor table is the ledger: raise an entry when a new
//! advisory lands, never lower one.

use std::path::Path;

/// (crate, first patched version, advisories it closes).
const FLOORS: &[(&str, (u64, u64, u64), &str)] = &[(
    "serde_json",
    (1, 0, 157),
    "RUSTSEC-2026-0649, RUSTSEC-2026-0650, RUSTSEC-2026-0659",
)];

fn parse(v: &str) -> (u64, u64, u64) {
    let mut it = v
        .split(['.', '-', '+'])
        .map(|p| p.parse::<u64>().unwrap_or(0));
    (
        it.next().unwrap_or(0),
        it.next().unwrap_or(0),
        it.next().unwrap_or(0),
    )
}

/// Every `version` locked for package `name` in a Cargo.lock text.
fn locked_versions(lock: &str, name: &str) -> Vec<String> {
    let want = format!("name = \"{name}\"");
    let mut out = Vec::new();
    let mut lines = lock.lines();
    while let Some(line) = lines.next() {
        if line.trim() == want
            && let Some(v) = lines
                .next()
                .and_then(|l| l.trim().strip_prefix("version = \""))
        {
            out.push(v.trim_end_matches('"').to_string());
        }
    }
    out
}

fn violations(lock: &str) -> Vec<String> {
    let mut bad = Vec::new();
    for (name, floor, advisories) in FLOORS {
        for v in locked_versions(lock, name) {
            if parse(&v) < *floor {
                bad.push(format!(
                    "{name} {v} is below {}.{}.{} ({advisories})",
                    floor.0, floor.1, floor.2
                ));
            }
        }
    }
    bad
}

#[test]
fn shipped_lockfile_meets_every_security_floor() {
    let lock_path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../Cargo.lock");
    let lock = std::fs::read_to_string(&lock_path).expect("workspace Cargo.lock is readable");
    // Not vacuous: every floored crate must be in the closure, or the floor is stale.
    for (name, _, _) in FLOORS {
        assert!(
            !locked_versions(&lock, name).is_empty(),
            "{name} is not in Cargo.lock; drop its floor or fix the parser"
        );
    }
    let bad = violations(&lock);
    assert!(bad.is_empty(), "below a security floor: {bad:?}");
}

#[test]
fn a_lock_below_the_floor_is_refused() {
    let planted = "[[package]]\nname = \"serde_json\"\nversion = \"1.0.154\"\n";
    assert_eq!(violations(planted).len(), 1);
    let at_floor = "[[package]]\nname = \"serde_json\"\nversion = \"1.0.157\"\n";
    assert!(violations(at_floor).is_empty());
}
