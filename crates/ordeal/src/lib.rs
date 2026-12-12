//! # Ordeal
//!
//! `ordeal` (meaning "verdict / judgment") is a specialized,
//! **certificate-checked** QF_BV SMT solver for the [PulseEngine] toolchain. It
//! exists to replace the Z3 static-link build pain that loom (verified WASM
//! optimizer) and synth (verified WASM→ARM codegen) carry today — grounding:
//! loom issue #246.
//!
//! ## Design in one paragraph
//!
//! An **untrusted solver** emits a machine-checkable **LRAT UNSAT
//! certificate**; a small **formally-verified checker** validates it. Only the
//! checker is trusted (the CompCert certifying-algorithm pattern; blueprint =
//! Lean 4 `bv_decide`, OOPSLA 2025). Z3 is demoted to a differential *oracle*
//! and benchmark *rival*, not the production engine. The pipeline is: term
//! graph → bit-blast → AIG → CNF (Tseitin) → SAT → LRAT → verified checker.
//!
//! ## Modules
//!
//! - [`term`] — the closed QF_BV fragment (the exact loom #246 op set).
//! - [`lowering`] — blessed derived-op constructors (`bvnot`, `bvneg`,
//!   `bvrotl`, `bvurem`, `bvsdiv`, `bvsrem`) built over the closed core, for
//!   the ops synth-verify emits but the fragment omits (DES-018).
//! - [`solver`] — the one-shot `check-sat` interface and result types.
//! - [`eval`] — the concrete evaluator (executable SMT-LIB semantics; the
//!   test oracle for every blasting rule and the SAT-model self-check).
//! - [`aig`] — the And-Inverter Graph arena (structural hashing, folding).
//! - [`blast`] — per-op-family bit-blasting rules (term → AIG).
//! - [`cnf`] — CNF types and the Tseitin encoder (AIG → CNF).
//! - [`sat`] — the pure-Rust CDCL core (primary engine on every target).
//! - [`shared`] — shared-term (DAG) input: [`TermDag`], an append-only arena
//!   with typed handles, for queries whose tree expansion is exponential
//!   (#374); decided via `Solver::from_dag` / `Solver::check_dag`.
//! - [`lrat`] — LRAT certificate emission from the CDCL proof trace; the
//!   `ordeal-lrat` crate (the sole trusted component) validates it before
//!   any `Unsat` is returned.
//! - [`oracle`] — the Z3 differential oracle (behind the `oracle` feature).
//! - [`smtlib`] — a minimal QF_BV SMT-LIB2 reader for the standalone CLI /
//!   differential harness (not the production interface; that stays the API).
//!
//! [PulseEngine]: https://github.com/pulseengine

pub mod aig;
pub mod blast;
/// The proven lowering the solver runs (issue #68 / #192): since phase 4
/// a re-export of `ordeal_lrat::blast_kernel` (the Aeneas translation
/// target lives in the trusted crate so `check_query` re-encodes with the
/// same code), plus the solver-side differential tests. Kept out of the
/// public API surface.
#[doc(hidden)]
pub mod blast_kernel;
/// The TR-031 BMC-shaped benchmark corpus (spar#350). Not API — exists for
/// benches/bmc.rs and its tests; spar owns the real encoding.
#[doc(hidden)]
pub mod bmc_corpus;
pub mod canon;
/// `ordeal-cert/v1` bundle serialization (issue #91 / TR-025). Behind the
/// `cert-bundle` feature: the default build stays dependency-free.
#[cfg(feature = "cert-bundle")]
pub mod cert_bundle;
#[cfg(all(test, feature = "cert-bundle"))]
mod cert_bundle_v3_tests;
#[cfg(all(test, feature = "cert-bundle"))]
mod cert_bundle_v4_tests;
pub mod cnf;
/// The term DAG the proven encoder consumes (issue #192 phase 3): the
/// hash-consed builder from assertions and the structural-hashing hints
/// for `blast_kernel::compact`. Untrusted glue; not API.
#[doc(hidden)]
pub mod dag;
pub(crate) mod deadline;
#[cfg(test)]
mod deadline_tests;
pub mod eval;
pub mod layout;
pub mod lowering;
pub mod lrat;
/// The copy of the caller's trees into the kernel's tree type (TR-073):
/// the one trusted step of the term direction, a bijection.
pub mod mirror;
/// The certificate-carried query (#192 phase 4, `ordeal-cert/v2`) — always
/// compiled; the JSON envelope is in `cert_bundle`.
pub mod query;
#[cfg(test)]
mod query_term_tests;
pub mod sat;
/// In-tree SHA-256 for `ordeal-cert/v1` content hashes (#162 / TR-045):
/// integrity only, never part of the soundness argument.
pub mod sha256;
/// Shared-term (DAG) input for the core and the sliver (issue #374).
pub mod shared;
#[cfg(test)]
mod shared_tests;
pub mod sliver;
#[cfg(test)]
mod sliver_check_tests;
pub mod smtlib;
pub mod solver;
pub mod term;
pub mod trap;
pub mod verus;
/// The re-checkable SAT witness (TR-038) — always compiled.
pub mod witness;

#[cfg(feature = "oracle")]
pub mod oracle;

#[cfg(all(feature = "cadical", not(target_family = "wasm")))]
pub mod sat_cadical;

/// The certified query echo in a certificate (#281 E2, `ordeal-cert/v5`):
/// re-exported from the solver-free `ordeal-cert` crate.
pub use ordeal_cert::echo;
pub use ordeal_cert::echo::{EchoCertificate, EchoRecheckError, EchoSubject, QueryEcho};
pub use query::{
    QueryCertificate, QueryCheckResult, QueryDag, QueryInputs, QueryModelRecheckError,
    QueryRecheckError, QuerySatCertificate, QueryTerm, SliverBlock, SliverCertificate,
    SliverCheckResult, SliverModelRecheckError, SliverRecheckError, SliverSatCertificate,
    TermCertificate, TermCheckResult, TermModelRecheckError, TermRecheckError, TermSatCertificate,
};
pub use shared::{ArrayId, BoolId, BvId, DagError, TermDag};
pub use solver::{Certificate, CertificateError, CheckResult, Model, Solver};
pub use term::{BoolTerm, BvTerm, Sort};
pub use witness::{SatCertificate, SatRecheckError, WitnessCheckResult};
