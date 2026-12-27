//! The census replay: each term of a census tsv through `try_compile` and `gate_within`, one row each to a file. It lets
//! two builds of the gate (a base worktree and a changed one) answer the same terms, so the verdict, the work and the
//! wasm size of each term are compared per term. Run it through `run.ps1` (RUNS.md):
//! `TATIC_REPLAY_IN=<census.tsv> TATIC_REPLAY_OUT=<out.tsv> [TATIC_REPLAY_BUDGET=<work>] [TATIC_REPLAY_PIPELINE=1] cargo
//! test -p tatic --lib -j 4 -- --ignored census_replay`. With `TATIC_REPLAY_PIPELINE` set, each term goes through
//! `compile_specialised` and the gate checks the term it installs; each row then ends with the form installed
//! (`source` when it is the term itself, else `specialised`), the tree size of the specialiser's own term (0 when its trace is empty), so a term
//! that fell back to its source past the tree cap can be counted, and the length of the specialiser's trace.

use std::io::Write;

use crate::jit::compile::{compile_specialised_why, try_compile_why};
use crate::lang::term::TermStore;
use crate::gate::{gate_within, Verdict, MAX_GATE_WORK};

/// A one-line, tab-free cell.
fn cell(s: &str) -> String {
    s.chars().map(|c| if c == '\t' || c == '\n' || c == '\r' { ' ' } else { c }).take(200).collect()
}

/// `(verdict, reason, work, wasm bytes)` of the term `text`, parsed and compiled and gated on a checker-sized stack:
/// `NotCompiled`, with the cause as its reason (`compile.rs#Decline`), where the compiler declines. With `pipeline`, it compiles through `compile_specialised` and gates the
/// term that installs (the compiled one: the source itself or a rewrite of its call); the last cell is then `\t<form>\t<tree>\t<steps>`,
/// the form installed, the tree size of the specialiser's term (0 for an empty trace) and the length of its trace, and
/// empty otherwise.
fn replay(text: &str, want: &str, budget: u64, pipeline: bool) -> (String, String, u64, usize, String) {
    let (text, want) = (text.to_string(), want.to_string());
    std::thread::Builder::new()
        .stack_size(tatic_kernel::CHECK_STACK)
        .spawn(move || {
            let mut s = TermStore::new();
            let h = crate::lang::syntax::parse(&mut s, &text).unwrap_or_else(|e| panic!("`{text}` does not parse: {e:?}"));
            assert_eq!(h.to_hex().as_str(), want, "the term `{text}` is not the row's");
            let mut tail = String::new();
            let compiled = if pipeline {
                let n = crate::jit::shape::peel(&s, h).map_or(0, |p| p.0);
                let (applied_s, applied_h) = crate::verify::spec_check::applied(&s, h, n).expect("a closed term");
                let sp = crate::jit::specialise::specialise(&applied_s, applied_h, &crate::verify::spec_check::Laws::default());
                let tree = if sp.trace.is_empty() { 0 } else { crate::jit::compile::tree_size(&sp.store, sp.term) };
                let steps = sp.trace.len();
                compile_specialised_why(&s, h, n, &crate::verify::spec_check::Laws::default()).map(|c| {
                    let form = if c.term.1 == applied_h { "source" } else { "specialised" };
                    tail = format!("\t{form}\t{tree}\t{steps}");
                    (c.term.0, c.term.1, c.frag)
                })
            } else {
                try_compile_why(&s, h).map(|frag| (s, h, frag))
            };
            let (s, h, frag) = match compiled {
                Ok(c) => c,
                Err(why) => return ("NotCompiled".into(), format!("{why:?}"), 0, 0, tail),
            };
            let bytes = wat::parse_str(frag.wat()).map_or(0, |b| b.len());
            let w0 = tatic_kernel::work();
            let v = gate_within(budget, tatic_wasm::wasm::table(), &s, h, &frag);
            let work = tatic_kernel::work() - w0;
            match v {
                Verdict::Accepted => ("Accepted".into(), String::new(), work, bytes, tail),
                Verdict::Rejected(layer, why) => (format!("Rejected({layer:?})"), cell(&why), work, bytes, tail),
                Verdict::NotCovered(why) => ("NotCovered".into(), cell(&why), work, bytes, tail),
            }
        })
        .unwrap()
        .join()
        .unwrap_or_else(|_| ("Panicked".into(), String::new(), 0, 0, String::new()))
}

/// Writes `hash\tverdict\treason\twork\twasm_bytes` (and, through the pipeline, `\tform\ttree\tsteps`) for each row of `TATIC_REPLAY_IN` (the hash first, the printed term
/// last, tab-separated) to `TATIC_REPLAY_OUT`; the budget is `TATIC_REPLAY_BUDGET`, else `MAX_GATE_WORK`.
#[test]
#[ignore = "reads TATIC_REPLAY_IN; a replay of a census, not a check"]
fn census_replay() {
    let var = |k: &str| std::env::var(k).unwrap_or_else(|_| panic!("{k} is not set"));
    let (input, output) = (var("TATIC_REPLAY_IN"), var("TATIC_REPLAY_OUT"));
    let budget = std::env::var("TATIC_REPLAY_BUDGET").map_or(MAX_GATE_WORK, |b| b.parse().expect("TATIC_REPLAY_BUDGET is a number"));
    let pipeline = std::env::var_os("TATIC_REPLAY_PIPELINE").is_some();
    let mut out = std::io::BufWriter::new(std::fs::File::create(&output).unwrap());
    let mut rows = 0;
    for line in std::fs::read_to_string(&input).unwrap().lines().filter(|l| !l.is_empty()) {
        let (hash, term) = (line.split('\t').next().unwrap(), line.rsplit('\t').next().unwrap());
        let (verdict, why, work, bytes, tail) = replay(term, hash, budget, pipeline);
        writeln!(out, "{hash}\t{verdict}\t{why}\t{work}\t{bytes}{tail}").unwrap();
        out.flush().unwrap();
        rows += 1;
    }
    println!("replayed {rows} rows into {output} at budget {budget}, pipeline {pipeline}");
}

/// The pipeline switch gates the term the pipeline installs: `over_application_pap_producing_root` installs
/// as a rewrite of its call (its compiled term is not the source), and its gate verdict there is `Accepted`.
#[test]
fn a_pipeline_replay_gates_the_term_the_pipeline_installs() {
    let mut s = TermStore::new();
    let h = crate::support::samples::over_application_pap_producing_root(&mut s);
    let (text, hex) = (crate::lang::syntax::print(&s, h), h.to_hex().as_str().to_string());
    let (verdict, why, work, bytes, tail) = replay(&text, &hex, MAX_GATE_WORK, true);
    assert_eq!((verdict.as_str(), why.as_str()), ("Accepted", ""));
    assert!(tail.starts_with("\tspecialised\t") && tail != "\tspecialised\t0", "{tail:?}");
    let steps = crate::jit::specialise::specialise(&s, h, &crate::verify::spec_check::Laws::default()).trace.len();
    assert_eq!(tail.split('\t').count(), 4, "form, tree and trace length: {tail:?}");
    assert_eq!(tail.rsplit('\t').next(), Some(steps.to_string().as_str()), "{tail:?}");
    assert!(work > 0 && bytes > 0, "work {work}, bytes {bytes}");
}
