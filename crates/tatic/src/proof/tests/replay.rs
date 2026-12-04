//! The census replay: each term of a census tsv through `try_compile` and `gate_within`, one row each to a file. It lets
//! two builds of the gate (a base worktree and a changed one) answer the same terms, so the verdict, the work and the
//! wasm size of each term are compared per term. Run it through `run.ps1` (RUNS.md):
//! `TATIC_REPLAY_IN=<census.tsv> TATIC_REPLAY_OUT=<out.tsv> [TATIC_REPLAY_BUDGET=<work>] cargo test -p tatic --lib -j 4
//! -- --ignored census_replay`.

use std::io::Write;

use crate::jit::compile::try_compile;
use crate::lang::term::TermStore;
use crate::proof::gate::{gate_within, Verdict, MAX_GATE_WORK};

/// A one-line, tab-free cell.
fn cell(s: &str) -> String {
    s.chars().map(|c| if c == '\t' || c == '\n' || c == '\r' { ' ' } else { c }).take(200).collect()
}

/// `(verdict, reason, work, wasm bytes)` of the term `text`, parsed and compiled and gated on a checker-sized stack:
/// `NotCompiled` where `try_compile` declines.
fn replay(text: &str, want: &str, budget: u64) -> (String, String, u64, usize) {
    let (text, want) = (text.to_string(), want.to_string());
    std::thread::Builder::new()
        .stack_size(tatic_kernel::CHECK_STACK)
        .spawn(move || {
            let mut s = TermStore::new();
            let h = crate::lang::syntax::parse(&mut s, &text).unwrap_or_else(|e| panic!("`{text}` does not parse: {e:?}"));
            assert_eq!(h.to_hex().as_str(), want, "the term `{text}` is not the row's");
            let Some(frag) = try_compile(&s, h) else { return ("NotCompiled".into(), String::new(), 0, 0) };
            let bytes = wat::parse_str(frag.wat()).map_or(0, |b| b.len());
            let w0 = tatic_kernel::work();
            let v = gate_within(budget, tatic_wasm::wasm::table(), &s, h, &frag);
            let work = tatic_kernel::work() - w0;
            match v {
                Verdict::Accepted => ("Accepted".into(), String::new(), work, bytes),
                Verdict::Rejected(layer, why) => (format!("Rejected({layer:?})"), cell(&why), work, bytes),
                Verdict::NotCovered(why) => ("NotCovered".into(), cell(&why), work, bytes),
            }
        })
        .unwrap()
        .join()
        .unwrap_or_else(|_| ("Panicked".into(), String::new(), 0, 0))
}

/// Writes `hash\tverdict\treason\twork\twasm_bytes` for each row of `TATIC_REPLAY_IN` (the hash first, the printed term
/// last, tab-separated) to `TATIC_REPLAY_OUT`; the budget is `TATIC_REPLAY_BUDGET`, else `MAX_GATE_WORK`.
#[test]
#[ignore = "reads TATIC_REPLAY_IN; a replay of a census, not a check"]
fn census_replay() {
    let var = |k: &str| std::env::var(k).unwrap_or_else(|_| panic!("{k} is not set"));
    let (input, output) = (var("TATIC_REPLAY_IN"), var("TATIC_REPLAY_OUT"));
    let budget = std::env::var("TATIC_REPLAY_BUDGET").map_or(MAX_GATE_WORK, |b| b.parse().expect("TATIC_REPLAY_BUDGET is a number"));
    let mut out = std::io::BufWriter::new(std::fs::File::create(&output).unwrap());
    let mut rows = 0;
    for line in std::fs::read_to_string(&input).unwrap().lines().filter(|l| !l.is_empty()) {
        let (hash, term) = (line.split('\t').next().unwrap(), line.rsplit('\t').next().unwrap());
        let (verdict, why, work, bytes) = replay(term, hash, budget);
        writeln!(out, "{hash}\t{verdict}\t{why}\t{work}\t{bytes}").unwrap();
        out.flush().unwrap();
        rows += 1;
    }
    println!("replayed {rows} rows into {output} at budget {budget}");
}
