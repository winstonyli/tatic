use super::*;

/// The phase clock: `phase(label)` prints the seconds since the previous mark.
pub(super) struct Clock(pub(super) std::cell::Cell<Instant>);

impl Clock {
    pub(super) fn phase(&self, label: &str) {
        println!("RULEMINER time {label}: {:.1}s", self.0.replace(Instant::now()).elapsed().as_secs_f64());
    }
}

/// Every `RULEMINER_*` switch of `rule_miner`, read once (defaults in `new`), except the law window's (`RULEMINER_LAWS`,
/// `_PHASE`, `_SKIP`), which the driver reads when it writes the law file (`driver::write_laws`).
pub struct MinerConfig {
    /// `RULEMINER_ROUNDS`: greedy rounds (default no cap: the mine stops when no candidate gains; a cap trimmed general rules,
    /// docs/tier-cycle/ "cmp3d's library lost its general rules").
    pub rounds: usize,
    /// `RULEMINER_THREADS`: scoring threads, clamped to 1..=12.
    pub threads: usize,
    /// `RULEMINER_FAST` (switch, off by default): score without rule proofs, proving only each round's winner.
    pub fast: bool,
    /// `RULEMINER_BASE=<file>`: rules (`lhs -> rhs` lines) in force throughout (section 74).
    pub base: Option<String>,
    /// `RULEMINER_LAWFILE=<file>` (required): mine from these `lhs = rhs` lines.
    pub lawfile: String,
    /// `RULEMINER_GUARD=<k>`: about k machine-free laws scored with the stragglers (default 120, 0 = off).
    pub guard: usize,
    /// `RULEMINER_NODUPLHS` (switch, on by default): drop candidates whose left side already has a rule in `base`.
    pub no_dup_lhs: bool,
    /// `RULEMINER_EXTRAS_FROM=<i>`, `_KEEP=<n>`, `_BY=first|small` (all three or none): the lawfile's laws from line `i` are a
    /// pool of extras and the mine keeps `n` of them (`kept_indices`); the laws before `i` are always read.
    pub extras: Option<ExtrasKeep>,
    /// `RULEMINER_CANDIDATES`: the most candidates a mine scores from each group naming the same words on top, the first
    /// applicable ones in the candidates' order (smallest left side first; default 800, t1 2026-11-27; `capped`).
    pub candidates: usize,
    /// `RULEMINER_TOP_CANDIDATES`: the same cap for each group naming a word on top (default `candidates`; 0 serves the
    /// words on top as laws but scores no candidate naming them, w2 2026-11-27).
    pub top_candidates: usize,
    /// `RULEMINER_BATCH` (switch, off by default): a round takes, after its winner, every proved candidate with a gain whose
    /// laws none taken touches (`rounds::disjoint_batch`, z1 2026-11-27).
    pub batch: bool,
    /// `LT_ON_TOP=1`: the words served on top (`streams::top_words`), whose groups the cap counts apart.
    pub top_words: &'static [usize],
}

/// How a mine picks its extras from the pool: `First` the first `n`, `Small` the stragglers the base rules leave, fewest
/// rewrite steps then smallest normal form first, any shortfall filled with the pool's other laws in order
/// (docs/superpowers/specs/2026-10-31-context-aware-selector-design.md).
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Keep {
    First,
    Small,
}

impl Keep {
    const NAMES: [(&'static str, Keep); 2] = [("first", Keep::First), ("small", Keep::Small)];

    /// The driver variable `EXTRAS_SELECT` / `RULEMINER_EXTRAS_BY`.
    pub fn parse(s: &str) -> Result<Keep, String> {
        Keep::NAMES.iter().find(|(n, _)| *n == s).map(|&(_, k)| k).ok_or_else(|| format!("EXTRAS_SELECT: expected first or small, got {s}"))
    }

    fn name(self) -> &'static str {
        Keep::NAMES.iter().find(|&&(_, k)| k == self).unwrap().0
    }
}

/// The lawfile's pool of extras starts at line `from`; the mine keeps `n` of it, chosen `by`.
#[derive(Clone, Copy, Debug)]
pub struct ExtrasKeep {
    pub from: usize,
    pub n: usize,
    pub by: Keep,
}

/// The driver's extras variables, parsed and checked once (`driver::scope_extras`) and written to a mine's environment by
/// `child_env`, which `MinerConfig::new` reads back as `extras`.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct ExtrasPlan {
    /// `EXTRAS_N`: the laws each mine keeps.
    pub n: usize,
    /// `POOL`: the mine is handed `pool x n` laws and cuts them down to `n` (1 without `by`).
    pub pool: usize,
    /// `EXTRAS_SELECT`: unset is today's draw (the mine's `n` extras as they come); a pool of more than one needs a selector.
    pub by: Option<Keep>,
}

impl ExtrasPlan {
    pub fn from_vars(s: &Setup, default_n: usize) -> Result<ExtrasPlan, String> {
        let (n, pool) = (s.or("EXTRAS_N", default_n), s.or("POOL", 1usize));
        if pool == 0 {
            return Err("POOL must be at least 1".to_string());
        }
        let by = match s.var("EXTRAS_SELECT") {
            Some(v) => Some(Keep::parse(v)?),
            None if pool > 1 => return Err(format!("POOL {pool} needs EXTRAS_SELECT=first or small")),
            None => None,
        };
        Ok(ExtrasPlan { n, pool, by })
    }

    /// The laws a mine is handed: its whole pool when `by` cuts it, else its `n`.
    pub fn per_mine(&self) -> usize {
        if self.by.is_some() { self.pool * self.n } else { self.n }
    }

    /// A mine's `RULEMINER_*` variables for a pool read from line `from` of its lawfile (none without `by`).
    pub fn child_env(&self, from: usize) -> Vec<(String, String)> {
        let Some(by) = self.by else { return vec![] };
        vec![
            ("RULEMINER_EXTRAS_FROM".to_string(), from.to_string()),
            ("RULEMINER_EXTRAS_KEEP".to_string(), self.n.to_string()),
            ("RULEMINER_EXTRAS_BY".to_string(), by.name().to_string()),
        ]
    }
}

impl MinerConfig {
    pub fn new(s: &Setup) -> Self {
        let candidates = s.or("RULEMINER_CANDIDATES", 800);
        MinerConfig {
            rounds: s.or("RULEMINER_ROUNDS", usize::MAX),
            threads: s.or("RULEMINER_THREADS", 1).clamp(1, 12),
            fast: s.flag("RULEMINER_FAST", false),
            base: s.var("RULEMINER_BASE").map(String::from),
            lawfile: s.var("RULEMINER_LAWFILE").expect("RULEMINER_LAWFILE: the laws to mine").to_string(),
            guard: s.or("RULEMINER_GUARD", 120),
            no_dup_lhs: s.flag("RULEMINER_NODUPLHS", true),
            candidates,
            top_candidates: s.or("RULEMINER_TOP_CANDIDATES", candidates),
            batch: s.flag("RULEMINER_BATCH", false),
            top_words: crate::streams::top_words(s.flag("LT_ON_TOP", false)),
            extras: s.var("RULEMINER_EXTRAS_FROM").map(|from| {
                let need = |k: &str| s.var(k).unwrap_or_else(|| panic!("RULEMINER_EXTRAS_FROM needs {k}"));
                let num = |k: &str| need(k).parse::<usize>().unwrap_or_else(|_| panic!("{k}={} is not a count", need(k)));
                ExtrasKeep {
                    from: from.parse().unwrap_or_else(|_| panic!("RULEMINER_EXTRAS_FROM={from} is not a count")),
                    n: num("RULEMINER_EXTRAS_KEEP"),
                    by: Keep::parse(need("RULEMINER_EXTRAS_BY")).unwrap_or_else(|e| panic!("RULEMINER_EXTRAS_BY: {e}")),
                }
            }),
        }
    }
}

