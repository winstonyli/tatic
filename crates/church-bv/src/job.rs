//! A task's configuration (`Setup`) and one rewriting thread's state (`Job`), passed explicitly
//! (docs/superpowers/plans/2026-10-21-rewrite-context.md). A `driver::worker` task builds one `Setup`; the one-test process
//! uses `Setup::process()`. Each thread that rewrites owns one `Job` over its task's `Setup`.
//!
//! Every other `std::env` read in the crate is a test's own run switch (`TATIC_WORKER`, the `*_PROBE` names) or the oracle
//! that `Setup` is compared with, which must see the raw environment; `UPDATE_GOLDEN` is in the `tatic` crate's tests.

use std::fmt::Display;
use std::str::FromStr;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering::Relaxed};
use std::sync::{Arc, Mutex, OnceLock, RwLock};

use tatic_kernel::{Expr, PExpr, Postulates};

use crate::rewrite::{JoinArena, JoinCost, JoinStoreUse, RewriteState, Rule, RuleKey, Rules, TableRule, Term};

/// Each name with its value and whether its read has been reported (`Setup::var`); a name the task's pairs set starts
/// reported.
type Env = hashbrown::HashMap<String, (String, AtomicBool)>;

/// A task's configuration, read once when it is built: its environment, and the values parsed from it on hot paths.
pub struct Setup {
    env: Env,
    /// The names read and not set, each reported once (`var`).
    unset: RwLock<hashbrown::HashSet<String>>,
    /// `ABLATE`'s comma list, each name with whether it has switched something off (`ablated`).
    ablate: Vec<(String, AtomicBool)>,
    /// The task's result file (`result`); `None` in a process that runs one test.
    results: Mutex<Option<std::fs::File>>,
    /// The fixed rules and their table rows, built at first use (the driver process builds a `Setup` only to read
    /// configuration).
    fixed: OnceLock<Vec<Rule>>,
    fixed_table: OnceLock<Vec<TableRule>>,
    /// The lemma cache's file and counters (`lemma_cache`).
    pub lemmas: crate::lemma_cache::TaskCache,
}

/// `purge_delay` in mimalloc v3's option list: `libmimalloc-sys` 0.1.49 names no constant for it (its list after id 13 is
/// v2's), so the id is written here once.
pub(crate) const MI_OPTION_PURGE_DELAY: libmimalloc_sys::mi_option_t = 15;

/// Turns mimalloc's purge off (`purge_delay`, option 15 in v3's list, to -1: freed pages stay mapped) unless `setup` names
/// `MIMALLOC_PURGE_DELAY`: -7.3% job CPU at one pinned thread, 8 of 8 rounds, peak memory unchanged (docs/tier-cycle/,
/// "P1 timed"). Set here, not by a compile-time define as `.cargo/config.toml` does for the large-page options, because v3's
/// default is a literal with no define; the purge expiry is read as pages are freed, so a set after load takes effect.
fn purge_off_unless_set(setup: &Setup) {
    if setup.var("MIMALLOC_PURGE_DELAY").is_none() {
        unsafe { libmimalloc_sys::mi_option_set(MI_OPTION_PURGE_DELAY, -1) };
    }
}

impl Setup {
    /// The one-test process's setup: the process's environment and `<exe>.env`, no task pairs, no result file. First use also
    /// turns the purge off (`purge_off_unless_set`).
    pub fn process() -> Arc<Setup> {
        static PROCESS_SETUP: OnceLock<Arc<Setup>> = OnceLock::new();
        PROCESS_SETUP
            .get_or_init(|| {
                let setup = Setup::from_env(merge_env(process_env(), exe_env().as_deref(), &[]));
                purge_off_unless_set(&setup);
                Arc::new(setup)
            })
            .clone()
    }

    /// A `driver::worker` task's setup: the process's environment with the task's `pairs` over it, results to `results`.
    pub fn for_task(pairs: Vec<(String, String)>, results: std::fs::File) -> Arc<Setup> {
        let mut s = Setup::from_env(merge_env(process_env(), exe_env().as_deref(), &pairs));
        s.results = Mutex::new(Some(results));
        Arc::new(s)
    }

    /// The process's setup with `pairs` over its environment and no result file: a test's job with a switch set.
    #[cfg(test)]
    pub fn with_env(pairs: Vec<(String, String)>) -> Arc<Setup> {
        Arc::new(Setup::from_env(merge_env(process_env(), exe_env().as_deref(), &pairs)))
    }

    /// A setup from an empty environment: no switch set, no `LEMMA_CACHE`, no result file, whatever the process's
    /// environment holds. A job on it proves every lemma itself (`class_laws`).
    pub fn empty() -> Arc<Setup> {
        Arc::new(Setup::from_env(Env::default()))
    }

    fn from_env(env: Env) -> Setup {
        let mut s = Setup {
            env,
            unset: Default::default(),
            ablate: Vec::new(),
            results: Mutex::new(None),
            fixed: OnceLock::new(),
            fixed_table: OnceLock::new(),
            lemmas: Default::default(),
        };
        s.ablate = s.var("ABLATE").map(|v| v.split(',').map(|n| (n.to_string(), AtomicBool::new(false))).collect()).unwrap_or_default();
        s
    }

    /// The environment variable `k`, or `None` when unset. The first read of a name the task's pairs do not set prints
    /// `ENV <name>=<value>` or `ENV <name> unset`, once per setup: `streams_ab.sh`'s arm cache reuses an arm only where
    /// the environment it read is unchanged. A repeated read costs an atomic load, or a shared lock when unset: some
    /// readers run once per join or per lookup (`JOIN_VISIT`, `TREE_BITS`).
    pub fn var(&self, k: &str) -> Option<&str> {
        let name = env_name(k);
        match self.env.get(&*name) {
            Some((v, seen)) => {
                if !seen.load(Relaxed) && !seen.swap(true, Relaxed) {
                    println!("ENV {name}={v}");
                }
                Some(v)
            }
            None => {
                if !self.unset.read().unwrap_or_else(|e| e.into_inner()).contains(&*name)
                    && self.unset.write().unwrap_or_else(|e| e.into_inner()).insert(name.to_string())
                {
                    println!("ENV {name} unset");
                }
                None
            }
        }
    }

    /// The environment variable `k` parsed as `T` (`parsed`).
    pub fn or<T: FromStr>(&self, k: &str, d: T) -> T {
        parsed(k, self.var(k), d)
    }

    /// The environment variable `k` as a switch: `d` when unset, off at `0`, on at any other value. Every church_bv switch
    /// reads this way.
    pub fn flag(&self, k: &str, d: bool) -> bool {
        self.var(k).map_or(d, |v| v != "0")
    }

    /// Whether the rewriter's rule `name` is switched off by `ABLATE` (comma list: comm, assoc, collapse, join,
    /// promoted, a built-in rule's name, the class table's normal form classes, `prove_eq`'s eq_truth, eq_pos,
    /// shrmask, and the driver's gen). Parsed once: `rule_step` asks for every rule it tries, and reading the
    /// environment each time was 11% of a mine (docs/tier-cycle/, "The rewriter is now the mine's largest part"). The first time a name is switched off, this prints
    /// `ABLATED <name>`, once per setup: `streams_ab.sh` fails an arm whose `.exe.env` names a switch that never took
    /// effect, a misspelled or deleted one, or one the arm never reached.
    pub fn ablated(&self, name: &str) -> bool {
        let Some((_, hit)) = self.ablate.iter().find(|(x, _)| x == name) else { return false };
        if !hit.load(Relaxed) && !hit.swap(true, Relaxed) {
            println!("ABLATED {name}");
        }
        true
    }

    /// The rules that do not change during the task (`rewrite::build_fixed_rules`).
    pub fn fixed_rules(&self) -> &[Rule] {
        self.fixed.get_or_init(|| crate::rewrite::build_fixed_rules())
    }

    /// `fixed_rules` as the rule table's rows.
    pub(crate) fn fixed_table(&self) -> &[TableRule] {
        self.fixed_table.get_or_init(|| self.fixed_rules().iter().map(|r| TableRule::new(r.name, r.lhs, r.rhs)).collect())
    }

    /// Hands the driver one record of this task's outcome: a `key<TAB>value` line in the task's result file, which
    /// `Worker::run` returns, in order, as `(key, value)` pairs. Does nothing in a process that runs one test.
    pub fn result(&self, key: &str, value: impl Display) {
        use std::io::Write;
        let value = value.to_string();
        assert!(![key, value.as_str()].iter().any(|f| f.contains(['\t', '\n', '\r'])), "a result field holds a tab or a newline: {key:?} {value:?}");
        if let Some(f) = self.results.lock().unwrap_or_else(|e| e.into_inner()).as_mut() {
            writeln!(f, "{key}\t{value}").expect("write a task result");
        }
    }
}

/// The value `v` of the variable `k` parsed as `T`, or `d` when unset. A value that does not parse stops the run: a typo
/// would otherwise mine under the default unseen.
pub fn parsed<T: FromStr>(k: &str, v: Option<&str>, d: T) -> T {
    v.map_or(d, |v| v.parse().unwrap_or_else(|_| panic!("{k}={v}: not a valid {}", std::any::type_name::<T>())))
}

/// `k` as the environment stores it: upper-cased on Windows, where names ignore case.
fn env_name(k: &str) -> std::borrow::Cow<'_, str> {
    if cfg!(windows) && k.bytes().any(|b| b.is_ascii_lowercase()) { k.to_ascii_uppercase().into() } else { k.into() }
}

/// The process's environment, leaving out names and values that are not Unicode.
fn process_env() -> impl Iterator<Item = (String, String)> {
    std::env::vars_os().filter_map(|(k, v)| Some((k.into_string().ok()?, v.into_string().ok()?)))
}

/// `<exe>.env`'s text (lines `KEY=VALUE`), so a profiler launcher that cannot pass env (the elevated Samply task) runs the
/// same configuration. The exe's path is canonical first: started by its 8.3 short path, `current_exe` names the short
/// file, and `<short>.env` does not exist.
fn exe_env() -> Option<String> {
    std::env::current_exe().and_then(std::fs::canonicalize).map(|mut p| { p.as_mut_os_string().push(".env"); p }).and_then(std::fs::read_to_string).ok()
}

/// The task's environment from its three sources, later ones over earlier: the process's, `<exe>.env` for names the
/// process does not set, then the task's pairs (marked reported: `Setup::var` reports only what the first two decided).
/// Names are upper-cased on Windows.
fn merge_env(process: impl Iterator<Item = (String, String)>, exe_env: Option<&str>, task: &[(String, String)]) -> Env {
    let mut env: Env = process.map(|(k, v)| (env_name(&k).into_owned(), (v, AtomicBool::new(false)))).collect();
    for (k, v) in exe_env.into_iter().flat_map(str::lines).filter_map(|l| l.split_once('=')) {
        env.entry(env_name(k.trim()).into_owned()).or_insert_with(|| (v.trim().to_string(), AtomicBool::new(false)));
    }
    for (k, v) in task {
        env.insert(env_name(k).into_owned(), (v.clone(), AtomicBool::new(true)));
    }
    env
}

/// One rewriting thread's state over its task's `Setup`.
pub struct Job {
    id: u64,
    setup: Arc<Setup>,
    /// Replaced only by `with_rules`, which puts the outer rules back.
    rules: Rules,
    /// The rewriting in progress.
    pub rw: RewriteState,
    /// Rules being proved by `prove_rule` through the rewriter (`rewrite::proving`); `rule_step` skips them.
    pub blocked: Vec<RuleKey>,
    /// The join store this job feeds or reads (`JoinStore`), if any.
    pub join_store: Option<JoinStoreUse>,
    /// The join's cost so far, which M does not show (a joined law is free in M).
    pub join_cost: JoinCost,
    /// The tables `join_search` reuses from one search to the next.
    pub join_arena: JoinArena,
    /// This job's join visit cap over `JOIN_VISIT`, if it has its own (`rewrite::join_visit`; the miner's scoring workers).
    pub visit: Option<usize>,
    /// The lemmas proved so far, as a table of entries, and the proofs that cite them.
    pub lemmas: Lemmas,
    /// The distinct class-table replacements `classes::Classes::step` used, each with a proof (spec decision 2: counted
    /// apart from M, as a learning cost).
    pub table_steps: hashbrown::HashSet<(Term, Term)>,
}

/// A job's lemmas: each is checked once and kept as an entry of the job's table (`rewrite::shared_lemma`), so a law using
/// it is checked against the entry's `Const`. Everything here may cite the entries, so it lives and ends with the table.
#[derive(Default)]
pub struct Lemmas {
    /// `shared_lemma`'s (entry, statement) by key.
    pub bound: hashbrown::HashMap<String, (PExpr, PExpr)>,
    /// The lemmas' statements as entries, each a theorem checked against the entries before it (a mined rule proved
    /// through a machine proof cites its case lemmas) or a statement loaded from `LEMMA_CACHE`. Empty, it checks as
    /// `encoding::holds` does.
    pub table: Postulates,
    /// Keep each entry's proof in `proofs` (a test build always does): set on a fresh job, before its first lemma.
    pub keep_proofs: bool,
    /// Per entry, its proof (`None`: loaded from `LEMMA_CACHE`), for `replay` and for a caller that hands the table
    /// on with its proofs (`class_laws`). Empty unless proofs are kept.
    pub proofs: Vec<Option<PExpr>>,
    /// `machine::add_tree_law` results (a proof citing the entries, or none) by width, variable count and the two terms:
    /// the rewriter asks for the same pair again for every law and every mined candidate that reaches the same subterm.
    pub tree_laws: hashbrown::HashMap<(usize, usize, Term, Term), Option<(PExpr, PExpr)>>,
}

impl Lemmas {
    /// Whether `e : ty`, against the entries so far.
    pub fn holds(&self, e: &Expr, ty: &Expr) -> Result<(), String> {
        self.table.check(e, ty)
    }
    /// Adds `statement` as an entry once `proof` checks against it, panicking with `name` when it does not.
    pub fn prove(&mut self, name: &str, proof: Expr, statement: Expr) -> usize {
        let pos = self.table.prove(statement, proof).unwrap_or_else(|e| panic!("{name}: {e}"));
        if cfg!(test) || self.keep_proofs {
            self.proofs.push(Some(tatic_kernel::persist(proof)));
        }
        pos
    }
    /// Adds a statement an earlier process of this build checked (`lemma_cache`), with no proof.
    pub fn postulate(&mut self, statement: Expr) -> usize {
        if cfg!(test) || self.keep_proofs {
            self.proofs.push(None);
        }
        self.table.push(statement)
    }
    /// The table rebuilt from nothing by proving each entry again, in order, from its kept proof: `Err` on an entry
    /// with no proof (a postulate) or one that no longer checks. Audits the table end to end with the kernel alone.
    #[cfg(test)]
    pub fn replay(&self) -> Result<Postulates, String> {
        let mut t = Postulates::new();
        for (i, p) in self.proofs.iter().enumerate() {
            let p = p.as_ref().ok_or_else(|| format!("entry {i} is a postulate (loaded from LEMMA_CACHE)"))?;
            t.prove(self.table.globals[i].get(), p.get())?;
        }
        Ok(t)
    }
    /// `holds`, panicking with `name` when it fails.
    pub fn ck(&self, name: &str, e: &Expr, ty: &Expr) {
        tatic_wasm::encoding::checked(name, self.holds(e, ty))
    }
}

/// The next `Job::id`: unique in the process, so `Job::with_rules` can tell a job from its replacement.
static NEXT_JOB: AtomicU64 = AtomicU64::new(0);

impl Job {
    /// A job with the built-in rules of `setup` alone, both switches off.
    pub fn new(setup: Arc<Setup>) -> Job {
        let rules = Rules::new(&setup, vec![]);
        Job { id: NEXT_JOB.fetch_add(1, Relaxed), setup, rules, rw: RewriteState::default(), blocked: vec![], join_store: None, join_cost: JoinCost::default(), join_arena: JoinArena::default(), visit: None, lemmas: Lemmas::default(), table_steps: Default::default() }
    }

    pub fn setup(&self) -> &Arc<Setup> {
        &self.setup
    }

    pub fn rules(&self) -> &Rules {
        &self.rules
    }

    /// `f` with `rules` installed; the job's rules are put back after. Panics if `f` left this job holding other rules,
    /// or swapped it for another job.
    pub fn with_rules<T>(&mut self, rules: Rules, f: impl FnOnce(&mut Job) -> T) -> T {
        let (id, outer) = (self.id, std::mem::replace(&mut self.rules, rules));
        let installed = self.rules.clone();
        let out = f(self);
        assert!(self.id == id && self.rules.is(&installed), "a job's rules were replaced outside with_rules");
        self.rules = outer;
        out
    }

    /// `f` with `mined` in place of the job's mined rules, its switches kept (`with_rules`).
    #[cfg(test)]
    pub fn with_mined<T>(&mut self, mined: Vec<(Term, Term)>, f: impl FnOnce(&mut Job) -> T) -> T {
        let rules = self.rules.with_mined(&self.setup, mined);
        self.with_rules(rules, f)
    }

    /// Runs `f` with the class-table steps it takes counted apart, and keeps them (in `table_steps`) only when `f` returns
    /// `Some`: the replacements a closed law used (spec decision 2), whichever phase took them.
    pub fn steps_if_closed<R>(&mut self, f: impl FnOnce(&mut Job) -> Option<R>) -> Option<R> {
        let kept = std::mem::take(&mut self.table_steps);
        let r = f(self);
        let used = std::mem::replace(&mut self.table_steps, kept);
        if r.is_some() {
            self.table_steps.extend(used);
        }
        r
    }

    /// `f`, and what it spent from this job's budget and counters.
    pub fn spent<T>(&mut self, f: impl FnOnce(&mut Job) -> T) -> (T, Spent) {
        let (budget, fallbacks, cycle_cuts, join) = (self.rw.budget, self.rw.fallbacks, self.rw.cycle_cuts, self.join_cost);
        let out = f(self);
        let spent = Spent { steps: budget - self.rw.budget, fallbacks: self.rw.fallbacks - fallbacks, cycle_cuts: self.rw.cycle_cuts - cycle_cuts, join: self.join_cost.since(join) };
        (out, spent)
    }

    /// `f` under a step budget of `budget`, and what it spent (`spent`); the caller's budget is put back after.
    pub fn measured<T>(&mut self, budget: i64, f: impl FnOnce(&mut Job) -> T) -> (T, Spent) {
        let outer = std::mem::replace(&mut self.rw.budget, budget);
        let out = self.spent(f);
        self.rw.budget = outer;
        out
    }
}

/// What a call spent (`Job::spent`): rule applications, whole-term machine proofs, cycle cuts and join work.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Spent {
    pub steps: i64,
    pub fallbacks: u64,
    pub cycle_cuts: u64,
    pub join: JoinCost,
}

#[cfg(test)]
mod tests;
