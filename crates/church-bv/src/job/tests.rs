use super::*;

#[test]
fn or_reads_a_number_or_its_default_and_stops_at_a_typo() {
    let s = Setup::from_env(merge_env([("N".to_string(), "12".to_string()), ("BAD".to_string(), "1O".to_string())].into_iter(), None, &[]));
    assert_eq!((s.or("N", 0usize), s.or("UNSET", 7usize)), (12, 7));
    let err = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| s.or("BAD", 0usize))).expect_err("a typo stops the run");
    let msg = err.downcast_ref::<String>().cloned().unwrap_or_default();
    assert!(msg.contains("BAD=1O"), "{msg}");
}

/// A value read outside `Setup` (a child's own pair, `driver::extras`) stops the run at a typo too.
#[test]
#[should_panic(expected = "RULEMINER_LAWS=25O")]
fn parsed_stops_at_an_unparsable_value() {
    parsed("RULEMINER_LAWS", Some("25O"), 250usize);
}

/// `<exe>.env` is read when the exe is started by its 8.3 short path, as the ablations driver starts it. `current_exe`
/// then names the short file (`B_PROM~1.EXE`), whose `.env` does not exist: every B arm of the driver's ablations ran
/// unablated until 2026-10-24 (docs/tier-cycle/, "Ablations of the class table").
#[cfg(windows)]
#[test]
fn exe_env_is_found_from_a_short_path() {
    use std::os::windows::process::CommandExt;
    let dir = std::env::temp_dir().join(format!("exe_env_short_{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let exe = dir.join("long_exe_name.exe");
    std::fs::copy(std::env::current_exe().unwrap(), &exe).unwrap();
    std::fs::write(dir.join("long_exe_name.exe.env"), "EXE_ENV_PROBE=found\n").unwrap();
    let short = std::process::Command::new("cmd").raw_arg(format!("/c for %I in (\"{}\") do @echo %~sI", exe.display())).output().unwrap();
    let short = String::from_utf8_lossy(&short.stdout).trim().to_string();
    assert!(short.ends_with("LONG_E~1.EXE"), "no 8.3 name for {}: {short:?}", exe.display());
    let out = std::process::Command::new(&short)
        .args(["job::tests::exe_env_probe", "--exact", "--ignored", "--nocapture"])
        .env("EXE_ENV_PROBE_RUN", "1")
        .stdin(std::process::Stdio::null())
        .output()
        .unwrap();
    let text = String::from_utf8_lossy(&out.stdout).to_string();
    // The child has exited, but Windows can still hold its exe open for a moment, so the delete stays pending and the
    // directory reads as not empty (os error 145, once in the 2026-10-27 review run): retry until a deadline, then
    // leave the directory, since cleanup is not what this test checks.
    let deadline = std::time::Instant::now() + std::time::Duration::from_secs(10);
    while std::fs::remove_dir_all(&dir).is_err() && std::time::Instant::now() < deadline {
        std::thread::sleep(std::time::Duration::from_millis(50));
    }
    assert!(text.lines().any(|l| l == "EXE_ENV_PROBE found"), "{text}");
}

/// `exe_env_is_found_from_a_short_path`'s child: prints what its `.env` set.
#[test]
#[ignore]
fn exe_env_probe() {
    if std::env::var_os("EXE_ENV_PROBE_RUN").is_some() {
        println!("EXE_ENV_PROBE {}", Setup::process().var("EXE_ENV_PROBE").unwrap_or("<unset>"));
    }
}

#[test]
fn spent_counts_what_its_call_used_and_leaves_the_budget_used() {
    let job = &mut Job::new(Setup::process());
    job.rw.budget = 100;
    let ((), spent) = job.spent(|job| {
        (job.rw.budget, job.rw.fallbacks, job.rw.cycle_cuts, job.join_cost.met) = (93, job.rw.fallbacks + 2, job.rw.cycle_cuts + 1, 3);
    });
    assert_eq!(spent, Spent { steps: 7, fallbacks: 2, cycle_cuts: 1, join: JoinCost { met: 3, ..JoinCost::default() } });
    assert_eq!(job.rw.budget, 93);
}

#[test]
fn measured_runs_under_its_budget_and_puts_the_callers_back() {
    let job = &mut Job::new(Setup::process());
    job.rw.budget = 1234;
    let (inside, spent) = job.measured(crate::rewrite::LAW_STEPS, |job| {
        job.rw.budget -= 7;
        job.rw.budget
    });
    assert_eq!((inside, spent.steps, job.rw.budget), (crate::rewrite::LAW_STEPS - 7, 7, 1234));
}

#[test]
fn task_pairs_override_the_process_and_exe_env_fills_only_unset_names() {
    let p = [("A".to_string(), "proc".to_string()), ("B".to_string(), "proc".to_string())];
    let env = merge_env(p.into_iter(), Some("B=file\nC=file\n"), &[("A".into(), "task".into())]);
    assert_eq!((env["A"].0.as_str(), env["B"].0.as_str(), env["C"].0.as_str()), ("task", "proc", "file"));
}

#[test]
fn flags_are_off_only_at_zero() {
    let s = Setup::from_env(merge_env([("X".to_string(), "0".to_string()), ("Y".to_string(), "no".to_string())].into_iter(), None, &[]));
    assert_eq!((s.flag("X", true), s.flag("Y", false), s.flag("Z", true)), (false, true, true));
}

#[test]
fn var_reads_the_process_environment() {
    for k in ["PATH", "Path", "path"] {
        // names ignore case on Windows only
        let want = std::env::var(k).ok();
        assert_eq!(Setup::process().var(k), want.as_deref(), "{k}");
    }
    assert_eq!(Setup::process().var("CHURCH_BV_SURELY_UNSET"), None);
}

#[test]
fn a_switch_is_off_only_at_0_and_its_default_when_unset() {
    let s = Setup::from_env(merge_env([("Z".to_string(), "0".to_string()), ("O".to_string(), "1".to_string()), ("T".to_string(), "2".to_string())].into_iter(), None, &[]));
    for d in [false, true] {
        assert_eq!(s.flag("U", d), d);
    }
    assert!(!s.flag("Z", true));
    assert!(s.flag("O", false));
    assert!(s.flag("T", false)); // `== 1` read this as off
}

#[test]
fn with_rules_puts_the_outer_rules_back() {
    use crate::rewrite::parse_term;
    let s = Setup::process();
    let mut job = Job::new(s.clone());
    let outer = job.rules().clone();
    let inner = Rules::new(&s, vec![(parse_term("add(x, 0)"), parse_term("x"))]);
    let seen = job.with_rules(inner.clone(), |job| job.rules().is(&inner));
    assert!(seen && job.rules().is(&outer));
}

/// A test's switch: `with_env` lays its pairs over the process's environment.
#[test]
fn with_env_sets_a_switch() {
    let s = Setup::with_env(vec![("ABLATE".into(), "classes,comm".into())]);
    assert!(s.ablated("classes") && s.ablated("comm") && !s.ablated("assoc"));
}

/// A switch that takes effect says so once per setup: `ABLATED <name>` on stdout the first time `ablated(name)` is
/// true, and nothing for a listed name never asked about, so the gate can fail an arm whose switch did nothing. It runs
/// `ablated_probe` in a child process, whose stdout holds only the probe's lines.
#[test]
fn a_switch_that_takes_effect_says_so_once() {
    let out = std::process::Command::new(std::env::current_exe().unwrap())
        .args(["job::tests::ablated_probe", "--exact", "--ignored", "--nocapture"])
        .env("ABLATED_PROBE", "1")
        .stdin(std::process::Stdio::null())
        .output()
        .unwrap();
    let text = String::from_utf8_lossy(&out.stdout);
    let lines: Vec<&str> = text.lines().filter(|l| l.starts_with("ABLATED ")).collect();
    assert_eq!(lines, ["ABLATED comm", "ABLATED comm"], "{text}");
}

/// `a_switch_that_takes_effect_says_so_once`' child: two setups listing comm and gen; each asks comm twice and assoc once.
#[test]
#[ignore]
fn ablated_probe() {
    if std::env::var_os("ABLATED_PROBE").is_none() {
        return;
    }
    for _ in 0..2 {
        let s = Setup::with_env(vec![("ABLATE".into(), "comm,gen".into())]);
        assert!(s.ablated("comm") && s.ablated("comm") && !s.ablated("assoc"));
    }
}

/// Each name a setup reads from the process environment or `<exe>.env` says so once per setup: `ENV <name>=<value>`, or
/// `ENV <name> unset`, on stdout at its first read, so the gate's arm cache can tell whether a cached arm read the same
/// environment. A name the task's pairs set is not reported (the sweep sets those itself). It runs `env_probe` in a child
/// process with `ENV_PROBE_X=a` set; only the probe's names are compared (the setup reads others, such as `ABLATE`).
#[test]
fn a_read_of_the_environment_says_so_once() {
    let out = std::process::Command::new(std::env::current_exe().unwrap())
        .args(["job::tests::env_probe", "--exact", "--ignored", "--nocapture"])
        .env("ENV_PROBE", "1")
        .env("ENV_PROBE_X", "a")
        .stdin(std::process::Stdio::null())
        .output()
        .unwrap();
    let text = String::from_utf8_lossy(&out.stdout);
    let lines: Vec<&str> = text.lines().filter(|l| l.starts_with("ENV ENV_PROBE_")).collect();
    let one = ["ENV ENV_PROBE_X=a", "ENV ENV_PROBE_U unset"];
    assert_eq!(lines, [one, one].concat(), "{text}");
}

/// `a_read_of_the_environment_says_so_once`' child: two setups with the task pair `ENV_PROBE_T=t`; each reads X, the unset
/// U and T twice.
#[test]
#[ignore]
fn env_probe() {
    if std::env::var_os("ENV_PROBE").is_none() {
        return;
    }
    for _ in 0..2 {
        let s = Setup::with_env(vec![("ENV_PROBE_T".into(), "t".into())]);
        for _ in 0..2 {
            assert_eq!((s.var("ENV_PROBE_X"), s.var("ENV_PROBE_U"), s.var("ENV_PROBE_T")), (Some("a"), None, Some("t")));
        }
    }
}

/// Table steps taken inside `steps_if_closed` are kept only when it returns `Some` (spec decision 2: a closed law's
/// steps), and the steps counted before it stay either way.
#[test]
fn steps_are_kept_only_for_a_closed_law() {
    use crate::rewrite::parse_term;
    let job = &mut Job::new(Setup::process());
    let (p, q) = ((parse_term("x"), parse_term("y")), (parse_term("y"), parse_term("x")));
    job.table_steps.insert(p);
    let open = job.steps_if_closed(|job| {
        job.table_steps.insert(q);
        None::<()>
    });
    assert!(open.is_none() && job.table_steps.len() == 1 && job.table_steps.contains(&p));
    let closed = job.steps_if_closed(|job| {
        job.table_steps.insert(q);
        Some(())
    });
    assert!(closed.is_some() && job.table_steps.contains(&p) && job.table_steps.contains(&q));
}

#[test]
#[should_panic(expected = "replaced outside with_rules")]
fn with_rules_catches_a_swapped_job() {
    let s = Setup::process();
    let (mut a, mut b) = (Job::new(s.clone()), Job::new(s.clone()));
    a.with_rules(Rules::new(&s, vec![]), |job| std::mem::swap(job, &mut b));
}

#[test]
fn every_job_has_its_own_id() {
    let s = Setup::process();
    assert_ne!(Job::new(s.clone()).id, Job::new(s).id);
}

/// State a church_bv source line holds outside `Setup` and `Job`, or a step around `Job`'s guards.
#[derive(Debug, PartialEq)]
#[cfg(test)]
enum Hidden<'a> {
    /// a static inside a `thread_local!` block
    ThreadLocal(&'a str),
    /// a process-wide mutable static (`static mut`, or one whose type names a lock, a once-cell or an atomic) other than
    /// a `SharedMemo`
    ProcessWide(&'a str),
    /// a whole job swapped or assigned (`mem::swap/replace/take(&mut job, ..)`, `*job = ..`), which would get past
    /// `with_rules`' identity check
    JobSwap,
    /// a job bound under another name than `job` (a parameter or field typed `Job`, `&Job` or `&mut Job`, or a `let` of
    /// `Job::new`), which `job_swap` could not follow
    JobAlias(&'a str),
}

/// The `static` declared on `line`: whether `mut`, its name and its type.
#[cfg(test)]
fn declared(line: &str) -> Option<(bool, &str, &str)> {
    let rest = ["pub(crate) static ", "pub static ", "static "].iter().find_map(|p| line.trim_start().strip_prefix(p))?;
    let (is_mut, rest) = rest.strip_prefix("mut ").map_or((false, rest), |r| (true, r));
    let (name, ty) = rest.split_once(':')?;
    Some((is_mut, name.trim(), ty))
}

/// Whether `line` swaps, replaces, takes or assigns a whole job (not one of its fields).
#[cfg(test)]
fn job_swap(line: &str) -> bool {
    let assigned = line.trim_start().strip_prefix("*job").is_some_and(|r| r.trim_start().strip_prefix('=').is_some_and(|r| !r.starts_with('=')));
    let moved = ["mem::swap(", "mem::replace(", "mem::take("].iter().any(|m| {
        line.split(m).skip(1).any(|arg| {
            let arg = arg.trim_start();
            let arg = arg.strip_prefix("&mut").map_or(arg, str::trim_start);
            let arg = arg.strip_prefix('*').unwrap_or(arg);
            arg.strip_prefix("job").is_some_and(|r| r.trim_start().starts_with([',', ')']))
        })
    });
    assigned || moved
}

/// The name a job is bound to on `line` when it is not `job`: a parameter or field typed `Job`, `&Job` or `&mut Job`, or a
/// `let` of `Job::new` (the whole pattern, for a tuple).
#[cfg(test)]
fn job_alias(line: &str) -> Option<&str> {
    let ident = |c: char| c.is_alphanumeric() || c == '_';
    for ty in [": &mut Job", ": &Job", ": Job"] {
        for (i, _) in line.match_indices(ty) {
            if line[i + ty.len()..].starts_with(ident) {
                continue;
            }
            let name = line[..i].rsplit(|c: char| !ident(c)).next().unwrap_or_default();
            if name != "job" {
                return Some(name);
            }
        }
    }
    let (pat, value) = line.trim_start().strip_prefix("let ")?.split_once('=')?;
    let value = value.trim_start().trim_start_matches('(');
    let value = value.strip_prefix("&mut").or_else(|| value.strip_prefix('&')).map_or(value, str::trim_start);
    let pat = pat.split(':').next()?.trim();
    let name = pat.strip_prefix("mut ").unwrap_or(pat);
    (value.starts_with("Job::new(") && name != "job").then_some(name)
}

/// What `text` (one source file) holds or does that `hidden_state_is_classified` checks, by line number. A static inside a
/// `thread_local!` block is a `ThreadLocal`, whatever its type; comment lines are skipped.
#[cfg(test)]
fn hidden(text: &str) -> Vec<(usize, Hidden<'_>)> {
    let mut out = vec![];
    // the brace depth inside a `thread_local!` block, 0 outside one
    let mut depth = 0i32;
    for (i, line) in text.lines().enumerate() {
        if line.trim_start().starts_with("//") {
            continue;
        }
        // a block opens on a line that starts with `thread_local!`; a one-line `thread_local! { static X: .. }` declares
        // after the brace
        let opens = line.trim_start().strip_prefix("thread_local!");
        let decl = declared(line).or_else(|| declared(opens?.trim_start().strip_prefix('{')?));
        if depth > 0 || opens.is_some() {
            if let Some((_, name, _)) = decl {
                out.push((i + 1, Hidden::ThreadLocal(name)));
            }
            depth += line.matches('{').count() as i32 - line.matches('}').count() as i32;
            continue;
        }
        if let Some((is_mut, name, ty)) = decl {
            let mutable = is_mut || ["Mutex", "RwLock", "Once", "LazyLock", "Atomic"].iter().any(|m| ty.contains(m));
            if mutable && !ty.contains("SharedMemo") {
                out.push((i + 1, Hidden::ProcessWide(name)));
            }
        }
        if job_swap(line) {
            out.push((i + 1, Hidden::JobSwap));
        }
        if let Some(name) = job_alias(line) {
            out.push((i + 1, Hidden::JobAlias(name)));
        }
    }
    out
}

#[test]
fn hidden_finds_thread_locals_process_wide_statics_and_job_swaps() {
    use Hidden::*;
    let tl = "thread_local! {\n    /// doc {\n    static A: Cell<u8> = const { Cell::new(0) };\n    static B: Mutex<u8> = Mutex::new(0);\n}\nstatic C: u8 = 0;";
    assert_eq!(hidden(tl), vec![(3, ThreadLocal("A")), (4, ThreadLocal("B"))]);
    assert_eq!(hidden("    thread_local! { static D: RefCell<u8> = Default::default(); }"), vec![(1, ThreadLocal("D"))]);
    assert_eq!(hidden("    static X: std::sync::OnceLock<u8> = std::sync::OnceLock::new();"), vec![(1, ProcessWide("X"))]);
    assert_eq!(hidden("pub static Y: [std::sync::atomic::AtomicU64; 3] = x;"), vec![(1, ProcessWide("Y"))]);
    assert_eq!(hidden("static mut Z: u8 = 0;"), vec![(1, ProcessWide("Z"))]);
    assert_eq!(hidden("static M: crate::task::SharedMemo<u8, std::sync::Arc<u8>> = SharedMemo::new();"), vec![]);
    assert_eq!(hidden("// static mut Z: u8 = 0;"), vec![]);
    assert_eq!(hidden("    let s = \"thread_local! { static E: u8 = 0; }\";"), vec![]);
    for swap in ["std::mem::swap(job, &mut other);", "let j = mem::replace(&mut *job, fresh);", "mem::take(&mut job)", "    *job = Job::new(s);"] {
        assert_eq!(hidden(swap), vec![(1, JobSwap)], "{swap}");
    }
    for field in ["std::mem::take(&mut job.lemmas)", "mem::replace(&mut job.rw, inner)", "*job == other", "*jobs = vec![]"] {
        assert_eq!(hidden(field), vec![], "{field}");
    }
    for (alias, name) in [
        ("fn f(j: &mut Job) {", "j"),
        ("fn g(&self, other: &Job, n: usize)", "other"),
        ("    owned: Job,", "owned"),
        ("    let (mut a, mut b) = (Job::new(s.clone()), Job::new(s));", "(mut a, mut b)"),
        ("    let mut fresh = Job::new(s);", "fresh"),
        ("    let other = &mut Job::new(s);", "other"),
    ] {
        assert_eq!(hidden(alias), vec![(1, JobAlias(name))], "{alias}");
    }
    for named in ["fn f(job: &mut Job, jobs: Vec<Job>) -> Job {", "let job = &mut Job::new(Setup::process());", "let out = run(&mut Job::new(s));", "kind: JobKind,"] {
        assert_eq!(hidden(named), vec![], "{named}");
    }
}

/// Every piece of hidden state in church_bv is classified: a thread-local is a pure memo on `THREAD_LOCAL` (D3 of
/// docs/superpowers/plans/2026-10-21-rewrite-context.md) or the work counts, which no task reads, a process-wide mutable static is a `SharedMemo` or on
/// `PROCESS_WIDE`, and only `job.rs` and its tests replace a whole job or name one other than `job` (so the swap scan sees every job). Everything else a task or a rewrite carries lives in its `Setup`
/// or `Job`, so a `driver::worker` task never sees another task's state, nor a job another job's.
#[test]
fn hidden_state_is_classified() {
    const THREAD_LOCAL: [(&str, &str, &str); 7] = [
        ("rewrite/term.rs", "OP_CACHE", "op results by operator and operand values"),
        ("rewrite/plan.rs", "CLOSED", "memo's closed library terms by key"),
        ("rewrite/plan.rs", "COUNTING", "the one Counting plan, shared"),
        ("../tatic-wasm/src/encoding/gates.rs", "CONSTANTS", "gen_memo: closed constants by build function"),
        ("library.rs", "BODIES", "gen_memo: closed case-tree bodies by truth table"),
        ("work.rs", "SLOT", "this thread's work counts: no task reads them, the worker prints them after it"),
        ("rewrite/join.rs", "WALKED", "test builds only: the nodes join_walk visited, the oracle of a failed search's examined set"),
    ];
    const PROCESS_WIDE: [(&str, &str, &str); 11] = [
        ("work.rs", "SLOTS", "every thread's work counts, read only by take"),
        ("rewrite/term.rs", "TABLE", "the term table: interning is pure"),
        ("rewrite/term.rs", "OP_PROPS", "commutes and associates per operator, computed once from OP_INFO, pure"),
        ("classes.rs", "CLASSES", "the class table: built once from the baked-in key, pure"),
        ("rewrite/rules.rs", "CACHE", "promoted_rules parses a constant table"),
        ("lemma_cache.rs", "ID", "the running exe's identity"),
        ("driver.rs", "NONCE", "env_echo's per-process nonce, process-wide on purpose"),
        ("job.rs", "PROCESS_SETUP", "the one-test process's Setup; tasks build their own"),
        ("job.rs", "NEXT_JOB", "job ids, unique per process on purpose"),
        ("driver.rs", "REENTRY", "how this exe is started as a worker: set once by the binary's main, before any task"),
        ("../tatic-wasm/src/wasm.rs", "TABLE", "the wasm table: built once, pure"),
    ];
    // tatic-wasm's memos (`CONSTANTS`, the wasm table) live there, which church-bv runs on: its files are keyed `../tatic-wasm/src/<file>`
    let dir = crate::crate_dir().join("src");
    let wasm_dir = dir.join("../../tatic-wasm/src");
    let (mut bad, mut seen) = (vec![], vec![]);
    let mut todo = vec![dir.clone(), wasm_dir.clone()];
    while let Some(path) = todo.pop() {
        if path.is_dir() {
            todo.extend(std::fs::read_dir(&path).unwrap().map(|e| e.unwrap().path()));
            continue;
        }
        if path.extension().is_none_or(|e| e != "rs") {
            continue;
        }
        let file = match path.strip_prefix(&wasm_dir) {
            Ok(rel) => format!("../tatic-wasm/src/{}", rel.to_str().unwrap()),
            Err(_) => path.strip_prefix(&dir).unwrap().to_str().unwrap().to_string(),
        }
        .replace('\\', "/");
        let listed = |list: &[(&str, &str, &str)], name: &str| list.iter().any(|p| p.0 == file && p.1 == name);
        for (line, h) in hidden(&std::fs::read_to_string(&path).unwrap()) {
            let ok = match h {
                Hidden::ThreadLocal(name) => listed(&THREAD_LOCAL, name),
                Hidden::ProcessWide(name) => listed(&PROCESS_WIDE, name),
                Hidden::JobSwap | Hidden::JobAlias(_) => file == "job.rs" || file == "job/tests.rs",
            };
            if !ok {
                bad.push(format!("{file}:{line} {h:?}"));
            }
            if let Hidden::ThreadLocal(name) | Hidden::ProcessWide(name) = h {
                seen.push((file.clone(), name.to_string()));
            }
        }
    }
    assert!(bad.is_empty(), "hidden state that is not classified: {bad:?}");
    // a listed static that is gone leaves the list
    let stale: Vec<_> = THREAD_LOCAL.iter().chain(&PROCESS_WIDE).filter(|p| !seen.iter().any(|(f, n)| f == p.0 && n == p.1)).map(|p| p.1).collect();
    assert!(stale.is_empty(), "listed statics that no longer exist: {stale:?}");
}
