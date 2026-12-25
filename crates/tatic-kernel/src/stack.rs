// --- stack growth ----------------------------------------------------------
//
// Every traversal in this module recurses over `Expr` structure, and
// `whnf`/`nf` also recurse once per reduction step, so native stack use
// grows with both a term's depth and its reduction length. Measured
// before this existed: a debug build on a 1 MB thread (the Windows main
// thread) overflowed at depth ~90, a release build at ~450-570
// (`docs/related-work/` 31). Rather than hand-convert `infer`/`check` into
// an explicit continuation machine -- hundreds of new lines inside the
// trusted kernel, no longer reading like the typing rules they implement
// -- each recursive entry point runs through `grow`, which spills onto a
// fresh heap-allocated stack segment when the current one runs low. The
// approach and constants are rustc's own `ensure_sufficient_stack`; the
// per-call check is this module's own, because stacker's measured too
// slow to make at every node (see `FLOOR`).

/// Headroom below which `grow` switches to a new segment: enough for the
/// deepest chain of un-wrapped frames between two wrapped calls.
const RED_ZONE: usize = 100 * 1024;
/// Size of each new segment `grow` allocates.
const STACK_PER_RECURSION: usize = 1024 * 1024;
/// Size of the one segment a large `check_in` runs on unless the thread already has this much stack
/// left ([`room`]). On Windows stacker builds a fiber per segment and frees it on return, so a deep
/// recursion that straddles a segment boundary pays that cost at every crossing (65k+ times at n=512,
/// a third of the CPU in page faults, doc section 76). Starting the check on a stack big enough that
/// it never reaches the end avoids it, and a deeper recursion still chains further segments. A new
/// segment's pages cost no RAM until touched, but stacker's `CreateFiber` commits all of it: about
/// 150 MB of a sweep worker's peak commit (PARKED.md, "Large `check_in` segments that commit only
/// what they touch"), which a thread with the room never pays.
pub(super) const CHECK_SEGMENT: usize = 64 * 1024 * 1024;

/// The stack size to give a thread that runs checks or other deep recursion: 256 MB, reserved and not
/// committed, so a large `check_in` on it has the room and takes no segment ([`has_check_room`]).
pub const CHECK_STACK: usize = 4 * CHECK_SEGMENT;

thread_local! {
    /// The lowest stack address the current segment can reach with
    /// [`RED_ZONE`] still to spare; `usize::MAX` -- "unknown", which
    /// every check fails -- until [`learn_floor`] first learns it on this
    /// thread. Tracked here rather than asking stacker each
    /// time: `stacker::remaining_stack` measured 8.9 ns a call on Windows
    /// (a lazily-initialized thread-local plus a non-inlined assembly
    /// call), and at one check per `shift`/`==`/`Drop` node that nearly
    /// doubled every proof benchmark. This check is a local's address
    /// against a const thread-local, ~1 ns.
    static FLOOR: std::cell::Cell<usize> = const { std::cell::Cell::new(usize::MAX) };
}

/// An address inside the current frame -- close enough to the stack
/// pointer, with [`RED_ZONE`] of slack.
#[inline(always)]
fn stack_addr() -> usize {
    let here = 0u8;
    std::hint::black_box(&here) as *const u8 as usize
}

/// Whether at least [`RED_ZONE`] bytes of the current segment remain.
#[inline(always)]
fn stack_ok() -> bool {
    stack_addr() > FLOOR.with(|f| f.get())
}

/// Whether the current stack has at least `size` bytes left above `FLOOR` (which already keeps
/// [`RED_ZONE`] clear). False while the thread's stack is unmeasured.
fn room(size: usize) -> bool {
    learn_floor();
    let floor = FLOOR.with(|f| f.get());
    floor != usize::MAX && stack_addr().saturating_sub(floor) >= size
}

/// Whether a large `check_in` started here would run in place, on this thread's own stack, and not on
/// a [`CHECK_SEGMENT`] of its own. True at the top of a [`CHECK_STACK`] thread.
pub fn has_check_room() -> bool {
    room(CHECK_SEGMENT)
}

/// Runs `f` with the room a large `check_in` wants: in place on a thread that has it ([`has_check_room`]), else on
/// one segment of [`CHECK_SEGMENT`]. For a recursion that is not wrapped in [`grow`] and may be deep, too.
/// A call inside that segment runs in place as well: the segment's own room is under its size from the first frame.
pub fn with_check_room<R>(f: impl FnOnce() -> R) -> R {
    thread_local! {
        static ON_CHECK_SEGMENT: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    }
    struct Leave;
    impl Drop for Leave {
        fn drop(&mut self) {
            ON_CHECK_SEGMENT.with(|on| on.set(false));
        }
    }
    if ON_CHECK_SEGMENT.with(|on| on.get()) || has_check_room() {
        return f();
    }
    on_segment(CHECK_SEGMENT, || {
        ON_CHECK_SEGMENT.with(|on| on.set(true));
        let _leave = Leave;
        f()
    })
}

/// Runs `f`, first moving onto a fresh stack segment if fewer than
/// [`RED_ZONE`] bytes remain. Wraps the body of every recursive function
/// in this module, and `Debug` for `Expr` -- so their depth is bounded by
/// heap, not native stack.
#[inline(always)]
pub fn grow<R>(f: impl FnOnce() -> R) -> R {
    if stack_ok() { f() } else { grow_slow(f) }
}

/// [`grow`]'s slow path: the first check on a thread (`FLOOR` unknown),
/// or a segment genuinely running low.
#[cold]
#[inline(never)]
fn grow_slow<R>(f: impl FnOnce() -> R) -> R {
    learn_floor();
    if stack_ok() { f() } else { on_segment(STACK_PER_RECURSION, f) }
}

/// The floor of the stack we are on, as stacker measures it.
fn floor_here() -> Option<usize> {
    stacker::remaining_stack().map(|left| stack_addr().saturating_sub(left) + RED_ZONE)
}

/// `FLOOR` unknown means the current stack has not been measured: learned
/// once and kept. Where stacker cannot measure it, `FLOOR` stays unknown
/// and every call grows a fresh segment: slow, but never unprotected.
///
/// This must run before a thread's first segment too. Stacker reads a
/// thread's limit lazily, and on Windows a first read on a segment leaves
/// the segment's limit as the thread's after it returns: the thread then
/// has no stack left (a segment for every call past that point) or more
/// than it has (no segment at its real end), by where the OS put the two.
fn learn_floor() {
    if FLOOR.with(|f| f.get()) == usize::MAX
        && let Some(floor) = floor_here()
    {
        FLOOR.with(|f| f.set(floor));
    }
}

thread_local! {
    static SEGMENT_SWITCHES: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// How many times this thread has moved onto a new stack segment (by `grow`, or by [`with_check_room`]
/// on a thread without [`CHECK_SEGMENT`] bytes of room, as a large `check_in` and tatic's install call it).
/// A segment is a fiber on Windows, so a recursion that crosses a boundary over and over is costly
/// (doc section 76): tests read this to catch a return of that.
pub fn segment_switches() -> u64 {
    SEGMENT_SWITCHES.with(|c| c.get())
}

/// Runs `f` on a new stack segment of `size` bytes, with `FLOOR` describing it meanwhile: set on entry,
/// restored on the way out by a guard, so an unwinding panic restores it too.
pub(super) fn on_segment<R>(size: usize, f: impl FnOnce() -> R) -> R {
    SEGMENT_SWITCHES.with(|c| c.set(c.get() + 1));
    learn_floor();
    struct Restore(usize);
    impl Drop for Restore {
        fn drop(&mut self) {
            FLOOR.with(|f| f.set(self.0));
        }
    }
    stacker::grow(size, || {
        let _restore = Restore(FLOOR.with(|f| f.replace(floor_here().unwrap_or(usize::MAX))));
        f()
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A thread's first stack use can be a large `check_in`, whose segment is bigger than the thread's
    /// stack here, so a limit learned on the segment reads as no stack left or as more than the thread
    /// has, wherever the OS places the two. The size asked for bounds the thread's stack on Windows only, where
    /// the fault was: glibc gives a new thread the stack of a finished one that is at least as large (2 MiB of a
    /// test's thread for the 1 MiB asked here, seen under WSL2), so elsewhere the bound is the segment's size,
    /// which no reused stack reaches (glibc keeps 40 MiB of them at most).
    #[test]
    fn a_first_segment_leaves_the_thread_its_own_stack_limit() {
        const THREAD_STACK: usize = 1024 * 1024;
        let (left, floor_known) = std::thread::Builder::new()
            .stack_size(THREAD_STACK)
            .spawn(|| {
                on_segment(CHECK_SEGMENT, || ());
                (stacker::remaining_stack().unwrap(), stack_ok())
            })
            .unwrap()
            .join()
            .unwrap();
        let most = if cfg!(windows) { THREAD_STACK } else { CHECK_SEGMENT - 1 };
        assert!(0 < left && left <= most, "{left} bytes left on a stack asked for at {THREAD_STACK} bytes");
        assert!(floor_known, "the thread's own floor is known after its first segment");
    }

    /// `with_check_room` inside itself takes no second segment: a segment's own room is always under
    /// `CHECK_SEGMENT`, so the room test alone would take one at every nested call.
    #[test]
    fn check_room_inside_check_room_takes_one_segment() {
        let (outer, inner, after) = std::thread::Builder::new()
            .stack_size(1024 * 1024)
            .spawn(|| {
                let before = segment_switches();
                let inner = with_check_room(|| with_check_room(|| with_check_room(segment_switches))) - before;
                (segment_switches() - before, inner, with_check_room(segment_switches) - before)
            })
            .unwrap()
            .join()
            .unwrap();
        assert_eq!((outer, inner, after), (1, 1, 2), "one segment for the nest, and a new one after it has returned");
    }

    /// A large `check_in` takes its segment only on a thread without the room, as `has_check_room` says
    /// beforehand: none on a `CHECK_STACK` thread, at least one (and still a correct answer) on a 1 MiB
    /// one. In kernel tests every check is large.
    #[test]
    fn a_large_check_takes_a_segment_only_without_room() {
        let room_and_switches_on = |stack_size: usize| {
            std::thread::Builder::new()
                .stack_size(stack_size)
                .spawn(|| {
                    let (room, before) = (has_check_room(), segment_switches());
                    assert!(crate::check(&crate::Ctx::new(), &crate::sort(0), &crate::sort(1)).is_ok());
                    (room, segment_switches() - before)
                })
                .unwrap()
                .join()
                .unwrap()
        };
        assert_eq!(room_and_switches_on(CHECK_STACK), (true, 0), "a check-stack thread has room for the segment");
        let (room, switches) = room_and_switches_on(1 << 20);
        assert!(!room && switches >= 1, "a 1 MiB thread does not: room {room}, {switches} switches");
    }
}

