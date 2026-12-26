import Air2Lean.Air.Op
import Air2Lean.Air.Dialect

/-! # Built-in std model registry

The single table of qualified standard-library names that the translator recognizes
(`docs/std-models.md`, `docs/external-models.md`). `Check.lean`, `Emit.lean`, `Memory.lean`,
`Diagnose.lean` and the project registry (`ModelRegistry.lean`) consult it through
`stdModel?` and the typed projections below; none of them carries its own name table.

Each entry records the typed model it selects, its Zig-version qualification, and its
semantic dependencies: the `ZigLean` declarations the emitter may reference for it. The
qualification is the explicit list of reviewed std sources (`StdReview`): one Zig version and
the SHA-256 of the std file that defines the symbol, reviewed against the model. A version that
is not listed (a new Zig release, or an empty list) is rejected, never assumed
(`tests/roadmap/models/test_std_sources.py` rechecks the hashes against the std sources). `tests/roadmap/models/StdModels.lean`
checks that every dependency exists in the `ZigLean` environment. Adding a model means one row
here, one typed signature case in `checkModelSignature` and one emission case; no name test. -/
namespace Air2Lean

/-- A function of `std.mem.Allocator` that the model has (`ZigLean/Mem/Alloc.lean`). -/
inductive AllocFn where
  | create | destroy | alloc | alignedAlloc | allocSentinel | free | dupe | remap | realloc
  deriving BEq, Repr

/-- `std.Thread.spawn`/`.join`/`.detach`, modelled like `AllocFn` (`ZigLean/Mem/Thread.lean`). -/
inductive ThreadFn where
  | spawn | join
  /-- `Thread.detach` (C07): the handle is consumed and the thread runs on (`Zig.detachC`). -/
  | detach
  /-- `Io.futexWait` (cancelable), `Io.futexWaitUncancelable`, `Io.futexWake` (0.16.0). -/
  | futexWait | futexWaitU | futexWake
  /-- `Thread.Mutex.DarwinImpl.lock`, `.unlock`, `.tryLock` (0.15.2 on macOS): each is one call of
  `os_unfair_lock_*`, a C function (the exporter does not name an `extern` function). -/
  | osLock | osUnlock | osTryLock
  /-- `Io.Group.async` (a thread, the caller or deferred), `.concurrent`, `.await`, `.cancel` (0.16.0). -/
  | groupAsync | groupConcurrent | groupAwait | groupCancel
  /-- `Io.async`, `Io.Future(T).await`, `Io.Future(T).cancel`, `Io.checkCancel` (0.16.0, 0.17.1;
  `ZigLean/Conc/Future.lean`, `docs/futures.md`): a future's task is a thread with a result. -/
  | futureAsync | futureAwait | futureCancel | checkCancel
  deriving BEq, Repr

/-- The trusted OS primitives (`ZigLean/Os/`, `docs/os-threads.md`). The page-mapping ones of
`--allocator-model translated` (`ZigLean/Os/Mmap.lean`, premise OSM-01) are cut at `posix.*`,
above the syscall/libc layer, on Linux and macOS alike; the others at the named OS wrapper
(Linux: the `os.linux.*` function above `syscallN`; libc: the `extern` symbol). -/
inductive OsFn where
  | mmap | munmap | mremap
  /-- `os.linux.sched_yield() usize` (OSY-01, `Zig.Os.Linux.sched_yield`). -/
  | schedYield
  /-- libc `sched_yield() c_int` (OSY-01, macOS, `Zig.Os.Darwin.sched_yield`). -/
  | cSchedYield
  /-- libc `__error() *c_int` (OSK-02, macOS, `Zig.Os.Darwin.__error`): the thread's `errno`
  cell, which `c.errno` reads after a failing libc call. -/
  | cErrno
  /-- libc `__errno_location() *c_int` (OSK-02, Linux, `Zig.Os.Linux.__errno_location`): the same
  cell. -/
  | cErrnoLinux
  /-- libc `sched_getaffinity(pid: c_int, size: usize, set: *cpu_set_t) c_int` (OST-03, Linux,
  `Zig.Os.Linux.sched_getaffinity`): the raw call's result as a `c_int`. -/
  | cGetaffinity
  /-- `os.linux.clock_gettime(clk_id: clockid_t, tp: *timespec) usize` (OSK-01,
  `Zig.Os.Linux.clock_gettime`). -/
  | clockGettime
  /-- libc `clock_gettime(clk_id: clockid_t, tp: *timespec) c_int` (OSK-01, macOS,
  `Zig.Os.Darwin.clock_gettime`). -/
  | cClockGettime
  /-- `os.linux.futex_4arg(uaddr, futex_op: FUTEX_OP, val: u32, timeout: ?*const timespec) usize`
  (OSF-01, `Zig.Os.Linux.futex_4arg`; 0.15.2 on). -/
  | futex4
  /-- `os.linux.futex_wait(uaddr: *const i32, futex_op: u32, val: i32, timeout: ?*const timespec)
  usize` (OSF-01, 0.14.1): the same `futex` system call as `futex_4arg`, so the same model. -/
  | futexWaitRaw
  /-- libc `__ulock_wait2(op: UL, addr, val: u64, timeout_ns: u64, val2: u64) c_int` (OSF-01,
  macOS ≥ 11, `Zig.Os.Darwin.__ulock_wait2`). -/
  | ulockWait2
  /-- libc `__ulock_wait(op: UL, addr, val: u64, timeout_us: u32) c_int` (OSF-01, macOS before 11,
  `Zig.Os.Darwin.__ulock_wait`). -/
  | ulockWait
  /-- `os.linux.futex_3arg(uaddr: *const anyopaque, futex_op: FUTEX_OP, val: u32) usize`
  (OSF-02, `Zig.Os.Linux.futex_3arg`; 0.15.2 on). -/
  | futex3
  /-- `os.linux.futex_wake(uaddr: *const i32, futex_op: u32, val: i32) usize` (OSF-02, 0.14.1):
  the same `futex` system call as `futex_3arg`, so the same model. -/
  | futexWakeRaw
  /-- libc `__ulock_wake(op: UL, addr: ?*const anyopaque, val: u64) c_int` (OSF-02, macOS,
  `Zig.Os.Darwin.__ulock_wake`). -/
  | ulockWake
  deriving BEq, Repr

/-- The OS primitive lets another thread run: a call of it is a sync op (`Func.syncLocally`), so
its caller is a concurrent function. -/
def OsFn.sync : OsFn → Bool
  | .schedYield | .cSchedYield | .clockGettime | .cClockGettime | .futex4 | .futexWaitRaw
  | .ulockWait2 | .ulockWait | .futex3 | .futexWakeRaw | .ulockWake => true
  | .mmap | .munmap | .mremap | .cErrno | .cErrnoLinux | .cGetaffinity => false

/-- The OS primitive reads or changes state that other threads change, and no race check covers it:
the address space (`docs/architecture-audit/2026-12-24-shared-state-scheduling-points.md`). A
concurrent function runs it after a stop (`Effects.shared`). -/
def OsFn.shared : OsFn → Bool
  | .mmap | .munmap | .mremap => true
  | .schedYield | .cSchedYield | .clockGettime | .cClockGettime | .futex4 | .futexWaitRaw
  | .ulockWait2 | .ulockWait | .futex3 | .futexWakeRaw | .ulockWake | .cErrno | .cErrnoLinux
  | .cGetaffinity => false

/-- The OS primitive's model holds at every byte order of a Linux target: the futex rows, whose
WAIT takes the target's `Zig.Os.Linux.Abi` (`Dialect.linuxAbiArg?`) and whose WAKE reads no
memory. The checker rejects the other OS primitives on a big-endian target (`checkOsCall`). -/
def OsFn.byteOrdered : OsFn → Bool
  | .futex4 | .futexWaitRaw | .futex3 | .futexWakeRaw => true
  | _ => false

/-- The OS primitive's model takes the OS environment (`Zig.Os.Env`): a generated definition
that reaches it takes `[Zig.Os.HasEnv]` (`envFunctions`, `docs/os-threads.md` §Environment). -/
def OsFn.env : OsFn → Bool
  | .clockGettime | .cClockGettime | .cGetaffinity => true
  | _ => false

/-- What a recognized std name selects: an allocator, thread or OS model, or an explicit
rejection (outside the fork-join subset) with its reason. -/
inductive StdModelKind where
  | alloc (fn : AllocFn)
  | thread (fn : ThreadFn)
  | os (fn : OsFn)
  | rejected (reason : String)
  deriving BEq, Repr

/-- The targets a reviewed std source was compared with the model for, among those the model
supports. -/
inductive ReviewTargets where
  | every
  /-- Only the targets where std selects `Thread.PosixThreadImpl` (`Dialect.usesPthreads`); `why`
  says what the other implementation does that the model does not. -/
  | pthreads (why : String)
  deriving BEq, Repr

/-- One reviewed std source of a model row: the Zig version, the std file (relative to
`lib/std`), its SHA-256 at review time and the targets the review covers. -/
structure StdReview where
  zigVersion : ZigVersion
  file : String
  sha256 : String
  targets : ReviewTargets := .every
  deriving Repr

structure StdModel where
  /-- The qualified std name; an instance `<symbol>__anon_<n>` selects the same model. -/
  symbol : String
  kind : StdModelKind
  /-- The std sources this model was reviewed against, one per qualified Zig version. Empty:
  qualified for no version (the row only rejects). -/
  reviewed : Array StdReview := #[]
  /-- `ZigLean` declarations the emitted term may reference (the semantic dependencies). -/
  dependencies : Array String := #[]
  /-- The `--allocator-model` this row is active in; `none`: every mode. Allocator rows are
  `std`-only (translated mode translates `mem.Allocator.*` from its AIR); OS rows are
  `translated`-only. -/
  allocatorModel : Option AllocatorModel := none
  /-- The premise (`docs/premises.md`) that a claim relying on this model lists: `OSM-01` for an
  OS primitive; `STD-<nn>` for a hand-written model of std code, which is transitional and is
  deleted with its premise once the std code is translated (`docs/std-models.md` §Retiring the
  hand models). `none` for a rejected row. -/
  premise : Option String := none
  deriving Repr

/-- The Zig versions this model is qualified for: exactly the reviewed ones. -/
def StdModel.zigVersions (m : StdModel) : Array ZigVersion := m.reviewed.map (·.zigVersion)

/-- Fail closed: a version without a reviewed std source is not qualified. -/
def StdModel.qualifies (m : StdModel) (zigVersion : ZigVersion) : Bool :=
  m.zigVersions.contains zigVersion

/-- Why the review of a qualified version does not cover the program's target, if it does not. -/
def StdModel.targetGap? (m : StdModel) (d : Dialect) : Option String := do
  let review ← m.reviewed.find? (·.zigVersion == d.version)
  match review.targets with
  | .every => none
  | .pthreads why => if d.usesPthreads then none else some why

/-- Why the model is stated for 64-bit pointers only, if it is. `ZigLean/Mem/Width.lean`
parameterizes create/alloc/alignedAlloc/destroy/free of the hand-written std model, which is not
extended (CLAUDE.md); the translated allocators run at any width. -/
def StdModel.widthGap? (m : StdModel) : Option String :=
  match m.kind with
  | .alloc fn =>
    if fn == .create || fn == .alloc || fn == .alignedAlloc || fn == .destroy || fn == .free then none
    else some "only create, alloc, alignedAlloc, destroy and free are width-parameterized in the \
      std model; --allocator-model translated translates the allocator's own code"
  | .thread _ => some "thread calls, futexes and Io calls are modelled for 64-bit targets only"
  | .os _ => some "the OS primitives are modelled for 64-bit targets only"
  | .rejected _ => none

/-- Reviewed std file hashes (`sha256` of `lib/std/<file>` in the release tarball). Each row
below cites the files whose definition of its symbol was compared with the model. -/
private def review (file : String) (hashes : List (ZigVersion × String)) : Array StdReview :=
  (hashes.map fun (zigVersion, sha256) => { zigVersion, file, sha256 }).toArray
/-- 0.17.1 rows: the std source (name, signature and semantics) did not change from 0.16.0 for
the models that list 0.17.1 (`docs/std-models.md` §Zig 0.17.1 audit). -/
private def allocatorZig (versions : List ZigVersion := ZigVersion.all) : Array StdReview :=
  review "mem/Allocator.zig" <| [
    (.v0_14_1, "2abc46d48236f1914c5cb9f1a8d526210c1159613bdf19bb57dda054c4f408b5"),
    (.v0_15_2, "679b9ca1d9314e138a7c7303bce1520c7a8fd7de7cfaf3d47659e23c3ae3aa77"),
    (.v0_16_0, "f6ad8a10185701ef1399350f127692ed5e89141773ea3c7e5ccc54a652120397"),
    (.v0_17_1, "25099a1aaed1fe80b811e1eaedf8c3e2059a3fe7b6c29db868a68da3085b7997")].filter
    (versions.contains ·.1)
private def threadZig : Array StdReview := review "Thread.zig" [
  (.v0_14_1, "6cc77eb377153ac08394e7422984bbb684c1ba7b0118dee33c9be50b6184f12d"),
  (.v0_15_2, "d5c5453d21967d531575ae2809aeda8848468a9d202aad4c4d2596e746a46f8a"),
  (.v0_16_0, "14260c03063b52821c5369fc09ec32456062b0366a8e1510c0f853a204ff7eeb"),
  (.v0_17_1, "36dab581ad0a30b2ac9fc3321db6b071331c3893f3811f1ec6628d59020c7f87")]
/-- `std.Io` has the futex and `Group` API only from 0.16.0 (0.14.1/0.15.2 `Io.zig` is the
reader/writer namespace). -/
private def ioZig : Array StdReview := review "Io.zig" [
  (.v0_16_0, "2d452f28cbeca10280f471b8e1962cdfe2a01000535050af6f6ebcc1a56365d6"),
  (.v0_17_1, "f9f8a0b04f98eee2d9fc4991f9a0c80e6b462f796894ba75cb5fbe70f4b7f075")]
/-- Byte-identical in 0.14.1 and 0.15.2; `Thread.Mutex` is removed in 0.16.0. -/
private def mutexZig : Array StdReview := review "Thread/Mutex.zig" [
  (.v0_14_1, "6916d64495922ac3b61386b659248c7fc0002edabc489f4a4fb64f973c754bcc"),
  (.v0_15_2, "6916d64495922ac3b61386b659248c7fc0002edabc489f4a4fb64f973c754bcc")]
/-- `posix.mmap`, `posix.munmap`, `posix.mremap` (`--allocator-model translated`, OS-01): reviewed
per release in `docs/std-models.md`. The protection argument changes representation
at 0.16.0 (`ZigVersion.mmapProtIsU32`). -/
private def posixZig : Array StdReview := review "posix.zig" [
  (.v0_14_1, "8927fde812b3f34f5edafc5681d169ac17e30405e316c814eae710ef6fb2ee54"),
  (.v0_15_2, "668d5a0d8332d10777a1a59bb9a45a4b01dcb2a5fd9e4a25fed9ab9caef9d6c3"),
  (.v0_16_0, "5b1462b18db6757d984e118e09c532ac8b98cf1cc1ed48f18fcdbb362b75b5e0"),
  (.v0_17_1, "b7fc61c37fb148f4d729d962644c36dfdef00d139d99790e340e66b342a8ba08")]
/-- `os.linux.sched_yield` (`syscall0(.sched_yield)`), `os.linux.clock_gettime` (the vDSO
pointer, else `syscall2(.clock_gettime)`), `os.linux.futex_4arg` (0.15.2 on) and
`os.linux.futex_wait` (0.14.1) (`syscall4(.futex)`), `os.linux.futex_3arg` (0.15.2 on) and
`os.linux.futex_wake` (0.14.1) (`syscall3(.futex)`): unchanged signatures in every version. -/
private def linuxZig : Array StdReview := review "os/linux.zig" [
  (.v0_14_1, "36e1b68b9c747a426c110fa8ce588253ca8a895a5241ab1452e8340901ee7d81"),
  (.v0_15_2, "49e632c05b4b5e3333ed318b8ae9ad26997fd507bcea111d88cabc628ba748d3"),
  (.v0_16_0, "54d019f38778161dfd57e0da36fcf9ed0cd25e4ac792617dff2dc35b7513f185"),
  (.v0_17_1, "99ca417fabe39a928b282ece89ad5e222fe33a992c99d03578c52f6511b0688c")]
/-- libc's `extern "c" fn sched_yield() c_int`, `fn __error() *c_int` and
`fn clock_gettime(clk_id: clockid_t, tp: *timespec) c_int` (unchanged in every version). -/
private def cZig : Array StdReview := review "c.zig" [
  (.v0_14_1, "d4139b4464d840a2cb538970edbeffee386bee6ef3122512ef2d2410be69c5ef"),
  (.v0_15_2, "a8138d10955a61fae402e1235e81685732f46e4cacca1e922609034183824bb1"),
  (.v0_16_0, "f7062a55808aac78c515abd8bee5d36a596ee2de4116f61a51125107f84be158"),
  (.v0_17_1, "134c44b6d84f2b74913e59b48b5292b1786cf9d6facb8e94f4d3d933d72f9103")]
/-- macOS libc's `extern "c" fn __ulock_wait2(op: UL, addr: ?*const anyopaque, val: u64,
timeout_ns: u64, val2: u64) c_int`, `__ulock_wait(…, timeout_us: u32) c_int` and
`__ulock_wake(op: UL, addr: ?*const anyopaque, val: u64) c_int` (unchanged in every version). -/
private def darwinZig : Array StdReview := review "c/darwin.zig" [
  (.v0_14_1, "ab9b468c43a73ab1ea9ae46911adf3c8cf2b049761cf4e5476ae50748e3885ac"),
  (.v0_15_2, "4565e4abbe32fa6cdbdcee67d52376dacee82aa7c489d0048e509663500358c9"),
  (.v0_16_0, "82eb9ed604a1adcf34be1e961caaa7395fd20d6ee90daec26af67f6a8c869be1"),
  (.v0_17_1, "cc262eee5afb345b3ff2628bcd0d645fa0bc95d81effc85524cb2bd8d9976fbc")]

/-- A row of `std.Io` (`Io.*`: the futex, group and future models and the rejected `Io` APIs).
Under `--io-model translated` none is active: std's `Io` code is translated, and its calls
through `Io.VTable` are checked against the slot contracts (`ioSlotContracts`). -/
def StdModel.ioRow (m : StdModel) : Bool := m.symbol.startsWith "Io."

/-- The row is active under `--allocator-model mode` and `--io-model io`. -/
def StdModel.activeIn (m : StdModel) (mode : AllocatorModel) (io : IoModel := .std) : Bool :=
  (match m.allocatorModel with
   | none => true
   | some only => only == mode) && (io == .std || !m.ioRow)

private def allocModel (symbol premise : String) (fn : AllocFn) (deps : Array String)
    (reviewed : Array StdReview := allocatorZig) : StdModel :=
  { symbol, kind := .alloc fn, reviewed, dependencies := deps.map ("Zig.Allocator." ++ ·),
    allocatorModel := some .std, premise }
private def threadModel (symbol premise : String) (fn : ThreadFn) (deps : Array String)
    (reviewed : Array StdReview) : StdModel :=
  { symbol, kind := .thread fn, reviewed, dependencies := deps.map ("Zig." ++ ·), premise }
/-- An OS primitive. The page-mapping rows are `--allocator-model translated`-only (std mode
models the allocator above them); the others are active in every mode. -/
private def osModel (symbol premise : String) (fn : OsFn) (deps : Array String)
    (reviewed : Array StdReview := posixZig)
    (allocatorModel : Option AllocatorModel := some .translated) : StdModel :=
  { symbol, kind := .os fn, reviewed, dependencies := deps.map ("Zig.Os." ++ ·), allocatorModel,
    premise }

/-- `reviewed` restricted to the Zig versions in `versions` (a model qualified for fewer versions
than the std file exists in). -/
private def only (versions : List ZigVersion) (reviewed : Array StdReview) : Array StdReview :=
  reviewed.filter (versions.contains ·.zigVersion)

/-- `reviewed` with the versions in `versions` covering only the targets that use pthreads. -/
private def pthreadsOnly (versions : List ZigVersion) (why : String) (reviewed : Array StdReview) :
    Array StdReview :=
  reviewed.map fun r => if versions.contains r.zigVersion then { r with targets := .pthreads why } else r

/-- Zig 0.14.1 and 0.15.2 on Linux without libc: `LinuxThreadImpl.ThreadCompletion.freeAndExit`
unmaps the detached thread's block and exits without `set_tid_address(null)`, which 0.16.0 added. -/
private def detachClearTid : String :=
  "a detached thread of std's LinuxThreadImpl unmaps its own block and exits with CHILD_CLEARTID \
  set, so the kernel writes 0 into memory that another mapping may use by then \
  (docs/architecture-audit/2026-12-24-detach-clear-tid.md); link libc (profile.link_libc = true) \
  or use Zig 0.16.0 or later"

/-- The reason of an async API outside the qualified future subset (`docs/futures.md`). -/
private def asyncReason (symbol reason : String) : String :=
  s!"{symbol} is not a qualified async API: {reason} (docs/futures.md)"

/-- The one table of built-in std models. Rows without a 0.17.1 review are 0.17.1-unqualified on
purpose (`docs/std-models.md` §Zig 0.17.1 audit): the `Thread.Mutex.DarwinImpl`,
`time.Timer` and `Thread.spinLoopHint` rows name std declarations that 0.17.0 no longer has. -/
def stdModels : Array StdModel := #[
  allocModel "mem.Allocator.create" "STD-01" .create #["create"],
  allocModel "mem.Allocator.destroy" "STD-01" .destroy #["destroy"],
  allocModel "mem.Allocator.alloc" "STD-01" .alloc #["alloc"],
  allocModel "mem.Allocator.alignedAlloc" "STD-01" .alignedAlloc #["alloc"],
  allocModel "mem.Allocator.allocSentinel" "STD-01" .allocSentinel #["allocSentinel"] (allocatorZig [.v0_16_0, .v0_17_1]),
  allocModel "mem.Allocator.free" "STD-01" .free #["free", "freeSentinel"],
  allocModel "mem.Allocator.dupe" "STD-01" .dupe #["dupe"],
  allocModel "mem.Allocator.remap" "STD-01" .remap #["remap"],
  allocModel "mem.Allocator.realloc" "STD-01" .realloc #["realloc"] (allocatorZig [.v0_16_0]),
  threadModel "Thread.spawn" "STD-02" .spawn #["spawnC", "spawnWithPolicyC"] threadZig,
  threadModel "Thread.join" "STD-02" .join #["joinC"] threadZig,
  threadModel "Thread.detach" "STD-03" .detach #["detachC"] (pthreadsOnly [.v0_14_1, .v0_15_2] detachClearTid threadZig),
  threadModel "Io.futexWait" "STD-05" .futexWait #["futexWaitCancelableC"] ioZig,
  threadModel "Io.futexWaitUncancelable" "STD-05" .futexWaitU #["futexWaitC"] ioZig,
  threadModel "Io.futexWake" "STD-05" .futexWake #["futexWakeC"] ioZig,
  threadModel "Thread.Mutex.DarwinImpl.lock" "STD-06" .osLock #["osUnfairLockC"] mutexZig,
  threadModel "Thread.Mutex.DarwinImpl.unlock" "STD-06" .osUnlock #["osUnfairUnlockC"] mutexZig,
  threadModel "Thread.Mutex.DarwinImpl.tryLock" "STD-06" .osTryLock #["osUnfairTryLockC"] mutexZig,
  threadModel "Io.Group.async" "STD-08" .groupAsync #["groupAsyncWithPolicyC", "groupAsyncC", "groupDeferC"] ioZig,
  threadModel "Io.Group.concurrent" "STD-08" .groupConcurrent #["groupConcurrentC", "groupConcurrentWithPolicyC"] ioZig,
  threadModel "Io.Group.await" "STD-08" .groupAwait #["groupAwaitC"] ioZig,
  threadModel "Io.Group.cancel" "STD-08" .groupCancel #["groupCancelC"] ioZig,
  threadModel "Io.async" "STD-09" .futureAsync #["asyncWithPolicyC", "asyncC", "Future.complete"] ioZig,
  threadModel "Io.Future.await" "STD-09" .futureAwait #["awaitC"] ioZig,
  threadModel "Io.Future.cancel" "STD-09" .futureCancel #["cancelC"] ioZig,
  threadModel "Io.checkCancel" "STD-09" .checkCancel #["checkCancelC"] ioZig,
  { symbol := "Io.concurrent",
    kind := .rejected (asyncReason "Io.concurrent" "its guaranteed unit of concurrency and ConcurrencyUnavailable outcome are not modelled for futures") },
  { symbol := "Io.recancel",
    kind := .rejected (asyncReason "Io.recancel" "re-arming an acknowledged cancelation is not modelled") },
  { symbol := "Io.swapCancelProtection",
    kind := .rejected (asyncReason "Io.swapCancelProtection" "cancel protection is not modelled") },
  { symbol := "Io.Select.async",
    kind := .rejected (asyncReason "Io.Select.async" "Select queues task results; only Io.async futures are qualified") },
  { symbol := "Io.Select.concurrent",
    kind := .rejected (asyncReason "Io.Select.concurrent" "Select queues task results; only Io.async futures are qualified") },
  { symbol := "Io.Select.await",
    kind := .rejected (asyncReason "Io.Select.await" "Select queues task results; only Io.async futures are qualified") },
  { symbol := "Io.Select.cancel",
    kind := .rejected (asyncReason "Io.Select.cancel" "Select queues task results; only Io.async futures are qualified") },
  { symbol := "Io.Select.cancelDiscard",
    kind := .rejected (asyncReason "Io.Select.cancelDiscard" "Select queues task results; only Io.async futures are qualified") },
  { symbol := "Io.Batch.awaitAsync",
    kind := .rejected (asyncReason "Io.Batch.awaitAsync" "Io operations and batches are not modelled") },
  { symbol := "Io.Batch.awaitConcurrent",
    kind := .rejected (asyncReason "Io.Batch.awaitConcurrent" "Io operations and batches are not modelled") },
  { symbol := "Io.Batch.cancel",
    kind := .rejected (asyncReason "Io.Batch.cancel" "Io operations and batches are not modelled") },
  { symbol := "Io.operate",
    kind := .rejected (asyncReason "Io.operate" "Io operations and batches are not modelled") },
  { symbol := "Io.operateTimeout",
    kind := .rejected (asyncReason "Io.operateTimeout" "Io operations and batches are not modelled") },
  { symbol := "Io.sleep",
    kind := .rejected (asyncReason "Io.sleep" "it has no clock") },
  osModel "posix.mmap" "OSM-01" .mmap #["mmap", "Target.linux", "Target.macos"],
  osModel "posix.munmap" "OSM-01" .munmap #["munmap", "Target.linux", "Target.macos"],
  osModel "posix.mremap" "OSM-01" .mremap #["mremap", "Target.linux"],
  -- `Thread.yield` is translated from std (`posix.errno(posix.system.sched_yield())`) down to these.
  osModel "os.linux.sched_yield" "OSY-01" .schedYield #["Linux.sched_yield"] linuxZig none,
  osModel "extern:sched_yield" "OSY-01" .cSchedYield #["Darwin.sched_yield"] cZig none,
  osModel "extern:__error" "OSK-02" .cErrno #["Darwin.__error"] cZig none,
  osModel "extern:__errno_location" "OSK-02" .cErrnoLinux #["Linux.__errno_location"] cZig none,
  osModel "extern:sched_getaffinity" "OST-03" .cGetaffinity #["Linux.sched_getaffinity", "HasEnv.env"] cZig none,
  -- `time.Timer`/`Instant` (0.14.1, 0.15.2) are translated from std (`posix.clock_gettime`) down
  -- to these; they take the OS environment (`OsFn.env`).
  osModel "os.linux.clock_gettime" "OSK-01" .clockGettime #["Linux.clock_gettime", "HasEnv.env"] linuxZig none,
  osModel "extern:clock_gettime" "OSK-01" .cClockGettime #["Darwin.clock_gettime", "HasEnv.env"] cZig none,
  -- `Thread.Futex.wait` and `timedWait` (0.14.1, 0.15.2) are translated from std
  -- (`LinuxImpl.wait`, `DarwinImpl.wait`) down to these (audit S6, finding 4).
  osModel "os.linux.futex_4arg" "OSF-01" .futex4 #["Linux.futex_4arg"] (only [.v0_15_2, .v0_16_0, .v0_17_1] linuxZig) none,
  osModel "os.linux.futex_wait" "OSF-01" .futexWaitRaw #["Linux.futex_4arg"] (only [.v0_14_1] linuxZig) none,
  osModel "extern:__ulock_wait2" "OSF-01" .ulockWait2 #["Darwin.__ulock_wait2"] darwinZig none,
  osModel "extern:__ulock_wait" "OSF-01" .ulockWait #["Darwin.__ulock_wait"] darwinZig none,
  -- The futex wake under std's translated `Thread.Futex.wake` (`LinuxImpl.wake`,
  -- `DarwinImpl.wake`; 0.14.1, 0.15.2), with the kernel's wake count (audit S6, finding 4).
  osModel "os.linux.futex_3arg" "OSF-02" .futex3 #["Linux.futex_3arg"] (only [.v0_15_2, .v0_16_0, .v0_17_1] linuxZig) none,
  osModel "os.linux.futex_wake" "OSF-02" .futexWakeRaw #["Linux.futex_3arg"] (only [.v0_14_1] linuxZig) none,
  osModel "extern:__ulock_wake" "OSF-02" .ulockWake #["Darwin.__ulock_wake"] darwinZig none,
  { symbol := "Io.futexWaitTimeout",
    kind := .rejected "Io.futexWaitTimeout is outside the model: it has no clock" },
  { symbol := "Thread.spinLoopHint",
    kind := .rejected "Thread.spinLoopHint is not a std declaration in any audited Zig version; std.atomic.spinLoopHint (inline: its pause/isb instruction) is the supported hint" }]
  -- The cancelation points of the model (`docs/std-models.md` §Cancelation, C05/C08):
  -- `Io.futexWait` (and the std code over it), `Io.Group.await` and `Io.checkCancel`; the
  -- requests come from `Io.Group.cancel` and `Io.Future.cancel`. Every other cancelable `std.Io`
  -- API above is rejected with its reason.

/-- Split on non-overlapping occurrences of a sequence, retaining empty pieces. Structural
list recursion avoids the UTF-8 position machinery of `String.splitOn` in kernel reduction. -/
private def splitOnSequence {α : Type} [BEq α] (separator input : List α) : List (List α) :=
  if separator.isEmpty then [input] else
    let skipCount := separator.length - 1
    let rec scan : List α → Nat → List α → List (List α) → List (List α)
      | [], _, current, parts => (current.reverse :: parts).reverse
      | _ :: rest, skip + 1, current, parts => scan rest skip current parts
      | whole@(c :: rest), 0, current, parts =>
        if separator.isPrefixOf whole then scan rest skipCount [] (current.reverse :: parts)
        else scan rest 0 (c :: current) parts
    scan input 0 [] []

/-- The qualified std name of `name`: an instance `<fn>__anon_<n>` names its generic `<fn>`, and
a method of an instantiated generic type `Io.Future(T).<fn>` or `Io.Select(U).<fn>` names
`Io.Future.<fn>` or `Io.Select.<fn>` (the type argument is everything up to the last `).`). -/
def stdModelBase (name : String) : String :=
  let base := (splitOnSequence "__anon_".toList name.toList).headD []
  let generic (ty : String) : Option String := do
    unless (ty ++ "(").toList.isPrefixOf base do none
    let parts := splitOnSequence ").".toList base
    unless parts.length ≥ 2 do none
    some (ty ++ "." ++ String.ofList (parts.getLast!))
  ((generic "Io.Future").orElse fun _ => generic "Io.Select").getD (String.ofList base)

/-- The built-in std model row of `name` in any `--allocator-model`: the names that a project
binding (`ModelRegistry`) can never claim, the OS boundary included. Searching the single table
from the end preserves insertion's last-row precedence and reduces in the kernel without an
opaque string hash. -/
def anyStdModel? (name : String) : Option StdModel :=
  let symbol := stdModelBase name
  stdModels.findRev? (·.symbol == symbol)

/-- The built-in std model (modelled or rejected) that the function `name` is an instance of,
among the rows active under `mode` and `io` (`StdModel.activeIn`). Selection precedes
filtering: an inactive last row does not expose an earlier row with the same name. -/
def stdModel? (name : String) (mode : AllocatorModel := .std) (io : IoModel := .std) :
    Option StdModel :=
  (anyStdModel? name).filter (·.activeIn mode io)

private def stdKind? (name : String) (mode : AllocatorModel := .std) (io : IoModel := .std) :
    Option StdModelKind :=
  (stdModel? name mode io).map (·.kind)

/-- The allocator function that the function `name` is an instance of
(`mem.Allocator.<fn>__anon_<n>`). Std mode only. -/
def allocFn? (name : String) (mode : AllocatorModel := .std) : Option AllocFn :=
  match stdKind? name mode with
  | some (.alloc fn) => some fn
  | _ => none

/-- The trusted OS primitive that `name` selects. `--allocator-model translated` only. -/
def osFn? (name : String) (mode : AllocatorModel := .std) : Option OsFn :=
  match stdKind? name mode with
  | some (.os fn) => some fn
  | _ => none

/-- The `Thread` function that the function `name` is an instance of
(`Thread.spawn__anon_<n>`, `Thread.join`, `Thread.detach`), under `--io-model io`. -/
def threadFn? (name : String) (io : IoModel := .std) : Option ThreadFn :=
  match stdKind? name .std io with
  | some (.thread fn) => some fn
  | _ => none

/-- A thread or sync primitive outside the fork-join subset (`docs/std-models.md` §Thread
model): `Check.lean` rejects a call to one of these, with this reason. -/
def rejectedThreadFn? (name : String) (io : IoModel := .std) : Option String :=
  match stdKind? name .std io with
  | some (.rejected reason) => some reason
  | _ => none

/-- The slots of `std.Io`'s `Io.VTable` that have a contract (`docs/interfaces.md` §`std.Io`),
with the library contract that a call through the slot is proved against. Under
`--io-model translated` a call through any other slot is rejected at the call site
(`Check.lean`'s `checkIoSlotCall`), and a function of an implementation's vtable literal that
sits in such a slot is not followed (the export closure's cut, `scripts/fixture-exports.py`
`io_vtable_cut`; the translator gives it the `.illegal` arm, never the environment's). A slot
enters this table when its contract exists in the library; its clients and implementations
are then proved against it. Zig 0.16.0 and 0.17.1 (`std.Io` has no `VTable` before 0.16.0).
* `random` (`io.random(buffer)`): `std.Random`'s fill contract (`Zig.randomFillPre`,
  `randomFillPost`, `FnSpec.randomFill`; `ZigLean/Sep/Iface/Dispatch.lean`): the buffer gets
  integer bytes, the implementation's state `R` is kept, nothing else is touched.
* `now` (a clock read): `Zig.clockReadPre`, `clockReadPost`, `FnSpec.clockRead` (the same file):
  some timestamp for every clock, `R` is kept, nothing else is touched.
* `futexWait`, `futexWaitUncancelable`, `futexWake`: `Zig.IoFutexImpl`
  (`ZigLean/Sep/Sync/IoFutex.lean`), of which the slots are the operations `waitCancelable`
  (called with no timeout; no rule covers another), `wait` and `wake` (`IoFutexImpl.CancelSlot`,
  `Slots`, `ZigLean/Sep/Sync/IoSlots.lean`).
* `operate` (`File.writeStreaming`, `readStreaming`) and `fileClose` (`File.close`):
  `Zig.fileWritePre`, `fileReadPre`, `fileClosePre` and their posts, `FnSpec.fileWrite`, `fileRead`,
  `fileClose` (`ZigLean/Sep/Iface/FileIface.lean`): partial progress, enumerated errors, and a handle
  that is open or closed. No rule covers another operation of `operate`. -/
def ioSlotContracts : Array (String × String) := #[
  ("random", "Zig.randomFillPre"),
  ("now", "Zig.clockReadPre"),
  ("futexWait", "Zig.IoFutexImpl"),
  ("futexWaitUncancelable", "Zig.IoFutexImpl"),
  ("futexWake", "Zig.IoFutexImpl"),
  ("operate", "Zig.fileWritePre"),
  ("fileClose", "Zig.fileClosePre")]

/-- The slot `slot` of `Io.VTable` has a contract (`ioSlotContracts`). -/
def ioSlotHasContract (slot : String) : Bool := ioSlotContracts.any (·.1 == slot)

/-- Translated std functions whose generated definition starts with the owner check of a mutex
unlock (`Zig.mutexOwnerCheck p0`, `ZigLean/Conc/Call.lean`): `.illegal` unless the current thread
made the most recent successful acquire of the mutex word, at offset 0 of the first argument.
They are translated, not modelled; the check is ghost (it reads no byte and writes nothing).
`Thread.Mutex.FutexImpl.unlock` (0.14.1, 0.15.2): std makes an unlock from another thread undefined
behavior. `Io.Mutex.unlock` (0.16.0, 0.17.1) is not listed: std names no owner, so an unlock by
another thread of a held `Io.Mutex` is legal (`docs/std-models.md` §Thread model). -/
def ownerCheckedUnlocks : Array String := #["Thread.Mutex.FutexImpl.unlock"]

/-- `name` selects an allocator, thread or OS model (not a rejection) under `mode` and `io`. -/
def modelledStdFn (name : String) (mode : AllocatorModel := .std) (io : IoModel := .std) : Bool :=
  match stdKind? name mode io with
  | some (.alloc _) | some (.thread _) | some (.os _) => true
  | _ => false

/-- The std functions a project registry may bind (W4, `docs/external-models.md`): OS primitives
only, the trusted base of the allocators-from-OS-primitives design (class A of
`docs/architecture-audit/models.md`). Every other std function is translated from its source or
modelled by a reviewed `stdModels` row; a project cannot hand-model it. -/
def osPrimitiveBindings : Array String := #[
  "os.linux.read", "os.linux.write", "os.linux.close", "os.linux.readv", "os.linux.writev",
  "os.linux.mmap", "os.linux.munmap",
  "os.linux.mremap", "os.linux.clock_gettime", "os.linux.futex_3arg", "os.linux.futex_4arg",
  "os.linux.futex_wait", "os.linux.futex_wake", "os.linux.sched_yield",
  "posix.mmap", "posix.munmap", "posix.mremap"]

/-- Why a project registry binding of `symbol` is rejected as a hand model of std code, if it is.
`module` is the callee's module identity (`Air2Lean/Air/Identity.lean`, B1): the binding is std
code exactly when that module is `std`, so a user module named like a std namespace
(`posix.zig`, key `posix.helper` of module `root`) may be bound. Without module identity (a
legacy export, `module = none`) the namespace is matched against `Identity.stdNamespaces`,
which also refuses such a user module (fail closed). -/
def projectStdBinding? (symbol : String) (module : Option String := none) : Option String :=
  let base := stdModelBase symbol
  if Identity.stdDeclared module base && !osPrimitiveBindings.contains base then
    some s!"model '{symbol}' hand-models std code: a project registry may bind only the OS primitives {", ".intercalate osPrimitiveBindings.toList} in a std namespace; translate the std function instead"
  else none

end Air2Lean
