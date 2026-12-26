import ZigLean.Conc.Spawn
import ZigLean.Os.ClockKind

/-!
# The OS environment of the thread primitives (premises OST-01, OST-03, OSK-01, OSM-02)

The trusted OS thread primitives (`docs/os-threads.md`) take an explicit environment record
`Os.Env`: what the operating system decides and the program cannot (user decision D2,
2026-10-09: the CPU count, the spawn policy and the allocator's thread safety are explicit
parameters or premises of every concurrent theorem, never constants of the model).

* `cpuMask`: the CPUs the process may run on (`sched_getaffinity`), so `cpus` is
  `std.Thread.getCpuCount()` and `Io.Threaded`'s `async_limit` is `cpus - 1`.
* The spawn policy is not here: whether thread creation (`clone`, `pthread_create`) may fail
  is the run's `Zig.Env.spawn` (`ZigLean/Conc/Basic.lean`), which the scheduler's `spawn`
  applies (`available`, or `fallible` with `Mem.spawnLimit`). A theorem over `Io.Threaded` on
  this environment states `Zig.Env.io = .threaded env.cpus` (`Env.Matches`).
* `tid`, `pid`: the kernel's thread ids and process id. A model thread's id never changes.
* `clock`: the value of the `i`-th clock read of a run, per clock (`clock_gettime`).
* `mallocSlack`: the bytes `malloc` adds to request `n` at allocation attempt `i`
  (`malloc_size` reports them).

`Env.Valid n` collects the premises on the environment of a run of at most `n` threads: at least one
CPU, ids of those threads that are distinct and positive, monotone clocks for `awake` and `boot`
(`Env.ClockMono`), and clock values that fit a `timespec` (`Env.ClockLt`). The ids are distinct only
among the threads of one run: 32 bits do not hold a distinct id for every natural number. An
environment meets it (`Env.valid_example`). `Env.ClockFits` is a premise of its
own (OSK-03): the readings of `awake` and `boot` are so small that their differences fit in a `u64`.
Libc's `malloc`/`free` are thread-safe (OSM-02): no allocator flag is needed for them.
-/

namespace Zig
namespace Os


/-- The bits of a Linux `cpu_set_t` (`[1024 / 64]usize`). -/
def cpuSetBits : Nat := 1024

/-- The OS environment (module doc). -/
structure Env where
  /-- Bit `i` set: CPU `i` is in the process's affinity mask. Bits from `cpuSetBits` on are
  ignored. -/
  cpuMask : Nat
  /-- The kernel thread id of model thread `t` (Linux `gettid`; macOS `pthread_threadid_np`,
  zero-extended). -/
  tid : ThreadId → BitVec 32
  /-- The process id (Linux `getpid`). -/
  pid : BitVec 32
  /-- `clock k i`: the nanoseconds that clock `k` reads at the `i`-th clock read of the run
  (`OsState.clockReads`). -/
  clock : Clock → Nat → Nat
  /-- `mallocSlack i n`: the bytes beyond `n` that `malloc(n)` at allocation attempt `i` makes
  usable. -/
  mallocSlack : Nat → Nat → Nat
  deriving Inhabited

/-- The CPU count: the CPUs of the affinity mask (`posix.CPU_COUNT`, `hw.logicalcpu`). -/
def Env.cpus (env : Env) : Nat := (List.range cpuSetBits).countP (env.cpuMask.testBit ·)

/-- One above the largest number of nanoseconds whose seconds fit the `i64` of a `timespec`. -/
def timespecLimit : Nat := 2 ^ 63 * 1000000000

/-- The monotone clocks never go back: the clock conjunct of `Env.Valid`, also on its own
(ENV-02's `Ops.withOsClock_contract` takes this part). -/
def Env.ClockMono (env : Env) : Prop :=
  ∀ k : Clock, k.monotone = true → ∀ i j, i ≤ j → env.clock k i ≤ env.clock k j

/-- Every reading of a clock fits a `timespec`: the other clock conjunct of `Env.Valid`, also on
its own (as `Env.ClockMono`). -/
def Env.ClockLt (env : Env) : Prop :=
  ∀ k i, env.clock k i < timespecLimit

/-- **The monotone clocks read at most `2^64 - 10^9` nanoseconds** (premise OSK-03), about 584 years
from their start, so the time between two readings fits the `u64` in which std computes it.
`real` is not covered: it can be set. It is no part of `Env.Valid`, and a theorem takes it only for a
program that computes such a difference. -/
def Env.ClockFits (env : Env) : Prop :=
  ∀ k : Clock, k.monotone = true → ∀ i, env.clock k i ≤ 2 ^ 64 - 1000000000

/-- The premise on the environment of a run of at most `n` threads (module doc; `n` bounds
`Mem.threads`, whose indices are the model's thread ids). -/
structure Env.Valid (env : Env) (n : Nat) : Prop where
  cpus_pos : 0 < env.cpus
  tid_inj : ∀ a b, a < n → b < n → env.tid a = env.tid b → a = b
  tid_pos : ∀ t, t < n → 0 < (env.tid t).toInt
  pid_pos : 0 < env.pid.toInt
  clock_mono : env.ClockMono
  clock_lt : env.ClockLt

/-- The run's environment (`Zig.Env`) agrees with the OS: `Io.Threaded`'s `async_limit` is
`cpus - 1` for the CPU count of the affinity mask. -/
def Env.Matches (env : Env) (run : Zig.Env) : Prop := ∀ c, run.io = .threaded c → c = env.cpus

/-- The environment of the runtime regressions and examples: CPUs 0–3, thread `t`
has id `1000 + t`, a clock that ticks once per read, and no malloc slack. Its clock leaves the range
of a `timespec` after `timespecLimit` reads, so it is not `Valid`; theorems quantify over
environments instead. -/
def Env.example : Env where
  cpuMask := 0xf
  tid t := BitVec.ofNat 32 (1000 + t)
  pid := 1000
  clock _ i := i
  mallocSlack _ _ := 0

/-- An environment meets the premise for every run of at most `2 ^ 31 - 1000` threads. -/
theorem Env.valid_example {n : Nat} (hn : n ≤ 2 ^ 31 - 1000) :
    ({ Env.example with clock := fun _ _ => 0 } : Env).Valid n where
  cpus_pos := List.countP_pos_iff.mpr ⟨0, List.mem_range.mpr (by decide), by decide⟩
  tid_inj a b ha hb h := by
    have := congrArg BitVec.toNat h
    simp only [Env.example, BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega
  tid_pos t ht := by
    simp only [Env.example]
    rw [BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  pid_pos := by decide
  clock_mono _ _ _ _ _ := Nat.le_refl _
  clock_lt _ _ := Nat.mul_pos (Nat.two_pow_pos 63) (by decide)

/-- The OS environment of a translated program. A generated definition that reaches an OS
primitive taking an `Env` (`clock_gettime`, …; `OsFn.env` in `Air2Lean/StdModels.lean`) takes
`[HasEnv]`, and its calls of the primitive pass `HasEnv.env`. A theorem about such a
definition holds for the instance in its context, so for every environment it quantifies over
(user decision D2: the environment is explicit, never a constant of the model). -/
class HasEnv where
  env : Env

end Os
end Zig
