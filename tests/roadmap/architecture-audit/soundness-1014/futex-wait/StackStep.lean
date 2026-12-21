import ZigLean.Sep.Full.Lock
import ZigLean.Sep.Full.AutoWP

/-!
# Audit 2026-10-14, finding 4, step D3: a lock's protocol may forbid the stack push of the
# translated `Thread.Futex.wait`

`Thread.Futex.wait` (0.14.1, 0.15.2) was a hand model (STD-05, `Zig.threadFutexWaitC`): one
scheduler wait, no memory. Std's code (`Thread.Futex.LinuxImpl.wait`, translated since step D3)
first pushes a 16-byte `timespec` on the caller's stack (`allocStack 16 8`), also for a null
timeout, then calls `futex_4arg`. The Linux `Thread.Mutex.lock` reaches it from its slow path
at the lock place `spin` (`FutexImpl.lockSlow`).

`MutexImpl.lock_wp_resource` promises `lock` for every protocol `P` with `L.Fits K P U ok`.
`Fits` kept `U` over the lock's own steps (`stable`: an `L.Step` keeps the block count,
`LockWord.Step.bsize`), over stops (`atStop`) and over the caller's ticks (`kstep` with the
tick-only `FLock.PartTick`, decision 2026-11-24), but over no other step of the caller on its own
part. So `U₀ N` ("there are `N` blocks") met every obligation of `Fits` on `U` (below), and a
successful `allocStack` breaks it: under such a protocol `P.inv` fails after the push, so the
translated lock could not meet the contract. The hand row hid the push.

**Fixed** (maintainer decision 2026-12-21, option (A)): `Fits.pstep` keeps `U` over every framed
step of the caller on its own part (`FLock.PartStep`; a stack block's `allocStack`, stores, loads
and `free`, and the ticks). `U₀_step` below, the old tick proof stated with that obligation, no
longer elaborates: after a `PartStep` the memory is any framed step's, which may add a block
(`allocStack_breaks`). So the file fails to elaborate and the case prints `fixed`;
`StackStepCovered.lean` is the positive regression (every protocol with the lock keeps its
invariant over the push).
-/

open Zig Zig.Conc Zig.Conc.Proto Zig.Full

namespace AuditS6D3

variable {γ : Type} (L : FLock γ)

/-- A rest that pins the number of blocks. -/
def U₀ (N : Nat) : (ThreadId → γ) → Res → Mem → Prop := fun _ _ m => m.blocks.size = N

/-- `Fits.stable`: a step of the lock's code keeps the block count. -/
theorem U₀_stable (N : Nat) (G : ThreadId → γ) (rX : Res) (m m' : Mem) (t : ThreadId)
    (p : LPh) (h : Res) (hs : L.Step t m m') (hU : U₀ N G rX m) :
    U₀ N (upd G t (L.set (G t) p h)) rX m' := by
  unfold U₀ at *; rw [hs.bsize]; exact hU

/-- `Fits.atStop`: a stop changes only the current thread. -/
theorem U₀_atStop (N : Nat) (G : ThreadId → γ) (rX : Res) (m : Mem) (t : ThreadId)
    (hU : U₀ N G rX m) : U₀ N G rX { m with current := t } := hU

/-- `Fits.pstep` at a caller's step on its own part (`FLock.PartStep`), with the old tick proof:
it no longer elaborates, since the step's memory is not the ticked one. -/
theorem U₀_step (N : Nat) (t : ThreadId) (G G' : ThreadId → γ) (rX : Res) (m m' : Mem)
    (hs : L.PartStep t G rX m G' m') (hU : U₀ N G rX m) :
    ∃ rX', Res.Sim rX' rX ∧ U₀ N G' rX' m' := by
  obtain ⟨-, -, -, -, _, -, -, rfl, -⟩ := hs
  exact ⟨rX, .refl _, hU⟩

/-- **The translated wait's stack push breaks `U₀`**: a successful `allocStack 16 8` adds a
block. -/
theorem allocStack_breaks (N : Nat) {G G' : ThreadId → γ} {rX rX' : Res} {m m' : Mem} {q : Ptr}
    (hr : ((allocStack 16 8).run m).run = some (.ok (q, m'))) (hU : U₀ N G rX m) :
    ¬ U₀ N G' rX' m' := by
  unfold U₀ at *
  have := (allocStack_runFacts hr).2.1
  omega

/-- The push succeeds on the empty memory (no stack budget): the scenario is not vacuous. -/
theorem allocStack_ok : ∃ q m', ((allocStack 16 8).run ({} : Mem)).run = some (.ok (q, m')) :=
  ⟨_, _, rfl⟩

end AuditS6D3
