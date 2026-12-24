import ZigLean.Sep.Os.OsFutexTimed
import ZigLean.Os.Clock

/-!
# Reading a clock (premise OSK-01)

`Os.readClock env k` in the full-state logic, over the clock component of the environment
(`clockOwn n`: `n` clock reads have run; `ZigLean/Sep/Core/Ghost.lean`, `docs/sep-full-state.md`
§Environment fragments): the next read gives `env.clock k n`, and `clockOwn n` becomes
`clockOwn (n + 1)`. It is the clock component's own step (`Holds.putEnv` with `k := .clock`), as a host
request is the host's (`ZigLean/Sep/Os/EnvHost.lean`), and local to the thread that holds the component.

`clock_gettime` of Linux and macOS (`Linux.clock_gettime`, `Darwin.clock_gettime`) is a stop and then
that read into an owned `timespec`: a contract (`CTriple`) of the thread that holds `clockOwn n`. So
only that thread reads the clock. The rules say which value a read gives, for every environment, and
nothing about its size or its order: a caller that needs either takes it as a hypothesis on `env`.
-/

namespace Zig

open FAssn Conc Os

/-- The `timespec` seconds of a reading in nanoseconds. Opaque, like `nsecOf`: a proof that computes with
a reading unfolds them, and no other step reduces their literal. -/
@[irreducible] def Os.secOf (v : Nat) : BitVec 64 := BitVec.ofNat 64 (v / 1000000000)

/-- The `timespec` nanoseconds of a reading. -/
@[irreducible] def Os.nsecOf (v : Nat) : BitVec 64 := BitVec.ofNat 64 (v % 1000000000)

/-- A clock read's run: the value, the count, and the thread leaves the SC order. -/
theorem Os.readClock_run (env : Os.Env) (k : Clock) (m : Mem) :
    (Os.readClock env k).run m = pure (env.clock k m.os.clockReads,
      (m.putEnv .clock (m.os.clockReads + 1)).leaveSc true) := rfl

/-- **The next read of clock `k`**: `env.clock k n`. -/
@[fsym] theorem FTotalTriple.readClock {env : Os.Env} {k : Clock} {n : Nat} :
    FTotalTriple (clockOwn n) (Os.readClock env k)
      (fun v => ⟪v = env.clock k n⟫ ⋆ clockOwn (n + 1)) :=
  of_run fun m r rF hh hp hs => by
    have hn : m.os.clockReads = n := hh.env (k := .clock) (sep_emp.mpr hp)
    obtain ⟨r₂, hb₂, rfl⟩ := envOwn_sep_elim (sep_emp.mpr hp)
    refine ⟨_, _, _, by rw [Os.readClock_run, hn],
      (hh.putEnv (k := .clock) (n + 1)).leaveSc true,
      sep_lift.mpr ⟨rfl, sep_emp.mp (envOwn_sep_intro hb₂)⟩, (hs.putEnv .clock (n + 1)).leaveSc true⟩

/-- **A clock read is local** to the thread that holds the clock component: no other thread's resource
names the count. -/
@[fsym_provider] theorem ThreadLocal.readClock {P : FAssn} {env : Os.Env} {k : Clock} {n : Nat}
    (hw : Within (clockOwn n) P) : ThreadLocal P (Os.readClock env k) := by
  intro m r rF hh hp hc ho
  obtain ⟨R, hr⟩ := hw r hp
  have hn : m.os.clockReads = n := hh.env (k := .clock) hr
  refine ⟨rfl, fun v m' e => ?_⟩
  rw [Os.readClock_run] at e
  cases e
  exact ⟨.of_same (fun _ h => h) (hsc := fun u hu => Mem.onSc_scOffIf rfl u hu), fun _ _ _ hl hn => absurd hn hl⟩

/-- **A clock read into an owned `timespec`** in a stack block (`Os.clockRead`): a stop, then the read
and its two stores. -/
theorem CTriple.clockRead {Tgt : Type} {env : Os.Env} {k : Clock} {n A : Nat} {tp : Ptr} {b : BlockId}
    {bs : Array Byte} (hb : tp.block = some b) (h0 : tp.off = 0) (hA : A % 8 = 0)
    (hbs : bs.size = 16) :
    CTriple (clockOwn n ⋆ (up (bytesAt tp A 16 .stack bs) ⋆ bext b 16 .stack))
      (Os.clockRead env k tp : ConcM Tgt Unit)
      (fun _ => clockOwn (n + 1) ⋆ (up (bytesAt tp A 16 .stack
        (timespecBytes (secOf (env.clock k n)) (nsecOf (env.clock k n)))) ⋆ bext b 16 .stack)) := by
  have hw : ∀ x y, writeBytes (writeBytes bs 0 (Enc.encode (x : BitVec 64))) 8
      (Enc.encode (y : BitVec 64)) = timespecBytes x y := timespecBytes_all hbs
  have hs : ∀ v : BitVec 64, (Enc.encode v).size = 8 := fun v => LawfulEnc.size_encode v
  unfold Os.clockRead Os.writeTimespec
  refine CTriple.sync_bind (op := .yield) rfl fun _ => CTriple.liftMem ?_
  rw [← hw, secOf, nsecOf]
  fsym

/-- **`os.linux.clock_gettime(clk, tp)`** (OSK-01): `0`, with the next read of the clock `k` in `tp`. -/
theorem CTriple.linux_clock_gettime {Tgt : Type} {env : Os.Env} {clk : BitVec 32} {k : Clock}
    {n A : Nat} {tp : Ptr} {b : BlockId} {bs : Array Byte} (hk : Linux.clockOf clk = some k)
    (hb : tp.block = some b) (h0 : tp.off = 0) (hA : A % 8 = 0) (hbs : bs.size = 16) :
    CTriple (clockOwn n ⋆ (up (bytesAt tp A 16 .stack bs) ⋆ bext b 16 .stack))
      (Linux.clock_gettime env clk tp : ConcM Tgt (BitVec 64))
      (fun v => ⟪v = 0⟫ ⋆ (clockOwn (n + 1) ⋆ (up (bytesAt tp A 16 .stack
        (timespecBytes (secOf (env.clock k n)) (nsecOf (env.clock k n)))) ⋆ bext b 16 .stack))) := by
  unfold Linux.clock_gettime
  rw [hk]
  exact (CTriple.clockRead hb h0 hA hbs).bind fun _ => .ret' _ fun _ h => sep_lift.mpr ⟨rfl, h⟩

/-- **macOS's `clock_gettime(clk, tp)`** (OSK-01): `0`, with the next read of the clock `k` in `tp`. -/
theorem CTriple.darwin_clock_gettime {Tgt : Type} {env : Os.Env} {clk : BitVec 32} {k : Clock}
    {n A : Nat} {tp : Ptr} {b : BlockId} {bs : Array Byte} (hk : Darwin.clockOf clk = some k)
    (hb : tp.block = some b) (h0 : tp.off = 0) (hA : A % 8 = 0) (hbs : bs.size = 16) :
    CTriple (clockOwn n ⋆ (up (bytesAt tp A 16 .stack bs) ⋆ bext b 16 .stack))
      (Darwin.clock_gettime env clk tp : ConcM Tgt (BitVec 32))
      (fun v => ⟪v = 0⟫ ⋆ (clockOwn (n + 1) ⋆ (up (bytesAt tp A 16 .stack
        (timespecBytes (secOf (env.clock k n)) (nsecOf (env.clock k n)))) ⋆ bext b 16 .stack))) := by
  unfold Darwin.clock_gettime
  rw [hk]
  exact (CTriple.clockRead hb h0 hA hbs).bind fun _ => .ret' _ fun _ h => sep_lift.mpr ⟨rfl, h⟩

end Zig
