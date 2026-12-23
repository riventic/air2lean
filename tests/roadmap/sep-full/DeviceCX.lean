import ZigLean.Sep.Mem.Ops
import ZigLean.Mem.Device

/-!
# The device state as a ghost component: regressions (`docs/sep-full-state.md` §Environment fragments)

Until 2026-11-25 `Holds` did not read `Mem.dev`: a memory whose device oracles answer nothing held
the same resources as any other, so every `FTriple` of a device read had a precondition that no
memory satisfies (engine-ledger row `device-read-rules`). Since the maintainer decision of
2026-11-25 the device state is an exclusive ghost component (`devOwn`, `MemAuth.env`; since
2026-12-17 one instance of the environment-fragment family, `envOwn .dev`):

1. `vload_no_triple`, `vasm_no_triple`: **a device read has no triple without `devOwn`**. A
   resource and a frame that hold no device fragment are held as well by the memory whose oracles
   answer nothing (`holds_silent`), where the read throws `.unspecified` or `.illegal`, which a
   triple forbids. So the device state must be owned, exactly as before; what changed is that it
   now can be.
2. `vload_run_of_devOwn`: **`devOwn D` fixes the read**: the memory's device state is `D`
   (`Holds.env`), so the read answers what `D`'s oracle answers for `D`'s trace.
3. `vload_step_holds`: **the read's step keeps `Holds`**: the memory after the read (one more
   event) holds the resource with `devOwn` of the longer trace (`Holds.putEnv`), with the same
   frame. Together with 2 this is the memory side of the `vload` rule.
4. `devOwn_twice`: two `devOwn` are never held together (`Holds.envOwn_excl`).

Kernel-checked; the expected axioms are `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Zig.DeviceCX

open Zig Zig.FAssn

/-- The device state of `m` with oracles that answer nothing (same trace). -/
def silentDev (m : Mem) : DevState :=
  { m.dev with oracle := fun _ _ _ => none, asmOracle := fun _ _ _ _ => none }

/-- `m` with a device whose oracles answer nothing. -/
def silent (m : Mem) : Mem := { m with dev := silentDev m }

/-- **Without device fragments `Holds` does not read the device state.** -/
theorem holds_silent {m : Mem} {r rF : Res} (hh : Holds m r rF)
    (h0 : ∀ D : DevState, (r.gh.add rF.gh).env ⟨.dev, D⟩ = 0) : Holds (silent m) r rF :=
  hh.envChange (g' := r.gh) .dev (silentDev m) rfl (hh.ghost.2.2.2.putEnv_free .dev (silentDev m) h0)

theorem fseq_silent {m : Mem} (hs : m.FSeq) : (silent m).FSeq := ⟨⟨hs.1.single⟩, hs.2.1, hs.2.2⟩

theorem vload_silent (d : Device) (bits align : Nat) (p : Ptr) (m : Mem) :
    ∃ e, e ≠ Error.stackOverflow ∧
      ((vload d bits align p).run (silent m)).run = some (.error e) := by
  unfold vload
  simp only [StateT.run]
  split
  · exact ⟨_, by decide, rfl⟩
  · split
    · exact ⟨_, by decide, rfl⟩
    · split
      · exact ⟨_, by decide, rfl⟩
      · exact ⟨_, by decide, rfl⟩

theorem vasm_silent (d : Device) (t : String) (ins : List Nat) (bits : Nat) (m : Mem) :
    ∃ e, e ≠ Error.stackOverflow ∧ ((vasm d t ins bits).run (silent m)).run = some (.error e) := by
  unfold vasm
  simp only [StateT.run]
  split
  · exact ⟨_, by decide, rfl⟩
  · exact ⟨_, by decide, rfl⟩

/-- **No triple of a device read from a resource without `devOwn`.** -/
theorem vload_no_triple {d : Device} {bits align : Nat} {p : Ptr} {P : FAssn}
    {Q : BitVec bits → FAssn} (ht : FTriple P (vload d bits align p) Q)
    {m : Mem} {r rF : Res} (hh : Holds m r rF) (hp : P r) (hs : m.FSeq)
    (h0 : ∀ D : DevState, (r.gh.add rF.gh).env ⟨.dev, D⟩ = 0) : False := by
  have h := ht (silent m) r rF (holds_silent hh h0) hp (fseq_silent hs)
  obtain ⟨e, he, hr⟩ := vload_silent d bits align p m
  rw [hr] at h
  exact he h

theorem vasm_no_triple {d : Device} {t : String} {ins : List Nat} {bits : Nat} {P : FAssn}
    {Q : BitVec bits → FAssn} (ht : FTriple P (vasm d t ins bits) Q)
    {m : Mem} {r rF : Res} (hh : Holds m r rF) (hp : P r) (hs : m.FSeq)
    (h0 : ∀ D : DevState, (r.gh.add rF.gh).env ⟨.dev, D⟩ = 0) : False := by
  have h := ht (silent m) r rF (holds_silent hh h0) hp (fseq_silent hs)
  obtain ⟨e, he, hr⟩ := vasm_silent d t ins bits m
  rw [hr] at h
  exact he h

/-- **`devOwn D` fixes the read**: it answers what `D`'s oracle answers for `D`'s trace. -/
theorem vload_run_of_devOwn {d : Device} {bits align addr : Nat} {p : Ptr} {D : DevState}
    {R : FAssn} {v : BitVec bits} {m : Mem} {r rF : Res} (hh : Holds m r rF)
    (hr : (devOwn D ⋆ R) r) (hp : devAddr? p = some addr) (hal : addr % align = 0)
    (hrd : d.readable addr bits = true) (ho : D.oracle D.trace addr bits = some v) :
    (vload d bits align p).run m = pure (v, m.withEvent (.read addr bits v.toNat)) := by
  obtain rfl := hh.env hr
  exact vload_run hp hal hrd ho

/-- **The read's step keeps `Holds`**, with `devOwn` of the longer trace and the same frame. -/
theorem vload_step_holds {D : DevState} {addr bits : Nat} {v : BitVec bits} {m : Mem}
    {r rF : Res} (hh : Holds m ⟨r.heap, r.know, (Ghost.envAt .dev D).add r.gh⟩ rF) :
    Holds (m.withEvent (.read addr bits v.toNat))
      ⟨r.heap, r.know, (Ghost.envAt .dev { D with trace := D.trace ++ [.read addr bits v.toNat] }).add r.gh⟩
      rF := by
  obtain rfl := hh.env (envOwn_sep_intro (k := .dev) (R := fun x => x = r) rfl)
  exact (hh.putEnv (k := .dev)
    { m.env .dev with trace := (m.env .dev).trace ++ [.read addr bits v.toNat] }).leaveSc true

/-- **Two `devOwn` are never held together.** -/
theorem devOwn_twice {m : Mem} {r rF : Res} {D D' : DevState} (hh : Holds m r rF)
    (h : (devOwn D ⋆ devOwn D' ⋆ emp) r) : False :=
  hh.envOwn_excl h

end Zig.DeviceCX

#print axioms Zig.DeviceCX.vload_no_triple
#print axioms Zig.DeviceCX.vasm_no_triple
#print axioms Zig.DeviceCX.vload_run_of_devOwn
#print axioms Zig.DeviceCX.vload_step_holds
#print axioms Zig.DeviceCX.devOwn_twice
