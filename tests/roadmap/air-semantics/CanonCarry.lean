import Air2Lean.Air.Normalize
import Air2Lean.CanonCertificate
import Air2Lean.CarryPlan
import Air2Lean.SemCarry

/-!
The boundaries of the theorem about the values that are carried as bytes (`Air2Lean/CarryTheorem.lean`, V02,
`Sem.carryProgram`).

Kernel-checked, for every program and oracle:

* `defined_alike`, `defined_value`: `fn f(p: *const S) u8 { return p.*.a; }`, `S = struct { a: u8, b: u8 }`, with the
  `S` carried as bytes. The theorem holds of it, and where `b` is defined the run before the pass returns, so the
  theorem gives the value after it: it is not vacuous.
* `undef_not_ub`: the same with an undefined `b` is in none of the relations `=`, `⊑` and `≼`. The load is
  `.unspecified` before the pass and a value after it.
* `float_not_defined`: with a field `a: f32` the relation of the theorem is false too. A constant NaN in memory has its
  exact bits; the load of the struct gives a value, and the run before the pass returns it. The bytes of a NaN that a
  value holds have undefined bits, so the read of `a` after the pass is `.unspecified`. `Retype.step` has no such type.
* `local_not_defined`, `local_runs`: `var s: S = p.*; return s;` with a register local. Its value is no value in bytes, so the pass
  makes it a stack block. The run after then leaves another memory, and has a stack overflow where the budget has no
  room for the block. `Retype.step` keeps the class of every local.

`main` (`lean --run`) binds the output of `Sem.carryProgram` for the first function to `Retype.step`, and checks that
each other one has no step, with its reason.
-/

namespace CanonCarry

open Air2Lean Air2Lean.Sem

/-- `0`: `T`; `1`: `u8`; `2`: `S`; `3`: `*const S`; `4`: `noreturn`. `size`: that of `T`. -/
def types (t : Ty) : Array Ty :=
  #[t, .int false 8, .struct "S" "auto" #[("a", 0), ("b", 1)], .ptr "one" true 2, .noreturn, .ptr "one" false 2]

def layouts (size : Nat) : Array Layout :=
  let ptr : Layout := { size := some 8, align := some 8, ptrAlign := some size }
  #[{ size := some size, align := some size }, { size := some 1, align := some 1 },
    { size := some (2 * size), align := some size, offsets := #[0, size] }, ptr, {}, ptr]

def fn (t : Ty) (size : Nat) (ret : TyId) (raw : RawValues) (body : Array Inst) : Func :=
  { dialect := .ofVersion .v0_17_1, name := "carry.f", params := #[3], ret, raw, body, types := types t,
    layouts := layouts size, globals := #[] }

/-- `return p.*.a;`, with the loaded value of the type `load`. -/
def read (t : Ty) (size : Nat) (load : TyId) : Func :=
  fn t size 0 { insts := #[1] } #[⟨0, 3, .arg 0⟩, ⟨1, load, .load (.inst 0)⟩, ⟨2, 0, .structFieldVal (.inst 1) 0⟩,
    ⟨3, 4, .ret (.inst 2)⟩]

/-- `var s: S = p.*; return s.a;`. `block`: a cast makes the local a stack block, as the pass does. -/
def viaLocal (load : TyId) (block : Bool) : Func :=
  fn (.int false 8) 1 0 { insts := #[1, 4], locals := #[2] } <| match block with
    | true => #[⟨0, 3, .arg 0⟩, ⟨2, 5, .alloc⟩, ⟨7, 5, .bitcast false (.inst 2)⟩, ⟨1, load, .load (.inst 0)⟩,
      ⟨3, 4, .store (.inst 2) (.inst 1)⟩, ⟨4, load, .load (.inst 2)⟩, ⟨5, 0, .structFieldVal (.inst 4) 0⟩,
      ⟨6, 4, .ret (.inst 5)⟩]
    | false => #[⟨0, 3, .arg 0⟩, ⟨2, 5, .alloc⟩, ⟨1, load, .load (.inst 0)⟩, ⟨3, 4, .store (.inst 2) (.inst 1)⟩,
      ⟨4, load, .load (.inst 2)⟩, ⟨5, 0, .structFieldVal (.inst 4) 0⟩, ⟨6, 4, .ret (.inst 5)⟩]

/-- `S` carried as bytes (`carriedId`): 6 types. -/
def bytesOfS : TyId := 9

def u8 : Ty := .int false 8

/-- One block at address 4096. -/
def mem (bytes : Array Zig.Byte) (budget : Option Nat := none) : Zig.Mem :=
  { blocks := #[{ bytes, align := 4, kind := .heap, live := true, addr := 4096 }], stacks := #[{ budget }] }

def arg : Value := .ptr ⟨some 0, 0⟩

/-- What a run does on the memory `m`: stuck (`none`), an error, or a value (`some none`). -/
def outcome {α : Type} (x : Zig.MemM α) (m : Zig.Mem) : Option (Option Zig.Error) :=
  match (x.run m).run with
  | none => none
  | some (.error e) => some (some e)
  | some (.ok _) => some none

/-- The number of blocks in the memory after a run that returns. -/
def blocksAfter {α : Type} (x : Zig.MemM α) (m : Zig.Mem) : Option Nat :=
  match (x.run m).run with
  | some (.ok (_, m)) => some m.blocks.size
  | _ => none

/-- `x` returns the `u8` 7 on `m`. -/
def gives7 (x : Zig.MemM Value) (m : Zig.Mem) : Bool :=
  match (x.run m).run with
  | some (.ok (.int false 8 v, _)) => v == 7
  | _ => false

theorem outcome_ub {α : Type} {x y : Zig.MemM α} (h : UbM x y) (m : Zig.Mem) :
    outcome x m = none ∨ outcome x m = some (some .illegal) ∨ outcome x m = outcome y m := by
  rcases ubM_memM.mp h m with h | h | h
  · exact .inl (by simp only [outcome, h])
  · exact .inr (.inl (by simp only [outcome, h]))
  · exact .inr (.inr (by simp only [outcome, h]))

theorem outcome_def {α β : Type} {R : α → β → Prop} {x : Zig.MemM α} {y : Zig.MemM β} (h : DefM R x y) (m : Zig.Mem) :
    outcome x m = none ∨ outcome x m = some (some .illegal) ∨ outcome x m = some (some .unspecified) ∨
      outcome x m = outcome y m := by
  have h := h m
  unfold DefR at h
  simp only [outcome]
  generalize (x.run m).run = r at h
  generalize (y.run m).run = r' at h
  cases h <;> simp

theorem blocks_def {α β : Type} {R : α → β → Prop} {x : Zig.MemM α} {y : Zig.MemM β} (h : DefM R x y) {m : Zig.Mem}
    {n : Nat} (hx : blocksAfter x m = some n) : blocksAfter y m = some n := by
  have h := h m
  unfold DefR at h
  simp only [blocksAfter] at hx ⊢
  generalize (x.run m).run = r at h hx
  generalize (y.run m).run = r' at h
  cases h with
  | value h => simp only [← h.2]; exact hx
  | _ => cases hx

section Runs
variable (prog : Prog) (o : Oracle)

/-- The memory of an `S` with an undefined field `b`. -/
def undefMem : Zig.Mem := mem #[.int 7, .undef]

/-- The memory of an `S` without an undefined part. -/
def definedMem : Zig.Mem := mem #[.int 7, .int 1]

/-- A NaN of `f32` with its exact bits, then a `u8` and padding. -/
def nanMem : Zig.Mem := mem #[.int 0, .int 0, .int 0xc0, .int 0x7f, .int 1, .undef, .undef, .undef]

set_option maxHeartbeats 1000000 in
/-- The runs of the functions before (`load` is `2`) and after the pass (`bytesOfS`), evaluated. -/
theorem runs :
    gives7 (execFunc prog o (read u8 1 2) [arg]) definedMem = true ∧
    outcome (execFunc prog o (read u8 1 2) [arg]) undefMem = some (some .unspecified) ∧
    outcome (execFunc prog o (read u8 1 bytesOfS) [arg]) undefMem = some none ∧
    outcome (execFunc prog o (read (.float 32) 4 2) [arg]) nanMem = some none ∧
    outcome (execFunc prog o (read (.float 32) 4 bytesOfS) [arg]) nanMem = some (some .unspecified) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    cases ht : prog.entryTicked "carry.f" <;> cases hf : prog.framed "carry.f" <;>
    simp only [outcome, gives7, execFunc, read, fn, types, layouts, argsOk, bytesOfS, u8, arg, ht,
      hf, air_sem] <;> decide +kernel

/-! ## The theorem holds, and says something -/

def plan : Retype.Plan := Retype.planOf [] (read u8 1 2)

theorem read_step : Retype.step plan (read u8 1 2) { insts := #[1] } = some (read u8 1 bytesOfS) := by cbv

theorem plan_me : plan.me = ⟨[none], none⟩ := by cbv

theorem defined_alike (v : Value) :
    DefM (HeldAs none) (execFunc prog o (read u8 1 2) [v]) (execFunc prog o (read u8 1 bytesOfS) [v]) := by
  have h := Retype.execFunc_step (p := prog) (q := prog) (o := o) (o' := o) (vs := [v]) (ws := [v]) read_step rfl
    (fun _ _ => .refl _) (by rw [plan_me]; exact .cons rfl .nil)
  rwa [plan_me] at h

/-- The value that the theorem gives after the pass. -/
theorem defined_value : gives7 (execFunc prog o (read u8 1 bytesOfS) [arg]) definedMem = true := by
  have h := defined_alike prog o arg definedMem
  have hb := (runs prog o).1
  unfold DefR at h
  simp only [gives7] at hb ⊢
  generalize ((execFunc prog o (read u8 1 2) [arg]).run definedMem).run = r at h hb
  generalize ((execFunc prog o (read u8 1 bytesOfS) [arg]).run definedMem).run = r' at h
  cases h with
  | @value a b h =>
    obtain ⟨a, _⟩ := a
    obtain ⟨b, _⟩ := b
    obtain ⟨h, h'⟩ := h
    simp only [HeldAs] at h h'
    subst h h'
    exact hb
  | _ => cases hb

/-! ## Why the relation is no stronger, and has these conditions -/

theorem undef_not_ub : ¬ UbM (execFunc prog o (read u8 1 2) [arg]) (execFunc prog o (read u8 1 bytesOfS) [arg]) := by
  intro h
  obtain ⟨-, hb, ha, -⟩ := runs prog o
  rcases outcome_ub h undefMem with h | h | h <;> rw [hb] at h
  · cases h
  · cases h
  · rw [ha] at h; cases h

theorem float_not_defined (R : Value → Value → Prop) :
    ¬ DefM R (execFunc prog o (read (.float 32) 4 2) [arg]) (execFunc prog o (read (.float 32) 4 bytesOfS) [arg]) := by
  intro h
  obtain ⟨-, -, -, hb, ha⟩ := runs prog o
  rcases outcome_def h nanMem with h | h | h | h <;> rw [hb] at h
  · cases h
  · cases h
  · cases h
  · rw [ha] at h; cases h

set_option maxHeartbeats 1000000 in
/-- The runs of the function with a local, evaluated. The last two are on a stack without room for the block
(`framed`: a recursive function overflows such a stack in both). -/
theorem local_runs :
    blocksAfter (execFunc prog o (viaLocal 2 false) [arg]) definedMem = some 1 ∧
    blocksAfter (execFunc prog o (viaLocal bytesOfS true) [arg]) definedMem = some 2 ∧
    (prog.framed "carry.f" = false →
      outcome (execFunc prog o (viaLocal 2 false) [arg]) (mem #[.int 7, .int 1] (some 0)) = some none) ∧
    (prog.framed "carry.f" = false →
      outcome (execFunc prog o (viaLocal bytesOfS true) [arg]) (mem #[.int 7, .int 1] (some 0)) =
        some (some .stackOverflow)) := by
  refine ⟨?_, ?_, fun h => ?_, fun h => ?_⟩ <;>
    cases ht : prog.entryTicked "carry.f" <;> cases hf : prog.framed "carry.f" <;>
    first
      | (rw [hf] at h; cases h; done)
      | (simp only [outcome, blocksAfter, execFunc, viaLocal, fn, types, layouts, argsOk, bytesOfS, arg, ht, hf,
          air_sem]; first | decide +kernel | cbv)

theorem local_not_defined (R : Value → Value → Prop) :
    ¬ DefM R (execFunc prog o (viaLocal 2 false) [arg]) (execFunc prog o (viaLocal bytesOfS true) [arg]) := by
  intro h
  obtain ⟨hb, ha, -⟩ := local_runs prog o
  rw [blocks_def h hb] at ha
  cases ha

end Runs

/-- The program of one function, after the pass, and the reason that it has no step (`none`: it has one). -/
def bound (f : Func) : Option String :=
  let p := carryProgram ⟨#[f], #[]⟩ (closed := false)
  let plan := Retype.planOf [(f.name, Retype.sigOf f)] f
  match p.funcs[0]? with
  | some g => if (Retype.step plan f g.raw).any (CanonCertificate.sameFunction · g) then none else some (Retype.reason plan f)
  | none => some "no function"

/-- The function after the pass, alone in its program, is `g`. -/
def gives (f g : Func) : Bool :=
  let p := carryProgram ⟨#[f], #[]⟩ (closed := false)
  p.funcs.size == 1 && p.funcs.all (CanonCertificate.sameFunction · g)

def main : IO UInt32 := do
  let checks : List (String × Bool) := [
    ("carry.read", bound (read u8 1 2) == none),
    ("carry.read.after", gives (read u8 1 2) (read u8 1 bytesOfS)),
    ("carry.float", bound (read (.float 32) 4 2) == some "bytes of a type that `Sem.shape?` does not have"),
    ("carry.local", bound (viaLocal 2 false) == some "a register local or read-only copy of bytes, a stack block after the pass"),
    ("carry.local.after",
      gives (viaLocal 2 false) (viaLocal bytesOfS true))]
  for (name, ok) in checks do IO.println s!"check {if ok then "ok" else "FAILED"} {name}"
  return if checks.all (·.2) then 0 else 1

end CanonCarry

def main : IO UInt32 := CanonCarry.main
