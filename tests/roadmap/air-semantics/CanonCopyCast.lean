import Air2Lean.CanonCertificate
import Air2Lean.Air.Normalize

/-!
A copy read through a cast to a stricter alignment is not its value (V02,
docs/architecture-audit/2026-12-24-canon-copy-cast.md).

`castBefore` stores the parameter to an `alloc` of alignment 1, casts the address to
`*align(2) const u8` and loads through the cast. Kernel-checked, for every program in which `canon.f`
is any function and every call oracle:

* `cast_before`: with the `alloc` at an odd address it is `.illegal`, at the cast (`Zig.checkAlign`).
* `cast_after`: the function that returns the parameter has its value.
* `cast_not_refined`: so forwarding the copy is no refinement in `⊑`, and no equality.

`Raw.forwardReadOnlyCopies` did forward it. `main` (`lean --run`) checks that `castBefore` is what the
raw function decodes to and that the rewrite now leaves that function alone.
-/

namespace CanonCopyCast

open Air2Lean Air2Lean.Sem

def tU8 : TyId := 0
def tVoid : TyId := 1
def tNoret : TyId := 2
def tPtr : TyId := 3
/-- `*align(2) const u8`. -/
def tAligned : TyId := 4

def types : Array Ty :=
  #[.int false 8, .void, .noreturn, .ptr "one" false 0, .ptr "one" true 0]

def ptrLayout : Layout := { size := some 8, align := some 8, ptrAlign := some 1 }

def layouts : Array Layout := #[
  { size := some 1, align := some 1 }, { size := some 0, align := some 1 }, {}, ptrLayout,
  { ptrLayout with ptrAlign := some 2 }]

def profile : BuildProfile :=
  { name := "abi64-le-v1", schema := 12, zigVersion := ZigVersion.v0_16_0.toString }

def fn (body : Array Inst) : Func :=
  { dialect := .ofVersion .v0_16_0, name := "canon.f", params := #[0], ret := 0, body, types, layouts,
    globals := #[], libmKey := profile.libmKey }

def castBefore : Func :=
  fn #[⟨0, 0, .arg 0⟩, ⟨1, 3, .alloc⟩, ⟨2, 1, .store (.inst 1) (.inst 0)⟩,
    ⟨3, 4, .bitcast false (.inst 1)⟩, ⟨4, 0, .load (.inst 3)⟩, ⟨5, 2, .ret (.inst 4)⟩]

/-- `castBefore` with the copy forwarded. -/
def castAfter : Func := fn #[⟨0, 0, .arg 0⟩, ⟨5, 2, .ret (.inst 0)⟩]

def args : List Value := [.int false 8 7]

/-- An empty memory that places the first block at an odd address. -/
def mem : Zig.Mem := { blocks := #[], place := { propose := fun _ => some 65537 } }

/-- What `x` does on the memory `m`: stuck (`none`), an error, or its value. -/
def outcome (x : Zig.MemM Value) (m : Zig.Mem) : Option (Except Zig.Error Value) :=
  match (x.run m).run with
  | none => none
  | some (.error e) => some (.error e)
  | some (.ok (v, _)) => some (.ok v)

theorem cast_before (prog : Prog) (o : Oracle) :
    outcome (execFunc prog o castBefore args) mem = some (.error .illegal) := by
  cases ht : prog.entryTicked "canon.f" <;> cases hf : prog.framed "canon.f" <;>
    simp only [outcome, execFunc, castBefore, args, fn, types, layouts, ptrLayout, argsOk, ht, hf, air_sem,
      decide_true, decide_false, Bool.not_true, Bool.not_false, Nat.zero_add, Nat.add_zero, beq_self_eq_true] <;>
    decide +kernel

theorem cast_after (prog : Prog) (o : Oracle) :
    outcome (execFunc prog o castAfter args) mem = some (.ok (.int false 8 7)) := by
  cases ht : prog.entryTicked "canon.f" <;> cases hf : prog.framed "canon.f" <;>
    simp only [outcome, execFunc, castAfter, args, fn, types, layouts, ptrLayout, argsOk, ht, hf, air_sem] <;>
    decide +kernel

open Lean.Order in
/-- Forwarding the copy is no refinement: the illegal cast is gone. -/
theorem cast_not_refined (prog : Prog) (o : Oracle) :
    ¬ (execFunc prog o castBefore args ⊑ execFunc prog o castAfter args) := by
  intro h
  have hb := cast_before prog o
  have ha := cast_after prog o
  have hle : (execFunc prog o castBefore args).run mem ⊑ (execFunc prog o castAfter args).run mem := h mem
  have heq := Result.eq_of_le hle fun hs => by simp only [outcome, hs] at hb; cases hb
  simp only [outcome, heq] at hb
  simp only [outcome] at ha
  rw [ha] at hb
  cases hb

/-! ## The rewrite's own input -/

open Air2Lean.Raw

def inst (id : InstId) (tag : String) (ty : TyId) (args : Array Val := #[]) : RawInst :=
  { id, tag, ty := some ty, args, body := #[], thenBody := #[], elseBody := #[], cases := #[],
    target := none, param := none, callee := none, index := none, name := none, line := none,
    order := none, rmwOp := none, successOrder := none, failureOrder := none, op := none,
    mask := #[], asm := none, unsupported := false }

def raw : RawFunc :=
  { schema := 12, version? := some .v0_16_0, profile, name := "canon.f", params := #[0], ret := 0,
    body := #[{ inst 0 "arg" 0 with param := some 0 }, inst 1 "alloc" 3,
      inst 2 "store" 1 #[.inst 1, .inst 0], inst 3 "bitcast" 4 #[.inst 1], inst 4 "load" 0 #[.inst 3],
      inst 5 "ret" 2 #[.inst 4]],
    types, layouts, globals := #[] }

end CanonCopyCast

open Air2Lean CanonCopyCast

def main : IO Unit := do
  let decoded ← IO.ofExcept (normalizeCanonical raw)
  unless CanonCertificate.sameFunction castBefore decoded do
    throw (IO.userError "canon copy cast: the raw function decodes otherwise")
  unless Raw.forwardReadOnlyCopies raw == raw do
    throw (IO.userError "canon copy cast: a copy read at a stricter alignment is forwarded")
  IO.println "canon-copy-cast: a copy read at a stricter alignment stays"
