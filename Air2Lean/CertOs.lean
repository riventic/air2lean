import Air2Lean.CertPacked
import Air2Lean.SemModels

/-!
# Calls of the OS rows in certificates

A call that a row of the OS model binds (`Sem.osFn?`) runs a definition of `ZigLean/Os/` on both sides of a
certificate: the interpreter by `Sem.evalOs`, the generated code by the call that `FCtx.osCall` emits. So one rule
serves every row, over memory and in a concurrent function:

* `callValue_os`: the call is `evalOs` of its row;
* `osRun_pure`: on operands with the values `x`, a row is its definition at `x`, and the result's encoding.

After them the two sides have the same definition at the same operands, and nothing of it is unfolded: a changed
definition in `ZigLean/Os/` changes no certificate. What is left to state are the operands that the two sides read in
different ways: a flags operand goes through the bits of a value (`bits32`, `Cert.flagBits_via`), and the target's OS and
its futex ABI are facts of the function that the kernel evaluates (`Certificate.osFacts`).
-/

namespace Air2Lean.Sem

open Zig (ConcM MemM Result)

variable {M : Type → Type} {Tgt : Type}

/-- The row of a call on the OS model. Any other call has the one that has no meaning (`osReason`). -/
def osRow : Option BoundFn → OsFn
  | some (.os fn) => fn
  | _ => .cGetaffinity

/-- Has the row a meaning (`evalOs`)? Reducible, as `callsBack` is. -/
@[reducible] def osMeaning : OsFn → Bool
  | .cGetaffinity => false
  | _ => true

/-- A call of an OS row. `h` names the row for `simp`, as in `callValue_bound`. -/
theorem callValue_os [Monad M] [BodyMonad M Tgt] {c : Ctx M} {name : String} {fn : OsFn}
    (h : osRow (boundFn? c.func name) = fn) (hf : osMeaning fn = true) (env : Env) (worker : Option String)
    (args : Array Val) :
    (callValue c env name worker args : StateT Frame M Value) = evalOs c.func env fn args.toList := by
  unfold callValue
  cases h' : boundFn? c.func name with
  | none => rw [h'] at h; cases h; cases hf
  | some row =>
    rw [h'] at h
    cases row with
    | thread _ => cases h; cases hf
    | os fn' => cases h; rfl

theorem shared_memM {α : Type} (x : MemM α) : (BodyMonad.shared x : MemM α) = x := rfl
theorem shared_concM [SpawnTargets Tgt] {α : Type} (x : MemM α) :
    (BodyMonad.shared x : ConcM Tgt α) = ConcM.shared x := rfl

namespace Cert

open Lean.Order in
/-- **The rule of the OS rows**: on operands with the values `x`, the call runs the row's definition at `x`. -/
theorem osRun_pure [Monad M] [LawfulMonad M] [∀ α, CCPO (M α)] [MonoBind M] [MonadExceptOf Zig.Error M] [BodyMonad M Tgt]
    [LawfulBody M] {X α : Type} (enc : α → Value) (x : X) (step : X → M α) :
    (osRun enc (pure x) step : StateT Frame M Value) = StateT.lift (enc <$> step x) := by
  have h : (liftR (pure x) : StateT Frame M X) = pure x := by
    show StateT.lift (BodyMonad.mem (StateT.lift (pure x))) = _
    rw [show (StateT.lift (pure x : Result X) : MemM X) = pure x from rfl, LawfulBody.mem_pure]
    apply StateT.ext; intro s
    simp only [StateT.run_lift, StateT.run_pure, pure_bind]
  unfold osRun
  rw [h, pure_bind]

/-! ## Flags operands -/

/-- The 32 bits of a value with the dictionary `d?` (`bits32`), the value given by `r`. -/
def flagBits (d? : Option PackedDict) (r : Result Value) : Result (BitVec 32) :=
  match d? with
  | some d => if h : d.bits = 32 then do
      let x ← r
      if d.ok x then pure ((d.inst.toBits x).cast h) else stuck
    else stuck
  | none => stuck

theorem bits32_eq (f : Func) (env : Env) (v : Val) :
    bits32 f env v = flagBits ((operandTy env v).bind (packable? f)) (operand f env v) := by
  unfold bits32 flagBits
  cases (operandTy env v).bind (packable? f) with
  | none => rfl
  | some d =>
    dsimp only
    split
    · unfold packedOperand
      rw [bind_assoc]
      congr 1
      funext x
      split <;> rfl
    · rfl

/-- The bits of a value are those of the generated instance (`g`: as the generated code writes them). -/
theorem flagBits_via {E : Type} {d : PackedDict} {i : Zig.Packed E d.bits} {enc : E → Value} {dec : Value → E}
    (h : PackedVia d i enc) (h32 : d.bits = 32) {g : E → BitVec 32} (hg : ∀ a, (i.toBits a).cast h32 = g a) {w : Value}
    (hw : Encodes enc dec w) : flagBits (some d) (pure w) = pure (g (dec w)) := by
  have e : enc (dec w) = w := hw
  clear hw
  generalize dec w = a at e ⊢
  subst e
  rw [← hg]
  simp only [flagBits, h32, ↓reduceDIte, pure_bind, h.ok, ↓reduceIte, h.toBits]

/-- The bits of an operand with the known value `a`: of a constant. -/
theorem bits32_of {E : Type} {d : PackedDict} {i : Zig.Packed E d.bits} {enc : E → Value} {f : Func} {env : Env}
    {v : Val} {a : E} (h : PackedVia d i enc) (h32 : d.bits = 32) (g : E → BitVec 32)
    (hg : ∀ a, (i.toBits a).cast h32 = g a) (ht : (operandTy env v).bind (packable? f) = some d)
    (ho : operand f env v = pure (enc a)) : bits32 f env v = pure (g a) := by
  rw [bits32_eq, ho, ht, ← hg]
  simp only [flagBits, h32, ↓reduceDIte, pure_bind, h.ok, ↓reduceIte, h.toBits]

end Cert

attribute [air_sem] callValue_os osRow osMeaning evalOs shared_memM shared_concM Cert.osRun_pure Cert.bits32_eq
  Value.asSlice Value.asPtr

end Air2Lean.Sem
