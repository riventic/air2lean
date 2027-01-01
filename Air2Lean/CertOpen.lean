import Air2Lean.SemOpen
import Air2Lean.SemStruct

/-!
# Calls of the environment with every kind of value

An open type (docs/interfaces.md) has implementations outside the program, `Ext.call<i>` of the generated code. A value
of the Lean type of a parameter or of the result need not be one of the Zig type: `Zig.ErrName` has every name, where a
declared error set has some, and a generated union has values with an undefined payload. The interpreter's call
(`openCall`) is then stuck, and the generated code goes on. So two statements replace the one of `openCall_of_ext`, for
every implementation and with no assumption on it:

* `openCall_le`: the interpreter's call is below the generated one. The certificate's oracle answers an open type by the
  generated definition, as it answers a function of the program (`Sem.Answers`).
* `openCall_typed`: the interpreter's call *is* the generated one with a test of each result against the type of the
  calls. A stuck run satisfies the first statement trivially, this one not. Where every result passes the test, the
  certificate states the equation without it (`openCall_of_ext`).
-/

namespace Air2Lean.Sem

open Zig Lean.Order

variable {Tgt : Type} {p : Prog} [Environment Tgt p] {tn : String} {args : List Value}

/-- A call is below the environment's answer: a value of another type than the call's has no behaviour. -/
theorem openCall_le_ext : openCall Tgt p tn args ⊑ Environment.ext p tn args := by
  unfold openCall
  split
  · conv => rhs; rw [← bind_pure (Environment.ext p tn args)]
    refine MonoBind.bind_mono_right fun v => ?_
    unfold openValue
    split
    · split
      · exact rel_of_eq rfl
      · exact liftMem_stuck_le _
    · exact liftMem_stuck_le _
  · exact liftMem_stuck_le _

/-- The environment of a certificate is stuck at arguments of other types (`c`), else the generated definition `x`. -/
theorem openCall_le {c : Bool} {x : ConcM Tgt Value}
    (h : Environment.ext p tn args = if c = true then x else ConcM.liftMem (StateT.lift stuck)) :
    openCall Tgt p tn args ⊑ x := by
  refine PartialOrder.rel_trans openCall_le_ext ?_
  rw [h]
  split
  · exact PartialOrder.rel_refl
  · exact liftMem_stuck_le _

/-- **The equation of an open type** whose results the Lean type does not bound: a call is the environment's encoded
run, stuck where a result is no value of the type of the calls. -/
theorem openCall_typed {f : Func} {t : TyId} {α : Type} {enc : α → Value} {x : ConcM Tgt α} (h : p.isOpen tn = true)
    (ht : p.openRet? tn = some (f, t)) (hx : Environment.ext p tn args = enc <$> x) :
    openCall Tgt p tn args = x >>= fun a =>
      if valOkIn f (f.types.size + 1) t (enc a) = true then pure (enc a) else ConcM.liftMem (StateT.lift stuck) := by
  rw [openCall, ite_eq_left h, hx, map_eq_pure_bind, bind_assoc]
  refine bind_congr fun a => ?_
  simp only [pure_bind, openValue, ht]
  split <;> rfl

/-! The signature of an open type is a function of the program with other parameters and another result
(`air_air2lean_open_<i>`). The certificate proves by its laws (`Typed`) that the encoded arguments and results are
values of their types. -/

theorem packedOf_sig (f : Func) (name : String) (params : Array TyId) (ret : TyId) :
    ∀ k t, packedOf { f with name, params, ret } k t = packedOf f k t
  | 0, _ => rfl
  | k + 1, t => by
    have ih : packedOf { f with name, params, ret } k = packedOf f k := funext (packedOf_sig f name params ret k)
    unfold packedOf
    rw [ih]
    rfl

/-- The signature of a function has no part in its values' types. -/
theorem valOkIn_sig (f : Func) (name : String) (params : Array TyId) (ret : TyId) :
    ∀ n t v, valOkIn { f with name, params, ret } n t v = valOkIn f n t v
  | 0, _, _ => rfl
  | n + 1, t, v => by
    have ih : valOkIn { f with name, params, ret } n = valOkIn f n :=
      funext fun t => funext fun v => valOkIn_sig f name params ret n t v
    have hp : packedStruct? { f with name, params, ret } = packedStruct? f := funext fun t => by
      unfold packedStruct? packable?
      rw [show packedOf (Func.noBody { f with name, params, ret }) (f.types.size + 1) t = packedOf f.noBody (f.types.size + 1) t
        from packedOf_sig f.noBody name params ret _ t]
    unfold valOkIn
    rw [ih, hp]
    rfl

theorem argsOk_cons_of {f : Func} {t : TyId} {ts : List TyId} {v : Value} {vs : List Value}
    (h : valOkIn f (f.types.size + 1) t v = true) (hs : argsOk f ts vs = true) : argsOk f (t :: ts) (v :: vs) = true := by
  rw [argsOk, h, hs]
  rfl

/-- An error of a declared set is a value of its type. -/
theorem valOkIn_err {f : Func} {n : Nat} {t : TyId} {names : Array String} {e : String}
    (h : f.types[t]? = some (.errorSet (some names))) (he : names.toList.contains e = true) :
    valOkIn f (n + 1) t (.errName e) = true := by
  simpa [valOkIn, h, errIn] using he

/-- An arm of a certificate's environment at arguments of its types. -/
theorem openArm {c : Bool} {x y : ConcM Tgt Value} (h : c = true) (hx : x = y) :
    (if c = true then x else ConcM.liftMem (StateT.lift stuck)) = y := (ite_eq_left h).trans hx

end Air2Lean.Sem
