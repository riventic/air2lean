import Air2Lean.SemModels
import ZigLean.Conc.Call
/-!
# Calls of the environment in a certificate

A certificate of a program with an open interface (docs/interfaces.md) is about every environment: its theorems
have the generated class `Ext` as a parameter, whose field `call<i>` is what the environment's functions of the
`i`-th open type do (EXT-05). The interpreter's environment (`Sem.Environment`) is defined from it, and for each
open type that the certified functions call there is an *equation*, for all pointers and arguments, as for a
registry model (`Air2Lean/SemModels.lean`): `openCall` of the encoded arguments is the encoded run of
`Ext.call<i>` (`openCall_of_ext`, `Certificate.environmentCert`).
-/

namespace Air2Lean.Sem
open Zig Lean.Order

/-- The type of the first call in `f` through a pointer of the function type `tn`. -/
def openTy? (f : Func) (tn : String) : Option TyId :=
  f.allInsts.findSome? fun i => match i.op with
    | .call v _ => if f.calleeValFnTy? v == some tn then some i.ty else none
    | _ => none

/-- `openRet?` by `firstRet_of`: the first function with a call of the type is the one at `i`. -/
theorem openRet?_of {p : Prog} {tn : String} {i : Nat} {f : Func} {t : TyId}
    (hi : (p.funcs.toList.map (openTy? · tn)).findIdx? (·.isSome) = some i)
    (hf : p.funcs.toList[i]? = some f) (ht : openTy? f tn = some t) : p.openRet? tn = some (f, t) := by
  have hp : p.openRet? tn = p.funcs.toList.findSome? fun f => (openTy? f tn).map (f, ·) := by
    rw [Program.openRet?, ← Array.findSome?_toList]
    congr 1
    funext f
    rw [openTy?, ← Array.findSome?_toList, ← Array.findSome?_toList, List.map_findSome?]
    congr 1
    funext i
    dsimp only [Function.comp]
    generalize i.op = o
    cases o with
    | call v _ => dsimp only; split <;> rfl
    | _ => rfl
  rw [hp]
  exact firstRet_of (ty? := (openTy? · tn)) hi hf ht

/-- **The equation of an open type**: where the environment's answer is an encoded run whose every value has the
type of the calls, a call is that run. -/
theorem openCall_of_ext {Tgt : Type} {p : Prog} [Environment Tgt p] {tn : String} {args : List Value} {f : Func}
    {t : TyId} {α : Type} {enc : α → Value} {x : ConcM Tgt α} (h : p.isOpen tn = true)
    (ht : p.openRet? tn = some (f, t)) (hx : Environment.ext p tn args = enc <$> x)
    (hv : ∀ a, valOkIn f (f.types.size + 1) t (enc a) = true) : openCall Tgt p tn args = enc <$> x := by
  rw [openCall, ite_eq_left h, hx, map_eq_pure_bind, bind_assoc]
  refine bind_congr fun a => ?_
  simp only [pure_bind, openValue, ht, hv, ite_true]
  rfl

attribute [air_sem] Zig.extCall

end Air2Lean.Sem
