import Air2Lean.PolicyTable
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

theorem openTy?_none {f : Func} {tn : String} (ho : f.openFnTys.contains tn = true) (h : f.hasOpenCall = false) :
    openTy? f tn = none := by
  have hne : f.openFnTys.isEmpty = false := by
    rw [Bool.eq_false_iff]; intro he
    rw [Array.isEmpty_iff.mp he] at ho; simp at ho
  simp only [Func.hasOpenCall, hne, Bool.not_false, Bool.true_and, Array.any_eq_false'] at h
  rw [openTy?, Array.findSome?_eq_none_iff]
  intro i hi
  have := h i hi
  split
  · next v _ hop =>
    rw [hop] at this
    dsimp only at this
    split
    · next hty => rw [eq_of_beq hty] at this; exact absurd ho this
    · rfl
  · rfl

/-- None of the first `n` functions calls through the type `tn`, by the rows of the certificate (`Eval.Row`): a function
without a call of an open type needs no look at its body. -/
def noOpenCall (tn : String) : Nat → List Func → List Eval.Fn → Bool
  | 0, _, _ => true
  | n + 1, f :: fs, g :: gs => (match g.openCall with | true => (Eval.callTy f tn).isNone | false => true) && noOpenCall tn n fs gs
  | _, _, _ => false

/-- `openRet?`: the first function with a call of the type is the one at `i`. -/
theorem openRet?_of {p : Prog} {tn : String} {codes : List Nat} {refs : List (String × String)} {gs : List Eval.Fn}
    (rows : Eval.Rows codes refs p.funcs.toList gs) (ho : p.funcs.toList.all (·.openFnTys.contains tn) = true) (i : Nat)
    {f : Func} {t : TyId} (hi : noOpenCall tn i p.funcs.toList gs = true) (hf : p.funcs.toList[i]? = some f)
    (ht : Eval.callTy f tn = some t) : p.openRet? tn = some (f, t) := by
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
  replace ht : openTy? f tn = some t := (Eval.callTy_eq f tn).trans ht
  generalize p.funcs.toList = fs at rows ho hi hf
  induction i generalizing fs gs with
  | zero => cases fs with
    | nil => cases hf
    | cons g fs => cases hf; rw [List.findSome?_cons, ht]; rfl
  | succ n ih => cases fs with
    | nil => cases hf
    | cons g fs => cases gs with
      | nil => cases hi
      | cons r gs =>
        rw [List.all_cons, Bool.and_eq_true] at ho
        rw [noOpenCall, Bool.and_eq_true] at hi
        have hg : openTy? g tn = none := by
          cases hr : r.openCall with
          | true => rw [hr] at hi; exact (Eval.callTy_eq g tn).trans (Option.isNone_iff_eq_none.mp hi.1)
          | false => exact openTy?_none ho.1 (rows.1.openCall.trans hr)
        rw [List.findSome?_cons, hg]
        exact ih fs rows.2 ho.2 hi.2 hf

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
