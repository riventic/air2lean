import Air2Lean.CertAnswers
import Air2Lean.SemConc
/-!
# Registry models in a certificate

A certificate of a program with a model registry defines the oracle `Sem.Models.ext` from the generated
definitions (`air2lean_model_<i>`), so that a call of a model means the same definition on both sides. A run
that is stuck is below every other run, so an inequality alone would hold of an oracle without an answer.
Each certificate therefore states for each model that its functions call an *equation*, for all arguments:
`modelCall` of the encoded arguments is the encoded run of the generated definition
(`modelCall_of_ext`, `Certificate.modelsCert`).
-/

namespace Air2Lean.Sem
open Zig Lean.Order

/-- A call of a model is below the oracle's answer: a value of another type than the call's has no behaviour. -/
theorem modelCall_le_ext {p : Prog} [Models p] (name : String) (args : List Value) :
    modelCall p name args ⊑ Models.ext p name args := by
  refine modelCall_le fun h => ?_
  simp only [modelCall, h, ite_true]
  intro m
  show ((Models.ext p name args >>= fun v => modelValue p name v).run m : Result _) ⊑ (Models.ext p name args).run m
  rw [StateT.run_bind]
  conv => rhs; rw [← bind_pure ((Models.ext p name args).run m)]
  refine MonoBind.bind_mono_right fun r => ?_
  unfold modelValue
  split
  · split
    · exact PartialOrder.rel_refl
    · exact FlatOrder.rel.bot
  · exact FlatOrder.rel.bot

/-- The type of the first direct call of `name` in `f`. -/
def callTy? (f : Func) (name : String) : Option TyId :=
  f.allInsts.findSome? fun i => match i.op with
    | .call (.func callee ..) _ => if callee == name then some i.ty else none
    | _ => none

/-- The first function of `fs` with a type `ty?`, by a computation without the function in its result, which the
kernel evaluates: it is the one at `i`. -/
theorem firstRet_of {ty? : Func → Option TyId} {fs : List Func} {i : Nat} {f : Func} {t : TyId}
    (hi : (fs.map ty?).findIdx? (·.isSome) = some i) (hf : fs[i]? = some f) (ht : ty? f = some t) :
    fs.findSome? (fun f => (ty? f).map (f, ·)) = some (f, t) := by
  induction fs generalizing i with
  | nil => simp at hf
  | cons g l ih =>
    rw [List.findSome?_cons]
    cases hg : ty? g with
    | some u =>
      simp only [List.map_cons, List.findIdx?_cons, hg, Option.isSome_some, ite_true, Option.some.injEq] at hi
      subst hi
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hf
      subst hf
      rw [hg] at ht
      simpa using ht
    | none =>
      simp only [List.map_cons, List.findIdx?_cons, hg, Option.isSome_none, Bool.false_eq_true, ite_false,
        Option.map_eq_some_iff] at hi
      obtain ⟨j, hj, rfl⟩ := hi
      simpa using ih hj (by simpa using hf)

/-- `directRet?` by the type of the first direct call in each function. -/
theorem directRet?_callTy (p : Prog) (name : String) :
    p.directRet? name = p.funcs.toList.findSome? fun f => (callTy? f name).map (f, ·) := by
  rw [Program.directRet?, ← Array.findSome?_toList]
  congr 1
  funext f
  rw [callTy?, ← Array.findSome?_toList, ← Array.findSome?_toList, List.map_findSome?]
  congr 1
  funext i
  dsimp only [Function.comp]
  generalize i.op = o
  cases o with
  | call v _ => cases v with
    | func n _ _ => dsimp only; split <;> rfl
    | _ => rfl
  | _ => rfl

/-- `callRet?` by `firstRet_of`: the first function that calls `name` is the one at `i`. -/
theorem callRet?_of {p : Prog} {name : String} {i : Nat} {f : Func} {t : TyId}
    (hi : (p.funcs.toList.map (callTy? · name)).findIdx? (·.isSome) = some i)
    (hf : p.funcs.toList[i]? = some f) (ht : callTy? f name = some t) : p.callRet? name = some (f, t) := by
  rw [Program.callRet?, directRet?_callTy, firstRet_of (ty? := (callTy? · name)) hi hf ht]
  rfl

/-- **The equation of a model**: where the oracle's answer is an encoded run whose every value has the type of
the calls, a call is that run. No part of it is lost to a value of a wrong type. -/
theorem modelCall_of_ext {p : Prog} [Models p] {name : String} {args : List Value} {f : Func} {t : TyId} {α : Type}
    {enc : α → Value} {x : MemM α} (h : p.isModel name = true) (ht : p.callRet? name = some (f, t))
    (hx : Models.ext p name args = enc <$> x) (hv : ∀ a, valOkIn f (f.types.size + 1) t (enc a) = true) :
    modelCall p name args = enc <$> x := by
  rw [modelCall, ite_eq_left h, hx, map_eq_pure_bind, bind_assoc]
  refine bind_congr fun a => ?_
  simp only [pure_bind, modelValue, ht, hv, ite_true]

/-- Where the oracle has no answer, a call has none. -/
theorem modelCall_of_stuck {p : Prog} [Models p] {name : String} {args : List Value}
    (hx : Models.ext p name args = StateT.lift stuck) : modelCall p name args = StateT.lift stuck := by
  cases h : p.isModel name with
  | false => exact modelCall_stuck h args
  | true => rw [modelCall, ite_eq_left h, hx]; rfl

/-- The oracle itself answers the calls of the models. -/
theorem ModelsBelow.of_ext {p : Prog} [Models p] {G : Oracle}
    (h : ∀ name args, p.isModel name = true → G name args = Models.ext p name args) : ModelsBelow p G :=
  fun name args hm => by rw [h name args hm]; exact modelCall_le_ext name args

/-- `of_ext` for the oracle of a certificate (`answer`), a proof for each of its names. -/
theorem ModelsBelow.of_answers {p : Prog} [Models p] {arms : List (String × (List Value → MemM Value))}
    (h : Arms (fun name x => p.isModel name = true → ∀ args, x args = Models.ext p name args) arms) :
    ModelsBelow p (answer (Models.ext p) arms) :=
  .of_ext fun name args hm => answer_of (P := fun name x => p.isModel name = true → ∀ args, x args = Models.ext p name args)
    name (fun _ _ => rfl) h hm args

theorem not_model {p : Prog} {name : String} {f : Func} {Q : Prop} (h : p.lookup name = some f) (hm : p.isModel name = true) : Q :=
  (Bool.false_ne_true ((isModel_of_lookup h).symm.trans hm)).elim

/-- The generated concurrent definitions answer a model's call before which another thread can run. -/
@[air_sem] theorem shared_map {Tgt α β : Type} (g : α → β) (x : MemM α) :
    (ConcM.shared (g <$> x) : ConcM Tgt β) = g <$> ConcM.shared x := by
  simp only [ConcM.shared, Cert.liftMem_map, map_bind]

attribute [air_sem] Zig.callSharedC

end Air2Lean.Sem
