import Air2Lean.SemConc
import Air2Lean.SemStruct

/-!
# Certificates of spawns: the captured values

A spawn captures values (`Sem.captured`), and the generated spawn makes a target of the values of the generated types.
A step has a struct, an optional or an error union as its parts, whichever way the program made it, so the
equation of a target is over any value that is the encoding of its decoding (`Encodes`), one rule for every
type of a captured value (`captured_cons`).

The generated type of a tagged union has values that no value of the semantics encodes: those whose payload is
undefined (`Air2Lean/SemUnion.lean`). A target that captures one stands for no task (`definedTask`): no spawn of the
semantics makes it, and its child is stuck.
-/

namespace Air2Lean.Sem

open Zig (ConcM)

variable {Tgt : Type}

/-- The captured value `w` of a spawn is the one that the target's field encodes. -/
theorem captured_cons {α : Type} {enc : α → Value} {dec : Value → α} {w : Value} {vs ws : List Value}
    (h : Encodes enc dec w) (hs : vs = ws) : enc (dec w) :: vs = w :: ws := by
  rw [show enc (dec w) = w from h, hs]

open Classical in
/-- The task `t` of a target whose captured values are encodings (`p`), else none. -/
noncomputable def definedTask (p : Prop) (t : String × List Value) : Option (String × List Value) :=
  if p then some t else none

theorem definedTask_of {p : Prop} {t : String × List Value} (h : p) : definedTask p t = some t := if_pos h

theorem definedTask_not {p : Prop} {t : String × List Value} (h : ¬p) : definedTask p t = none := if_neg h

variable [SpawnTargets Tgt] {G : Oracle (ConcM Tgt)} {t : Tgt} {name : String} {args : List Value}

theorem eagerTask_of (ht : SpawnTargets.task t = some (name, args)) :
    eagerTask G t = discard (G name args) := by
  simp only [eagerTask, ht]

/-- The child of a target without a task. -/
theorem runTask_none (ht : SpawnTargets.task t = none) : runTask G t = ConcM.liftMem (StateT.lift stuck) := by
  simp only [runTask, ht]

theorem runTask_thread (ht : SpawnTargets.task t = some (name, args)) (hg : SpawnTargets.group t = none)
    (hs : SpawnTargets.slot t = none) : runTask G t = discard (G name args) := by
  simp only [runTask, ht, hg, hs]

theorem runTask_group {g : Zig.Ptr} (ht : SpawnTargets.task t = some (name, args)) (hg : SpawnTargets.group t = some g)
    (_ : SpawnTargets.slot t = none) : runTask G t = ConcM.groupTask g (discard (G name args)) := by
  simp only [runTask, ht, hg]

theorem runTask_future {p : Zig.Ptr} (ht : SpawnTargets.task t = some (name, args)) (hg : SpawnTargets.group t = none)
    (hs : SpawnTargets.slot t = some p) : runTask G t = G name args >>= fun r =>
      ConcM.liftMem (completeTask p (SpawnTargets.worker Tgt name) r) := by
  simp only [runTask, ht, hg, hs]

end Air2Lean.Sem
