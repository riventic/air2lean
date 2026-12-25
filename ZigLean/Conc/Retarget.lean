import ZigLean.Conc.Basic

/-!
# A concurrent function in a program with other spawn targets

A generated module has its own spawn-target type `Tgt`, so a function of one module runs in the
program of another only after its targets are mapped there. `ConcM.retarget f x` maps every target
that `x` spawns by `f` and keeps every sync op, memory, response and result. A module that spawns
nothing has an empty `Tgt`, and `f` is then `nomatch`.
-/

namespace Zig

variable {T T' α β : Type}

/-- A run with every spawn target mapped by `f`: the same ops, memories, responses and results. -/
def CoN.retarget (f : T → T') : {n : Nat} → CoN T α n → CoN T' α n
  | _, .leaf r => .leaf r
  | _, .sync .yield m k => .sync .yield m fun r m' => (k r m').retarget f
  | _, .sync (.choose c) m k => .sync (.choose c) m fun r m' => (k r m').retarget f
  | _, .sync (.pick c) m k => .sync (.pick c) m fun r m' => (k r m').retarget f
  | _, .sync (.spawn t) m k => .sync (.spawn (f t)) m fun r m' => (k r m').retarget f
  | _, .sync .asyncChoice m k => .sync .asyncChoice m fun r m' => (k r m').retarget f
  | _, .sync (.spawnGated t) m k => .sync (.spawnGated (f t)) m fun r m' => (k r m').retarget f
  | _, .sync .gate m k => .sync .gate m fun r m' => (k r m').retarget f
  | _, .sync (.join tid) m k => .sync (.join tid) m fun r m' => (k r m').retarget f
  | _, .sync (.wait p e sh) m k => .sync (.wait p e sh) m fun r m' => (k r m').retarget f
  | _, .sync (.wake p c) m k => .sync (.wake p c) m fun r m' => (k r m').retarget f
  | _, .sync (.unfairWait p) m k => .sync (.unfairWait p) m fun r m' => (k r m').retarget f

theorem CoN.retarget_bind (f : T → T') {n : Nat} (x : CoN T α n) (g : α → (k : Nat) → CoN T β k) :
    (x.bind g).retarget f = (x.retarget f).bind fun a k => (g a k).retarget f := by
  induction x with
  | leaf r => rcases r with _ | _ | a <;> rfl
  | sync op m k ih =>
    cases op <;> simp only [CoN.bind, CoN.retarget] <;> congr <;> funext r m' <;> exact ih r m'

namespace ConcM

/-- `x` with every spawn target mapped by `f`. -/
def retarget (f : T → T') (x : ConcM T α) : ConcM T' α := fun n m => (x n m).retarget f

theorem retarget_bind (f : T → T') (x : ConcM T α) (g : α → ConcM T β) :
    (x >>= g).retarget f = x.retarget f >>= fun a => (g a).retarget f := by
  funext n m
  exact CoN.retarget_bind f (x n m) _

theorem retarget_pure (f : T → T') (a : α) : (pure a : ConcM T α).retarget f = pure a := rfl

theorem retarget_liftMem (f : T → T') (x : MemM α) :
    (ConcM.liftMem x : ConcM T α).retarget f = ConcM.liftMem x := rfl

end ConcM

end Zig
