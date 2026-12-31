import DeadlineBudget.Spec
namespace DeadlineBudget
open Zig Zig.FAssn Zig.Budget Client
@[fsym_inv] def solveUntil.loop7.inv (ext : Ext) (p0 : Io) (p1 : Solver) (p2 : Io_Timestamp) (p3 : BitVec 32) (κ σ : Type)
    (C : Model κ Io_Timestamp) (M : Model σ Bool) (f : Ptr) (c : κ) (x : σ) (s0 s : solveUntilLocals) : FAssn :=
  FAssn.ex fun c' : κ => FAssn.ex fun x' : σ =>
    ⟪s.i.toNat ≤ p3.toNat⟫ ⋆ ⟪Post Eq C.Step M.Step nanos (nanos p2) c x s.i.toNat .capped c' x'⟫ ⋆
      vtR (p0.vtable.add 704) [f] ⋆ C.own c' ⋆ M.own x' ⋆ plain
@[fsym_inv] def solveUntil.loop7.meas (p3 : BitVec 32) (s : solveUntilLocals) : Nat := p3.toNat - s.i.toNat
@[fsym_inv] def solveUntil.loop7.post (ext : Ext) (p0 : Io) (p1 : Solver) (p2 : Io_Timestamp) (p3 : BitVec 32) (κ σ : Type)
    (C : Model κ Io_Timestamp) (M : Model σ Bool) (f : Ptr) (c : κ) (x : σ) (s0 : solveUntilLocals)
    (r : solveUntilExit × solveUntilLocals) : FAssn :=
  match r.1 with
  | .ret v => FAssn.ex fun c' : κ => FAssn.ex fun x' : σ =>
      ⟪Post Eq C.Step M.Step nanos (nanos p2) c x p3.toNat (outcome v) c' x'⟫ ⋆ vtR (p0.vtable.add 704) [f] ⋆ C.own c' ⋆ M.own x' ⋆ plain
  | .br6 => FAssn.ex fun c' : κ => FAssn.ex fun x' : σ =>
      ⟪Post Eq C.Step M.Step nanos (nanos p2) c x p3.toNat .capped c' x'⟫ ⋆ vtR (p0.vtable.add 704) [f] ⋆ C.own c' ⋆ M.own x' ⋆ plain
  | _ => ⟪False⟫
end DeadlineBudget
