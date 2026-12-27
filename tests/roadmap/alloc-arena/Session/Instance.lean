import Session.Two
import Session.Fixed
import ArenaSpecFixed

/-!
# The session's two scopes meet the contract of a resettable allocator

* `arenaScope`: the translated patched `ArenaAllocator` over **every** child that meets the allocator contract,
  with the program's `arenaReset` (`arena.reset(.free_all)`) and `arenaDeinit`. After `deinit` the
  arena has no grant (`arenaClosed`: its struct, the empty ledger and the child's own state).
* `fixedScope`: the module's `FixedBufferAllocator` with `fixedReset` and `fixedDeinit` (nothing to give back).

So `serve_spec` and `twoRequests_spec` (`Session/Spec.lean`, `Session/Two.lean`), which name neither, hold of both.
-/

namespace Session

open Zig Zig.FAssn AllocArena AllocArena.Core AllocArena.ArenaFixedLinux AllocArena.ArenaSpecFixed

/-! ## The arena over any child -/

section Arena

variable (CI : ChildAlloc) (h : CAllocSpec (CVTable.dispatch tables CI.fns) CI.cctx CI.toFAllocInv) (γ : Nat) (ctx : Ptr)

/-- What the arena leaves after `e` resets and `deinit`: its struct, the ledger with no grant, and its
child's own state with some part of the child's fee (`ChildAlloc.cown`). -/
def arenaClosed (e : Nat) : FAssn :=
  FAssn.ex fun u : Option Ptr => FAssn.ex fun f : Option Ptr => mem CI ctx u f ⋆
    ((noGrants CI.tag γ (e + 1) ⋆ epTok γ (e + 1) Frac.one) ⋆ (CI.cown ⋆ (vtR CI.vtp CI.fns.toList ⋆ plain)))

include h

theorem arenaReset_ct (e : Nat) :
    CTriple ((Code.specInv CI γ e ctx).own ⋆ epTok γ e Frac.one) (session_arenaReset ctx)
      (fun _ => (Code.specInv CI γ (e + 1) ctx).own ⋆ epTok γ (e + 1) Frac.one) := by
  unfold session_arenaReset
  fsym [Code.reset_free_all_inst CI h reset_free_all_ct γ e ctx]

theorem arenaDeinit_released (e cu cf : Nat) :
    CTriple (ReleasedC CI γ e ctx cu cf ⋆ plain) (session_arenaDeinit ctx) (fun _ => arenaClosed CI γ ctx e) := by
  have hd := child_decode CI
  unfold session_arenaDeinit arenaClosed
  fsym [deinit_ct CI h]

/-- The whole epoch token shows that no grant is out, so `deinit` gives every node back. -/
theorem arenaDeinit_ct (e : Nat) :
    CTriple ((Code.specInv CI γ e ctx).own ⋆ epTok γ e Frac.one) (session_arenaDeinit ctx)
      (fun _ => arenaClosed CI γ ctx e) :=
  CTriple.eupd (EUpd.of_imp (P' := ((inv CI γ e ctx).own ⋆ epTok γ e Frac.one) ⋆ plain) fun _ =>
      of_eq (show (((inv CI γ e ctx).own ⋆ plain) ⋆ epTok γ e Frac.one) = _ by ac_rfl)) <|
    CTriple.eupd (P' := FAssn.ex fun cu => FAssn.ex fun cf => ReleasedC CI γ e ctx cu cf ⋆ plain)
      (EUpd.trans (EUpd.frame (EUpd.ex fun cu => EUpd.ex fun cf => EUpd.trans node_releaseC
        (EUpd.of_imp (P' := FAssn.ex fun cu => FAssn.ex fun cf => ReleasedC CI γ e ctx cu cf)
          fun _ h => ⟨cu, cf, h⟩))) (EUpd.ex fun cu => EUpd.ex fun cf => EUpd.of_imp fun _ h => ⟨cu, cf, h⟩)) <|
    CTriple.ex fun cu => CTriple.ex fun cf => arenaDeinit_released CI h γ ctx e cu cf

/-- **The patched arena, over every child that meets the contract, is a scope.** -/
def arenaScope : ResetScope (CVTable.dispatch tables ArenaSpecFixed.fns) ctx (callbacks.call ⟨some 17, 0⟩)
    (callbacks.call ⟨some 18, 0⟩) γ (fun e => Code.specInv CI γ e ctx) (arenaClosed CI γ ctx) where
  alloc e := cAllocSpec_dispatch CI h γ e ctx
  ledger e := Code.specInv.ledger CI γ e ctx
  reset e := arenaReset_ct CI h γ ctx e
  deinit e := arenaDeinit_ct CI h γ ctx e

end Arena

/-! ## The fixed buffer -/

/-- **The module's `FixedBufferAllocator` is a scope**, for every struct and buffer. -/
def fixedScope (ctx : Ptr) (N : BumpBuf) (γ : Nat) :
    ResetScope (CVTable.dispatch tables Fixed.fns) ctx (callbacks.call ⟨some 23, 0⟩) (callbacks.call ⟨some 24, 0⟩) γ
      (fun e => Fixed.finv ctx N γ e) (fun e => (Fixed.finv ctx N γ e).own ⋆ epTok γ e Frac.one) where
  alloc e := Fixed.cAllocSpec_dispatch ctx N γ e
  ledger _ := bumpInv.ledger
  reset e := CTriple.liftMem (Fixed.reset_ct ctx N γ e).toPartial
  deinit _ := CTriple.liftMem (Fixed.deinit_ct ctx).toPartial

end Session
