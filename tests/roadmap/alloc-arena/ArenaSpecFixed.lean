import ArenaSpecFixed.Entries
import ArenaSpecFixed.Loop66C0
import ArenaSpecFixed.Loop66C1
import ArenaSpecFixed.Spec
import ArenaSpecFixed.Bound
import AllocArena.Admission

/-!
# The patched `ArenaAllocator`

The contracts of `AllocArena/Code.lean` for the arena of `upstream/arena-fix.patch`
(`AllocArena/ArenaFixedLinux.lean`), with the same invariant (`AllocArena.Core`), proved by
`fsym` over its own code (`free_ct`, …); `Code`'s theorems applied to them are its specification.
The patched `free`
and `resize` load the node's size after `end_index` and return when `end_index` is past the
buffer (a racing `alloc`'s reservation, `docs/upstream/arena-oob-gep.md`); the invariant keeps
`end_index` within the buffer, so they go on as the stock ones do (`fsym` decides the check from
`BumpBuf.Ok`). `deinit`, `reset(.free_all)` and `reset`'s retaining modes are
the stock ones. The blocks between the `case instances` markers here and in `ArenaSpecFixed/*.lean`
are generated from `ArenaSpec*.lean`'s (`scripts/gen-integrity.py write-instances`), except the
ones this translation owns (`source`): its `free` and `resize` walks and its vtable ids (`tables`).
-/

namespace AllocArena.ArenaSpecFixed

open Zig Zig.Region Zig.FAssn AllocArena.Core AllocArena.ArenaFixedLinux

-- BEGIN case instances from reset
/-! ## Creation -/

/-- **Creation**: `allocator` of an initialized struct (`init`: the child and two empty lists) over a child
whose state and a part of whose fee the arena takes: the invariant of a fresh ledger with a positive fee
and an accepted request (`FAllocInv.creationPost`). -/
theorem creation (CI : ChildAlloc) (ctx : Ptr) :
    FTotalTriple (mem CI ctx none none ⋆ (CI.cown ⋆ vtR CI.vtp CI.fns.toList)) (heap_ArenaAllocator_allocator ctx)
      (fun _ => FAssn.ex fun γ => FAssn.ex fun e => (inv CI γ e ctx).creationPost) := by fsym

-- The precondition holds at a program's start.
nonvacuity_witness creation := ⟨Admission.child, ⟨some 1, 0⟩, Admission.creation_start.toFAdmit⟩

/-! ## `deinit` and `reset`

The child enters through `CAllocSpec` of the allocator that the arena's vtable selects among the
module's allocators (`tables`, `CVTable.dispatch`). Each loop is `CTriple.loop` with its invariant;
the bodies and the entries are walked by `fsym`. -/

/-- `countListCapacity`'s loop over a list from `it`, by induction on the list (the loop unfolded
once, `Zig.loop_run`), in the caller's thread (`reset` runs it). -/
theorem count_loop (CI : ChildAlloc) :
    ∀ (ns : List ChildNode) (it : Option Ptr) (c : BitVec 64),
      FTTotalTriple (⟪c.toNat + node.cap ns < 2 ^ 64⟫ ⋆ (node.Chain CI ns it ⋆ plain))
        ((Zig.loop heap_ArenaAllocator_countListCapacity.loop6
          heap_ArenaAllocator_countListCapacity.again6).run ⟨c, it⟩)
        (fun r => FAssn.ex fun c' : BitVec 64 =>
          ⟪r = (.br5, ⟨c', none⟩) ∧ c'.toNat = c.toNat + node.cap ns⟫ ⋆ (node.Chain CI ns it ⋆ plain))
  | [], none, c => by
    rw [Zig.loop_run]
    conv in StateT.run heap_ArenaAllocator_countListCapacity.loop6 _ =>
      rw [heap_ArenaAllocator_countListCapacity.loop6]
    fsym [heap_ArenaAllocator_countListCapacity.again6.eq_def]
  | nd :: ns, some N, c => by
    rw [Zig.loop_run]
    conv in StateT.run heap_ArenaAllocator_countListCapacity.loop6 _ =>
      rw [heap_ArenaAllocator_countListCapacity.loop6]
    fsym [heap_ArenaAllocator_countListCapacity.again6.eq_def, count_loop CI]
  | [], some _, _ | _ :: _, none, _ => by
    rw [Zig.loop_run]
    conv in StateT.run heap_ArenaAllocator_countListCapacity.loop6 _ =>
      rw [heap_ArenaAllocator_countListCapacity.loop6]
    fsym

/-- `countListCapacity` (`CountCt`). -/
theorem count_spec : CountCt heap_ArenaAllocator_countListCapacity := fun CI ns x =>
  FTTotalTriple.eupd (chain_cap_le (Y := node) (by decide)).sepL.eupd <| FTTotalTriple.lift fun _ => by
    unfold heap_ArenaAllocator_countListCapacity
    fsym [count_loop CI]

section Deinit

variable (CI : ChildAlloc) (h : CAllocSpec (CVTable.dispatch tables CI.fns) CI.cctx CI.toFAllocInv)

/-- The inner loop's invariant: the list from `it`. -/
def Inv19 (l : BitVec 64) (s : heap_ArenaAllocator_deinitLocals) : FAssn :=
  FAssn.ex fun ns : List ChildNode => ⟪s.local1 = l⟫ ⋆
    (node.Chain CI ns s.it ⋆ (CI.cown ⋆ vtR CI.vtp CI.fns.toList ⋆ plain))

/-- The inner loop's exit. -/
def Exit19 (l : BitVec 64) (r : heap_ArenaAllocator_deinitExit × heap_ArenaAllocator_deinitLocals) :
    FAssn :=
  ⟪r = (.br18, ⟨l, none⟩)⟫ ⋆ (CI.cown ⋆ vtR CI.vtp CI.fns.toList ⋆ plain)

include h in
/-- One node given back to the child (`free` through the vtable; the refund joins the
reservoir). -/
theorem loop19_step (st : heap_ArenaAllocator_State) (l : BitVec 64) (s : heap_ArenaAllocator_deinitLocals) :
    CTriple (Tgt := Tgt) (Inv19 CI l s) ((heap_ArenaAllocator_deinit.loop19 ⟨⟨CI.cctx, CI.vtp⟩, st⟩).run s)
      (fun r => if heap_ArenaAllocator_deinit.again19 r.1 then Inv19 CI l r.2 else Exit19 CI l r) := by
  rcases s with ⟨l', it⟩
  unfold heap_ArenaAllocator_deinit.loop19
  fsym [CAllocSpec.free' h, ChildAlloc.cown_refund]

include h in
theorem loop19_ct (st : heap_ArenaAllocator_State) (l : BitVec 64) (s : heap_ArenaAllocator_deinitLocals) :
    CTriple (Tgt := Tgt) (Inv19 CI l s)
      ((Zig.loop (heap_ArenaAllocator_deinit.loop19 ⟨⟨CI.cctx, CI.vtp⟩, st⟩)
        heap_ArenaAllocator_deinit.again19).run s)
      (Exit19 CI l) :=
  CTriple.loop (Inv19 CI l) _ (loop19_step CI h st l) s

/-- The outer loop's invariant (the lists not given back yet: `Lists9`). -/
def Inv9 (used fl : Option Ptr) (cu cf : Nat) (s : heap_ArenaAllocator_deinitLocals) : FAssn :=
  ⟪s.local1.toNat ≤ 2⟫ ⋆ (Lists9 CI used fl cu cf s.local1 ⋆ (CI.cown ⋆ vtR CI.vtp CI.fns.toList ⋆ plain))

/-- The outer loop's exit. -/
def Exit9 (r : heap_ArenaAllocator_deinitExit × heap_ArenaAllocator_deinitLocals) : FAssn :=
  FAssn.ex fun s' => ⟪r = (.br8, s')⟫ ⋆ (CI.cown ⋆ vtR CI.vtp CI.fns.toList ⋆ plain)

include h in
theorem loop9_step (used fl : Option Ptr) (cu cf : Nat) (s : heap_ArenaAllocator_deinitLocals) :
    CTriple (Tgt := Tgt) (Inv9 CI used fl cu cf s)
      ((heap_ArenaAllocator_deinit.loop9 ⟨⟨CI.cctx, CI.vtp⟩, ⟨used, fl⟩⟩ #v[used, fl]).run s)
      (fun r => if heap_ArenaAllocator_deinit.again9 r.1 then Inv9 CI used fl cu cf r.2 else Exit9 CI r) := by
  rcases s with ⟨l, it⟩
  unfold heap_ArenaAllocator_deinit.loop9
  obtain rfl | rfl | hl : l = 0 ∨ l = 1 ∨ 2 ≤ l.toNat := by bv_omega
  all_goals fsym [loop19_ct CI h]

include h in
theorem loop9_ct (used fl : Option Ptr) (cu cf : Nat) (s : heap_ArenaAllocator_deinitLocals) :
    CTriple (Tgt := Tgt) (Inv9 CI used fl cu cf s)
      ((Zig.loop (heap_ArenaAllocator_deinit.loop9 ⟨⟨CI.cctx, CI.vtp⟩, ⟨used, fl⟩⟩ #v[used, fl])
        heap_ArenaAllocator_deinit.again9).run s)
      (Exit9 CI) :=
  CTriple.loop (Inv9 CI used fl cu cf) _ (loop9_step CI h used fl cu cf) s

end Deinit

/-- `deinit` (`DeinitCt`): both lists, by `loop9`. -/
theorem deinit_ct : DeinitCt tables fun c v u f => heap_ArenaAllocator_deinit ⟨⟨c, v⟩, ⟨u, f⟩⟩ := by
  intro CI h used fl cu cf
  unfold heap_ArenaAllocator_deinit
  fsym [loop9_ct CI h]

/-! ## `reset`'s retaining modes

`loop78`, `loop66`'s invariant (`Inv66`, `Exit66`) and the walks of its body per list
(`loop66_c0`, `loop66_c1`) are in this module's parts `Retain`, `Loop66C0` and `Loop66C1` (the
doc of `Retain`'s block describes the walk). -/

section Retain

variable (CI : ChildAlloc) (h : CAllocSpec (CVTable.dispatch tables CI.fns) CI.cctx CI.toFAllocInv)
  (ctx : Ptr) (Ac Sc : Nat) (Kc : BlockKind)

include h in
/-- One run of `loop66`'s body, for every list index: the first list (`loop66_c0`), the second
(`loop66_c1`), or past both (`br65`). -/
theorem loop66_step (hfit : CI.FitsUpTo (2 ^ 63) 3) (pu pf : Ptr) (xu xf : Option Ptr)
    (cu cf : Nat) (v0 v1 : BitVec 64) (hv0 : v0.toNat + 24 ≤ 2 ^ 63)
    (hv1 : v1.toNat + 24 ≤ 2 ^ 63) (hu : v0.toNat ≤ cu) (hf : v1.toNat ≤ cf)
    (s : heap_ArenaAllocator_resetLocals) :
    CTriple (Tgt := Tgt) (Inv66 CI ctx Ac Sc Kc pu pf xu xf cu cf v0.toNat v1.toNat s)
      ((heap_ArenaAllocator_reset.loop66 ctx #v[pu, pf] #v[v0, v1]).run s)
      (fun r => if heap_ArenaAllocator_reset.again66 r.1 then
          Inv66 CI ctx Ac Sc Kc pu pf xu xf cu cf v0.toNat v1.toNat r.2
        else Exit66 CI ctx Ac Sc Kc pu pf cu cf v0.toNat v1.toNat r) := by
  rcases s with ⟨ok, l, it⟩
  obtain rfl | rfl | hl : l = 0 ∨ l = 1 ∨ 2 ≤ l.toNat := by bv_omega
  · exact loop66_c0 CI h ctx Ac Sc Kc hfit pu pf xu xf cu cf v0 v1 hv0 hu ok it
  · exact loop66_c1 CI h ctx Ac Sc Kc hfit pu pf xu xf cu cf v0 v1 hv1 hf ok it
  · unfold heap_ArenaAllocator_reset.loop66
    fsym

include h in
/-- **`loop66`** handles both lists in turn (`CTriple.loop`, `Inv66`): each list's nodes go back to
the child but the one it keeps (`KeptAt`), asked to keep `v0` of the used list (of capacity `cu`) and `v1` of
the free list (of capacity `cf`). -/
theorem loop66_ct (hfit : CI.FitsUpTo (2 ^ 63) 3) (pu pf : Ptr) (xu xf : Option Ptr)
    (cu cf : Nat) (v0 v1 : BitVec 64) (hv0 : v0.toNat + 24 ≤ 2 ^ 63)
    (hv1 : v1.toNat + 24 ≤ 2 ^ 63) (hu : v0.toNat ≤ cu) (hf : v1.toNat ≤ cf)
    (ok : Bool) (it : Option Ptr) :
    CTriple (Tgt := Tgt) (Inv66 CI ctx Ac Sc Kc pu pf xu xf cu cf v0.toNat v1.toNat ⟨ok, 0, it⟩)
      ((Zig.loop (heap_ArenaAllocator_reset.loop66 ctx #v[pu, pf] #v[v0, v1])
        heap_ArenaAllocator_reset.again66).run ⟨ok, 0, it⟩)
      (Exit66 CI ctx Ac Sc Kc pu pf cu cf v0.toNat v1.toNat) :=
  CTriple.loop (Inv66 CI ctx Ac Sc Kc pu pf xu xf cu cf v0.toNat v1.toNat) _
    (loop66_step CI h ctx Ac Sc Kc hfit pu pf xu xf cu cf v0 v1 hv0 hv1 hu hf) _

end Retain

/-! ## `reset` -/

/-- `reset(.free_all)` (`ResetFreeAllCt`): `deinit` gives both lists back to the child, the list
heads become empty, and the arena has no node at epoch `e + 1` (`bumps_restart`). -/
theorem reset_free_all_ct : ResetFreeAllCt tables fun ctx => heap_ArenaAllocator_reset ctx .free_all := by
  intro CI h γ e ctx cu cf
  have hd := child_decode CI
  unfold heap_ArenaAllocator_reset
  fsym [deinit_ct CI h, bumps_restart (L := node.lay CI)]

/-- `reset(.retain_capacity)` (`ResetRetainCt`): each list's capacity (`count_spec`), then
`loop66_ct` gives every node back to the child except at most one per list, and what is kept is
the arena at epoch `e + 1` with the kept nodes' capacities (`node_keep`). -/
theorem reset_retain_capacity_ct :
    ResetRetainCt tables fun ctx => heap_ArenaAllocator_reset ctx .retain_capacity := by
  intro CI h hfit γ e ctx cu cf
  have hd := child_decode CI
  unfold heap_ArenaAllocator_reset RetainPost
  fsym [count_spec CI, loop66_ct CI h ctx]

/-- `reset(.retain_with_limit l)` (`ResetLimitCt`): as `retain_capacity` with the limit `l` (a
limit of `0` is `free_all`'s path: `deinit`, `bumps_restart`). -/
theorem reset_retain_with_limit_ct :
    ResetLimitCt tables fun ctx l => heap_ArenaAllocator_reset ctx (.retain_with_limit l) := by
  intro CI h hfit γ e ctx cu cf l
  have hd := child_decode CI
  unfold heap_ArenaAllocator_reset RetainPost
  fsym [count_spec CI, loop66_ct CI h ctx, deinit_ct CI h, bumps_restart (L := node.lay CI)]
-- END case instances

/-! ## The instance's creation (`ArenaSpecFixed/Spec.lean`) -/

/-- **Creation of the instance**: `creation`'s precondition next to the plain mode, over a child that takes what the
arena asks for to serve one byte. -/
theorem cAllocSpec.creation (CI : ChildAlloc) (ctx : Ptr) (hfit : CI.FitsUpTo (need 1 0) 3) :
    FTotalTriple ((mem CI ctx none none ⋆ (CI.cown ⋆ vtR CI.vtp CI.fns.toList)) ⋆ plain) (heap_ArenaAllocator_allocator ctx)
      (fun _ => FAssn.ex fun γ => FAssn.ex fun e => (Code.specInv CI γ e ctx).creationPost) :=
  FTotalTriple.eupd_post (ArenaSpecFixed.creation CI ctx).frame fun _ => EUpd.ex fun γ => EUpd.ex fun e =>
    EUpd.trans (Code.creationPost_spec CI γ e ctx hfit) (EUpd.of_imp fun _ h => ⟨γ, e, h⟩)

-- The precondition holds at a program's start.
nonvacuity_witness cAllocSpec.creation :=
  ⟨Admission.child, ⟨some 1, 0⟩, fun _ _ => trivial, Admission.creation_start_plain.toFAdmit⟩

end AllocArena.ArenaSpecFixed

#print axioms AllocArena.ArenaSpecFixed.creation
#print axioms AllocArena.ArenaSpecFixed.alloc_ct
#print axioms AllocArena.ArenaSpecFixed.cAllocSpec.creation
#print axioms AllocArena.ArenaSpecFixed.free_ct
#print axioms AllocArena.ArenaSpecFixed.resize_ct
#print axioms AllocArena.ArenaSpecFixed.remap_ct
#print axioms AllocArena.ArenaSpecFixed.count_spec
#print axioms AllocArena.ArenaSpecFixed.deinit_ct
#print axioms AllocArena.ArenaSpecFixed.reset_free_all_ct
#print axioms AllocArena.ArenaSpecFixed.reset_retain_capacity_ct
#print axioms AllocArena.ArenaSpecFixed.reset_retain_with_limit_ct
