import ArenaSpecFixed.Entries
import ArenaSpecFixed.Loop66C0
import ArenaSpecFixed.Loop66C1

/-!
# The patched `ArenaAllocator`

The contracts of `AllocArena/Code.lean` for the arena of `upstream/arena-fix.patch`
(`AllocArena/ArenaFixedLinux.lean`), with the same invariant (`AllocArena.Core`), and its
`ArenaCode` instance (`code`); `ArenaCode`'s theorems are its specification. The patched `free`
and `resize` load the node's size after `end_index` and return when `end_index` is past the
buffer (a racing `alloc`'s reservation, `docs/upstream/arena-oob-gep.md`); the invariant keeps
`end_index` within the buffer, so they go on as the stock ones do (`fsym` decides the check from
`OV.FirstFacts`: `24 + ei ≤ sz`). `deinit`, `reset(.free_all)` and `reset`'s retaining modes are
the stock ones. The blocks between the `case instances` markers here and in `ArenaSpecFixed/*.lean`
are generated from `ArenaSpec*.lean`'s (`scripts/gen-integrity.py write-instances`), except the
ones this translation owns (`source`): its `free` and `resize` walks and its vtable ids (`tables`).
-/

namespace AllocArena.ArenaSpecFixed

open Zig Zig.Region Zig.Full Zig.Full.FAssn AllocArena.Core AllocArena.ArenaFixedLinux

-- BEGIN case instances from reset
/-! ## `deinit` and `reset`

The child enters through `CAllocSpec` of the allocator that the arena's vtable selects among the
module's allocators (`tables`, `CVTable.dispatch`). Each loop is `CTriple.loop` with its invariant;
the bodies and the entries are walked by `fsym`. -/

/-- `countListCapacity`'s loop over a list from `it`, by induction on the list (the loop unfolded
once, `Full.loop_run`), in the caller's thread (`reset` runs it). -/
theorem count_loop (CI : Child) (free : Bool) :
    ∀ (ns : List NodeV) (it : Option Ptr) (c : BitVec 64),
      FTTotalTriple (⟪c.toNat + capOf ns < 2 ^ 64⟫ ⋆ (Chain CI free ns it ⋆ plain))
        ((Zig.loop heap_ArenaAllocator_countListCapacity.loop6
          heap_ArenaAllocator_countListCapacity.again6).run ⟨c, it⟩)
        (fun r => FAssn.ex fun c' : BitVec 64 =>
          ⟪r = (.br5, ⟨c', none⟩) ∧ c'.toNat = c.toNat + capOf ns⟫ ⋆ (Chain CI free ns it ⋆ plain))
  | [], none, c => by
    rw [Full.loop_run]
    conv in StateT.run heap_ArenaAllocator_countListCapacity.loop6 _ =>
      rw [heap_ArenaAllocator_countListCapacity.loop6]
    fsym [heap_ArenaAllocator_countListCapacity.again6.eq_def]
  | nd :: ns, some N, c => by
    rw [Full.loop_run]
    conv in StateT.run heap_ArenaAllocator_countListCapacity.loop6 _ =>
      rw [heap_ArenaAllocator_countListCapacity.loop6]
    fsym [heap_ArenaAllocator_countListCapacity.again6.eq_def, count_loop CI free]
  | [], some _, _ | _ :: _, none, _ => by
    rw [Full.loop_run]
    conv in StateT.run heap_ArenaAllocator_countListCapacity.loop6 _ =>
      rw [heap_ArenaAllocator_countListCapacity.loop6]
    fsym

/-- `countListCapacity` (`CountSpec`). -/
theorem count_spec : CountSpec heap_ArenaAllocator_countListCapacity := fun CI ns x =>
  FTTotalTriple.eupd (chain_capOf_le CI ns x).sepL.eupd <| FTTotalTriple.lift fun _ => by
    unfold heap_ArenaAllocator_countListCapacity
    fsym [count_loop CI true]

section Deinit

variable (CI : Child) (h : CAllocSpec (CVTable.dispatch tables CI.fns) CI.cctx CI.toFAllocInv)

/-- The inner loop's invariant: the list from `it` (`FreeList`, its nodes opened). -/
def Inv19 (l : BitVec 64) (s : heap_ArenaAllocator_deinitLocals) : FAssn :=
  FAssn.ex fun ns : List NodeV => ⟪s.local1 = l⟫ ⋆
    (Chain CI true (ns.map NodeV.full) s.it ⋆ FreeCl CI ns ⋆ (CI.cown ⋆ vtR CI.vtp CI.fns.toList ⋆ plain))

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
  refine CTriple.ex fun ns => ?_
  rcases s with ⟨l', it⟩
  unfold heap_ArenaAllocator_deinit.loop19
  cases ns <;> cases it <;> simp only [List.map_cons, List.map_nil] <;>
    fsym [CAllocSpec.free' h, Child.cown_refund]

include h in
theorem loop19_ct (st : heap_ArenaAllocator_State) (l : BitVec 64) (s : heap_ArenaAllocator_deinitLocals) :
    CTriple (Tgt := Tgt) (Inv19 CI l s)
      ((Zig.loop (heap_ArenaAllocator_deinit.loop19 ⟨⟨CI.cctx, CI.vtp⟩, st⟩)
        heap_ArenaAllocator_deinit.again19).run s)
      (Exit19 CI l) :=
  CTriple.loop (Inv19 CI l) _ (loop19_step CI h st l) s

/-- The outer loop's invariant (the lists not given back yet: `Lists9`). -/
def Inv9 (used fl : Option Ptr) (s : heap_ArenaAllocator_deinitLocals) : FAssn :=
  ⟪s.local1.toNat ≤ 2⟫ ⋆ (Lists9 CI used fl s.local1 ⋆ (CI.cown ⋆ vtR CI.vtp CI.fns.toList ⋆ plain))

/-- The outer loop's exit. -/
def Exit9 (r : heap_ArenaAllocator_deinitExit × heap_ArenaAllocator_deinitLocals) : FAssn :=
  FAssn.ex fun s' => ⟪r = (.br8, s')⟫ ⋆ (CI.cown ⋆ vtR CI.vtp CI.fns.toList ⋆ plain)

include h in
theorem loop9_step (used fl : Option Ptr) (s : heap_ArenaAllocator_deinitLocals) :
    CTriple (Tgt := Tgt) (Inv9 CI used fl s)
      ((heap_ArenaAllocator_deinit.loop9 ⟨⟨CI.cctx, CI.vtp⟩, ⟨used, fl⟩⟩ #v[used, fl]).run s)
      (fun r => if heap_ArenaAllocator_deinit.again9 r.1 then Inv9 CI used fl r.2 else Exit9 CI r) := by
  rcases s with ⟨l, it⟩
  unfold heap_ArenaAllocator_deinit.loop9
  obtain rfl | rfl | hl : l = 0 ∨ l = 1 ∨ 2 ≤ l.toNat := by bv_omega
  all_goals fsym [loop19_ct CI h]

include h in
theorem loop9_ct (used fl : Option Ptr) (s : heap_ArenaAllocator_deinitLocals) :
    CTriple (Tgt := Tgt) (Inv9 CI used fl s)
      ((Zig.loop (heap_ArenaAllocator_deinit.loop9 ⟨⟨CI.cctx, CI.vtp⟩, ⟨used, fl⟩⟩ #v[used, fl])
        heap_ArenaAllocator_deinit.again9).run s)
      (Exit9 CI) :=
  CTriple.loop (Inv9 CI used fl) _ (loop9_step CI h used fl) s

end Deinit

/-- `deinit` (`DeinitCt`): both lists, by `loop9`. -/
theorem deinit_ct : DeinitCt tables fun c v u f => heap_ArenaAllocator_deinit ⟨⟨c, v⟩, ⟨u, f⟩⟩ := by
  intro CI h used fl
  unfold heap_ArenaAllocator_deinit
  fsym [loop9_ct CI h]

/-! ## `reset`'s retaining modes

`loop78`, `loop66`'s invariant (`Inv66`, `Exit66`) and the walks of its body per list
(`loop66_c0`, `loop66_c1`) are in this module's parts `Retain`, `Loop66C0` and `Loop66C1` (the
doc of `Retain`'s block describes the walk). -/

section Retain

variable (CI : Child) (h : CAllocSpec (CVTable.dispatch tables CI.fns) CI.cctx CI.toFAllocInv)
  (ctx : Ptr) (Ac Sc : Nat) (Kc : BlockKind)

attribute [local fsym_facts] MemFacts.region_end

include h in
/-- One run of `loop66`'s body, for every list index: the first list (`loop66_c0`), the second
(`loop66_c1`), or past both (`br65`). -/
theorem loop66_step (hfit : CI.FitsUpTo (2 ^ 63) 3) (pu pf : Ptr) (xu xf : Option Ptr)
    (v0 v1 : BitVec 64) (hv0 : v0.toNat + 24 ≤ 2 ^ 63) (hv1 : v1.toNat + 24 ≤ 2 ^ 63)
    (s : heap_ArenaAllocator_resetLocals) :
    CTriple (Tgt := Tgt) (Inv66 CI ctx Ac Sc Kc pu pf xu xf s)
      ((heap_ArenaAllocator_reset.loop66 ctx #v[pu, pf] #v[v0, v1]).run s)
      (fun r => if heap_ArenaAllocator_reset.again66 r.1 then Inv66 CI ctx Ac Sc Kc pu pf xu xf r.2
        else Exit66 CI ctx Ac Sc Kc pu pf r) := by
  rcases s with ⟨ok, l, it⟩
  obtain rfl | rfl | hl : l = 0 ∨ l = 1 ∨ 2 ≤ l.toNat := by bv_omega
  · exact loop66_c0 CI h ctx Ac Sc Kc hfit pu pf xu xf v0 v1 hv0 ok it
  · exact loop66_c1 CI h ctx Ac Sc Kc hfit pu pf xu xf v0 v1 hv1 ok it
  · unfold heap_ArenaAllocator_reset.loop66
    fsym

include h in
/-- **`loop66`** handles both lists in turn (`CTriple.loop`, `Inv66`): each list's nodes go back to
the child but the one it keeps (`KeptAt`). -/
theorem loop66_ct (hfit : CI.FitsUpTo (2 ^ 63) 3) (pu pf : Ptr) (xu xf : Option Ptr)
    (v0 v1 : BitVec 64) (hv0 : v0.toNat + 24 ≤ 2 ^ 63) (hv1 : v1.toNat + 24 ≤ 2 ^ 63) (ok : Bool)
    (it : Option Ptr) :
    CTriple (Tgt := Tgt) (Inv66 CI ctx Ac Sc Kc pu pf xu xf ⟨ok, 0, it⟩)
      ((Zig.loop (heap_ArenaAllocator_reset.loop66 ctx #v[pu, pf] #v[v0, v1])
        heap_ArenaAllocator_reset.again66).run ⟨ok, 0, it⟩)
      (Exit66 CI ctx Ac Sc Kc pu pf) :=
  CTriple.loop (Inv66 CI ctx Ac Sc Kc pu pf xu xf) _
    (loop66_step CI h ctx Ac Sc Kc hfit pu pf xu xf v0 v1 hv0 hv1) _

end Retain

/-! ## `reset` -/

/-- `reset(.free_all)` (`ResetFreeAllCt`): `deinit` gives both lists back to the child, the list
heads become empty, and the arena has no node at epoch `e + 1` (`own_empty`). -/
theorem reset_free_all_ct : ResetFreeAllCt tables fun ctx => heap_ArenaAllocator_reset ctx .free_all := by
  intro CI h γ e ctx
  have hd := child_decode CI
  unfold heap_ArenaAllocator_reset
  fsym [deinit_ct CI h, own_empty]

/-- `reset(.retain_capacity)` (`ResetRetainCt`): `loop66_ct` gives every node back to the child
except at most one per list, and what is kept is the arena at epoch `e + 1` (`own_kept`). -/
theorem reset_retain_capacity_ct :
    ResetRetainCt tables fun ctx => heap_ArenaAllocator_reset ctx .retain_capacity := by
  intro CI h hfit γ e ctx
  have hd := child_decode CI
  unfold heap_ArenaAllocator_reset
  fsym [count_spec CI, loop66_ct CI h ctx, own_kept]

/-- `reset(.retain_with_limit l)` (`ResetLimitCt`): as `retain_capacity` with the limit `l` (a
limit of `0` is `free_all`'s path: `deinit`, `own_empty`). -/
theorem reset_retain_with_limit_ct :
    ResetLimitCt tables fun ctx l => heap_ArenaAllocator_reset ctx (.retain_with_limit l) := by
  intro CI h hfit γ e ctx l
  have hd := child_decode CI
  unfold heap_ArenaAllocator_reset
  fsym [count_spec CI, loop66_ct CI h ctx, own_kept, deinit_ct CI h, own_empty]

/-- **The arena in this translation** (`ArenaCode`): its allocators, its entries and their walks
above, from which `ArenaCode`'s theorems give the specification. -/
def code : ArenaCode Tgt where
  tables := tables
  free ctx s k ra := heap_ArenaAllocator_free ctx s ⟨BitVec.ofNat 6 k⟩ ra
  resize ctx s k n ra := heap_ArenaAllocator_resize ctx s ⟨BitVec.ofNat 6 k⟩ n ra
  remap ctx s k n ra := heap_ArenaAllocator_remap ctx s ⟨BitVec.ofNat 6 k⟩ n ra
  count := heap_ArenaAllocator_countListCapacity
  deinit c v u f := heap_ArenaAllocator_deinit ⟨⟨c, v⟩, ⟨u, f⟩⟩
  resetFreeAll ctx := heap_ArenaAllocator_reset ctx .free_all
  resetRetain ctx := heap_ArenaAllocator_reset ctx .retain_capacity
  resetLimit ctx l := heap_ArenaAllocator_reset ctx (.retain_with_limit l)
  free_ct := free_ct
  resize_ct := resize_ct
  remap_ct := remap_ct
  count_spec := count_spec
  deinit_ct := deinit_ct
  reset_free_all_ct := reset_free_all_ct
  reset_retain_capacity_ct := reset_retain_capacity_ct
  reset_retain_with_limit_ct := reset_retain_with_limit_ct
-- END case instances

end AllocArena.ArenaSpecFixed

#print axioms AllocArena.ArenaSpecFixed.code
