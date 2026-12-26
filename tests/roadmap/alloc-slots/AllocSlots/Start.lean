import AllocSlots.Spec
import AllocSlots.Client
import ZigLean.Sep.Iface.StartGlobals
import ZigLean.Sep.Std.ThreadDeadline

/-!
# The program from its start: the client over a `Pool` over the program's own slots

`slots_client v n` makes a `Pool` over the first `n` slots of the program's buffer (at most all four) and runs the
client over it.

* `slots_client_spec`: the program over the memory of its buffer and its vtable.
* `start`: the start memory `mem0` holds exactly that. The proof names the globals that the program uses (`gs`) and
  frames the others, so one text holds for every Zig version.
* `client_start`: both together. No allocator is a hypothesis.
-/

namespace AllocSlots.Start

open Zig Zig.Witness Zig.FAssn Gen Gen.Pool AllocSlots

/-- The program's buffer of four slots: global 5. -/
abbrev bufp : Ptr := ⟨some 5, 0⟩

/-- The region of the slots that the pool gets. -/
abbrev buf (A : Nat) (n : BitVec 64) : BumpBuf := ⟨bufp, 16 * min 4 n.toNat, A, 64, .global⟩

/-- What the program returns: out of memory, or the client's sum. -/
def Res (v : BitVec 8) (r : BitVec 32) : Prop := r = 1000 ∨ r = Client.expected v

/-- **The client over the pool**, whose slots the program gives up afterwards (`Junk`). The pool's fees are empty
(`FAllocInv.fee`). -/
theorem client_pool [Ext] (ctx : Ptr) (N : BumpBuf) (m : BitVec 64) (v : BitVec 8) :
    CTriple ((inv ctx N m).own ⋆ (vtR vtp fns.toList ⋆ plain)) (budget_budget_client ⟨ctx, vtp⟩ v)
      (fun r => ⟪Client.Out v r⟫ ⋆
        ((FAssn.ex fun c : Nat => FAssn.ex fun hd : Option Ptr => mem ctx N m c hd ⋆ Junk) ⋆
          (vtR vtp fns.toList ⋆ plain))) := by
  have e : ((inv ctx N m).own ⋆ ((inv ctx N m).fee Frac.one ⋆ ((inv ctx N m).fee Frac.one ⋆ vtR vtp fns.toList)) ⋆
      plain) = ((inv ctx N m).own ⋆ (vtR vtp fns.toList ⋆ plain)) := by
    show (_ ⋆ (FAssn.emp ⋆ (FAssn.emp ⋆ _)) ⋆ _) = _
    simp only [Zig.emp_sep_eq]
  have h := Client.client_spec ctx vtp fns (inv ctx N m) Frac.one v trivial trivial (cAllocSpec_dispatch ctx N m)
  rw [e] at h
  exact h.eupd_post fun _ => EUpd.frameL (EUpd.frame slotInvAt.giveUp)

/-- The pool's slots out of the buffer: the rest of the buffer stays with the program. -/
theorem split {A : Nat} {n : BitVec 64} {q : Frac} {bs : Array Byte} (hs : bs.size = 64) :
    EUpd (up (regionIn bufp A 64 .global 8 bs) ⋆ (bshare 5 q 64 ⋆ bclaim 5 0 64 none))
      ((pshare bufp q (buf A n).fin none ⋆ (up (regionIn bufp A 64 .global 8 (bs.extract 0 (buf A n).cap)) ⋆
        pclaim bufp 0 (buf A n).fin none)) ⋆
          (up (regionIn (bufp.add (buf A n).cap) A 64 .global 1 (bs.extract (buf A n).cap bs.size)) ⋆
            bclaim 5 (buf A n).fin 64 none)) := by
  have hc : (buf A n).cap ≤ 64 := by simp only; omega
  have hf : (buf A n).fin = (buf A n).cap := by simp [BumpBuf.fin]
  rw [pclaim_eq rfl, ← bclaim_split (Nat.zero_le (buf A n).fin) (hf ▸ hc)]
  refine EUpd.trans (EUpd.frame (Auto.up_region_split (k := (buf A n).cap) (a' := 1) (by omega) (Nat.mod_one _)))
    (EUpd.trans (EUpd.frameL (EUpd.frame (EUpd.trans (EUpd.weaken (hf ▸ hc)) (EUpd.of_imp fun _ =>
      (pshare_iff (p := bufp) rfl).mpr)))) (EUpd.of_ac (by ac_rfl)))

/-- **The pool over the buffer**: the program owns the whole buffer when it makes the pool, and keeps the rest
(`split`). Zig 0.15.2 and 0.14.1 read the whole buffer before, so the split is at this step. -/
theorem pool_init {A : Nat} {n : BitVec 64} {q : Frac} {bs : Array Byte} (hs : bs.size = 64) (h8 : A % 8 = 0)
    (hN : (buf A n).Slots 16 3)
    (ctx : Ptr) (m : BitVec 64) :
    FTTotalTriple (mem ctx (buf A n) m 0 none ⋆ (known 5 A ⋆ (up (bytesAt bufp A 64 .global bs) ⋆
        (bshare 5 q 64 ⋆ bclaim 5 0 64 none)))) (Pool_allocator ctx)
      (fun r => (⟪r = (⟨ctx, vtp⟩ : mem_Allocator)⟫ ⋆ (inv ctx (buf A n) m).own) ⋆
        (up (regionIn (bufp.add (buf A n).cap) A 64 .global 1 (bs.extract (buf A n).cap bs.size)) ⋆
          bclaim 5 (buf A n).fin 64 none)) :=
  .eupd (EUpd.trans (EUpd.frameL (EUpd.frameL (EUpd.trans (EUpd.of_imp fun _ => sep_mono_left fun _ => up_imp fun _ y =>
      Region.regionIn_of_block y (by simpa using h8) (by decide)) (split hs)))) (EUpd.of_ac (by simp only [fresh]; ac_rfl)))
    (((allocator_init ctx (buf A n) m 5 q 8 (bs.extract 0 (buf A n).cap) hN rfl
      (by simp only [Array.size_extract]; omega)).conseq (fun _ h => h) fun _ _ => sep_mono_right fun _ =>
        slotInvAt.any).frame)

set_option maxHeartbeats 4000000 in
/-- **The program** over the memory of its buffer and its vtable: the client's sum or `1000`. The buffer is
given up at the end (`Junk`). -/
theorem slots_client_spec [Ext] (v : BitVec 8) (n : BitVec 64) (A : Nat) (q : Frac) (bs : Array Byte)
    (hs : bs.size = 64) (hA : A + 64 ≤ 2 ^ 63) (h8 : A % 8 = 0) :
    CTriple ((up (regionIn bufp A 64 .global 8 bs) ⋆ (bshare 5 q 64 ⋆ bclaim 5 0 64 none)) ⋆
        (known 5 A ⋆ (vtR vtp fns.toList ⋆ plain))) (slots_client v n)
      (fun r => ⟪Res v r⟫ ⋆ (Junk ⋆ plain)) := by
  have hN : (buf A n).Slots 16 3 := ⟨by decide, rfl, Int.le_refl 0, by simp only; omega, by simpa using h8, by decide⟩
  fsym [fun ctx m => pool_init (q := q) hs h8 hN ctx m, fun ctx m => client_pool ctx (buf A n) m v]

/-! ## The start memory holds the precondition -/

/-- The globals the program uses, blocks 0 to 5 in every Zig version: the vtable (0), its functions and the
buffer (5). -/
def gs : List (Array Byte × Nat × BlockKind) :=
  let f := (#[.undef], 1, .constGlobal)
  [(vtableBytes fns.toList, 8, .constGlobal), f, f, f, f, (Array.replicate 64 .undef, 8, .global)]

theorem globals0_eq : globals0 = gs ++ globals0.drop gs.length := by decide +kernel

/-- The start memory: these globals, then the program's others, with the oracle's words set apart. -/
theorem mem0_eq (σ : Placement) (arbitrary : Array (BitVec 64)) :
    mem0 σ arbitrary = { Mem.ofGlobals σ (gs ++ globals0.drop gs.length) with arbitrary } := by
  rw [← globals0_eq]; rfl

theorem fit : Mem.GlobalsFit (gs ++ globals0.drop gs.length) := by decide +kernel

theorem lo : ∀ g ∈ gs ++ globals0.drop gs.length, g.2.2.mappedLo = 0 := by decide +kernel

theorem mem0_fseq (σ : Placement) (arbitrary : Array (BitVec 64)) : (mem0 σ arbitrary).FSeq :=
  mem0_eq σ arbitrary ▸ (Mem.init_fseq σ _ fit).withOracle arbitrary

/-- **The program's precondition holds at its start**, under every placement and oracle. -/
theorem start (σ : Placement) (arbitrary : Array (BitVec 64)) : ∃ A, A + 64 ≤ 2 ^ 63 ∧ A % 8 = 0 ∧
    FAdmit.At (mem0 σ arbitrary) ((up (regionIn bufp A 64 .global 8 (Array.replicate 64 .undef)) ⋆
      (bshare 5 Frac.one.half 64 ⋆ bclaim 5 0 64 none)) ⋆ (known 5 A ⋆ (vtR vtp fns.toList ⋆ plain))) := by
  have h := FAdmit.At.init_claims_prefix σ gs _ lo
  simp only [globals, gclaims, gs, List.length_cons, List.length_nil, sepN, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Nat.reduceAdd, Array.size_replicate, List.size_toArray, vtableBytes_size,
    VTableFns.toList, Nat.reduceMul, Zig.sep_emp_eq] at h
  -- the buffer and the vtable; the functions' globals and the vtable's claim join the frame
  let b := gblock 5 (Array.replicate 64 .undef) 8 .global
  let v := gblock 0 (vtableBytes fns.toList) 8 .constGlobal
  let f (j : BlockId) := gblock j #[.undef] 1 .constGlobal
  have h := (h.mono fun _ x => ac_cast x (Q := (b ⋆ (v ⋆ (bclaim 5 0 64 ⋆ plain))) ⋆ ((f 1 ⋆ f 2 ⋆ f 3 ⋆ f 4) ⋆
      (bclaim 0 0 32 ⋆ bclaim 1 0 1 ⋆ bclaim 2 0 1 ⋆ bclaim 3 0 1 ⋆ bclaim 4 0 1))) (by
      simp only [b, v, f, VTableFns.toList]; ac_rfl)).frame
  have h := h.eupd (Mem.init_fseq σ _ fit) (EUpd.trans (EUpd.frame (gblock_region (n := 64) (by decide) (by decide)
    (Nat.dvd_refl 8) (by simp) (by simp))) (EUpd.frameL (EUpd.frame
      (gblock_vtR (by decide) (by decide) (by simp [VTableFns.toList])))))
  rw [sep_ex_eq] at h
  obtain ⟨A, h⟩ := h.ex
  obtain ⟨⟨-, h8, hA⟩, h⟩ := (h.mono fun _ x => sep_assoc x).lift
  simp only [Array.size_replicate] at hA h
  refine ⟨A, hA, h8, mem0_eq σ arbitrary ▸ ((h.mono fun _ x => ac_cast x ?_).frame
    (R := bauth 5 64 .global Frac.one.half ⋆ v)).withOracle arbitrary⟩
  simp only [v]
  ac_rfl

/-- **The program from its start.** From `mem0`, under every placement and every sequence of the oracle's words, in
every environment and for every number of slots: each run that ends returns the client's sum or `1000`; it is never
`.illegal` or a panic. No allocator is assumed. -/
theorem client_start [Ext] (σ : Placement) (arbitrary : Array (BitVec 64)) (v : BitVec 8) (slots : BitVec 64) (n : Nat) :
    match ((Sched.soloRun n (slots_client v slots)).run (mem0 σ arbitrary)).run with
    | none => True
    | some (.error e) => e = .stackOverflow
    | some (.ok (r, _)) => Res v r := by
  obtain ⟨A, hA, h8, r, rF, hh, hp⟩ := start σ arbitrary
  have h := (slots_client_spec v slots A _ _ (by simp) hA h8).toSolo n _ r rF hh hp (mem0_fseq σ arbitrary)
  split at h <;> rename_i he <;> rw [he]
  · trivial
  · exact h
  · have ⟨_, _, h, _⟩ := h
    exact (sep_lift.mp h).1

end AllocSlots.Start
