import Session.Copies
import ZigLean.Sep.Core.ConcLoop

/-!
# The answer to one request

`answer_spec`, for every allocator that meets `CAllocSpec` and has a reset ledger: `answer` copies the fields
and returns their checksum, or `OutOfMemory` at whichever allocation fails first. In both outcomes the blocks it
leaves in the scope go back to the allocator's state without code (`copies_ret`, `ResetLedger.ret`), so the
whole fee is there again and the scope can be reset.
-/

namespace Session

open Zig Zig.FAssn AllocArena.ArenaFixedLinux AllocArena.ArenaSpecFixed

variable {I : FAllocInv} {γ e : Nat}

/-! ## Giving the copies back -/

/-- The bytes of a copy go back without running code (nothing for an empty one). -/
theorem owned_ret (L : ResetLedger I γ e) (φ : Frac) (s : Slice) (vs : Array (BitVec 8))
    (hs : s.len.toNat = vs.size) :
    EUpd (I.own ⋆ I.owned 0 φ s.ptr (itemsBytes vs)) (I.own ⋆ I.fee φ) := by
  have hz : (itemsBytes vs).size = vs.size := by rw [itemsBytes_size]; exact Nat.mul_one _
  by_cases h0 : vs.size = 0
  · rw [I.owned_zero (by omega)]; exact EUpd.of_imp fun _ h => h
  · rw [I.owned_pos (by omega)]; exact L.ret s 0 φ _ (by omega) (by omega)

theorem copyBytes_size (q : Option Ptr) (s : Slice) :
    (writeBytes (writeBytes (Array.replicate 24 .undef) 0 (Enc.encode q)) 8 (Enc.encode s)).size = 24 := by
  have hq : (Enc.encode q).size = 8 := LawfulEnc.size_encode q
  have hs : (Enc.encode s).size = 16 := LawfulEnc.size_encode s
  have h := writeBytes_size (Array.replicate 24 .undef) 0 (Enc.encode q) (by simp; omega)
  rw [writeBytes_size _ _ _ (by rw [h]; simp; omega), h]; simp

theorem paid_cons {ρ : Frac} {c : Item} {cs : List Item} :
    (ρ.add (c.φ.add c.φ)).add (paid cs) = ρ.add (paid (c :: cs)) := Frac.add_assoc _ _ _

/-- **Every copy goes back**: with the fee `ρ` left, the allocator's state has all fees again. -/
theorem copies_ret (L : ResetLedger I γ e) :
    ∀ (cs : List Item) (hd : Option Ptr) (ρ : Frac), 0 < ρ.val → (∀ c ∈ cs, 0 < c.φ.val) →
      EUpd (I.own ⋆ (I.fee ρ ⋆ copies I hd cs)) (I.own ⋆ I.fee (ρ.add (paid cs)))
  | [], hd, ρ, _, _ => by
    rw [show ρ.add (paid []) = ρ from Frac.add_zero ρ]
    exact EUpd.of_imp fun r h => sep_mono_right (fun r h => (sep_lift.mp (sep_comm h)).2) h
  | c :: cs, hd, ρ, hρ, hc => by
    have hφ := hc c (by simp)
    have h2 : 0 < (c.φ.add c.φ).val := by simp only [Frac.add]; grind
    have h3 : 0 < (ρ.add (c.φ.add c.φ)).val := by simp only [Frac.add]; grind
    intro m r rF hh hp hm
    obtain ⟨p, q, s, hs, hp⟩ : ∃ (p : Ptr) (q : Option Ptr) (s : Slice), s.len.toNat = c.vs.size ∧ ((I.own ⋆ I.granted p 3 c.φ
        (writeBytes (writeBytes (Array.replicate 24 .undef) 0 (Enc.encode q)) 8 (Enc.encode s))) ⋆
        (I.owned 0 c.φ s.ptr (itemsBytes c.vs) ⋆ (I.fee ρ ⋆ listSeg (copyNode I) q none cs))) r := by
      have h' : (copies I hd (c :: cs) ⋆ (I.own ⋆ I.fee ρ)) r := ac_cast hp (by ac_rfl)
      obtain ⟨p, q, rfl, hn⟩ := listSeg_cons h'
      obtain ⟨s, hn⟩ := sep_ex.mp hn
      obtain ⟨hs, hn⟩ := sep_lift.mp (sep_assoc hn)
      exact ⟨p, q, s, hs, ac_cast hn (by ac_rfl)⟩
    refine EUpd.trans (EUpd.frame (L.ret ⟨p, 24⟩ 3 c.φ _ ?_ ?_)) (EUpd.trans
      (P' := (I.own ⋆ I.owned 0 c.φ s.ptr (itemsBytes c.vs)) ⋆ (I.fee c.φ ⋆ (I.fee ρ ⋆ listSeg (copyNode I) q none cs)))
      (EUpd.of_imp fun _ h => ac_cast h (by ac_rfl)) (EUpd.trans (EUpd.frame (owned_ret L c.φ s c.vs hs))
      (EUpd.trans (P' := I.own ⋆ (I.fee (ρ.add (c.φ.add c.φ)) ⋆ listSeg (copyNode I) q none cs)) ?_
        (paid_cons ▸ copies_ret L cs q _ h3 fun c' h => hc c' (by simp [h]))))) m r rF hh hp hm
    · exact (copyBytes_size q s).symm
    · rw [copyBytes_size]; decide
    · rw [I.fee_add _ _ hρ h2, I.fee_add _ _ hφ hφ]
      exact EUpd.of_imp fun _ h => ac_cast h (by ac_rfl)

/-- A fee pays the two blocks of a copy with a quarter each and half of it stays. -/
theorem fee_quarters {ρ : Frac} (hρ : 0 < ρ.val) :
    I.fee ρ = (I.fee ρ.half.half ⋆ (I.fee ρ.half.half ⋆ I.fee ρ.half)) := by
  rw [← sep_assoc_eq, ← I.fee_half (Frac.half_pos hρ), ← I.fee_half hρ]

/-- What a failed `create` leaves gives the fees back. -/
theorem create_ret {cs : List Item} {hd : Option Ptr} {ρ : Frac} (hρ : 0 < ρ.val) (hc : ∀ c ∈ cs, 0 < c.φ.val)
    (L : ResetLedger I γ e) :
    EUpd (I.own ⋆ (I.fee ρ.half.half ⋆ (I.fee ρ.half.half ⋆ (I.fee ρ.half ⋆ copies I hd cs))))
      (I.own ⋆ I.fee (ρ.add (paid cs))) := by
  refine EUpd.trans (EUpd.of_imp fun r h => ?_) (copies_ret L cs hd ρ hρ hc)
  rw [fee_quarters hρ]
  exact ac_cast h (by ac_rfl)

/-- What a failed `dupe` leaves, the node of the copy among it, gives the fees back. -/
theorem node_ret {cs : List Item} {hd : Option Ptr} {ρ : Frac} (hρ : 0 < ρ.val) (hc : ∀ c ∈ cs, 0 < c.φ.val)
    (L : ResetLedger I γ e) {p : Ptr} :
    EUpd (I.own ⋆ (I.granted p 3 ρ.half.half (Array.replicate 24 .undef) ⋆
        (I.fee ρ.half.half ⋆ (I.fee ρ.half ⋆ copies I hd cs))))
      (I.own ⋆ I.fee (ρ.add (paid cs))) := by
  refine EUpd.trans (EUpd.of_imp fun r h => sep_assoc' h) (EUpd.trans
    (EUpd.frame (L.ret ⟨p, 24⟩ 3 ρ.half.half _ (by simp) (by simp))) (EUpd.trans
    (EUpd.of_imp fun r h => sep_assoc h) (create_ret hρ hc L)))

/-! ## `copyAll` -/

variable (I) in
/-- The copies of `vss` in the scope and the fees that are left, `T` in all. -/
def Kept (T : Frac) (vss : List (Array (BitVec 8))) (hd : Option Ptr) : FAssn :=
  FAssn.ex fun cs : List Item => FAssn.ex fun ρ : Frac =>
    ⟪0 < ρ.val ∧ (∀ c ∈ cs, 0 < c.φ.val) ∧ ρ.add (paid cs) = T ∧ cs.map (·.vs) = vss⟫ ⋆
      (I.own ⋆ (I.fee ρ ⋆ copies I hd cs))

variable (I) in
/-- How `copyAll`'s loop ends: every field copied, or no memory and every copy given back. -/
def LoopPost (T : Frac) (vss : List (Array (BitVec 8))) : session_copyAllExit × session_copyAllLocals → FAssn
  | (.br6, s) => Kept I T vss s.copies
  | (.ret (.error e), _) => ⟪e = "OutOfMemory"⟫ ⋆ (I.own ⋆ I.fee T)
  | _ => ⟪False⟫

variable (ctx vtp : Ptr) (fns : VTableFns)

-- the store of `next` at the start of the node (not a default rule, `Alloc/Region.lean`)
attribute [local fsym] FTotalTriple.regionStore0

-- (`dupe` is walked by its contract: sealed, so that Lean does not run its code while it matches the call, as
-- `push` in `Proofs/Lists/Alloc.lean`)
seal mem_Allocator_dupe__anon_63991a21d32c in
/-- `copyAll`'s loop, by induction on the fields. -/
theorem copy_loop (L : ResetLedger I γ e) (h : CAllocSpec (CVTable.dispatch tables fns) ctx I)
    (hf : I.fits (24 : BitVec 64).toNat 3) :
    ∀ (fs : List Fld) (it hd : Option Ptr) (cs : List Item) (ρ : Frac), 0 < ρ.val →
      (∀ c ∈ cs, 0 < c.φ.val) → (∀ f ∈ fs, 0 < f.vs.size → I.fits f.vs.size 0) →
      CTriple ((I.own ⋆ (I.fee ρ ⋆ (copies I hd cs ⋆ (fields it fs ⋆ vtR vtp fns.toList)))) ⋆ plain)
        ((Zig.loop (session_copyAll.loop7 ⟨ctx, vtp⟩) session_copyAll.again7).run ⟨hd, it⟩)
        (fun r => (LoopPost I (ρ.add (paid cs)) ((fs.map (·.vs)).reverse ++ cs.map (·.vs)) r ⋆
          (fields it fs ⋆ vtR vtp fns.toList)) ⋆ plain)
  | [], none, hd, cs, ρ, hρ, hc, _ => by
    rw [CM.loop_run]
    conv in StateT.run (session_copyAll.loop7 _) _ => rw [session_copyAll.loop7]
    fsym [session_copyAll.again7.eq_def]
  | f :: fs, some p, hd, cs, ρ, hρ, hc, hv => by
    rw [CM.loop_run]
    conv in StateT.run (session_copyAll.loop7 _) _ => rw [session_copyAll.loop7]
    have hh : 0 < ρ.half.val := Frac.half_pos hρ
    have hφ : 0 < ρ.half.half.val := Frac.half_pos hh
    have ih := fun it hd => copy_loop L h hf fs it hd (⟨f.vs, ρ.half.half⟩ :: cs) ρ.half hh
      (fun c hc' => by rcases List.mem_cons.mp hc' with rfl | h; exact hφ; exact hc c h)
      (fun w hw => hv w (by simp [hw]))
    rw [show ρ.half.add (paid (⟨f.vs, ρ.half.half⟩ :: cs)) = ρ.add (paid cs) by
      rw [← paid_cons, Frac.half_add_half, Frac.half_add_half],
      show (fs.map (·.vs)).reverse ++ (⟨f.vs, ρ.half.half⟩ :: cs).map (·.vs) = ((f :: fs).map (·.vs)).reverse ++ cs.map (·.vs) by simp] at ih
    rw [fee_quarters hρ]
    by_cases h0 : f.vs.size = 0
    · fsym [session_copyAll.again7.eq_def, ih, create_spec ctx vtp fns I ρ.half.half h hf, dupe_empty,
        create_ret (cs := cs) hρ hc L, node_ret (cs := cs) hρ hc L]
    · have hfit := hv f (by simp) (by omega)
      fsym [session_copyAll.again7.eq_def, ih, create_spec ctx vtp fns I ρ.half.half h hf,
        dupe_spec ctx vtp fns I ρ.half.half h,
        create_ret (cs := cs) hρ hc L, node_ret (cs := cs) hρ hc L]
  | [], some _, _, _, _, _, _, _ | _ :: _, none, _, _, _, _, _, _ => by
    rw [CM.loop_run]
    conv in StateT.run (session_copyAll.loop7 _) _ => rw [session_copyAll.loop7]
    fsym

variable (I) in
/-- What `copyAll` returns: the copies in the reverse order of the fields, or no memory and every copy given
back. -/
def CopyPost (T : Frac) (fs : List Fld) : Except ErrName (Option Ptr) → FAssn
  | .ok hd => Kept I T (fs.map (·.vs)).reverse hd
  | .error e => ⟪e = "OutOfMemory"⟫ ⋆ (I.own ⋆ I.fee T)

theorem copyAll_spec (L : ResetLedger I γ e) (h : CAllocSpec (CVTable.dispatch tables fns) ctx I)
    (hf : I.fits (24 : BitVec 64).toNat 3) (fs : List Fld) (hd : Option Ptr) (T : Frac)
    (hT : 0 < T.val) (hv : ∀ f ∈ fs, 0 < f.vs.size → I.fits f.vs.size 0) :
    CTriple ((I.own ⋆ (I.fee T ⋆ (fields hd fs ⋆ vtR vtp fns.toList))) ⋆ plain)
      (session_copyAll ⟨ctx, vtp⟩ hd)
      (fun r => (CopyPost I T fs r ⋆ (fields hd fs ⋆ vtR vtp fns.toList)) ⋆ plain) := by
  have hl := copy_loop ctx vtp fns L h hf fs hd none [] T hT (by simp) hv
  rw [show T.add (paid []) = T from Frac.add_zero T, List.map_nil, List.append_nil] at hl
  unfold session_copyAll
  fsym [hl]

theorem fieldSum_reverse (fs : List (Array (BitVec 8))) : fieldSum fs.reverse = fieldSum fs := by
  have happ : ∀ a b, fieldSum (a ++ b) = fieldSum a + fieldSum b := fun a b => by simp [fieldSum]
  induction fs with
  | nil => rfl
  | cons v fs ih =>
    rw [List.reverse_cons, happ, ih, fieldSum_cons, BitVec.add_comm]
    simp [fieldSum]

/-- **`checksum`** of the copies: the sum of their bytes, the copies stay. -/
theorem checksum_spec (cs : List Item) (hd : Option Ptr) :
    FTTotalTriple (copies I hd cs ⋆ plain) (session_checksum hd)
      (fun r => ⟪r = fieldSum (cs.map (·.vs))⟫ ⋆ (copies I hd cs ⋆ plain)) := by
  unfold session_checksum
  fsym [checksum_loop I cs]

variable (I) in
/-- What `answer` returns: the checksum of the fields, or no memory. Either way every block is back and all
fees with it. -/
def AnswerPost (T : Frac) (fs : List Fld) : Except ErrName (BitVec 64) → FAssn
  | .ok v => ⟪v = fieldSum (fs.map (·.vs))⟫ ⋆ (I.own ⋆ I.fee T)
  | .error e => ⟪e = "OutOfMemory"⟫ ⋆ (I.own ⋆ I.fee T)

theorem answer_spec (L : ResetLedger I γ e) (h : CAllocSpec (CVTable.dispatch tables fns) ctx I)
    (hf : I.fits (24 : BitVec 64).toNat 3) (fs : List Fld) (hd : Option Ptr) (T : Frac)
    (hT : 0 < T.val) (hv : ∀ f ∈ fs, 0 < f.vs.size → I.fits f.vs.size 0) :
    CTriple ((I.own ⋆ (I.fee T ⋆ (fields hd fs ⋆ vtR vtp fns.toList))) ⋆ plain)
      (session_answer ⟨ctx, vtp⟩ hd)
      (fun r => (AnswerPost I T fs r ⋆ (fields hd fs ⋆ vtR vtp fns.toList)) ⋆ plain) := by
  unfold session_answer
  fsym [copyAll_spec ctx vtp fns L h hf, checksum_spec, copies_ret L]
  exact (congrArg fieldSum (by assumption)).trans (fieldSum_reverse _)

end Session
