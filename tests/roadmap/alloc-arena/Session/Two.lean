import Session.Spec
import ZigLean.Sep.Mem.BytesCut
import ZigLean.ReprCast

/-!
# Two requests from stack memory

`twoRequests_spec`: `twoRequests` builds two requests in its stack slots, serves them (`serve_spec`) and
returns the encoding of their replies (`Replies`), again for every scope that meets `ResetScope`.
-/

namespace Session

open Zig Zig.FAssn AllocArena.ArenaFixedLinux AllocArena.ArenaSpecFixed

-- (the array `text`)
attribute [local instance] lawfulEnc_vector

/-- Bytes that are an encoding are the value. -/
theorem pts_of_encode {T : Type} [Enc T] [LawfulEnc T] {p : Ptr} {A Sz a : Nat} {bs : Array Byte} {v : T} {r : Res}
    (he : bs = Enc.encode v) (ha : (A + p.off.toNat) % a = 0)
    (h : up (bytesAt p A Sz .stack bs) r) : up (pts p a v) r := by
  subst he
  exact up_pts_of_region (LawfulEnc.size_encode v) (LawfulEnc.decode_encode v) ⟨⟨A, Sz, .stack, ha, by decide, h.1⟩, h.2⟩

/-- A write in front of the byte `n` is a write into the first `n` bytes. -/
theorem writeBytes_extract (bs cs : Array Byte) {o n : Nat} (h : o + cs.size ≤ n) (hn : n ≤ bs.size) :
    (writeBytes bs o cs).extract 0 n = writeBytes (bs.extract 0 n) o cs := by
  have h1 : (writeBytes bs o cs).size = bs.size := writeBytes_size _ _ _ (by omega)
  have h2 : (writeBytes (bs.extract 0 n) o cs).size = n := by
    rw [writeBytes_size _ _ _ (by simp; omega)]; simp; omega
  apply Array.ext
  · simp only [Array.size_extract]; omega
  · intro i hi hi'
    simp only [writeBytes_eq, Array.getElem_extract, Array.getElem_append, Array.size_append, Array.size_extract] at *
    split <;> split <;> first | rfl | omega | skip
    all_goals (try split) <;> (try split) <;> first | rfl | omega | (congr 1; omega) | skip

/-- **The last field of a struct's bytes**: the bytes in front of it and its value. -/
theorem last_field {T : Type} [Enc T] [LawfulEnc T] {p : Ptr} {A Sz a o : Nat} {bs : Array Byte} {v : T} {r : Res}
    (h0 : 0 ≤ p.off) (hs : bs.size = o + Enc.size T) (ha : (A + p.off.toNat + o) % a = 0)
    (h : up (bytesAt p A Sz .stack (writeBytes bs o (Enc.encode v))) r) :
    (up (bytesAt p A Sz .stack (bs.extract 0 o)) ⋆ up (pts (p.add o) a v)) r := by
  have hv := LawfulEnc.size_encode v
  have h1 : (writeBytes bs o (Enc.encode v)).size = bs.size := writeBytes_size _ _ _ (by omega)
  have h := up_sep ⟨bytesAt_split h.1 (k := o) (by omega), h.2⟩
  refine sep_mono (fun r h => ?_) (fun r h => ?_) h
  · have e := extract_writeBytes_disjoint bs o (Enc.encode v) 0 o (by omega) (by omega) (by omega)
    rw [Nat.zero_add] at e
    exact e ▸ h
  · have e := extract_writeBytes bs o (Enc.encode v) (by omega)
    rw [hv, ← hs, ← h1] at e
    exact pts_of_encode e (by simp only [Ptr.add]; rw [← ha]; congr 1; omega) h

theorem field_in {s : Ptr} {A : Nat} {q : Option Ptr} {t : Slice} (h0 : s.off = 0) (hA : A % 8 = 0) {r : Res}
    (h : (up (bytesAt s A 24 .stack (writeBytes (writeBytes (Array.replicate 24 .undef) 0 (Enc.encode q)) (Int.toNat 8) (Enc.encode t)))) r) :
      (up (pts s 8 q) ⋆ up (pts (s.add 8) 8 t)) r := by
  have hq : (Enc.encode q).size = 8 := LawfulEnc.size_encode q
  refine sep_mono_left (fun r h => ?_) (last_field (o := 8) (by omega)
    (by rw [writeBytes_size _ _ _ (by simp; omega)]; simp; rfl) (by omega) h)
  rw [writeBytes_extract _ _ (by omega) (by simp)] at h
  exact pts_of_encode (by simp [writeBytes_eq, hq]) (by omega) h

theorem req_in {s : Ptr} {A : Nat} {q hd : Option Ptr} {v : Option (BitVec 64)} (h0 : s.off = 0) (hA : A % 8 = 0) {r : Res}
    (h : (up (bytesAt s A 32 .stack (writeBytes (writeBytes (writeBytes (Array.replicate 32 .undef) 0 (Enc.encode q)) (Int.toNat 8) (Enc.encode hd))
    (Int.toNat 16) (Enc.encode v)))) r) :
      (up (pts s 8 q) ⋆ (up (pts (s.add 8) 8 hd) ⋆ up (pts (s.add 16) 8 v))) r := by
  have hq : (Enc.encode q).size = 8 := LawfulEnc.size_encode q
  have hd' : (Enc.encode hd).size = 8 := LawfulEnc.size_encode hd
  have e8 : Int.toNat 8 = 8 := rfl
  have e1 : (writeBytes (Array.replicate 32 .undef) 0 (Enc.encode q)).size = 32 := by
    rw [writeBytes_size _ _ _ (by simp; omega)]; simp
  refine sep_assoc (sep_mono_left (fun r h => ?_) (last_field (o := 16) (by omega)
    (by rw [writeBytes_size _ _ _ (by omega), e1]; rfl) (by omega) h))
  rw [writeBytes_extract _ _ (by omega) (by omega), writeBytes_extract _ _ (by omega) (by simp)] at h
  refine sep_mono_left (fun r h => ?_) (last_field (o := 8) (by omega)
    (by rw [writeBytes_size _ _ _ (by simp; omega)]; simp; rfl) (by omega) h)
  rw [writeBytes_extract _ _ (by omega) (by simp)] at h
  exact pts_of_encode (by simp [writeBytes_eq, hq]) (by omega) h

theorem text_in {s : Ptr} {A : Nat} {v1 v2 v3 : BitVec 8} {r : Res}
    (h : (up (bytesAt s A 3 .stack (writeBytes (Array.replicate 3 .undef) 0 (Enc.encode #v[v1, v2, v3])))) r) :
      (up (regionIn s A 3 .stack 1 (itemsBytes #[v1])) ⋆ (up (regionIn (s.elem 1 1#64) A 3 .stack 1 (itemsBytes #[v2])) ⋆
        up (regionIn (s.elem 1 2#64) A 3 .stack 1 (itemsBytes #[v3])))) r := by
  have hz : ∀ v : BitVec 8, (Enc.encode v).size = 1 := fun v => LawfulEnc.size_encode v
  have e : writeBytes (Array.replicate 3 .undef) 0 (Enc.encode #v[v1, v2, v3]) = itemsBytes #[v1] ++ (itemsBytes #[v2] ++ itemsBytes #[v3]) := by
    have : Enc.encode #v[v1, v2, v3] = itemsBytes #[v1] ++ (itemsBytes #[v2] ++ itemsBytes #[v3]) := by
      simp [itemsBytes, show Enc.encode #v[v1, v2, v3] = (#[v1, v2, v3].map Enc.encode).flatten from rfl]
    rw [this]; simp [writeBytes_eq, itemsBytes, hz]
  rw [e] at h
  have hz' : ∀ v : BitVec 8, (itemsBytes #[v]).size = 1 := fun v => by simp [itemsBytes, hz]
  have h := up_sep ⟨Region.bytesAt_append.mpr h.1, h.2⟩
  rw [hz'] at h
  refine sep_mono (fun r h => ⟨⟨Nat.mod_one _, by decide, h.1⟩, h.2⟩) (fun r h => ?_) h
  have h := up_sep ⟨Region.bytesAt_append.mpr h.1, h.2⟩
  rw [hz'] at h
  exact sep_mono (fun r h => ⟨⟨Nat.mod_one _, by decide, h.1⟩, h.2⟩)
    (fun r h => ⟨⟨Nat.mod_one _, by decide, by simpa [Ptr.elem, Ptr.add, Int.add_assoc] using h.1⟩, h.2⟩) h

/-- The two requests of `twoRequests`: the bytes `v`, `v + 1` in two fields and `v + 2` in one. -/
def two (s2 s7 s16 s26 s35 s43 : Ptr) (b : BlockId) (A : Nat) (v : BitVec 8) (r1 r2 : Option (BitVec 64)) : List Req :=
  [⟨s43, some s16, [⟨s16, ⟨s2, 1#64⟩, #[v], b, A, 3, .stack, 1⟩,
      ⟨s7, ⟨s2.elem 1 1#64, 1#64⟩, #[addWrap v 1#8], b, A, 3, .stack, 1⟩], r1⟩,
    ⟨s35, some s26, [⟨s26, ⟨s2.elem 1 2#64, 1#64⟩, #[addWrap v 2#8], b, A, 3, .stack, 1⟩], r2⟩]

/-- The memory of the two requests. -/
abbrev twoMem (s2 s7 s16 s26 s35 s43 : Ptr) (A : Nat) (v : BitVec 8) (r1 r2 : Option (BitVec 64)) : FAssn :=
  (up (pts s43 8 (some s35)) ⋆ (up (pts (s43.add 8) 8 (some s16)) ⋆ up (pts (s43.add 16) 8 r1))) ⋆
  ((up (pts s35 8 (none : Option Ptr)) ⋆ (up (pts (s35.add 8) 8 (some s26)) ⋆ up (pts (s35.add 16) 8 r2))) ⋆
  ((up (pts s26 8 (none : Option Ptr)) ⋆ up (pts (s26.add 8) 8 (Slice.mk (s2.elem 1 2#64) 1#64))) ⋆
  ((up (pts s16 8 (some s7)) ⋆ up (pts (s16.add 8) 8 (Slice.mk s2 1#64))) ⋆
  ((up (pts s7 8 (none : Option Ptr)) ⋆ up (pts (s7.add 8) 8 (Slice.mk (s2.elem 1 1#64) 1#64))) ⋆
  (up (regionIn s2 A 3 .stack 1 (itemsBytes #[v])) ⋆ (up (regionIn (s2.elem 1 1#64) A 3 .stack 1 (itemsBytes #[addWrap v 1#8])) ⋆
        up (regionIn (s2.elem 1 2#64) A 3 .stack 1 (itemsBytes #[addWrap v 2#8]))))))))

variable {s2 s7 s16 s26 s35 s43 : Ptr} {b : BlockId} {A : Nat} {v : BitVec 8} {r1 r2 : Option (BitVec 64)}

theorem two_in (hb : s2.block = some b) :
    EUpd (twoMem s2 s7 s16 s26 s35 s43 A v r1 r2)
      (requests (some s43) (two s2 s7 s16 s26 s35 s43 b A v r1 r2)) := by
  simp only [twoMem, two, requests, fields, listSeg, reqNode, fieldNode, Fld.bytes]
  fsym_entail

theorem two_out :
    EUpd (requests (some s43) (two s2 s7 s16 s26 s35 s43 b A v r1 r2))
      (twoMem s2 s7 s16 s26 s35 s43 A v r1 r2) := by
  simp only [twoMem, two, requests, fields, listSeg, reqNode, fieldNode, Fld.bytes]
  fsym_entail

/-- The checksum of the first request. -/
def sum1 (v : BitVec 8) : BitVec 64 := v.setWidth 64 + (addWrap v 1#8).setWidth 64
/-- The checksum of the second request. -/
def sum2 (v : BitVec 8) : BitVec 64 := (addWrap v 2#8).setWidth 64

/-- The replies of the two requests: each one its checksum, or `null` (no memory). -/
def Replies (v : BitVec 8) (r1 r2 : Option (BitVec 64)) : Prop :=
  (r1 = some (sum1 v) ∨ r1 = none) ∧ (r2 = some (sum2 v) ∨ r2 = none)

theorem two_answered {rs : List Req} (h : Answered (two s2 s7 s16 s26 s35 s43 b A v none none) rs) :
    ∃ r1 r2, Replies v r1 r2 ∧ rs = two s2 s7 s16 s26 s35 s43 b A v r1 r2 := by
  have e1 : fieldSum [#[v], #[addWrap v 1#8]] = sum1 v := by simp [fieldSum, byteSum, sum1]
  have e2 : fieldSum [#[addWrap v 2#8]] = sum2 v := by simp [fieldSum, byteSum, sum2]
  match rs, h with
  | [r, r'], ⟨h1, h2, _⟩ =>
    have h1 : r = _ ∨ r = _ := h1
    have h2 : r' = _ ∨ r' = _ := h2
    simp only [Req.sum, List.map_cons, List.map_nil, e1, e2] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact ⟨_, _, ⟨.inl rfl, .inl rfl⟩, rfl⟩
    · exact ⟨_, _, ⟨.inl rfl, .inr rfl⟩, rfl⟩
    · exact ⟨_, _, ⟨.inr rfl, .inl rfl⟩, rfl⟩
    · exact ⟨_, _, ⟨.inr rfl, .inr rfl⟩, rfl⟩

theorem two_sizes {r : Req} {f : Fld} (hr : r ∈ two s2 s7 s16 s26 s35 s43 b A v r1 r2) (hf : f ∈ r.fs) :
    f.vs.size = 1 := by
  simp only [two, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> simp at hf <;> rcases hf with rfl | rfl <;> rfl

variable {ctx vtp rp dp : Ptr} {fns : VTableFns} {γ : Nat} {I : Nat → FAllocInv} {closed : Nat → FAssn}

/-- `serve` of the two requests, over the stack slots as `twoRequests` wrote them. -/
theorem serve_two (h : ResetScope (CVTable.dispatch tables fns) ctx (callbacks.call rp) (callbacks.call dp) γ I closed)
    (hf : ∀ e, (I e).fits (24 : BitVec 64).toNat 3) (h1 : ∀ e, (I e).fits 1 0) (e : Nat) {A7 A16 A26 A35 A43 : Nat}
    (hb : s2.block = some b) (h7 : s7.off = 0 ∧ A7 % 8 = 0) (h16 : s16.off = 0 ∧ A16 % 8 = 0)
    (h26 : s26.off = 0 ∧ A26 % 8 = 0) (h35 : s35.off = 0 ∧ A35 % 8 = 0) (h43 : s43.off = 0 ∧ A43 % 8 = 0) :
    CTriple (((up (bytesAt s43 A43 32 .stack (writeBytes (writeBytes (writeBytes (Array.replicate 32 .undef) 0
        (Enc.encode (some s35))) (Int.toNat 8) (Enc.encode (some s16))) (Int.toNat 16) (Enc.encode (none : Option (BitVec 64))))) ⋆
      (up (bytesAt s35 A35 32 .stack (writeBytes (writeBytes (writeBytes (Array.replicate 32 .undef) 0
        (Enc.encode (none : Option Ptr))) (Int.toNat 8) (Enc.encode (some s26))) (Int.toNat 16) (Enc.encode (none : Option (BitVec 64))))) ⋆
      (up (bytesAt s26 A26 24 .stack (writeBytes (writeBytes (Array.replicate 24 .undef) 0 (Enc.encode (none : Option Ptr)))
        (Int.toNat 8) (Enc.encode (Slice.mk (s2.elem 1 2#64) 1#64)))) ⋆
      (up (bytesAt s16 A16 24 .stack (writeBytes (writeBytes (Array.replicate 24 .undef) 0 (Enc.encode (some s7)))
        (Int.toNat 8) (Enc.encode (Slice.mk s2 1#64)))) ⋆
      (up (bytesAt s7 A7 24 .stack (writeBytes (writeBytes (Array.replicate 24 .undef) 0 (Enc.encode (none : Option Ptr)))
        (Int.toNat 8) (Enc.encode (Slice.mk (s2.elem 1 1#64) 1#64)))) ⋆
      up (bytesAt s2 A 3 .stack (writeBytes (Array.replicate 3 .undef) 0 (Enc.encode #v[v, addWrap v 1#8, addWrap v 2#8])))))))) ⋆
      ((I e).own ⋆ ((I e).fee Frac.one ⋆ vtR vtp fns.toList))) ⋆ plain)
      (session_serve ⟨⟨ctx, vtp⟩, rp, dp⟩ (some s43))
      (fun _ => (FAssn.ex fun r1 => FAssn.ex fun r2 => ⟪Replies v r1 r2⟫ ⋆
        (twoMem s2 s7 s16 s26 s35 s43 A v r1 r2 ⋆ (closed (e + 2) ⋆ vtR vtp fns.toList))) ⋆ plain) := by
  have hs := serve_spec (vtp := vtp) h hf (two s2 s7 s16 s26 s35 s43 b A v none none) (some s43) e
      fun r hr f hf' _ e => two_sizes hr hf' ▸ h1 e
  refine CTriple.eupd_post (CTriple.eupd (EUpd.trans (EUpd.of_imp (P' := twoMem s2 s7 s16 s26 s35 s43 A v none none ⋆
    (((I e).own ⋆ ((I e).fee Frac.one ⋆ vtR vtp fns.toList)) ⋆ plain)) fun _ h => ?_) (EUpd.trans (EUpd.frame (two_in hb))
    (EUpd.of_imp fun _ h => ac_cast h (by ac_rfl)))) hs) fun _ => EUpd.frame (EUpd.exAll fun rs => ?_)
  · exact sep_mono_left (fun _ => sep_mono (fun _ => req_in h43.1 h43.2) (fun _ => sep_mono (fun _ => req_in h35.1 h35.2)
        (fun _ => sep_mono (fun _ => field_in h26.1 h26.2) (fun _ => sep_mono (fun _ => field_in h16.1 h16.2)
        (fun _ => sep_mono (fun _ => field_in h7.1 h7.2) (fun _ => text_in)))))) (sep_assoc h)
  · refine EUpd.lift fun ha => ?_
    obtain ⟨r1, r2, hr, rfl⟩ := two_answered ha
    refine EUpd.trans (EUpd.of_imp fun _ h => ac_cast h (by ac_rfl)) (EUpd.trans (EUpd.frame two_out)
      (EUpd.of_imp fun _ h => ⟨r1, r2, sep_lift.mpr ⟨hr, h⟩⟩))

/-- A `Request`'s stack slot ends with its fields (once for both slots). -/
theorem free_req {s : Ptr} {b : BlockId} {q hd : Option Ptr} {v : Option (BitVec 64)} (hb : s.block = some b)
    (h0 : s.off = 0) :
    FTTotalTriple (bauth b 32 .stack Frac.one ⋆ (up (pts s 8 q) ⋆ (up (pts (s.add 8) 8 hd) ⋆ up (pts (s.add 16) 8 v))))
      (Zig.free s) (fun _ => emp) := by
  fsym

/-- A `Field`'s stack slot ends with its fields. -/
theorem free_field {s : Ptr} {b : BlockId} {q : Option Ptr} {t : Slice} (hb : s.block = some b) (h0 : s.off = 0) :
    FTTotalTriple (bauth b 24 .stack Frac.one ⋆ (up (pts s 8 q) ⋆ up (pts (s.add 8) 8 t)))
      (Zig.free s) (fun _ => emp) := by
  fsym

/-- The text's stack slot ends with the three fields' bytes. -/
theorem free_text {s : Ptr} {b : BlockId} {A : Nat} {v1 v2 v3 : BitVec 8} (hb : s.block = some b) (h0 : s.off = 0) :
    FTTotalTriple (bauth b 3 .stack Frac.one ⋆ (up (regionIn s A 3 .stack 1 (itemsBytes #[v1])) ⋆ (up (regionIn (s.elem 1 1#64) A 3 .stack 1 (itemsBytes #[v2])) ⋆
        up (regionIn (s.elem 1 2#64) A 3 .stack 1 (itemsBytes #[v3])))))
      (Zig.free s) (fun _ => emp) := by
  fsym

seal session_serve in
set_option maxHeartbeats 1000000 in
/-- **`twoRequests`** over every allocator with a reset ledger: the encoding of the replies, each request's
checksum or `0xffff`. -/
theorem twoRequests_spec (h : ResetScope (CVTable.dispatch tables fns) ctx (callbacks.call rp) (callbacks.call dp) γ I closed)
    (hf : ∀ e, (I e).fits (24 : BitVec 64).toNat 3) (h1 : ∀ e, (I e).fits 1 0) (v : BitVec 8) (e : Nat) :
    CTriple (((I e).own ⋆ ((I e).fee Frac.one ⋆ vtR vtp fns.toList)) ⋆ plain)
      (session_twoRequests ⟨⟨ctx, vtp⟩, rp, dp⟩ v)
      (fun x => ⟪∃ r1 r2, Replies v r1 r2 ∧ x = r1.getD 65535#64 ||| (r2.getD 65535#64) <<< 16⟫ ⋆
        ((closed (e + 2) ⋆ vtR vtp fns.toList) ⋆ plain)) := by
  unfold session_twoRequests
  fsym [serve_two h hf h1 e, free_req, free_field, free_text] <;>
    exact ⟨_, _, ⟨by assumption, by assumption⟩, rfl⟩
end Session
