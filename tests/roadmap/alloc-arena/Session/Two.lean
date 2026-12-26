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

/-! The stack slots as the fields that the list nodes of `requests` and `fields` name: the slot's bytes cut at the
fields' offsets (`up_bytesAt_cuts0`). By hand until `fsym` does it (ledger `struct-slot-as-fields`). -/

/-- A `Field`'s slot is its two fields. -/
theorem field_in {s : Ptr} {A : Nat} {q : Option Ptr} {t : Slice} (h0 : s.off = 0) (hA : A % 8 = 0) {r : Res}
    (h : (up (bytesAt s A 24 .stack (writeBytes (writeBytes (Array.replicate 24 .undef) 0 (Enc.encode q)) (Int.toNat 8) (Enc.encode t)))) r) :
      (up (pts s 8 q) ⋆ up (pts (s.add 8) 8 t)) r := by
  have hq : (Enc.encode q).size = 8 := LawfulEnc.size_encode q
  have ht : (Enc.encode t).size = 16 := LawfulEnc.size_encode t
  have e8 : Int.toNat 8 = 8 := rfl
  have z0 : (Array.replicate 24 Byte.undef).size = 24 := Array.size_replicate ..
  have z1 := writeBytes_size (Array.replicate 24 .undef) 0 (Enc.encode q) (by omega)
  have z2 := writeBytes_size (writeBytes (Array.replicate 24 .undef) 0 (Enc.encode q)) (Int.toNat 8) (Enc.encode t) (by omega)
  have x0 := extract_writeBytes_disjoint _ (Int.toNat 8) (Enc.encode t) 0 (Enc.encode q).size (by omega) (by omega) (by omega)
    |>.trans (extract_writeBytes (Array.replicate 24 .undef) 0 (Enc.encode q) (by omega))
  have x1 := extract_writeBytes (writeBytes (Array.replicate 24 .undef) 0 (Enc.encode q)) (Int.toNat 8) (Enc.encode t) (by omega)
  have h := up_bytesAt_cuts0 (l := [8]) h (by simp only [Cuts]; omega)
  rw [z2, z1, z0] at h
  rw [hq, Nat.zero_add] at x0
  have e0 : s.add ((0 : Nat) : Int) = s := by simp [Ptr.add]
  rw [ht, e8] at x1
  refine sep_mono (fun r h => ?_) (fun r h => ?_) h
  · exact up_pts_of_region hq (LawfulEnc.decode_encode q)
      ⟨⟨A, 24, .stack, by omega, by decide, x0 ▸ e0 ▸ h.1⟩, h.2⟩
  · exact up_pts_of_region ht (LawfulEnc.decode_encode t)
      ⟨⟨A, 24, .stack, by simp only [Ptr.add]; omega, by decide, x1 ▸ h.1⟩, h.2⟩

/-- A `Request`'s slot is its three fields. -/
theorem req_in {s : Ptr} {A : Nat} {q hd : Option Ptr} {v : Option (BitVec 64)} (h0 : s.off = 0) (hA : A % 8 = 0) {r : Res}
    (h : (up (bytesAt s A 32 .stack (writeBytes (writeBytes (writeBytes (Array.replicate 32 .undef) 0 (Enc.encode q)) (Int.toNat 8) (Enc.encode hd))
    (Int.toNat 16) (Enc.encode v)))) r) :
      (up (pts s 8 q) ⋆ (up (pts (s.add 8) 8 hd) ⋆ up (pts (s.add 16) 8 v))) r := by
  have hq : (Enc.encode q).size = 8 := LawfulEnc.size_encode q
  have hh : (Enc.encode hd).size = 8 := LawfulEnc.size_encode hd
  have hv : (Enc.encode v).size = 16 := LawfulEnc.size_encode v
  have e8 : Int.toNat 8 = 8 := rfl
  have e16 : Int.toNat 16 = 16 := rfl
  have z0 : (Array.replicate 32 Byte.undef).size = 32 := Array.size_replicate ..
  have z1 := writeBytes_size (Array.replicate 32 .undef) 0 (Enc.encode q) (by omega)
  have z2 := writeBytes_size (writeBytes (Array.replicate 32 .undef) 0 (Enc.encode q)) (Int.toNat 8) (Enc.encode hd) (by omega)
  have z3 := writeBytes_size (writeBytes (writeBytes (Array.replicate 32 .undef) 0 (Enc.encode q)) (Int.toNat 8) (Enc.encode hd))
    (Int.toNat 16) (Enc.encode v) (by omega)
  have x0 := extract_writeBytes_disjoint _ (Int.toNat 16) (Enc.encode v) 0 (Enc.encode q).size (by omega) (by omega) (by omega)
    |>.trans (extract_writeBytes_disjoint _ (Int.toNat 8) (Enc.encode hd) 0 (Enc.encode q).size (by omega) (by omega) (by omega))
    |>.trans (extract_writeBytes (Array.replicate 32 .undef) 0 (Enc.encode q) (by omega))
  have x1 := extract_writeBytes_disjoint _ (Int.toNat 16) (Enc.encode v) (Int.toNat 8) (Enc.encode hd).size (by omega) (by omega) (by omega)
    |>.trans (extract_writeBytes (writeBytes (Array.replicate 32 .undef) 0 (Enc.encode q)) (Int.toNat 8) (Enc.encode hd) (by omega))
  have x2 := extract_writeBytes (writeBytes (writeBytes (Array.replicate 32 .undef) 0 (Enc.encode q)) (Int.toNat 8) (Enc.encode hd))
    (Int.toNat 16) (Enc.encode v) (by omega)
  have h := up_bytesAt_cuts0 (l := [8, 16]) h (by simp only [Cuts]; omega)
  rw [z3, z2, z1, z0] at h
  rw [hq, Nat.zero_add] at x0
  have e0 : s.add ((0 : Nat) : Int) = s := by simp [Ptr.add]
  rw [hh, e8] at x1
  rw [hv, e16] at x2
  refine sep_mono (fun r h => ?_) (fun _ => sep_mono (fun r h => ?_) (fun r h => ?_)) h
  · exact up_pts_of_region hq (LawfulEnc.decode_encode q)
      ⟨⟨A, 32, .stack, by omega, by decide, x0 ▸ e0 ▸ h.1⟩, h.2⟩
  · exact up_pts_of_region hh (LawfulEnc.decode_encode hd)
      ⟨⟨A, 32, .stack, by simp only [Ptr.add]; omega, by decide, x1 ▸ h.1⟩, h.2⟩
  · exact up_pts_of_region hv (LawfulEnc.decode_encode v)
      ⟨⟨A, 32, .stack, by simp only [Ptr.add]; omega, by decide, x2 ▸ h.1⟩, h.2⟩

/-- The text's slot is the three fields' bytes. -/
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
    (cases ‹session_twoRequestsExit.ret _ = _›; exact ⟨_, _, ⟨by assumption, by assumption⟩, rfl⟩)
end Session
