import Session.Arena
import ZigLean.Sep.Core.WitnessStart
import ZigLean.Sep.Fsym.AutoAll

/-!
# `arena_session` from the program's start

`arena_session_start`: every run of the translated `arena_session` from the program's start memory (every
placement of its blocks, every sequence of the words that `@returnAddress()` reads, every byte `v` and capacity
`cap`) that ends has the two replies and the log's byte `v` as its result, and the ledgers of the arena and of the log
end without a grant; or it stops with `.stackOverflow` (premise STK-01). No premise about an allocator is left:
`arena_session_spec`'s precondition holds in that memory (`statics_start`).
-/

namespace Session

open Zig Zig.Witness Zig.FAssn AllocArena AllocArena.Core AllocArena.ArenaFixedLinux AllocArena.ArenaSpecFixed

/-- `session_fixed` at the start. -/
def fixed0 : heap_FixedBufferAllocator := ⟨0, ⟨⟨some 20, 0⟩, 1024⟩⟩
/-- `session_arena` at the start. -/
def arena0 : heap_ArenaAllocator := ⟨⟨⟨some 21, 0⟩, ⟨some 25, 0⟩⟩, ⟨none, none⟩⟩

/-- The bytes of a vtable constant. -/
def vtBytes (fns : VTableFns) : Array Byte :=
  Enc.encode (⟨fns.alloc, fns.resize, fns.remap, fns.free⟩ : mem_Allocator_VTable)

/-- The globals that the session uses, 19 to 26; the others are functions and other clients' globals. -/
def used : List (Array Byte × Nat × BlockKind) :=
  [(Array.replicate 16 .undef, 1, .global), (Array.replicate 1024 .undef, 1, .global), (Enc.encode fixed0, 8, .global),
    (Enc.encode arena0, 8, .global), (#[.undef], 1, .constGlobal), (#[.undef], 1, .constGlobal),
    (vtBytes Fixed.fns, 8, .constGlobal), (vtBytes ArenaSpecFixed.fns, 8, .constGlobal)]

/-- The globals in front of them. -/
def front : List (Array Byte × Nat × BlockKind) := globals0.take 19

theorem globals_eq : globals0 = front ++ used := rfl
theorem front_length : front.length = 19 := rfl
theorem fit : Mem.GlobalsFit (front ++ used) := by decide +kernel
theorem lo : ∀ g ∈ front ++ used, g.2.2.mappedLo = 0 := by decide +kernel

theorem mem0_eq (σ : Placement) (arbitrary : Array (BitVec 64)) :
    mem0 σ arbitrary = { Mem.ofGlobals σ (front ++ used) with arbitrary } := rfl

theorem fixed_vt_size : (vtBytes Fixed.fns).size = 32 := by decide +kernel
theorem arena_vt_size : (vtBytes ArenaSpecFixed.fns).size = 32 := by decide +kernel
theorem fixed0_size : (Enc.encode fixed0).size = 24 := by decide +kernel
theorem arena0_size : (Enc.encode arena0).size = 32 := by decide +kernel
theorem fixed0_decode : Enc.decode (Enc.encode fixed0) = (pure fixed0 : Result heap_FixedBufferAllocator) :=
  result_eq _ (by decide +kernel)

theorem fixed_decode : ∀ i (hi : i < Fixed.fns.toList.length),
    Enc.decode ((vtBytes Fixed.fns).extract (8 * i) (8 * i + 8)) = pure Fixed.fns.toList[i] := by
  intro i hi
  simp only [VTableFns.toList, List.length_cons, List.length_nil] at hi
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
    simp only [VTableFns.toList, List.getElem_cons_succ, List.getElem_cons_zero]
    exact result_eq _ (by decide +kernel)

theorem arena_decode : ∀ i (hi : i < ArenaSpecFixed.fns.toList.length),
    Enc.decode ((vtBytes ArenaSpecFixed.fns).extract (8 * i) (8 * i + 8)) = pure ArenaSpecFixed.fns.toList[i] := by
  intro i hi
  simp only [VTableFns.toList, List.length_cons, List.length_nil] at hi
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
    simp only [VTableFns.toList, List.getElem_cons_succ, List.getElem_cons_zero]
    exact result_eq _ (by decide +kernel)

/-- `session_arena`'s bytes are its child's `std.mem.Allocator` and two list heads. -/
theorem arena0_bytes : Enc.encode arena0 =
    (fixedChild 0 0 0).bytes ++ (Enc.encode (none : Option Ptr) ++ Enc.encode (none : Option Ptr)) := by decide +kernel

attribute [local fsym_facts] MemFacts.bytesAt_bound MemFacts.regionIn_bound in
/-- A buffer's region, half of its extent lent, and the bound of its block. -/
theorem buffer_parts (j : BlockId) (A N : Nat) (hN : 0 < N) :
    EUpd (up (bytesAt ⟨some j, 0⟩ A N .global (Array.replicate N .undef)) ⋆ bext j N .global)
      (⟪A + 0 + N ≤ 2 ^ 63⟫ ⋆ (up (regionIn ⟨some j, 0⟩ A N .global 1 (Array.replicate N .undef)) ⋆
        (bshare j Frac.one.half N ⋆ bauth j N .global Frac.one.half))) := by
  fsym_entail

/-- `session_arena`'s bytes are its child's and two words. -/
theorem arena_parts {A : Nat} {r : Res} (h : up (bytesAt ⟨some 22, 0⟩ A 32 .global (Enc.encode arena0)) r) :
    (up (bytesAt ⟨some 22, 16⟩ A 32 .global (Enc.encode (none : Option Ptr))) ⋆
      (up (bytesAt ⟨some 22, 24⟩ A 32 .global (Enc.encode (none : Option Ptr))) ⋆
        up (bytesAt ⟨some 22, 0⟩ A 32 .global (fixedChild 0 0 0).bytes))) r := by
  rw [arena0_bytes] at h
  have h := up_sep ⟨Region.bytesAt_append.mpr h.1, h.2⟩
  rw [ChildAlloc.bytes_size] at h
  refine ac_cast (sep_mono_right (fun r h => ?_) h) (P := up (bytesAt ⟨some 22, 0⟩ A 32 .global (fixedChild 0 0 0).bytes) ⋆
    (up (bytesAt ⟨some 22, 16⟩ A 32 .global (Enc.encode (none : Option Ptr))) ⋆
      up (bytesAt ⟨some 22, 24⟩ A 32 .global (Enc.encode (none : Option Ptr))))) (by ac_rfl)
  have h := up_sep ⟨Region.bytesAt_append.mpr h.1, h.2⟩
  rwa [LawfulEnc.size_encode] at h

/-- Two updates of two parts. -/
theorem sepE {P P' Q Q' : FAssn} (h : EUpd P P') (h' : EUpd Q Q') : EUpd (P ⋆ Q) (P' ⋆ Q') :=
  (EUpd.frame h).trans (EUpd.frameL h')

theorem mem0_fseq (σ : Placement) (arbitrary : Array (BitVec 64)) : (mem0 σ arbitrary).FSeq :=
  mem0_eq σ arbitrary ▸ (Mem.init_fseq σ _ fit).withOracle arbitrary

/-- **The session's precondition holds at the program's start.** -/
theorem statics_start (σ : Placement) (arbitrary : Array (BitVec 64)) : ∃ A B C,
    (A + 16 < 2 ^ 64 ∧ B + 1024 < 2 ^ 64 ∧ C % 8 = 0) ∧ FAdmit.At (mem0 σ arbitrary)
      (statics A B C Frac.one.half Frac.one.half fixed0 (Array.replicate 16 .undef) (Array.replicate 1024 .undef) ⋆ plain) := by
  rw [mem0_eq]
  suffices h : ∃ A B C, (A + 16 < 2 ^ 64 ∧ B + 1024 < 2 ^ 64 ∧ C % 8 = 0) ∧ FAdmit.At (Mem.ofGlobals σ (front ++ used))
      (statics A B C Frac.one.half Frac.one.half fixed0 (Array.replicate 16 .undef) (Array.replicate 1024 .undef) ⋆ plain) by
    obtain ⟨A, B, C, hA, r, rF, hh, hp⟩ := h
    exact ⟨A, B, C, hA, r, rF, hh.withOracle arbitrary, hp⟩
  have hs : (Mem.ofGlobals σ (front ++ used)).FSeq := Mem.init_fseq σ _ fit
  have h := FAdmit.At.init_claims σ (front ++ used) lo
  rw [globals_append, gclaims_append, front_length] at h
  have h := (h.mono fun _ h => ac_cast h (Q := (globals front ⋆ gclaims front) ⋆ ((globalsAt 19 used ⋆ gclaimsAt 19 used) ⋆ plain))
    (by ac_rfl)).dropL
  simp only [globalsAt, gclaimsAt, used, List.length_cons, List.length_nil, sepN, gblock, gext,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Nat.reduceAdd, fixed_vt_size, arena_vt_size, fixed0_size, arena0_size, Array.size_replicate, List.size_toArray,
    sep_ex_eq, sep_ex_eq_right] at h
  simp only [Nat.reduceLT, ↓reduceIte, true_implies, Zig.sep_emp_eq, Nat.zero_lt_one] at h
  obtain ⟨a19, h⟩ := h.ex
  obtain ⟨a20, h⟩ := h.ex
  obtain ⟨a21, h⟩ := h.ex
  obtain ⟨a22, h⟩ := h.ex
  obtain ⟨a23, h⟩ := h.ex
  obtain ⟨a24, h⟩ := h.ex
  obtain ⟨a25, h⟩ := h.ex
  obtain ⟨a26, h⟩ := h.ex
  have h := (h.mono fun _ h => ac_cast h (Q :=
    ((⟪0 < a24 ∧ a24 % 1 = 0⟫ ⋆ up (bytesAt ⟨some 24, 0⟩ a24 1 .constGlobal #[.undef]) ⋆ known 24 a24 ⋆ bext 24 1 .constGlobal ⋆ bclaim 24 0 1) ⋆
      (⟪0 < a23 ∧ a23 % 1 = 0⟫ ⋆ up (bytesAt ⟨some 23, 0⟩ a23 1 .constGlobal #[.undef]) ⋆ known 23 a23 ⋆ bext 23 1 .constGlobal ⋆ bclaim 23 0 1) ⋆
      (known 22 a22 ⋆ bext 22 32 .global ⋆ bclaim 22 0 32) ⋆ (bext 21 24 .global ⋆ bclaim 21 0 24) ⋆
      (known 25 a25 ⋆ bext 25 32 .constGlobal ⋆ bclaim 25 0 32) ⋆ (known 26 a26 ⋆ bext 26 32 .constGlobal ⋆ bclaim 26 0 32) ⋆
      ⟪0 < a19 ∧ a19 % 1 = 0⟫ ⋆ ⟪0 < a20 ∧ a20 % 1 = 0⟫) ⋆
    (⟪0 < a25 ∧ a25 % 8 = 0⟫ ⋆ (⟪0 < a26 ∧ a26 % 8 = 0⟫ ⋆ (⟪0 < a22 ∧ a22 % 8 = 0⟫ ⋆ (⟪0 < a21 ∧ a21 % 8 = 0⟫ ⋆
      ((up (bytesAt ⟨some 19, 0⟩ a19 16 .global (Array.replicate 16 .undef)) ⋆ bext 19 16 .global) ⋆
      ((up (bytesAt ⟨some 20, 0⟩ a20 1024 .global (Array.replicate 1024 .undef)) ⋆ bext 20 1024 .global) ⋆
      (up (bytesAt ⟨some 25, 0⟩ a25 32 .constGlobal (vtBytes Fixed.fns)) ⋆
      (up (bytesAt ⟨some 26, 0⟩ a26 32 .constGlobal (vtBytes ArenaSpecFixed.fns)) ⋆
      (up (bytesAt ⟨some 22, 0⟩ a22 32 .global (Enc.encode arena0)) ⋆
      (up (bytesAt ⟨some 21, 0⟩ a21 24 .global (Enc.encode fixed0)) ⋆
      ((known 19 a19 ⋆ bclaim 19 0 16) ⋆ ((known 20 a20 ⋆ bclaim 20 0 1024) ⋆ (known 21 a21 ⋆ plain)))))))))))))) (by ac_rfl)).dropL
  obtain ⟨h25, h⟩ := h.lift
  obtain ⟨h26, h⟩ := h.lift
  obtain ⟨h22, h⟩ := h.lift
  obtain ⟨h21, h⟩ := h.lift
  have h := h.eupd hs (sepE (buffer_parts 19 a19 16 (by decide)) (sepE (buffer_parts 20 a20 1024 (by decide))
    (sepE (vtR_intro (vtp := ⟨some 25, 0⟩) (fns := Fixed.fns.toList) (by simpa using h25.2) fixed_vt_size (by decide) fixed_decode)
      (EUpd.frame (vtR_intro (vtp := ⟨some 26, 0⟩) (fns := ArenaSpecFixed.fns.toList) (by simpa using h26.2) arena_vt_size
        (by decide) arena_decode)))))
  have h := (h.mono fun _ h => ac_cast h (Q :=
    (bauth 19 16 .global Frac.one.half ⋆ (bauth 20 1024 .global Frac.one.half ⋆
      (up (bytesAt ⟨some 25, 0⟩ a25 32 .constGlobal (vtBytes Fixed.fns)) ⋆
        up (bytesAt ⟨some 26, 0⟩ a26 32 .constGlobal (vtBytes ArenaSpecFixed.fns))))) ⋆
    (⟪a19 + 0 + 16 ≤ 2 ^ 63⟫ ⋆ (⟪a20 + 0 + 1024 ≤ 2 ^ 63⟫ ⋆ (up (bytesAt ⟨some 22, 0⟩ a22 32 .global (Enc.encode arena0)) ⋆
      (((known 19 a19 ⋆ (bshare 19 Frac.one.half 16 ⋆ (up (regionIn ⟨some 19, 0⟩ a19 16 .global 1 (Array.replicate 16 .undef)) ⋆
          bclaim 19 0 16))) ⋆
        ((known 20 a20 ⋆ (bshare 20 Frac.one.half 1024 ⋆ (up (regionIn ⟨some 20, 0⟩ a20 1024 .global 1 (Array.replicate 1024 .undef)) ⋆
          bclaim 20 0 1024))) ⋆
        ((known 21 a21 ⋆ up (bytesAt ⟨some 21, 0⟩ a21 24 .global (Enc.encode fixed0))) ⋆
          (vtR ⟨some 25, 0⟩ Fixed.fns.toList ⋆ vtR ⟨some 26, 0⟩ ArenaSpecFixed.fns.toList)))) ⋆ plain))))) (by ac_rfl)).dropL
  obtain ⟨h19, h⟩ := h.lift
  obtain ⟨h20, h⟩ := h.lift
  refine ⟨a19, a20, a21, ⟨by omega, by omega, h21.2⟩, ?_⟩
  have h := h.mono fun _ h => sep_assoc (sep_mono_left (fun _ => arena_parts) h)
  have h := h.aptsE (v := (none : Option Ptr)) rfl (by show (a22 + 16) % 8 = 0; omega) (by decide)
    (LawfulEnc.size_encode _) (LawfulEnc.decode_encode _)
  have h := h.mono fun _ h => of_eq (sep_left_comm_eq _ _ _) (sep_mono_right (fun _ => sep_assoc) h)
  have h := h.aptsE (v := (none : Option Ptr)) rfl (by show (a22 + 24) % 8 = 0; omega) (by decide)
    (LawfulEnc.size_encode _) (LawfulEnc.decode_encode _)
  refine h.mono fun _ h => ?_
  have h := ac_cast h (Q := ((known 19 a19 ⋆ (bshare 19 Frac.one.half 16 ⋆ (up (regionIn ⟨some 19, 0⟩ a19 16 .global 1
      (Array.replicate 16 .undef)) ⋆ bclaim 19 0 16))) ⋆
    ((known 20 a20 ⋆ (bshare 20 Frac.one.half 1024 ⋆ (up (regionIn ⟨some 20, 0⟩ a20 1024 .global 1 (Array.replicate 1024 .undef)) ⋆
      bclaim 20 0 1024))) ⋆
    ((known 21 a21 ⋆ up (bytesAt ⟨some 21, 0⟩ a21 24 .global (Enc.encode fixed0))) ⋆
    ((up (bytesAt ⟨some 22, 0⟩ a22 32 .global (fixedChild 0 0 0).bytes) ⋆
      (aptsE ⟨some 22, 16⟩ (none : Option Ptr) ⋆ aptsE ⟨some 22, 24⟩ (none : Option Ptr))) ⋆
    (vtR ⟨some 25, 0⟩ Fixed.fns.toList ⋆ vtR ⟨some 26, 0⟩ ArenaSpecFixed.fns.toList))))) ⋆ plain) (by ac_rfl)
  simp only [statics, arenaAt, pclaim_eq (p := ⟨some 19, 0⟩) rfl, pclaim_eq (p := ⟨some 20, 0⟩) rfl]
  refine sep_mono_left (fun _ => sep_mono (fun _ => sep_mono_right fun _ => sep_mono_left fun _ => (pshare_iff rfl).mpr)
    (fun _ => sep_mono (fun _ => sep_mono_right fun _ => sep_mono_left fun _ => (pshare_iff rfl).mpr)
      (fun _ => sep_mono (fun _ => sep_mono_right fun _ h => ?_) (fun _ => sep_mono_left fun _ h => ?_)))) h
  · exact up_pts_of_region fixed0_size fixed0_decode ⟨⟨a21, 24, .global, by simpa using h21.2, by decide, h.1⟩, h.2⟩
  · exact sep_mono_left (fun _ h => ⟨a22, 32, .global, ⟨by simpa using h22.2, by decide, h.1⟩, h.2⟩) h

nonvacuity_witness arena_session_spec := by
  obtain ⟨A, B, C, ⟨hA, hB, hC⟩, h⟩ := statics_start .fresh #[]
  exact ⟨0, 0, A, B, C, _, _, _, _, _, Array.size_replicate .., Array.size_replicate .., hA, hB, hC,
    FAdmit.Start.cadmit ⟨_, ⟨mem0_fseq .fresh #[], mem0_eq .fresh #[] ▸ Mem.ofGlobals_footprint _ _⟩, h⟩⟩

/-- **The session, closed from the program's start.** For every placement of the blocks, every byte `v` and every
capacity `cap` of the buffer, so at whichever allocation the memory runs out: a run that ends has the checksums or
`0xffff` of the two requests and the log's byte `v`, and in its memory the
ledgers of the arena and of the log have no grant, with the log's buffer whole again (`arenaDone`, `logDone`; limits:
`arena_session_spec`). -/
theorem arena_session_start (σ : Placement) (arbitrary : Array (BitVec 64)) (n : Nat) (v : BitVec 8) (cap : BitVec 64) :
    match ((Sched.soloRun n (session_arena_session v cap)).run (mem0 σ arbitrary)).run with
    | none => True
    | some (.error e) => e = .stackOverflow
    | some (.ok (x, m)) => Served v x ∧ ∃ A B, FAdmit.At m (arenaDone B (min 1024 cap.toNat) 2 ⋆ logDone A) := by
  obtain ⟨A, B, C, ⟨hA, hB, hC⟩, r, rF, hh, hp⟩ := statics_start σ arbitrary
  have h := (arena_session_spec v cap A B C _ _ _ _ _ (by simp) (by simp) hA hB hC).toSolo n _ r rF hh hp (mem0_fseq σ arbitrary)
  revert h
  cases ((Sched.soloRun n (session_arena_session v cap)).run (mem0 σ arbitrary)).run with
  | none => exact fun _ => trivial
  | some x =>
    match x with
    | .error e => exact fun h => h
    | .ok (x, m) =>
      rintro ⟨r', hh', ⟨R, h⟩, -⟩
      obtain ⟨hx, h⟩ := sep_lift.mp h
      exact ⟨hx, A, B, FAdmit.At.frame ⟨r', _, hh', sep_assoc' h⟩⟩

end Session
