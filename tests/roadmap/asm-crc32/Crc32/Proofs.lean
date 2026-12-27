import Crc32.Gen
import ZigLean.CrcLemmas
import ZigLean.Sep.Core.WitnessStart
import ZigLean.Sep.Fsym.AutoAll

/-!
# CRC-32C and CRC-32 with the aarch64 CRC32 instructions equal std's table-driven code (A02)

`crc32cHard` and `crc32Hard` (`crc32.zig`) are loops over `crc32c{x,w,h,b}` and `crc32{x,w,h,b}`;
`crc32cSoft` and `crc32Soft` are std's own `hash.crc` with its table. All four have one
specification: the result is `~~~(bytes poly ones bs)`, the reflected CRC of the message `bs`, of any
length (`ZigLean/Crc.lean`). So the two functions of an algorithm return the same value from every
memory that holds a message (`crc32c_agree`, `crc32_agree`). `crc32c_start` and `crc32_start` are
that from a program's start, with any message as a global and a stack budget for the one local of
std's code (`start`: the assumption of the theorems is one that a memory satisfies).

The accelerated functions rest on ASM-07/aarch64; std's run no asm. The laws are the library's: a step
with a word is a step for each of its bytes (`crc32_next`), and a table lookup is the step with one
byte (`table_next`).
-/

open Zig Zig.FAssn Zig.Crc

namespace Crc32

/-- The list of several items loaded at once. -/
theorem vectorFrom_toList [Inhabited T] {xs : List T} {k n : Nat} (h : k + n ≤ xs.length) :
    (vectorFrom xs k n).toList = (xs.drop k).take n := by
  rw [← itemsAt_eq_vectorFrom h, itemsAt_toList]

/-- The initial state of both algorithms. -/
abbrev ones : BitVec 32 := 0xffffffff

/-- The accelerated loop: `next` is the rest of the message, `state` the checksum of what is before
it. -/
abbrev hardInv (poly : BitVec 32) (p : Ptr) (bs : List (BitVec 8)) (state : BitVec 32) (next : Slice) :
    FAssn :=
  ⟪next.len.toNat ≤ bs.length ∧ next.ptr.block = p.block ∧
    next.ptr.off = p.off + ((bs.length - next.len.toNat : Nat) : Int) ∧
    state = bytes poly ones (bs.take (bs.length - next.len.toNat))⟫ ⋆ up (arr p bs) ⋆ unmetered

/-- The table loop: `*state` is the checksum of the first `i` bytes. -/
abbrev softInv (poly : BitVec 32) (state : Ptr) (msg : Slice) (bs : List (BitVec 8)) (i : Nat) :
    FAssn :=
  FAssn.ex fun c : BitVec 32 =>
    ⟪i ≤ bs.length ∧ msg.len.toNat = bs.length ∧ c = bytes poly ones (bs.take i)⟫ ⋆
      up (pts state 4 c) ⋆ up (arr msg.ptr bs) ⋆ unmetered

/-- Two total triples with one precondition and one result: both runs return it. -/
theorem agree {α : Type} {P Q₂ : FAssn} {Q₁ : α → FAssn} {c₁ c₂ : MemM α} {v : α}
    (h₁ : FTotalTriple P c₁ Q₁) (hv : ∀ x r, Q₁ x r → x = v)
    (h₂ : FTotalTriple P c₂ (fun r => ⟪r = v⟫ ⋆ Q₂)) {m : Mem} (hs : m.FSeq)
    (hm : Witness.FAdmit.At m P) :
    ∃ m₁ m₂, c₁.run m = pure (v, m₁) ∧ c₂.run m = pure (v, m₂) := by
  obtain ⟨r, rF, hh, hp⟩ := hm
  obtain ⟨x, m₁, r₁, e₁, -, q₁, -⟩ := h₁.runs hh hp hs
  obtain ⟨y, m₂, r₂, e₂, -, q₂, -⟩ := h₂.runs hh hp hs
  exact ⟨m₁, m₂, hv x r₁ q₁ ▸ e₁, (sep_lift.mp q₂).1 ▸ e₂⟩

/-- **A program's start holds a message**: one global with the bytes of any `v`, and a stack budget. -/
theorem start {n : Nat} (v : Vector (BitVec 8) n) (σ : Placement) (S : Nat) (hS : stackCharge 4 4 ≤ S)
    (hr : ((Mem.ofGlobals σ [(Enc.encode v, 1, .global)]).reserveAt? 0 S).isSome) :
    Witness.FAdmit.At ((Mem.ofGlobals σ [(Enc.encode v, 1, .global)]).withStack S)
      (room (.budget 0 S 0) (stackCharge 4 4) ⋆ up (arr ⟨some 0, 0⟩ v.toList) ⋆ unmetered) := by
  have := lawfulEnc_bitVec 8
  have := lawfulEnc_vector (α := BitVec 8) n
  have hi := initRes_holds_stack σ [(Enc.encode v, 1, .global)] (by simp [BlockKind.mappedLo]) S hr
  let R := gblock_rest 0 (Enc.encode v).size .global ⋆ sepN 1 fun i => if i = 0 then emp
    else match [(Enc.encode v, 1, BlockKind.global)][i]? with
      | some (bs, a, K) => gblock i bs a K
      | none => emp
  refine Witness.FAdmit.At.frame (R := R) (Witness.FAdmit.At.mono
    (P := (up (arr ⟨some 0, 0⟩ v.toList) ⋆ R) ⋆ stackStart S) ⟨_, _, hi.1, ?_⟩ fun r h => ac_cast h ?_)
  · refine sep_mono_left (fun _ h => sep_mono_left (fun _ h => ?_) (globals_pts (T := Vector (BitVec 8) n)
      (j := 0) rfl (LawfulEnc.size_encode v) (LawfulEnc.decode_encode v) (by decide) (by decide) h)) hi.2
    exact ⟨(arr_pts_vector v.length_toList).mpr h.1, h.2⟩
  · rw [room_pos (by decide) (by simpa [StackPos.Fits] using hS), stackStart, StackPos.tok]
    ac_rfl

/-! ## CRC-32C -/

@[fsym_inv] def crc32cHard.loop11.inv (p : Ptr) (bs : List (BitVec 8)) (s : crc32cHardLocals) : FAssn :=
  hardInv castagnoli p bs s.state s.next

@[fsym_inv] def crc32cHard.loop11.meas (s : crc32cHardLocals) : Nat := s.next.len.toNat

@[fsym_inv] def crc32cHard.loop11.post (p : Ptr) (bs : List (BitVec 8)) (r : crc32cHardExit × crc32cHardLocals) :
    FAssn :=
  ⟪r.1 = .br10 ∧ r.2.next.len.toNat < 8⟫ ⋆ hardInv castagnoli p bs r.2.state r.2.next

theorem crc32cx (c : BitVec 32) (d : BitVec 64) : airIsa_4075706400 c d = crc32 castagnoli c d := by
  simp [zig_unfold]

theorem crc32cw (c : BitVec 32) (d : BitVec 32) : airIsa_3761386951 c d = crc32 castagnoli c d := by
  simp [zig_unfold]

theorem crc32ch (c : BitVec 32) (d : BitVec 16) : airIsa_2095546920 c d = crc32 castagnoli c d := by
  simp [zig_unfold]

theorem crc32cb (c : BitVec 32) (d : BitVec 8) : airIsa_459914653 c d = crc32 castagnoli c d := by
  simp [zig_unfold]

-- (ledger #join-context-fact-copies)
set_option maxHeartbeats 1000000 in
/-- The accelerated function computes the CRC-32C of the message. -/
theorem crc32cHard_spec (p : Ptr) (n : BitVec 64) (bs : List (BitVec 8)) (h : n.toNat = bs.length) :
    FTotalTriple (up (arr p bs) ⋆ unmetered) (crc32cHard p n)
      (fun r => ⟪r = ~~~(bytes castagnoli ones bs)⟫ ⋆ up (arr p bs) ⋆ unmetered) := by
  unfold crc32cHard
  fsym [crc32cx, crc32cw, crc32ch, crc32cb]
  · rw [show bs.length - i3.toNat = 0 by fsym_arith]; rfl
  · refine crc32_next (vectorFrom_toList (by fsym_arith)) (Eq.trans (by assumption) ?_) (by fsym_arith)
    exact congrArg (fun k => bytes castagnoli ones (bs.take k)) (by fsym_arith)
  all_goals
    refine congrArg (fun c : BitVec 32 => ~~~c) (Eq.trans ?_ (congrArg (bytes castagnoli ones) bs.take_length))
    repeat first
      | with_reducible refine crc32_next (vectorFrom_toList ?_) ?_ ?_; rotate_left
      | with_reducible refine crc32_next_byte _ ?_ ?_
    refine Eq.trans (by assumption) (congrArg (fun k => bytes castagnoli ones (bs.take k)) ?_)
  all_goals fsym_arith

@[fsym_inv] def
    hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___update.loop5.inv
    (p0 : Ptr) (p1 : Slice) (bs : List (BitVec 8))
    (s : hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___updateLocals) :
    FAssn :=
  softInv castagnoli p0 p1 bs s.i.toNat

@[fsym_inv] def
    hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___update.loop5.meas
    (p1 : Slice)
    (s : hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___updateLocals) :
    Nat :=
  p1.len.toNat - s.i.toNat

@[fsym_inv] def
    hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___update.loop5.post
    (p0 : Ptr) (p1 : Slice) (bs : List (BitVec 8))
    (r : hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___updateExit ×
      hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___updateLocals) :
    FAssn :=
  ⟪r.1 = .br4⟫ ⋆ softInv castagnoli p0 p1 bs bs.length

set_option maxRecDepth 8192 in
/-- std's function computes the CRC-32C of the message. Its state is a stack local. -/
theorem crc32cSoft_spec {κ : StackPos} [κ.Budgeted] {k : Nat} (hk : stackCharge 4 4 ≤ k)
    (p : Ptr) (n : BitVec 64) (bs : List (BitVec 8)) (h : n.toNat = bs.length) :
    FTotalTriple (room κ k ⋆ up (arr p bs) ⋆ unmetered) (crc32cSoft p n)
      (fun r => ⟪r = ~~~(bytes castagnoli ones bs)⟫ ⋆ room κ k ⋆ up (arr p bs) ⋆ unmetered) := by
  unfold crc32cSoft
  fsym
  · rfl
  · have hl : s.i.toNat < bs.length := by fsym_arith
    refine table_next (by decide +kernel) _ hl ?_ rfl (by fsym_arith)
    refine Eq.trans (by assumption) (congrArg BitVec.toNat ?_)
    rw [show i25 = bs[s.i.toNat].setWidth 32 from BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_setWidth_of_le (by decide)]; assumption)]
    ext i hi
    simp [Zig.trunc, show i < 32 by omega]
  · rw [BitVec.eq_of_toNat_eq ‹i6.toNat = _›, List.take_length]; exact BitVec.xor_allOnes

/-- **The instructions and std's table compute the same CRC-32C**, of every message, in every
memory that holds it and has stack room for std's state. -/
theorem crc32c_agree {κ : StackPos} [κ.Budgeted] {k : Nat} (hk : stackCharge 4 4 ≤ k) {m : Mem} (hs : m.FSeq)
    {p : Ptr} {n : BitVec 64} {bs : List (BitVec 8)} (h : n.toNat = bs.length)
    (hm : Witness.FAdmit.At m (room κ k ⋆ up (arr p bs) ⋆ unmetered)) :
    ∃ m₁ m₂, (crc32cHard p n).run m = pure (~~~(bytes castagnoli ones bs), m₁) ∧
      (crc32cSoft p n).run m = pure (~~~(bytes castagnoli ones bs), m₂) :=
  agree (((crc32cHard_spec p n bs h).frame (R := room κ k)).pre fun _ h => sep_comm h)
    (fun _ _ h => (sep_lift.mp (sep_assoc h)).1) (crc32cSoft_spec hk p n bs h) hs hm

/-- The same from a program's start, for the bytes `v` of a global. -/
theorem crc32c_start {len : Nat} (v : Vector (BitVec 8) len) {n : BitVec 64} (h : n.toNat = len) (σ : Placement)
    (S : Nat) (hS : stackCharge 4 4 ≤ S) (hf : Mem.GlobalsFit [(Enc.encode v, 1, .global)])
    (hr : ((Mem.ofGlobals σ [(Enc.encode v, 1, .global)]).reserveAt? 0 S).isSome) :
    ∃ m₁ m₂,
      (crc32cHard ⟨some 0, 0⟩ n).run ((Mem.ofGlobals σ [(Enc.encode v, 1, .global)]).withStack S) =
        pure (~~~(bytes castagnoli ones v.toList), m₁) ∧
      (crc32cSoft ⟨some 0, 0⟩ n).run ((Mem.ofGlobals σ [(Enc.encode v, 1, .global)]).withStack S) =
        pure (~~~(bytes castagnoli ones v.toList), m₂) :=
  crc32c_agree (Nat.le_refl _) ((Mem.init_fseq σ _ hf).withStack S) (h.trans v.length_toList.symm)
    (start v σ S hS hr)

/-! ## CRC-32 -/

@[fsym_inv] def crc32Hard.loop11.inv (p : Ptr) (bs : List (BitVec 8)) (s : crc32HardLocals) : FAssn :=
  hardInv ieee p bs s.state s.next

@[fsym_inv] def crc32Hard.loop11.meas (s : crc32HardLocals) : Nat := s.next.len.toNat

@[fsym_inv] def crc32Hard.loop11.post (p : Ptr) (bs : List (BitVec 8)) (r : crc32HardExit × crc32HardLocals) :
    FAssn :=
  ⟪r.1 = .br10 ∧ r.2.next.len.toNat < 8⟫ ⋆ hardInv ieee p bs r.2.state r.2.next

theorem crc32x (c : BitVec 32) (d : BitVec 64) : airIsa_4060038919 c d = crc32 ieee c d := by
  simp [zig_unfold]

theorem crc32w (c : BitVec 32) (d : BitVec 32) : airIsa_653199540 c d = crc32 ieee c d := by
  simp [zig_unfold]

theorem crc32h (c : BitVec 32) (d : BitVec 16) : airIsa_1168139059 c d = crc32 ieee c d := by
  simp [zig_unfold]

theorem crc32b (c : BitVec 32) (d : BitVec 8) : airIsa_4079494032 c d = crc32 ieee c d := by
  simp [zig_unfold]

-- (ledger #join-context-fact-copies)
set_option maxHeartbeats 1000000 in
/-- The accelerated function computes the CRC-32 of the message. -/
theorem crc32Hard_spec (p : Ptr) (n : BitVec 64) (bs : List (BitVec 8)) (h : n.toNat = bs.length) :
    FTotalTriple (up (arr p bs) ⋆ unmetered) (crc32Hard p n)
      (fun r => ⟪r = ~~~(bytes ieee ones bs)⟫ ⋆ up (arr p bs) ⋆ unmetered) := by
  unfold crc32Hard
  fsym [crc32x, crc32w, crc32h, crc32b]
  · rw [show bs.length - i3.toNat = 0 by fsym_arith]; rfl
  · refine crc32_next (vectorFrom_toList (by fsym_arith)) (Eq.trans (by assumption) ?_) (by fsym_arith)
    exact congrArg (fun k => bytes ieee ones (bs.take k)) (by fsym_arith)
  all_goals
    refine congrArg (fun c : BitVec 32 => ~~~c) (Eq.trans ?_ (congrArg (bytes ieee ones) bs.take_length))
    repeat first
      | with_reducible refine crc32_next (vectorFrom_toList ?_) ?_ ?_; rotate_left
      | with_reducible refine crc32_next_byte _ ?_ ?_
    refine Eq.trans (by assumption) (congrArg (fun k => bytes ieee ones (bs.take k)) ?_)
  all_goals fsym_arith

@[fsym_inv] def
    hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___update.loop5.inv
    (p0 : Ptr) (p1 : Slice) (bs : List (BitVec 8))
    (s : hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___updateLocals) :
    FAssn :=
  softInv ieee p0 p1 bs s.i.toNat

@[fsym_inv] def
    hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___update.loop5.meas
    (p1 : Slice)
    (s : hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___updateLocals) :
    Nat :=
  p1.len.toNat - s.i.toNat

@[fsym_inv] def
    hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___update.loop5.post
    (p0 : Ptr) (p1 : Slice) (bs : List (BitVec 8))
    (r : hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___updateExit ×
      hash_crc_Generic_u32_____polynomial___79764919___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___updateLocals) :
    FAssn :=
  ⟪r.1 = .br4⟫ ⋆ softInv ieee p0 p1 bs bs.length

set_option maxRecDepth 8192 in
/-- std's function computes the CRC-32 of the message. Its state is a stack local. -/
theorem crc32Soft_spec {κ : StackPos} [κ.Budgeted] {k : Nat} (hk : stackCharge 4 4 ≤ k)
    (p : Ptr) (n : BitVec 64) (bs : List (BitVec 8)) (h : n.toNat = bs.length) :
    FTotalTriple (room κ k ⋆ up (arr p bs) ⋆ unmetered) (crc32Soft p n)
      (fun r => ⟪r = ~~~(bytes ieee ones bs)⟫ ⋆ room κ k ⋆ up (arr p bs) ⋆ unmetered) := by
  unfold crc32Soft
  fsym
  · rfl
  · have hl : s.i.toNat < bs.length := by fsym_arith
    refine table_next (by decide +kernel) _ hl ?_ rfl (by fsym_arith)
    refine Eq.trans (by assumption) (congrArg BitVec.toNat ?_)
    rw [show i25 = bs[s.i.toNat].setWidth 32 from BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_setWidth_of_le (by decide)]; assumption)]
    ext i hi
    simp [Zig.trunc, show i < 32 by omega]
  · rw [BitVec.eq_of_toNat_eq ‹i6.toNat = _›, List.take_length]; exact BitVec.xor_allOnes

/-- **The instructions and std's table compute the same CRC-32**, of every message, in every
memory that holds it and has stack room for std's state. -/
theorem crc32_agree {κ : StackPos} [κ.Budgeted] {k : Nat} (hk : stackCharge 4 4 ≤ k) {m : Mem} (hs : m.FSeq)
    {p : Ptr} {n : BitVec 64} {bs : List (BitVec 8)} (h : n.toNat = bs.length)
    (hm : Witness.FAdmit.At m (room κ k ⋆ up (arr p bs) ⋆ unmetered)) :
    ∃ m₁ m₂, (crc32Hard p n).run m = pure (~~~(bytes ieee ones bs), m₁) ∧
      (crc32Soft p n).run m = pure (~~~(bytes ieee ones bs), m₂) :=
  agree (((crc32Hard_spec p n bs h).frame (R := room κ k)).pre fun _ h => sep_comm h)
    (fun _ _ h => (sep_lift.mp (sep_assoc h)).1) (crc32Soft_spec hk p n bs h) hs hm

/-- The same from a program's start, for the bytes `v` of a global. -/
theorem crc32_start {len : Nat} (v : Vector (BitVec 8) len) {n : BitVec 64} (h : n.toNat = len) (σ : Placement)
    (S : Nat) (hS : stackCharge 4 4 ≤ S) (hf : Mem.GlobalsFit [(Enc.encode v, 1, .global)])
    (hr : ((Mem.ofGlobals σ [(Enc.encode v, 1, .global)]).reserveAt? 0 S).isSome) :
    ∃ m₁ m₂,
      (crc32Hard ⟨some 0, 0⟩ n).run ((Mem.ofGlobals σ [(Enc.encode v, 1, .global)]).withStack S) =
        pure (~~~(bytes ieee ones v.toList), m₁) ∧
      (crc32Soft ⟨some 0, 0⟩ n).run ((Mem.ofGlobals σ [(Enc.encode v, 1, .global)]).withStack S) =
        pure (~~~(bytes ieee ones v.toList), m₂) :=
  crc32_agree (Nat.le_refl _) ((Mem.init_fseq σ _ hf).withStack S) (h.trans v.length_toList.symm)
    (start v σ S hS hr)

end Crc32
