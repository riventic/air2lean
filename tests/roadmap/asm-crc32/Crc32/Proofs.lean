import Crc32.Gen
import Crc32.Inv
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
with a word is a step for each of its bytes (`words`, `crc32_next`), and a table lookup is the step with one
byte (`table_step`; `table_step_and` for std ≤ 0.16, which masks the low byte). The invariants of the four loops are generated (`Crc32/Inv.lean`): each states the state as the
fold of the step that its body makes, over the words or bytes passed.
-/

open Zig Zig.FAssn Zig.Crc

namespace Crc32

/-- The initial state of both algorithms. -/
abbrev ones : BitVec 32 := 0xffffffff

/-- **The word loop**: a state folded over the first `n` words of a message by a step that is the CRC step is the
checksum of their bytes. -/
theorem words {poly a s : BitVec 32} {op : BitVec 32 → BitVec 64 → BitVec 32} {bs : List (BitVec 8)} {n : Nat}
    (hop : ∀ c d, op c d = crc32 poly c d)
    (h : Folded (fun u x => op x (BitCast.ofLanes (vectorFrom bs (8 * u) 8))) 0 a n s) (hl : 8 * n ≤ bs.length) :
    s = bytes poly a (bs.take (8 * n)) := by
  rw [folded_iff.mp h, foldUp_congr fun u x _ _ => (hop _ _).trans (crc32_ofLanes (w := 8) (n := 8) ..)]
  exact foldUp_vectorFrom (crc32 poly) bs 8 a hl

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
  fsym [crc32cw, crc32ch, crc32cb]
  all_goals
    refine congrArg (fun c : BitVec 32 => ~~~c) (Eq.trans ?_ (congrArg (bytes castagnoli ones) bs.take_length))
    repeat first
      | with_reducible refine crc32_next (vectorFrom_toList ?_) ?_ ?_; rotate_left
      | with_reducible refine crc32_next_byte _ ?_ ?_
    refine Eq.trans (words crc32cx (by assumption) ?_) (congrArg (fun k => bytes castagnoli ones (bs.take k)) ?_)
  all_goals fsym_arith

-- (the 256 entries of the table in the invariant)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
/-- std's function computes the CRC-32C of the message. Its state is a stack local. -/
theorem crc32cSoft_spec {κ : StackPos} [κ.Budgeted] {k : Nat} (hk : stackCharge 4 4 ≤ k)
    (p : Ptr) (n : BitVec 64) (bs : List (BitVec 8)) (h : n.toNat = bs.length) :
    FTotalTriple (room κ k ⋆ up (arr p bs) ⋆ unmetered) (crc32cSoft p n)
      (fun r => ⟪r = ~~~(bytes castagnoli ones bs)⟫ ⋆ room κ k ⋆ up (arr p bs) ⋆ unmetered) := by
  unfold crc32cSoft
  fsym
  have hs := Folded.foldl ‹Folded _ _ _ _ _› (β := BitVec 8) (g := crc32 castagnoli) (fun _ _ => by
    first | exact table_step (by decide +kernel) | exact table_step_and (by decide +kernel)) rfl (by fsym_arith)
  rw [BitVec.eq_of_toNat_eq ‹i6.toNat = _›, hs]
  exact BitVec.xor_allOnes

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
  fsym [crc32w, crc32h, crc32b]
  all_goals
    refine congrArg (fun c : BitVec 32 => ~~~c) (Eq.trans ?_ (congrArg (bytes ieee ones) bs.take_length))
    repeat first
      | with_reducible refine crc32_next (vectorFrom_toList ?_) ?_ ?_; rotate_left
      | with_reducible refine crc32_next_byte _ ?_ ?_
    refine Eq.trans (words crc32x (by assumption) ?_) (congrArg (fun k => bytes ieee ones (bs.take k)) ?_)
  all_goals fsym_arith

-- (the 256 entries of the table in the invariant)
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
/-- std's function computes the CRC-32 of the message. Its state is a stack local. -/
theorem crc32Soft_spec {κ : StackPos} [κ.Budgeted] {k : Nat} (hk : stackCharge 4 4 ≤ k)
    (p : Ptr) (n : BitVec 64) (bs : List (BitVec 8)) (h : n.toNat = bs.length) :
    FTotalTriple (room κ k ⋆ up (arr p bs) ⋆ unmetered) (crc32Soft p n)
      (fun r => ⟪r = ~~~(bytes ieee ones bs)⟫ ⋆ room κ k ⋆ up (arr p bs) ⋆ unmetered) := by
  unfold crc32Soft
  fsym
  have hs := Folded.foldl ‹Folded _ _ _ _ _› (β := BitVec 8) (g := crc32 ieee) (fun _ _ => by
    first | exact table_step (by decide +kernel) | exact table_step_and (by decide +kernel)) rfl (by fsym_arith)
  rw [BitVec.eq_of_toNat_eq ‹i6.toNat = _›, hs]
  exact BitVec.xor_allOnes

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
