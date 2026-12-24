import AllocFba.Full
import ZigLean.Sep.Fsym.AutoThread
import ZigLean.Sep.Alloc.AllocBridge
import ZigLean.Os.MmapRun

/-!
# The fixed buffer's entries while other threads run, and `alloc` exactly

* `fthread_alloc`, `fthread_resize`, `fthread_remap`, `fthread_free`: each entry's contract as a
  **total thread triple** (`FTTotalTriple`): every step of its code is local to the thread that owns
  the invariant and the grant, so a thread may call it while other threads run. `fcallocSpec` is the
  allocator contract of a concurrent client (`CAllocSpec.ofRaw`).
* `fthread_alloc_at`: `alloc` **exactly**, for every request, from the state with the index `i`
  (`fownAt`): with the padding `fpad N i k` (std's `mem.alignPointerOffset` of the first free byte's
  address), the request has room when `i + fpad N i k + n ≤ cap`; then the result is the pointer
  after the padding and the new index is the grant's end, else the result is `null` and nothing
  changed. `fthread_alloc_room` is its success case.
-/

namespace AllocFba.FBA

open Zig Zig.FAssn Gen

/-- The invariant's state with the index `i`: `(finv ctx N γ e).own` is `∃ i, fownAt ctx N γ e i`. -/
abbrev fownAt (ctx : Ptr) (N : BumpBuf) (γ e : Nat) (i : BitVec 64) : FAssn :=
  heap_FixedBufferAllocator.hdr ctx N i ⋆ bump none N γ e i.toNat

theorem fthread_alloc (ctx : Ptr) (N : BumpBuf) (γ e : Nat) (n : BitVec 64) (k : Nat) (ra : BitVec 64)
    (φ : Frac) (hn : 0 < n.toNat) (hk : k < 64) (hfit : (finv ctx N γ e).fits n.toNat k) :
    FTTotalTriple ((finv ctx N γ e).own ⋆ (finv ctx N γ e).fee φ) (impl.alloc ctx n k ra)
      ((finv ctx N γ e).allocPost n.toNat k φ) := by fsym

theorem fthread_resize (ctx : Ptr) (N : BumpBuf) (γ e : Nat) (s : Slice) (k : Nat) (n ra : BitVec 64)
    (A S : Nat) (K : BlockKind) (q q' φ : Frac) (tl : Array Byte) (hk : k < 64) (hn : 0 < n.toNat)
    (hfit : (finv ctx N γ e).fits n.toNat k) (hpos : 0 < s.len.toNat) (hq : q'.val ≤ q.val) :
    FTTotalTriple ((finv ctx N γ e).own ⋆ ((finv ctx N γ e).held s.ptr s.len.toNat k A S K q q' φ ⋆
      (finv ctx N γ e).relBytes s.ptr A S K n.toNat s.len.toNat tl))
      (impl.resize ctx s k n ra)
      ((finv ctx N γ e).rresizePost s.ptr k s.len.toNat n.toNat A S K q q' φ tl) := by fsym

theorem fthread_remap (ctx : Ptr) (N : BumpBuf) (γ e : Nat) (s : Slice) (k : Nat) (n ra : BitVec 64)
    (φ : Frac) (bs : Array Byte) (hk : k < 64) (hn : 0 < n.toNat) (hfit : (finv ctx N γ e).fits n.toNat k)
    (hlen : s.len.toNat = bs.size) (hpos : 0 < bs.size) :
    FTTotalTriple ((finv ctx N γ e).own ⋆ (finv ctx N γ e).granted s.ptr k φ bs) (impl.remap ctx s k n ra)
      ((finv ctx N γ e).remapPost s.ptr k φ bs n.toNat) := by fsym

theorem fthread_free (ctx : Ptr) (N : BumpBuf) (γ e : Nat) (s : Slice) (k : Nat) (ra : BitVec 64)
    (φ : Frac) (bs : Array Byte) (hlen : s.len.toNat = bs.size) (hpos : 0 < bs.size) :
    FTTotalTriple ((finv ctx N γ e).own ⋆ (finv ctx N γ e).granted s.ptr k φ bs) (impl.free ctx s k ra)
      (fun _ => ((finv ctx N γ e).own ⋆ (finv ctx N γ e).fee φ) ⋆ (finv ctx N γ e).freed s.ptr) := by fsym

/-- **The contract of a concurrent client**, from the entries' thread triples. -/
theorem fcallocSpec {Tgt : Type} (ctx : Ptr) (N : BumpBuf) (γ e : Nat) :
    CAllocSpec (CVTable.ofRaw (Tgt := Tgt) impl) ctx (finv ctx N γ e) :=
  CAllocSpec.ofRaw
    (fun len k ra φ h1 h2 h3 => (fthread_alloc ctx N γ e len k ra φ h1 h2 h3).toPartial)
    (fun s k n ra A S K q q' φ tl h1 h2 h3 h4 h5 _ =>
      (fthread_resize ctx N γ e s k n ra A S K q q' φ tl h1 h2 h3 h4 h5).toPartial)
    (fun s k n ra φ bs h1 h2 h3 h4 h5 => (fthread_remap ctx N γ e s k n ra φ bs h1 h2 h3 h4 h5).toPartial)
    (fun s k ra φ bs _ h2 h3 => (fthread_free ctx N γ e s k ra φ bs h2 h3).toPartial)

/-! ## `alloc` exactly: the padding is std's `mem.alignPointerOffset` -/

/-- What std's `mem.alignPointerOffset(p, 2 ^ k)` returns for a pointer at the address `a`, in
the form its walk shows: `null` when rounding up overflows a `usize`, else an offset below the
alignment to a multiple of it. `fpad_spec` reads it as the distance to `alignUp`. -/
def alignWalk (P : FAssn) (a k : Nat) : Option (BitVec 64) → FAssn
  | none => ⟪2 ^ 64 ≤ a + (2 ^ k - 1)⟫ ⋆ P
  | some d => ⟪(a + d.toNat) % 2 ^ k = 0 ∧ d.toNat < 2 ^ k⟫ ⋆ P

/-- The state gives the address of the buffer's block. -/
theorem alignOffset_walk (p : Ptr) (N : BumpBuf) (γ e ei k : Nat) (hk : k < 64)
    (hb : p.block = N.ptr.block) (h0 : 0 ≤ p.off) (hA : N.A + p.off.toNat < 2 ^ 64) :
    FTTotalTriple (bump none N γ e ei)
      (mem_alignPointerOffset__anon_1fdb4fd23aee p (Zig.shl (1 : BitVec 64) (BitVec.ofNat 6 k)))
      (alignWalk (bump none N γ e ei) (N.A + p.off.toNat) k) := by
  fsym

/-- The padding before a grant at alignment `2 ^ k` when `end_index = ei`: the value of std's
`mem.alignPointerOffset(buffer.ptr + end_index, 2 ^ k)`, the distance from the address
`N.A + N.ptr.off + ei` of the first free byte to the next multiple of `2 ^ k`. -/
def fpad (N : BumpBuf) (ei k : Nat) : Nat :=
  alignUp (N.A + N.ptr.off.toNat + ei) (2 ^ k) - (N.A + N.ptr.off.toNat + ei)

theorem fpad_lt (N : BumpBuf) (ei k : Nat) : fpad N ei k < 2 ^ k := by
  have := alignUp_lt (n := N.A + N.ptr.off.toNat + ei) (Nat.two_pow_pos k)
  have := Nat.two_pow_pos k
  unfold fpad; omega

/-- The grant's start is aligned. -/
theorem fpad_aligned (N : BumpBuf) (ei k : Nat) :
    (N.A + N.ptr.off.toNat + (ei + fpad N ei k)) % 2 ^ k = 0 := by
  have := le_alignUp (N.A + N.ptr.off.toNat + ei) (2 ^ k)
  rw [show N.A + N.ptr.off.toNat + (ei + fpad N ei k) = alignUp (N.A + N.ptr.off.toNat + ei) (2 ^ k) by
    unfold fpad; omega]
  exact alignUp_mod_self (Nat.two_pow_pos k)

/-- An address that is aligned already takes no padding. -/
theorem fpad_of_aligned {N : BumpBuf} {ei k : Nat} (h : (N.A + N.ptr.off.toNat + ei) % 2 ^ k = 0) :
    fpad N ei k = 0 := by
  unfold fpad; rw [alignUp_of_mod (Nat.two_pow_pos k) h]; omega

/-- `mem.alignPointerOffset(buffer.ptr + end_index, 2 ^ k)` as `fpad`: `null` when the aligned
address is no `usize`. -/
def padPost (N : BumpBuf) (γ e ei k : Nat) : Option (BitVec 64) → FAssn
  | none => ⟪2 ^ 64 ≤ N.A + N.ptr.off.toNat + ei + fpad N ei k⟫ ⋆ bump none N γ e ei
  | some d => ⟪d.toNat = fpad N ei k ∧ fpad N ei k < 2 ^ k⟫ ⋆ bump none N γ e ei

theorem fpad_spec (N : BumpBuf) (γ e ei k : Nat) (p : Ptr) (hk : k < 64)
    (hb : p.block = N.ptr.block) (h0 : 0 ≤ p.off) (hp : p.off.toNat = N.ptr.off.toNat + ei)
    (hA : N.A + N.ptr.off.toNat + ei < 2 ^ 64) :
    FTTotalTriple (bump none N γ e ei)
      (mem_alignPointerOffset__anon_1fdb4fd23aee p (Zig.shl (1 : BitVec 64) (BitVec.ofNat 6 k)))
      (padPost N γ e ei k) := by
  refine (alignOffset_walk p N γ e ei k hk hb h0 (by omega)).conseq (fun _ h => h) fun r _ h => ?_
  have hP := Nat.two_pow_pos k
  have hle := le_alignUp (N.A + N.ptr.off.toNat + ei) (2 ^ k)
  rw [hp, ← Nat.add_assoc] at h
  cases r with
  | none =>
    refine sep_mono_left (fun _ h => ⟨?_, h.2⟩) h
    have := le_alignUp_of_overflow hP
      (by rw [show 64 = (64 - k) + k by omega, Nat.pow_add]; exact Nat.mul_mod_left _ _) h.1
    unfold fpad; omega
  | some d =>
    refine sep_mono_left (fun _ h => ⟨?_, h.2⟩) h
    have := alignUp_unique hP h.1.2 h.1.1
    exact ⟨by unfold fpad; omega, fpad_lt N ei k⟩

/-- **What `alloc` of `n` bytes at alignment `2 ^ k` does at the index `i`**, exactly: the
request has room when the padded request ends inside the buffer, `i + fpad N i k + n ≤ cap`.
Then the result is the pointer after the padding, the new index is the grant's end and the grant is
the client's; otherwise the result is `null` and nothing changed. -/
def allocAt (ctx : Ptr) (N : BumpBuf) (γ e : Nat) (i : BitVec 64) (n k : Nat) (φ : Frac) : Option Ptr → FAssn
  | none => ⟪N.cap < i.toNat + fpad N i.toNat k + n⟫ ⋆ (fownAt ctx N γ e i ⋆ epFee γ e φ)
  | some p => ⟪i.toNat + fpad N i.toNat k + n ≤ N.cap ∧ p.block = N.ptr.block ∧
        p.off = N.ptr.off + ((i.toNat + fpad N i.toNat k : Nat) : Int)⟫ ⋆
      ((FAssn.ex fun j : BitVec 64 => ⟪j.toNat = i.toNat + fpad N i.toNat k + n⟫ ⋆ fownAt ctx N γ e j) ⋆
        FAssn.ex fun bs => ⟪bs.size = n⟫ ⋆ (finv ctx N γ e).granted p k φ bs)

/-- **`alloc`, exactly, for every request** (`allocAt`): a total thread triple from the state with
the index `i`. The walk takes the padding from `fpad_spec`. -/
theorem fthread_alloc_at (ctx : Ptr) (N : BumpBuf) (γ e : Nat) (i n : BitVec 64) (k : Nat)
    (ra : BitVec 64) (φ : Frac) (hn : 0 < n.toNat) (hk : k < 64)
    (hfit : (finv ctx N γ e).fits n.toNat k) :
    FTTotalTriple (fownAt ctx N γ e i ⋆ epFee γ e φ) (impl.alloc ctx n k ra)
      (allocAt ctx N γ e i n.toNat k φ) := by
  have := fpad_aligned N i.toNat k
  have := fpad_lt N i.toNat k
  fsym [fpad_spec N γ e i.toNat k]

/-- **`alloc` succeeds when the padded request has room** (`fthread_alloc_at` without its `null`
case). -/
theorem fthread_alloc_room (ctx : Ptr) (N : BumpBuf) (γ e : Nat) (i n : BitVec 64) (k : Nat)
    (ra : BitVec 64) (φ : Frac) (hn : 0 < n.toNat) (hk : k < 64)
    (hfit : (finv ctx N γ e).fits n.toNat k) (hroom : i.toNat + fpad N i.toNat k + n.toNat ≤ N.cap) :
    FTTotalTriple (fownAt ctx N γ e i ⋆ epFee γ e φ) (impl.alloc ctx n k ra)
      (fun r => FAssn.ex fun p => ⟪r = some p ∧ p.block = N.ptr.block ∧
          p.off = N.ptr.off + ((i.toNat + fpad N i.toNat k : Nat) : Int)⟫ ⋆
        ((FAssn.ex fun j : BitVec 64 => ⟪j.toNat = i.toNat + fpad N i.toNat k + n.toNat⟫ ⋆ fownAt ctx N γ e j) ⋆
          FAssn.ex fun bs => ⟪bs.size = n.toNat⟫ ⋆ (finv ctx N γ e).granted p k φ bs)) := by
  refine (fthread_alloc_at ctx N γ e i n k ra φ hn hk hfit).conseq (fun _ h => h) fun v _ h => ?_
  cases v with
  | none => exact absurd (sep_lift.mp h).1 (by omega)
  | some p => exact ⟨p, sep_lift.mpr ⟨⟨rfl, (sep_lift.mp h).1.2⟩, (sep_lift.mp h).2⟩⟩

end AllocFba.FBA
