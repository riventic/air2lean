import Proofs.Lists.Growth
import ZigLean.Sep.Full.Wrappers
import ZigLean.Sep.Full.Dispatch
import ZigLean.Sep.Full.Auto
import ZigLean.Sep.Full.Block
import ZigLean.Sep.Full.AutoPrim
import ZigLean.Sep.Full.Typed
import ZigLean.Sep.Full.Try
import ZigLean.Sep.Full.Region
import ZigLean.Sep.Full.Fields
import ZigLean.Sep.Full.Slice

/-!
# `ArrayListUnmanaged(u32).append` for every translation and every allocator

The theorems about `std.ArrayListUnmanaged(u32).append` are stated and proved here once, over a
code structure `ArrayListCode`; no translation is named. Each translation supplies an instance
(`Proofs/Lists/Append.lean` for the public one, `Proofs/Lists/AppendCases.lean` for the golden
Linux Open cases) with its generated header type, its code and its proof of each per-function
contract below, which `fsym` walks from the case's own generated code.

**Why contracts, not normal forms.** The translations differ in the shape of their code, not
only in names: `ensureTotalCapacityPrecise` keeps the new slice in locals since Zig 0.16.0 and
checks the header's `pointer_stability` first since Zig 0.17.1; Zig 0.15.2 reads the length
through the items slice, grows from the capacity (`growCapacity(current, minimum)`) and maps the
items to bytes with `sliceAsBytes`. A normal form of that code in the library would copy std's
code and need a new variant for each std change. A contract is what a client of the code needs;
`fsym` proves it for each translation's code, so a std change is absorbed by re-translation.

**The list.** `Hdr.alist hdr I φ p xs`: the list header at `p` is the typed value `hdr ptr len
cap`, a function of its ownership fields (items pointer, length, capacity; an instance sets the
other fields, such as Zig 0.17.1's `pointer_stability`, to their unlocked values, and
`tests/roadmap/interfaces/ListHeader.lean` checks the complete constructor of each instance), and
its buffer (`buf`, keyed by `cap`): for `cap > 0` a grant of `I`'s allocator for the fee `φ`
(`FAllocInv.fee`, `docs/sep-full-state.md` §The fee of a grant) of `4 * cap` bytes whose first
`xs.length` items are `xs` (`ItemsOk`); for `cap = 0` no bytes, the unspent fee `I.fee φ` and
the knowledge of the address of the items pointer's block (`addrKnown`): `.empty` points into a
constant global, whose address is known (`docs/sep-full-state.md`).

**The contracts** (`RemapSpec`, `AllocSpec`, `FreeSpec` of the allocator wrappers the list
calls; `PrecisePos`, `PreciseZero` of `ensureTotalCapacityPrecise` with a buffer and without;
`AppendPos`, `AppendZero` of `append`). The allocator enters through `CAllocSpec` of the
environment's entries at the vtable `fns` only, so every theorem holds for every allocator that
meets the contract. They are `CTriple`s (partial correctness, no panic): the allocator contract is
one, so a client of an arbitrary allocator gets no more.

**The growth.** `growTo n`: the capacity that a full list of `n - 1` items asks for, the
translation's `Growth.Code` (`Proofs/Lists/GrowthCases.lean`, exact for each translation's
`growCapacity` at a full list: from the capacity on Zig 0.15.2, from the new length on later
versions); `Growth.Code.step` is its rule for `fsym`.

**The theorems** (`ArrayListCode.append_cap_spec`, `append_spec`, `append_bounded`):

* `append_cap_spec` (P06): from the list `xs` in a buffer of `c` items, `xs ++ [v]` in a buffer of
  `c` items when there was room and of `growTo (xs.length + 1)` items when the list was full, or
  `error.OutOfMemory` and the same list in the same buffer, nothing else retained; the fee back
  on both outcomes. When the buffer is full, `ensureTotalCapacityPrecise` first asks the
  allocator to `remap` the buffer; if it cannot, it allocates a new buffer (`alignedAlloc`, for
  the fee taken), copies the items with a `@memcpy` and frees the old buffer (whose fee comes
  back). An empty list's buffer is allocated for the list's unspent fee.
* `append_spec`: the weakening to `alist`.
* `append_bounded`: every `append` keeps the capacity within `capBound n = n + n / 2 + 33` items
  on every outcome, so a list built from `.empty` by `append`s retains at most `4 * capBound n`
  bytes. The capacity is a count of the model's bytes, not native memory.
-/

namespace Lists.ArrayList

open Zig Zig.Full Zig.Full.FAssn
open Lists.Append (Growth)

/-! ## Items -/

/-- Item `i` of the bytes `bs` is `xs[i]`. -/
def ItemsOk (bs : Array Byte) (xs : List (BitVec 32)) : Prop :=
  ∀ i (hi : i < xs.length), bs.extract (4 * i) (4 * i + 4) = Enc.encode xs[i]

theorem ItemsOk.of_length {bs : Array Byte} {xs : List (BitVec 32)} (h : xs.length = 0) :
    ItemsOk bs xs :=
  fun _ hi => absurd hi (by omega)

/-- A buffer that keeps the prefix of `bs` keeps its items. -/
theorem ItemsOk.keep {bs bs' : Array Byte} {xs : List (BitVec 32)} (h : ItemsOk bs xs)
    (hk : keepsPrefix bs bs') (h1 : 4 * xs.length ≤ bs.size) (h2 : 4 * xs.length ≤ bs'.size) :
    ItemsOk bs' xs := by
  intro i hi
  rw [← h i hi]
  have e1 : bs'.extract (4 * i) (4 * i + 4) = (bs'.extract 0 bs.size).extract (4 * i) (4 * i + 4) := by
    rw [Array.extract_extract]; congr 1 <;> omega
  have e2 : bs.extract (4 * i) (4 * i + 4) = (bs.extract 0 bs'.size).extract (4 * i) (4 * i + 4) := by
    rw [Array.extract_extract]; congr 1 <;> omega
  rw [e1, e2, hk]

/-- The first `m` bytes of `bs` copied to the front of `bn` keep the items. -/
theorem ItemsOk.copy {bs bn : Array Byte} {xs : List (BitVec 32)} {m : Nat} (h : ItemsOk bs xs)
    (h1 : 4 * xs.length ≤ m) (h2 : m ≤ bs.size) (h3 : m ≤ bn.size) :
    ItemsOk (writeBytes bn 0 (bs.extract 0 m)) xs := by
  intro i hi
  rw [← h i hi, extract_writeBytes_in _ _ _ _ _ (by simp; omega) (Nat.zero_le _) (by simp; omega)]
  simp only [Nat.sub_zero, Array.extract_extract, Nat.zero_add]
  congr 1 <;> omega

/-- `v` stored after the items is the last item. -/
theorem ItemsOk.push {bs : Array Byte} {xs : List (BitVec 32)} (v : BitVec 32) (h : ItemsOk bs xs)
    (hs : 4 * xs.length + 4 ≤ bs.size) {o : Nat} (ho : o = 4 * xs.length) :
    ItemsOk (writeBytes bs o (Enc.encode v)) (xs ++ [v]) := by
  subst ho
  have hw : (Enc.encode v).size = 4 := LawfulEnc.size_encode v
  intro i hi
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hil : i < xs.length
  · rw [extract_writeBytes_disjoint _ _ _ _ _ (by omega) (by omega) (by omega),
      List.getElem_append_left hil]
    exact h i hil
  · have hi' : i = xs.length := by omega
    subst hi'
    rw [show 4 * xs.length + 4 = 4 * xs.length + (Enc.encode v).size by rw [hw],
      extract_writeBytes_in _ _ _ _ _ (by omega) (Nat.le_refl _) (Nat.le_refl _)]
    simp only [Nat.sub_self, Nat.zero_add]
    rw [List.getElem_append_right (by omega)]
    simp [Array.extract_size]

/-- The items a walk of `ensureTotalCapacityPrecise` keeps, in either of its successful paths: the
buffer that `remap` grew in place or moved (`keepsPrefix`), or the new buffer with the old items
copied to its front (`@memcpy`). The one discharger of every instance's leftover `ItemsOk` goal of
`PrecisePos`. -/
theorem ItemsOk.grown {bs bs' : Array Byte} {xs : List (BitVec 32)} (h : ItemsOk bs xs)
    (h1 : 4 * xs.length ≤ bs.size) (h2 : 4 * xs.length ≤ bs'.size)
    (hk : keepsPrefix bs bs' ∨ ∃ bn m, 4 * xs.length ≤ m ∧ m ≤ bs.size ∧ m ≤ bn.size ∧
      bs' = writeBytes bn 0 (bs.extract 0 m)) :
    ItemsOk bs' xs := by
  rcases hk with hk | ⟨bn, m, hm, hm1, hm2, rfl⟩
  · exact h.keep hk h1 h2
  · exact h.copy hm hm1 hm2

/-! ## The buffer -/

/-- The address of `ptr`'s block is known (the items pointer of a list without a buffer). -/
def addrKnown (ptr : Ptr) : FAssn := FAssn.ex fun b => FAssn.ex fun A => ⟪ptr.block = some b⟫ ⋆ known b A

/-- The buffer of a list with capacity `cap` holding `xs`: for `cap = 0` no bytes, the unspent
fee `φ` and the address of `ptr`'s block, else a grant of `I`'s allocator for the fee `φ` of
`4 * cap` bytes whose first items are `xs`. The header's `cap` determines which. -/
def buf (I : FAllocInv) (φ : Frac) (ptr : Ptr) (cap : BitVec 64) (xs : List (BitVec 32)) : FAssn :=
  if cap.toNat = 0 then addrKnown ptr ⋆ I.fee φ
  else FAssn.ex fun bs => ⟪bs.size = 4 * cap.toNat ∧ ItemsOk bs xs⟫ ⋆ I.granted ptr 2 φ bs

/-! ## The allocator calls of `ArrayListUnmanaged(u32)` -/

/-- What `remap` of a buffer `bs` of `u32` items at `old` to `n` items returns. -/
def remapped (I : FAllocInv) (φ : Frac) (old : Ptr) (bs : Array Byte) (n : BitVec 64) :
    Option Slice → FAssn
  | none => I.granted old 2 φ bs
  | some s => ⟪s.len = n ∧ 4 * n.toNat < 2 ^ 64⟫ ⋆ FAssn.ex fun bs' =>
      ⟪bs'.size = 4 * n.toNat ∧ keepsPrefix bs bs'⟫ ⋆ I.granted s.ptr 2 φ bs'

/-- What `alignedAlloc(u32, n)` returns. -/
def allocated (I : FAllocInv) (φ : Frac) (n : BitVec 64) : Except ErrName Slice → FAssn
  | .ok s => ⟪s.len = n ∧ 4 * n.toNat < 2 ^ 64⟫ ⋆ I.owned 2 φ s.ptr (Array.replicate (4 * n.toNat) .undef)
  | .error e => ⟪e = "OutOfMemory"⟫ ⋆ I.fee φ

/-- The environment's allocator entries (premise EXT-05) of a translation whose open interface
`Ext` has the entries `alloc`, `remap` and `free` of `std.mem.Allocator.VTable` as its calls
`call0`, `call1`, `call2`, with the alignment as the generated `mem.Alignment` of its log2 (`al`);
`e`'s `resize`, which `ArrayListUnmanaged` never calls. -/
def extEnv {Tgt Al : Type} (al : Nat → Al)
    (call0 : Ptr → Ptr → BitVec 64 → Al → BitVec 64 → ConcM Tgt (Option Ptr))
    (call1 : Ptr → Ptr → Slice → Al → BitVec 64 → BitVec 64 → ConcM Tgt (Option Ptr))
    (call2 : Ptr → Ptr → Slice → Al → BitVec 64 → ConcM Tgt Unit) (e : AllocEnv Tgt) :
    AllocEnv Tgt :=
  { e with
    alloc := fun f a => call0 f a.1 a.2.1 (al a.2.2.1) a.2.2.2
    remap := fun f a => call1 f a.1 a.2.1 (al a.2.2.1) a.2.2.2.1 a.2.2.2.2
    free := fun f a => call2 f a.1 a.2.1 (al a.2.2.1) a.2.2.2 }

section Contracts

variable {Tgt A : Type} (env : AllocEnv Tgt → AllocEnv Tgt) (mk : Ptr → Ptr → A)

/-- **`remap` of `u32` items** (`std.mem.Allocator.remap`, the allocator value `mk ctx vtp`). -/
abbrev RemapSpec (remap : A → Slice → BitVec 64 → ConcM Tgt (Option Slice)) : Prop :=
  ∀ (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (e : AllocEnv Tgt) (φ : Frac) (s : Slice)
    (n : BitVec 64) (bs : Array Byte) (_hlen : 4 * s.len.toNat = bs.size)
    (_hs : 4 * s.len.toNat < 2 ^ 64) (_h0 : 0 < s.len.toNat) (_hn : 0 < n.toNat)
    (_hfit : I.fits (4 * n.toNat) 2) (_h : CAllocSpec (CVTable.env (env e) fns) ctx I),
    CTriple (I.own ⋆ (I.granted s.ptr 2 φ bs ⋆ vtR vtp fns.toList)) (remap (mk ctx vtp) s n)
      (fun r => I.own ⋆ (remapped I φ s.ptr bs n r ⋆ vtR vtp fns.toList))

/-- **`alignedAlloc(u32, n)`**. -/
abbrev AllocSpec (alignedAlloc : A → BitVec 64 → ConcM Tgt (Except ErrName Slice)) : Prop :=
  ∀ (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (e : AllocEnv Tgt) (φ : Frac)
    (n : BitVec 64) (_hfit : I.fits (4 * n.toNat) 2)
    (_h : CAllocSpec (CVTable.env (env e) fns) ctx I),
    CTriple (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) (alignedAlloc (mk ctx vtp) n)
      (fun r => I.own ⋆ (allocated I φ n r ⋆ vtR vtp fns.toList))

/-- **`free` of `u32` items**: the fee back. -/
abbrev FreeSpec (free : A → Slice → ConcM Tgt Unit) : Prop :=
  ∀ (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (e : AllocEnv Tgt) (φ : Frac) (s : Slice)
    (bs : Array Byte) (_hlen : 4 * s.len.toNat = bs.size) (_hs : 4 * s.len.toNat < 2 ^ 64)
    (_h0 : 0 < s.len.toNat) (_h : CAllocSpec (CVTable.env (env e) fns) ctx I),
    CTriple (I.own ⋆ (I.granted s.ptr 2 φ bs ⋆ vtR vtp fns.toList)) (free (mk ctx vtp) s)
      (fun _ => I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList))

end Contracts

/-! ## The list, over its header's fields -/

namespace Hdr

variable {H : Type} [Enc H] (hdr : Ptr → BitVec 64 → BitVec 64 → H) (I : FAllocInv) (φ : Frac)

/-- The list at `p` holds `xs` in a buffer whose capacity `cap` satisfies `P`: `alist` with what
is known of its capacity, so of the bytes it retains (`4 * cap`, one grant, none for
`cap = 0`). -/
def alistWith (P : Nat → Prop) (p : Ptr) (xs : List (BitVec 32)) : FAssn :=
  FAssn.ex fun ptr => FAssn.ex fun len : BitVec 64 => FAssn.ex fun cap : BitVec 64 =>
    ⟪P cap.toNat ∧ len.toNat = xs.length ∧ xs.length ≤ cap.toNat ∧ 4 * cap.toNat < 2 ^ 64⟫ ⋆
    (up (pts p 8 (hdr ptr len cap)) ⋆ buf I φ ptr cap xs)

/-- The list at `p` holds `xs`. -/
def alist (p : Ptr) (xs : List (BitVec 32)) : FAssn :=
  FAssn.ex fun ptr => FAssn.ex fun len : BitVec 64 => FAssn.ex fun cap : BitVec 64 =>
    ⟪len.toNat = xs.length ∧ xs.length ≤ cap.toNat ∧ 4 * cap.toNat < 2 ^ 64⟫ ⋆
    (up (pts p 8 (hdr ptr len cap)) ⋆ buf I φ ptr cap xs)

/-- The list at `p` holds `xs` in a buffer of exactly `c` items. -/
abbrev alistCap (p : Ptr) (xs : List (BitVec 32)) (c : Nat) : FAssn :=
  alistWith hdr I φ (· = c) p xs

/-- What `ensureTotalCapacityPrecise` to `g` items gives: a granted buffer of `g` items that
keeps the items, or `error.OutOfMemory` and the header and the old buffer `old` as they were. -/
def ensured (p ptr : Ptr) (len cap g : BitVec 64) (xs : List (BitVec 32)) (old : FAssn) :
    Except ErrName Unit → FAssn
  | .ok _ => FAssn.ex fun ptr' => FAssn.ex fun bs' =>
      ⟪bs'.size = 4 * g.toNat ∧ 4 * g.toNat < 2 ^ 64 ∧ ItemsOk bs' xs⟫ ⋆
        (up (pts p 8 (hdr ptr' len g)) ⋆ I.granted ptr' 2 φ bs')
  | .error e => ⟪e = "OutOfMemory"⟫ ⋆ (up (pts p 8 (hdr ptr len cap)) ⋆ old)

/-- What `append` gives: the list with `v` at the end, or `error.OutOfMemory` and the list as it
was. -/
def appended (p : Ptr) (xs : List (BitVec 32)) (v : BitVec 32) : Except ErrName Unit → FAssn
  | .ok _ => alist hdr I φ p (xs ++ [v])
  | .error e => ⟪e = "OutOfMemory"⟫ ⋆ alist hdr I φ p xs

/-- What `append` to the list `xs` of capacity `c` gives, with the capacity it retains: with room
the same capacity, on a full list the translation's grown capacity `growTo (xs.length + 1)`;
`error.OutOfMemory` leaves the list and its capacity as they were. -/
def appendedCap (growTo : Nat → Nat) (p : Ptr) (xs : List (BitVec 32)) (v : BitVec 32) (c : Nat) :
    Except ErrName Unit → FAssn
  | .ok _ => alistWith hdr I φ (fun c' =>
      (xs.length < c ∧ c' = c) ∨ (c ≤ xs.length ∧ c' = growTo (xs.length + 1))) p (xs ++ [v])
  | .error e => ⟪e = "OutOfMemory"⟫ ⋆ alistCap hdr I φ p xs c

/-- A bound on the capacity of a list of `n` items built by `append`s: `n + n / 2 + 33` (a full
list grows by half its length and `init_capacity`, 32 `u32` items, in every translation). -/
def capBound (n : Nat) : Nat := n + n / 2 + 33

/-- The list at `p` holds `xs` in a buffer of at most `capBound xs.length` items: it retains one
grant of at most `4 * capBound xs.length` bytes (none for an empty buffer). `.empty` is one. -/
abbrev alistBounded (p : Ptr) (xs : List (BitVec 32)) : FAssn :=
  alistWith hdr I φ (fun c => c ≤ capBound xs.length) p xs

/-- What `append` gives to a list within the bound: the longer list within its bound, or
`error.OutOfMemory` and the same list. -/
def appendedBounded (p : Ptr) (xs : List (BitVec 32)) (v : BitVec 32) :
    Except ErrName Unit → FAssn
  | .ok _ => alistBounded hdr I φ p (xs ++ [v])
  | .error e => ⟪e = "OutOfMemory"⟫ ⋆ alistBounded hdr I φ p xs

theorem alist_of_with {P : Nat → Prop} {p : Ptr} {xs : List (BitVec 32)} {r : Res}
    (h : alistWith hdr I φ P p xs r) : alist hdr I φ p xs r := by
  obtain ⟨ptr, len, cap, h⟩ := h
  obtain ⟨⟨-, h1⟩, h⟩ := sep_lift.mp h
  exact ⟨ptr, len, cap, sep_lift.mpr ⟨h1, h⟩⟩

theorem cap_of_alist {p : Ptr} {xs : List (BitVec 32)} {r : Res} (h : alist hdr I φ p xs r) :
    ∃ c, alistCap hdr I φ p xs c r := by
  obtain ⟨ptr, len, cap, h⟩ := h
  obtain ⟨h1, h⟩ := sep_lift.mp h
  exact ⟨cap.toNat, ptr, len, cap, sep_lift.mpr ⟨⟨rfl, h1⟩, h⟩⟩

theorem appended_of_cap {growTo : Nat → Nat} {p : Ptr} {xs : List (BitVec 32)} {v : BitVec 32}
    {c : Nat} {r : Res} :
    ∀ {x : Except ErrName Unit}, appendedCap hdr I φ growTo p xs v c x r → appended hdr I φ p xs v x r
  | .ok _, h => by simp only [appendedCap] at h; exact alist_of_with hdr I φ h
  | .error _, h => by
    simp only [appendedCap] at h
    exact sep_mono_right (fun _ h => alist_of_with hdr I φ h) h

theorem alistWith_mono {P Q : Nat → Prop} (hpq : ∀ c, P c → Q c) {p : Ptr}
    {xs : List (BitVec 32)} {r : Res} (h : alistWith hdr I φ P p xs r) : alistWith hdr I φ Q p xs r := by
  obtain ⟨ptr, len, cap, h⟩ := h
  obtain ⟨⟨hp, h1⟩, h⟩ := sep_lift.mp h
  exact ⟨ptr, len, cap, sep_lift.mpr ⟨⟨hpq _ hp, h1⟩, h⟩⟩

/-- **A growth keeps the bound**: the capacity after an `append` to a list of `n` items whose
capacity `c` is within `capBound n` is within `capBound (n + 1)`. -/
theorem grown_le (G : Growth) {c n c' : Nat} (hc : c ≤ capBound n)
    (hg : (n < c ∧ c' = c) ∨ (c ≤ n ∧ c' = G.growTo (n + 1))) : c' ≤ capBound (n + 1) := by
  rcases hg with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · unfold capBound at *
    omega
  · exact Nat.le_trans (G.bound (n + 1)) (by unfold capBound; omega)

theorem bounded_of_cap (G : Growth) {p : Ptr} {xs : List (BitVec 32)} {v : BitVec 32} {c : Nat}
    (hc : c ≤ capBound xs.length) {r : Res} :
    ∀ {x : Except ErrName Unit}, appendedCap hdr I φ G.growTo p xs v c x r →
      appendedBounded hdr I φ p xs v x r
  | .ok _, h => by
    simp only [appendedCap] at h
    simp only [appendedBounded, alistBounded]
    exact alistWith_mono hdr I φ (fun c' hg => by
      rw [List.length_append, List.length_singleton]; exact grown_le G hc hg) h
  | .error _, h => by
    simp only [appendedCap, alistCap] at h
    simp only [appendedBounded, alistBounded]
    exact sep_mono_right (fun _ h => alistWith_mono hdr I φ (fun c' hc' => hc' ▸ hc) h) h

end Hdr

/-! ## The contracts of `ensureTotalCapacityPrecise` and `append` -/

section Contracts

variable {Tgt A H : Type} [Enc H] (env : AllocEnv Tgt → AllocEnv Tgt) (mk : Ptr → Ptr → A)
  (hdr : Ptr → BitVec 64 → BitVec 64 → H)

/-- **`ensureTotalCapacityPrecise` of a granted buffer to `g > cap` items**: `remap`, else
`alignedAlloc`, `@memcpy` and `free`. -/
abbrev PrecisePos (precise : Ptr → A → BitVec 64 → ConcM Tgt (Except ErrName Unit)) : Prop :=
  ∀ (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (e : AllocEnv Tgt) (φ : Frac)
    (p ptr : Ptr) (len cap g : BitVec 64) (xs : List (BitVec 32)) (bs : Array Byte)
    (_hbs : bs.size = 4 * cap.toNat) (_hc4 : 4 * cap.toNat < 2 ^ 64) (_hcap : 0 < cap.toNat)
    (_hxs : xs.length = len.toNat) (_hit : ItemsOk bs xs)
    (_hle : len.toNat ≤ cap.toNat) (_hg : cap.toNat < g.toNat) (_hfit : I.fits (4 * g.toNat) 2)
    (_h : CAllocSpec (CVTable.env (env e) fns) ctx I),
    CTriple (I.own ⋆ (I.fee φ ⋆ ((up (pts p 8 (hdr ptr len cap)) ⋆ I.granted ptr 2 φ bs) ⋆
        vtR vtp fns.toList)))
      (precise p (mk ctx vtp) g)
      (fun r => I.own ⋆ (I.fee φ ⋆ (Hdr.ensured hdr I φ p ptr len cap g xs (I.granted ptr 2 φ bs) r ⋆
        vtR vtp fns.toList)))

/-- **`ensureTotalCapacityPrecise` of a list without a buffer to `g > 0` items**:
`alignedAlloc`, for the list's unspent fee; nothing is copied or freed. -/
abbrev PreciseZero (precise : Ptr → A → BitVec 64 → ConcM Tgt (Except ErrName Unit)) : Prop :=
  ∀ (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (e : AllocEnv Tgt) (φ : Frac)
    (p ptr : Ptr) (len cap g : BitVec 64) (xs : List (BitVec 32))
    (_hcap : cap.toNat = 0) (_hxs : xs.length = len.toNat)
    (_hle : len.toNat ≤ cap.toNat) (_hg : cap.toNat < g.toNat) (_hfit : I.fits (4 * g.toNat) 2)
    (_h : CAllocSpec (CVTable.env (env e) fns) ctx I),
    CTriple (I.own ⋆ (I.fee φ ⋆ ((up (pts p 8 (hdr ptr len cap)) ⋆ (addrKnown ptr ⋆ I.fee φ)) ⋆
        vtR vtp fns.toList)))
      (precise p (mk ctx vtp) g)
      (fun r => I.own ⋆ (I.fee φ ⋆ (Hdr.ensured hdr I φ p ptr len cap g xs (addrKnown ptr ⋆ I.fee φ) r ⋆
        vtR vtp fns.toList)))

/-- **`append` to a list with a granted buffer**, with the capacity it retains. -/
abbrev AppendPos (growTo : Nat → Nat)
    (append : Ptr → A → BitVec 32 → ConcM Tgt (Except ErrName Unit)) : Prop :=
  ∀ (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (e : AllocEnv Tgt) (φ : Frac)
    (p ptr : Ptr) (len cap : BitVec 64) (xs : List (BitVec 32)) (v : BitVec 32)
    (_hlen : len.toNat = xs.length) (_hle : xs.length ≤ cap.toNat)
    (_hc4 : 4 * cap.toNat < 2 ^ 64) (_hcap : cap.toNat ≠ 0)
    (_hfit : I.fits (4 * growTo (xs.length + 1)) 2)
    (_h : CAllocSpec (CVTable.env (env e) fns) ctx I),
    CTriple (I.own ⋆ (I.fee φ ⋆ ((up (pts p 8 (hdr ptr len cap)) ⋆ buf I φ ptr cap xs) ⋆
        vtR vtp fns.toList)))
      (append p (mk ctx vtp) v)
      (fun r => I.own ⋆ (I.fee φ ⋆ (Hdr.appendedCap hdr I φ growTo p xs v cap.toNat r ⋆
        vtR vtp fns.toList)))

/-- **`append` to a list without a buffer**, with the capacity it retains. -/
abbrev AppendZero (growTo : Nat → Nat)
    (append : Ptr → A → BitVec 32 → ConcM Tgt (Except ErrName Unit)) : Prop :=
  ∀ (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (e : AllocEnv Tgt) (φ : Frac)
    (p ptr : Ptr) (len cap : BitVec 64) (xs : List (BitVec 32)) (v : BitVec 32)
    (_hcap : cap.toNat = 0) (_hlen : len.toNat = xs.length)
    (_hle : xs.length ≤ cap.toNat) (_hfit : I.fits (4 * growTo (xs.length + 1)) 2)
    (_h : CAllocSpec (CVTable.env (env e) fns) ctx I),
    CTriple (I.own ⋆ (I.fee φ ⋆ ((up (pts p 8 (hdr ptr len cap)) ⋆ buf I φ ptr cap xs) ⋆
        vtR vtp fns.toList)))
      (append p (mk ctx vtp) v)
      (fun r => I.own ⋆ (I.fee φ ⋆ (Hdr.appendedCap hdr I φ growTo p xs v cap.toNat r ⋆
        vtR vtp fns.toList)))

end Contracts

/-! ## The code structure -/

/-- `std.ArrayListUnmanaged(u32)` in one translation: its allocator type and constructor, the
environment's allocator entries, its header type with the header as a function of its ownership
fields, its growth request and its `append` with its two contracts. -/
structure ArrayListCode (Tgt : Type) where
  /-- `std.mem.Allocator` and its value `⟨ctx, vtable⟩`. -/
  A : Type
  alloc : Ptr → Ptr → A
  /-- The environment's allocator entries (premise EXT-05) from the program's `Ext`. -/
  env : AllocEnv Tgt → AllocEnv Tgt
  /-- The generated header type and the header with items pointer, length and capacity. -/
  H : Type
  [enc : Enc H]
  hdr : Ptr → BitVec 64 → BitVec 64 → H
  /-- The capacity a full list asks for (`Proofs/Lists/GrowthCases.lean`). -/
  growth : Growth
  append : Ptr → A → BitVec 32 → ConcM Tgt (Except ErrName Unit)
  pos : AppendPos env alloc hdr growth.growTo append
  zero : AppendZero env alloc hdr growth.growTo append

namespace ArrayListCode

attribute [instance] ArrayListCode.enc

variable {Tgt : Type} (C : ArrayListCode Tgt) (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv)
  (e : AllocEnv Tgt) (φ : Frac)

/-- **`append` with the capacity it retains** (P06): from the list `xs` in a buffer of `c` items,
`xs ++ [v]` in a buffer of `c` items when there was room and of `growTo (xs.length + 1)` items
when the list was full, or `error.OutOfMemory` and the same list in the same buffer, nothing
else retained; the fee back on both outcomes. For every allocator that meets the contract. -/
theorem append_cap_spec (p : Ptr) (xs : List (BitVec 32)) (v : BitVec 32) (c : Nat)
    (hfit : I.fits (4 * C.growth.growTo (xs.length + 1)) 2)
    (h : CAllocSpec (CVTable.env (C.env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ (Hdr.alistCap C.hdr I φ p xs c ⋆ vtR vtp fns.toList)))
      (C.append p (C.alloc ctx vtp) v)
      (fun r => I.own ⋆ (I.fee φ ⋆ (Hdr.appendedCap C.hdr I φ C.growth.growTo p xs v c r ⋆
        vtR vtp fns.toList))) := by
  refine CTriple.pre (P := FAssn.ex fun ptr => FAssn.ex fun len : BitVec 64 =>
      FAssn.ex fun cap : BitVec 64 =>
      ⟪cap.toNat = c ∧ len.toNat = xs.length ∧ xs.length ≤ cap.toNat ∧ 4 * cap.toNat < 2 ^ 64⟫ ⋆
      (I.own ⋆ (I.fee φ ⋆ ((up (pts p 8 (C.hdr ptr len cap)) ⋆ buf I φ ptr cap xs) ⋆
        vtR vtp fns.toList))))
    (CTriple.ex fun ptr => CTriple.ex fun len => CTriple.ex fun cap =>
      CTriple.lift fun ⟨hc, hlen, hle, hc4⟩ => ?_) fun _ h => ?_
  · subst hc
    by_cases hcap : cap.toNat = 0
    · exact C.zero ctx vtp fns I e φ p ptr len cap xs v hcap hlen hle hfit h
    · exact C.pos ctx vtp fns I e φ p ptr len cap xs v hlen hle hc4 hcap hfit h
  · obtain ⟨r₁, r₂, hd, rfl, h1, r₃, r₄, hd', rfl, h3, r₅, r₆, hd'', rfl, ⟨ptr, len, cap, h5⟩, h6⟩ := h
    obtain ⟨hf, h5⟩ := Full.sep_lift.mp h5
    exact ⟨ptr, len, cap, Full.sep_lift.mpr ⟨hf, r₁, _, hd, rfl, h1, r₃, _, hd', rfl, h3,
      r₅, r₆, hd'', rfl, h5, h6⟩⟩

omit C ctx e in
/-- A weakening of the list's part of `append`'s pre- and postconditions, between the allocator's
share and fee and the vtable. -/
theorem around_mono {A B : FAssn} (hab : ∀ r, A r → B r) {r : Res}
    (h : (I.own ⋆ (I.fee φ ⋆ (A ⋆ vtR vtp fns.toList))) r) :
    (I.own ⋆ (I.fee φ ⋆ (B ⋆ vtR vtp fns.toList))) r :=
  sep_mono_right (fun _ h => sep_mono_right (fun _ h => sep_mono_left hab h) h) h

/-- **`append`** takes a fee and gives `xs ++ [v]`, or `error.OutOfMemory` and the same list,
and the fee back, for every allocator that meets the contract and takes the request of the grown
capacity (`growTo`, in every translation). -/
theorem append_spec (p : Ptr) (xs : List (BitVec 32)) (v : BitVec 32)
    (hfit : I.fits (4 * C.growth.growTo (xs.length + 1)) 2)
    (h : CAllocSpec (CVTable.env (C.env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ (Hdr.alist C.hdr I φ p xs ⋆ vtR vtp fns.toList)))
      (C.append p (C.alloc ctx vtp) v)
      (fun r => I.own ⋆ (I.fee φ ⋆ (Hdr.appended C.hdr I φ p xs v r ⋆ vtR vtp fns.toList))) := by
  refine CTriple.pre
    (P := FAssn.ex fun c => I.own ⋆ (I.fee φ ⋆ (Hdr.alistCap C.hdr I φ p xs c ⋆ vtR vtp fns.toList)))
    (CTriple.ex fun c => (C.append_cap_spec ctx vtp fns I e φ p xs v c hfit h).post fun _ _ h =>
      around_mono vtp fns I φ (fun _ h => Hdr.appended_of_cap C.hdr I φ h) h) fun _ h => ?_
  obtain ⟨r₁, r₂, hd, rfl, h1, r₃, r₄, hd', rfl, h3, r₅, r₆, hd'', rfl, h5, h6⟩ := h
  obtain ⟨c, h5⟩ := Hdr.cap_of_alist C.hdr I φ h5
  exact ⟨c, r₁, _, hd, rfl, h1, r₃, _, hd', rfl, h3, r₅, r₆, hd'', rfl, h5, h6⟩

/-- **Every `append` keeps the retained capacity within the bound** (P06): from a list of `xs`
whose capacity is at most `capBound xs.length` items, `append` gives `xs ++ [v]` with capacity at
most `capBound (xs.length + 1)`, or `error.OutOfMemory` and the same list; so a list built from
`.empty` by `append`s, on every outcome of each, retains at most `4 * capBound n` bytes for its
`n` items, for every allocator that meets the contract. -/
theorem append_bounded (p : Ptr) (xs : List (BitVec 32)) (v : BitVec 32)
    (hfit : I.fits (4 * C.growth.growTo (xs.length + 1)) 2)
    (h : CAllocSpec (CVTable.env (C.env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ (Hdr.alistBounded C.hdr I φ p xs ⋆ vtR vtp fns.toList)))
      (C.append p (C.alloc ctx vtp) v)
      (fun r => I.own ⋆ (I.fee φ ⋆ (Hdr.appendedBounded C.hdr I φ p xs v r ⋆
        vtR vtp fns.toList))) := by
  refine CTriple.pre (P := FAssn.ex fun c => ⟪c ≤ Hdr.capBound xs.length⟫ ⋆
      (I.own ⋆ (I.fee φ ⋆ (Hdr.alistCap C.hdr I φ p xs c ⋆ vtR vtp fns.toList))))
    (CTriple.ex fun c => CTriple.lift fun hc =>
      (C.append_cap_spec ctx vtp fns I e φ p xs v c hfit h).post fun _ _ h =>
        around_mono vtp fns I φ (fun _ h => Hdr.bounded_of_cap C.hdr I φ C.growth hc h) h)
    fun _ h => ?_
  obtain ⟨r₁, r₂, hd, rfl, h1, r₃, r₄, hd', rfl, h3, r₅, r₆, hd'', rfl, ⟨ptr, len, cap, h5⟩, h6⟩ := h
  obtain ⟨⟨hb, hf⟩, h5⟩ := Full.sep_lift.mp h5
  exact ⟨cap.toNat, Full.sep_lift.mpr ⟨hb, r₁, _, hd, rfl, h1, r₃, _, hd', rfl, h3, r₅, r₆, hd'',
    rfl, ⟨ptr, len, cap, Full.sep_lift.mpr ⟨⟨rfl, hf⟩, h5⟩⟩, h6⟩⟩

/-! ## An `append` loop for every allocator (M03)

`appendEach` calls `append` once per value and keeps going after `error.OutOfMemory`, as a caller
that reports each failure would. `appendEach_spec` holds for every allocator that meets the
allocator contract `CAllocSpec`, so for every failure decision the allocator makes: any number of
failures in one run, at any attempts. The allocator's failures include the OS primitives'
failures under every `Mem.allocPolicy` (`docs/allocation-policy.md`), and a full-state triple
holds from every memory, whatever its policy.

Each attempt's result is `ok` or `OutOfMemory`, never a panic or `.illegal`. Each failed attempt
leaves the list exactly as it was (`append_spec`'s `.error` case), so the final list is the
original one followed by exactly the values whose `append` succeeded (`succeeded`). The fee of
the list's buffer comes back after every attempt. -/

/-- Append each value with `append`; an `OutOfMemory` is a reported result and the loop goes on
with the next value. -/
def appendEach (p : Ptr) (a : C.A) : List (BitVec 32) → ConcM Tgt (List (Except ErrName Unit))
  | [] => pure []
  | v :: vs => do
    let r ← C.append p a v
    let rs ← appendEach p a vs
    pure (r :: rs)

omit C in
/-- The values whose `append` succeeded, in order. -/
def succeeded : List (BitVec 32) → List (Except ErrName Unit) → List (BitVec 32)
  | v :: vs, .ok _ :: rs => v :: succeeded vs rs
  | _ :: vs, .error _ :: rs => succeeded vs rs
  | _, _ => []

omit C in
/-- One result per value, each `ok` or `OutOfMemory`. -/
def Reported (vs : List (BitVec 32)) (rs : List (Except ErrName Unit)) : Prop :=
  rs.length = vs.length ∧ ∀ r ∈ rs, r = .ok () ∨ r = .error "OutOfMemory"

omit C in
theorem Reported.cons {v : BitVec 32} {vs : List (BitVec 32)} {r : Except ErrName Unit}
    {rs : List (Except ErrName Unit)} (hr : r = .ok () ∨ r = .error "OutOfMemory")
    (h : Reported vs rs) : Reported (v :: vs) (r :: rs) :=
  ⟨by simp [h.1], fun r' hr' => (List.mem_cons.mp hr').elim (· ▸ hr) (h.2 r')⟩

/-- **The `append` loop** reports one result per value, each `ok` or `OutOfMemory`, and leaves
the list holding the original items followed by the values whose `append` succeeded, with the
fee back, for every allocator that meets the contract. `hfit`: the allocator's room for every
capacity the list can grow to on the way (`growTo`, as in `append_spec`). -/
theorem appendEach_spec (p : Ptr) (h : CAllocSpec (CVTable.env (C.env e) fns) ctx I) :
    ∀ (vs xs : List (BitVec 32)),
      (∀ n, xs.length ≤ n → n < xs.length + vs.length → I.fits (4 * C.growth.growTo (n + 1)) 2) →
      CTriple (I.own ⋆ (I.fee φ ⋆ (Hdr.alist C.hdr I φ p xs ⋆ vtR vtp fns.toList)))
        (C.appendEach p (C.alloc ctx vtp) vs)
        (fun rs => ⟪Reported vs rs⟫ ⋆
          (I.own ⋆ (I.fee φ ⋆ (Hdr.alist C.hdr I φ p (xs ++ succeeded vs rs) ⋆ vtR vtp fns.toList))))
  | [], xs, _ => CTriple.ret' _ fun _ hr =>
      sep_lift.mpr ⟨⟨rfl, by simp⟩, by simpa [succeeded] using hr⟩
  | v :: vs, xs, hfit => by
    rw [appendEach]
    refine CTriple.bind (C.append_spec ctx vtp fns I e φ p xs v
      (hfit _ (Nat.le_refl _) (by simp)) h) fun r => ?_
    cases r with
    | ok u =>
      refine CTriple.bind (appendEach_spec p h vs (xs ++ [v]) fun n h1 h2 =>
        hfit n (by simp at h1; omega) (by simp at h2 ⊢; omega)) fun rs =>
        CTriple.ret' _ fun _ hr => ?_
      obtain ⟨hrep, hr⟩ := sep_lift.mp hr
      exact sep_lift.mpr ⟨hrep.cons (.inl rfl), by simpa [succeeded] using hr⟩
    | error e' =>
      show CTriple (I.own ⋆ (I.fee φ ⋆ ((⟪e' = "OutOfMemory"⟫ ⋆ Hdr.alist C.hdr I φ p xs) ⋆
        vtR vtp fns.toList))) _ _
      rw [show (I.own ⋆ (I.fee φ ⋆ ((⟪e' = "OutOfMemory"⟫ ⋆ Hdr.alist C.hdr I φ p xs) ⋆
          vtR vtp fns.toList))) = (⟪e' = "OutOfMemory"⟫ ⋆
          (I.own ⋆ (I.fee φ ⋆ (Hdr.alist C.hdr I φ p xs ⋆ vtR vtp fns.toList)))) by ac_rfl]
      refine CTriple.lift fun he => CTriple.bind (appendEach_spec p h vs xs fun n h1 h2 =>
        hfit n h1 (by simp; omega)) fun rs => CTriple.ret' _ fun _ hr => ?_
      obtain ⟨hrep, hr⟩ := sep_lift.mp hr
      exact sep_lift.mpr ⟨hrep.cons (.inr (by rw [he])), by simpa [succeeded] using hr⟩

end ArrayListCode

end Lists.ArrayList
