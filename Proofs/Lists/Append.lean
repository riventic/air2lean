import Proofs.Lists.Alloc
import ZigLean.Sep.Full.Slice

/-!
# `ArrayListUnmanaged(u32).append` for every allocator

`append` takes a `std.mem.Allocator`. In `Proofs/Lists/Open.lean` every call through it reaches
the environment (`Ext`, premise EXT-05; `docs/interfaces.md`), so the theorems here assume only
the allocator contract `CAllocSpec` of the environment's allocator at the vtable `fns`
(`CVTable.env`, `Lists.Alloc.env`), with invariant `I`, and hold for every allocator that meets
it: a concrete allocator enters only through its proved contract.

`alist I φ p xs`: the list header at `p` (`items = ⟨ptr, len⟩`, `capacity = cap`,
`pointer_stability` unlocked; a typed value) and its buffer (`buf`, keyed by `cap`): for
`cap > 0` a grant of `I`'s allocator for the fee `φ` (`FAllocInv.fee`, `docs/sep-full-state.md`
§The fee of a grant) of `4 * cap` bytes whose first `xs.length` items are `xs` (`ItemsOk`); for
`cap = 0` no bytes, the unspent fee `I.fee φ` and the
knowledge of the address of the items pointer's block (`addrKnown`): `.empty` points into a
constant global, whose address is known (`docs/sep-full-state.md`).

* `append_spec`: `append` takes a fee `I.fee φ`, gives `xs ++ [v]`, or `error.OutOfMemory` and the
  same list, and gives the fee back. When the buffer is full, `ensureTotalCapacityPrecise` first
  asks the allocator to `remap` the buffer; if it cannot, it allocates a new buffer
  (`alignedAlloc`, for the fee taken), copies the items with a `@memcpy` and frees the old buffer
  (whose fee comes back). The `@memcpy` alias check reads the two buffers' addresses: two grants
  are disjoint, for every placement (`docs/address-placement.md`). An empty list's buffer is
  allocated for the list's unspent fee; nothing is copied or freed.
* `I.fits (4 * growTo (xs.length + 1)) 2`: the room the allocator's contract asks of a request
  of the grown capacity (`growCapacity`), at the items' alignment `2 ^ 2`. `growTo` is the
  translation's: Zig 0.15.2 grows a full list from its capacity, later versions from the new
  length (`growCapacity_step` gives 0.15.2's value to `fsym`).
* `append_cap_spec` (P06): the capacity `append` retains (`alistCap`: one grant of `4 * cap`
  bytes, none for `cap = 0`): the same with room, `growTo (xs.length + 1)` on a full list, the
  same list and buffer on `error.OutOfMemory`. `append_bounded`: every `append` keeps the
  capacity within `capBound n = n + n / 2 + 33` items on every outcome, so a list built from
  `.empty` by `append`s retains at most `4 * capBound n` bytes. `append_pos` and `append_zero`
  are their weakenings. The capacity is a count of the model's bytes, not native memory.

These are `CTriple`s (partial correctness, no panic): the contract `CAllocSpec` is one, so a
client of an arbitrary allocator gets no more. The generated code is walked by `fsym` with the
allocator calls (`remap_spec`, `alignedAlloc_spec`, `free_spec`) and the slice rules of
`ZigLean/Sep/Full/Slice.lean` as its rules.
-/

namespace Lists.Append

open Zig Zig.Full Zig.Full.FAssn Lists.Open Lists.Alloc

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

/-! ## The allocator calls of `ArrayListUnmanaged(u32)` -/

variable [Ext] (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (e : AllocEnv Tgt) (φ : Frac)

/-- What `remap` of a buffer `bs` of `u32` items at `old` to `n` items returns. -/
def remapped (old : Ptr) (bs : Array Byte) (n : BitVec 64) : Option Slice → FAssn
  | none => I.granted old 2 φ bs
  | some s => ⟪s.len = n ∧ 4 * n.toNat < 2 ^ 64⟫ ⋆ FAssn.ex fun bs' =>
      ⟪bs'.size = 4 * n.toNat ∧ keepsPrefix bs bs'⟫ ⋆ I.granted s.ptr 2 φ bs'

theorem remap_spec (s : Slice) (n : BitVec 64) (bs : Array Byte) (hlen : 4 * s.len.toNat = bs.size)
    (hs : 4 * s.len.toNat < 2 ^ 64) (h0 : 0 < s.len.toNat) (hn : 0 < n.toNat)
    (hfit : I.fits (4 * n.toNat) 2) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 2 φ bs ⋆ vtR vtp fns.toList))
      (mem_Allocator_remap__anon_fdce5ddbfdcf ⟨ctx, vtp⟩ s n)
      (fun r => I.own ⋆ (remapped I φ s.ptr bs n r ⋆ vtR vtp fns.toList)) := by
  unfold mem_Allocator_remap__anon_fdce5ddbfdcf
  fsym [CAllocSpec.remap h]

/-- What `alignedAlloc(u32, n)` returns. -/
def allocated (n : BitVec 64) : Except ErrName Slice → FAssn
  | .ok s => ⟪s.len = n ∧ 4 * n.toNat < 2 ^ 64⟫ ⋆ I.owned 2 φ s.ptr (Array.replicate (4 * n.toNat) .undef)
  | .error e => ⟪e = "OutOfMemory"⟫ ⋆ I.fee φ

theorem alignedAlloc_spec (n : BitVec 64) (hfit : I.fits (4 * n.toNat) 2)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList))
      (mem_Allocator_alignedAlloc__anon_0b20c0554625 ⟨ctx, vtp⟩ n)
      (fun r => I.own ⋆ (allocated I φ n r ⋆ vtR vtp fns.toList)) := by
  fsym [CAllocSpec.alloc h]

theorem free_spec (s : Slice) (bs : Array Byte) (hlen : 4 * s.len.toNat = bs.size)
    (hs : 4 * s.len.toNat < 2 ^ 64) (h0 : 0 < s.len.toNat)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted s.ptr 2 φ bs ⋆ vtR vtp fns.toList))
      (mem_Allocator_free__anon_10fd68fdc68d ⟨ctx, vtp⟩ s)
      (fun _ => I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) := by
  unfold mem_Allocator_free__anon_10fd68fdc68d
  -- the freed bytes: `@memset` to `undefined` of the bytes of the items (`sliceAsBytes` before 0.16.0)
  fsym [fun (s : Slice) ra (bs : Array Byte) (h2 : s.len.toNat = bs.size) (h3 : 0 < bs.size) =>
    CAllocSpec.free' h s 2 ra φ bs (by decide) h2 h3]

/-! ## The list -/

-- Zig 0.17.1's header has a third field, `pointer_stability` (a `debug.SafetyLock`, which only
-- that translation has); before 0.17.0 (`allocBytesWithAlignment`, renamed in 0.17.0) it has
-- `items` and `capacity` only.
when_defined debug_SafetyLock_assertUnlocked
/-- The list header's value: `items = ⟨ptr, len⟩`, `capacity = cap`, `pointer_stability`
unlocked. -/
abbrev hdrVal (ptr : Ptr) (len cap : BitVec 64) : array_list_Aligned_u32_null :=
  { items := ⟨ptr, len⟩, capacity := cap,
    pointer_stability := { state := debug_SafetyLock_State__enum_1.unlocked } }
end_when
when_defined mem_Allocator_allocBytesWithAlignment__anon_4247f1fc6279
/-- The list header's value: `items = ⟨ptr, len⟩`, `capacity = cap`. -/
abbrev hdrVal (ptr : Ptr) (len cap : BitVec 64) : array_list_Aligned_u32_null :=
  { items := ⟨ptr, len⟩, capacity := cap }
end_when

omit [Ext] in
/-- The address of `ptr`'s block is known (the items pointer of a list without a buffer). -/
def addrKnown (ptr : Ptr) : FAssn := FAssn.ex fun b => FAssn.ex fun A => ⟪ptr.block = some b⟫ ⋆ known b A

omit [Ext] in
/-- The buffer of a list with capacity `cap` holding `xs`: for `cap = 0` no bytes, the unspent
fee `φ` and the address of `ptr`'s block, else a grant of `I`'s allocator for the fee `φ` of
`4 * cap` bytes whose first items are `xs`. The header's `cap` determines which. -/
def buf (ptr : Ptr) (cap : BitVec 64) (xs : List (BitVec 32)) : FAssn :=
  if cap.toNat = 0 then addrKnown ptr ⋆ I.fee φ
  else FAssn.ex fun bs => ⟪bs.size = 4 * cap.toNat ∧ ItemsOk bs xs⟫ ⋆ I.granted ptr 2 φ bs

omit [Ext] in
/-- The list at `p` holds `xs`. -/
def alist (p : Ptr) (xs : List (BitVec 32)) : FAssn :=
  FAssn.ex fun ptr => FAssn.ex fun len : BitVec 64 => FAssn.ex fun cap : BitVec 64 =>
    ⟪len.toNat = xs.length ∧ xs.length ≤ cap.toNat ∧ 4 * cap.toNat < 2 ^ 64⟫ ⋆
    (up (pts p 8 (hdrVal ptr len cap)) ⋆ buf I φ ptr cap xs)

/-- What `ensureTotalCapacityPrecise` to `g` items gives: a granted buffer of `g` items that
keeps the items, or `error.OutOfMemory` and the header and the old buffer `old` as they were. -/
def ensured (p ptr : Ptr) (len cap g : BitVec 64) (xs : List (BitVec 32)) (old : FAssn) :
    Except ErrName Unit → FAssn
  | .ok _ => FAssn.ex fun ptr' => FAssn.ex fun bs' =>
      ⟪bs'.size = 4 * g.toNat ∧ 4 * g.toNat < 2 ^ 64 ∧ ItemsOk bs' xs⟫ ⋆
        (up (pts p 8 (hdrVal ptr' len g)) ⋆ I.granted ptr' 2 φ bs')
  | .error e => ⟪e = "OutOfMemory"⟫ ⋆ (up (pts p 8 (hdrVal ptr len cap)) ⋆ old)

/-- `ensureTotalCapacityPrecise` of a granted buffer to `g > cap` items: `remap`, else
`alignedAlloc`, `@memcpy` and `free`. -/
theorem precise_pos (p ptr : Ptr) (len cap g : BitVec 64) (xs : List (BitVec 32)) (bs : Array Byte)
    (hbs : bs.size = 4 * cap.toNat) (hc4 : 4 * cap.toNat < 2 ^ 64) (hcap : 0 < cap.toNat)
    (hxs : xs.length = len.toNat) (hit : ItemsOk bs xs)
    (hle : len.toNat ≤ cap.toNat) (hg : cap.toNat < g.toNat) (hfit : I.fits (4 * g.toNat) 2)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ ((up (pts p 8 (hdrVal ptr len cap)) ⋆ I.granted ptr 2 φ bs) ⋆
        vtR vtp fns.toList)))
      (array_list_Aligned_u32_null_ensureTotalCapacityPrecise p ⟨ctx, vtp⟩ g)
      (fun r => I.own ⋆ (I.fee φ ⋆ (ensured I φ p ptr len cap g xs (I.granted ptr 2 φ bs) r ⋆
        vtR vtp fns.toList))) := by
  unfold array_list_Aligned_u32_null_ensureTotalCapacityPrecise
  fsym [remap_spec ctx vtp fns I e φ (h := h), alignedAlloc_spec ctx vtp fns I e φ (h := h),
    free_spec ctx vtp fns I e φ (h := h)]
  all_goals first
    | exact ItemsOk.keep hit ‹keepsPrefix _ _› (by fsym_arith) (by fsym_arith)
    | exact ItemsOk.copy hit (by fsym_arith) (by fsym_arith) (by fsym_arith)

/-- `ensureTotalCapacityPrecise` of a list without a buffer to `g > 0` items: `alignedAlloc`, for
the list's unspent fee; nothing is copied or freed. -/
theorem precise_zero (p ptr : Ptr) (len cap g : BitVec 64) (xs : List (BitVec 32))
    (hcap : cap.toNat = 0) (hxs : xs.length = len.toNat)
    (hle : len.toNat ≤ cap.toNat) (hg : cap.toNat < g.toNat) (hfit : I.fits (4 * g.toNat) 2)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ ((up (pts p 8 (hdrVal ptr len cap)) ⋆ (addrKnown ptr ⋆ I.fee φ)) ⋆
        vtR vtp fns.toList)))
      (array_list_Aligned_u32_null_ensureTotalCapacityPrecise p ⟨ctx, vtp⟩ g)
      (fun r => I.own ⋆ (I.fee φ ⋆ (ensured I φ p ptr len cap g xs (addrKnown ptr ⋆ I.fee φ) r ⋆
        vtR vtp fns.toList))) := by
  unfold array_list_Aligned_u32_null_ensureTotalCapacityPrecise
  fsym [alignedAlloc_spec ctx vtp fns I e φ (h := h)]
  all_goals exact ItemsOk.of_length (by fsym_arith)

/-! ## `append` -/

/-- What `append` gives: the list with `v` at the end, or `error.OutOfMemory` and the list as it
was. -/
def appended (p : Ptr) (xs : List (BitVec 32)) (v : BitVec 32) : Except ErrName Unit → FAssn
  | .ok _ => alist I φ p (xs ++ [v])
  | .error e => ⟪e = "OutOfMemory"⟫ ⋆ alist I φ p xs

/-- Zig 0.15.2's `growCapacity(current, minimum)`: from `current`, `new +|= new / 2 + 32` until
`new ≥ minimum` (32: `init_capacity` of `u32` items). -/
def growFrom (c n : Nat) : Nat :=
  if n ≤ Min.min (c + (c / 2 + 32)) (2 ^ 64 - 1) ∨ 2 ^ 64 - 1 ≤ c + (c / 2 + 32) then
    Min.min (c + (c / 2 + 32)) (2 ^ 64 - 1)
  else growFrom (c + (c / 2 + 32)) n
termination_by 2 ^ 64 - c
decreasing_by omega

omit [Ext] in
/-- One round of `growFrom` reaches `n`. -/
theorem growFrom_one {c n : Nat} (h : n ≤ c + (c / 2 + 32)) :
    growFrom c n = Min.min (c + (c / 2 + 32)) (2 ^ 64 - 1) := by
  rw [growFrom, ite_eq_left (by omega)]

-- A list grows only when it is full: from `n - 1` items (and capacity) to `n`. `growTo n`: the
-- capacity `ensureTotalCapacity` then asks for, in the translation at hand. Zig 0.15.2 grows from
-- the capacity (`growFrom (n - 1) n`, one round), Zig 0.16.0 and later from the new length alone.
when_defined array_list_Aligned_u32_null_growCapacity.loop4
/-- The capacity a full list asks for when it grows to `n` items (Zig 0.15.2: `growFrom (n - 1) n`,
one round). -/
def growTo (n : Nat) : Nat := Min.min ((n - 1) + ((n - 1) / 2 + 32)) (2 ^ 64 - 1)
end_when
when_defined mem_absorbSentinel__anon_6f5b4b6f7cb0
/-- The capacity a full list asks for when it grows to `n` items (Zig 0.16.0 and later). -/
def growTo (n : Nat) : Nat := Min.min (n + (n / 2 + 32)) (2 ^ 64 - 1)
end_when

when_defined array_list_Aligned_u32_null_growCapacity.loop4
omit [Ext] in
theorem growStep_run (n new : BitVec 64) :
    (array_list_Aligned_u32_null_growCapacity.loop4 n).run ⟨new⟩ =
      pure (if n.toNat ≤ (Zig.addSat false new (new / 2#64 + 32#64)).toNat then
        .ret (Zig.addSat false new (new / 2#64 + 32#64)) else .rep4,
        ⟨Zig.addSat false new (new / 2#64 + 32#64)⟩) := by
  have hd : (new / 2#64).toNat = new.toNat / 2 := by simp [BitVec.toNat_udiv]
  have hno : ¬ (new / 2#64).uaddOverflow 32#64 = true := by
    simp only [BitVec.uaddOverflow, hd]; have := new.isLt; simp; omega
  simp [array_list_Aligned_u32_null_growCapacity.loop4, Zig.divTrunc, Zig.add, hno, Zig.ge, Zig.le]
  by_cases hle : n.toNat ≤ (Zig.addSat false new (new / 2#64 + 32#64)).toNat
  · have : n.ule (Zig.addSat false new (new / 2#64 + 32#64)) = true := by simpa [BitVec.ule] using hle
    simp [this, hle]
  · have : n.ule (Zig.addSat false new (new / 2#64 + 32#64)) = false := by simpa [BitVec.ule] using hle
    simp [this, hle]

omit [Ext] in
/-- Zig 0.15.2's `growCapacity` (a loop in pure code: no steps) returns `growFrom`. -/
theorem growCapacity_run (c n : BitVec 64) :
    array_list_Aligned_u32_null_growCapacity c n =
      pure (BitVec.ofNat 64 (growFrom c.toNat n.toNat)) := by
  have hn := n.isLt
  obtain ⟨⟨e, s⟩, hr, hpost⟩ := Zig.loop_spec (array_list_Aligned_u32_null_growCapacity.loop4 n)
    array_list_Aligned_u32_null_growCapacity.again4
    (fun s => growFrom s.new.toNat n.toNat = growFrom c.toNat n.toNat)
    (fun s => 2 ^ 64 - s.new.toNat)
    (fun r => r.1 = .ret (BitVec.ofNat 64 (growFrom c.toNat n.toNat)))
    (fun ⟨new⟩ hg => by
      have hs := new.isLt
      have hv : (Zig.addSat false new (new / 2#64 + 32#64)).toNat =
          Min.min (new.toNat + (new.toNat / 2 + 32)) (2 ^ 64 - 1) := by
        rw [addSat_false, BitVec.toNat_add, BitVec.toNat_udiv]; simp; omega
      refine ⟨_, _, growStep_run n new, ?_⟩
      simp only at hg
      rw [growFrom] at hg
      by_cases hle : n.toNat ≤ (Zig.addSat false new (new / 2#64 + 32#64)).toNat
      · simp only [hle, ↓reduceIte, array_list_Aligned_u32_null_growCapacity.again4,
          Bool.false_eq_true]
        rw [hv] at hle
        rw [ite_eq_left (Or.inl hle)] at hg
        rw [← hg]
        congr 1
        apply BitVec.eq_of_toNat_eq
        rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      · simp only [hle, ↓reduceIte, array_list_Aligned_u32_null_growCapacity.again4]
        rw [hv] at hle ⊢
        rw [ite_eq_right (by omega)] at hg
        refine ⟨?_, by omega⟩
        rw [← hg, show Min.min (new.toNat + (new.toNat / 2 + 32)) (2 ^ 64 - 1) =
          new.toNat + (new.toNat / 2 + 32) by omega])
    ({ (default : array_list_Aligned_u32_null_growCapacityLocals) with new := c }) rfl
  unfold array_list_Aligned_u32_null_growCapacity
  simp only [StateT.run'] at hr ⊢
  simp only at hpost
  subst hpost
  have e1 : ((modify fun _ => ({ new := c } : array_list_Aligned_u32_null_growCapacityLocals)) >>=
      fun _ => Zig.loop (array_list_Aligned_u32_null_growCapacity.loop4 n)
        array_list_Aligned_u32_null_growCapacity.again4) default = pure (_, s) := hr
  rw [e1]
  rfl

omit [Ext] in
/-- **Zig 0.15.2's `growCapacity` to a `minimum` that one round reaches** (every growth by up to
`current / 2 + 32` items, so every `append`): its value, a word `omega` reads. Where the facts do
not decide the premise, `fsym` splits on it. -/
@[fsym] theorem growCapacity_step {P : FAssn} (c n : BitVec 64)
    (h : n.toNat ≤ c.toNat + (c.toNat / 2 + 32)) :
    FTotalTriple P (StateT.lift (array_list_Aligned_u32_null_growCapacity c n) : MemM (BitVec 64))
      (fun g => ⟪g.toNat = Min.min (c.toNat + (c.toNat / 2 + 32)) (2 ^ 64 - 1)⟫ ⋆ P) := by
  rw [growCapacity_run, growFrom_one h]
  exact Auto.read_val (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
end_when

attribute [local fsym_arith] List.length_append List.length_singleton List.length_cons List.length_nil

/-! ## The capacity an `append` retains (P06) -/

omit [Ext] in
/-- The list at `p` holds `xs` in a buffer whose capacity `cap` satisfies `P`: `alist` with what
is known of its capacity, so of the bytes it retains (`4 * cap`, one grant, none for
`cap = 0`). -/
def alistWith (P : Nat → Prop) (p : Ptr) (xs : List (BitVec 32)) : FAssn :=
  FAssn.ex fun ptr => FAssn.ex fun len : BitVec 64 => FAssn.ex fun cap : BitVec 64 =>
    ⟪P cap.toNat ∧ len.toNat = xs.length ∧ xs.length ≤ cap.toNat ∧ 4 * cap.toNat < 2 ^ 64⟫ ⋆
    (up (pts p 8 (hdrVal ptr len cap)) ⋆ buf I φ ptr cap xs)

omit [Ext] in
/-- The list at `p` holds `xs` in a buffer of exactly `c` items. -/
abbrev alistCap (p : Ptr) (xs : List (BitVec 32)) (c : Nat) : FAssn :=
  alistWith I φ (· = c) p xs

omit [Ext] in
/-- What `append` to the list `xs` of capacity `c` gives, with the capacity it retains: with room
the same capacity, on a full list the translation's grown capacity `growTo (xs.length + 1)`;
`error.OutOfMemory` leaves the list and its capacity as they were. -/
def appendedCap (p : Ptr) (xs : List (BitVec 32)) (v : BitVec 32) (c : Nat) :
    Except ErrName Unit → FAssn
  | .ok _ => alistWith I φ (fun c' =>
      (xs.length < c ∧ c' = c) ∨ (c ≤ xs.length ∧ c' = growTo (xs.length + 1))) p (xs ++ [v])
  | .error e => ⟪e = "OutOfMemory"⟫ ⋆ alistCap I φ p xs c

omit [Ext] in
theorem alist_of_with {P : Nat → Prop} {p : Ptr} {xs : List (BitVec 32)} {r : Res}
    (h : alistWith I φ P p xs r) : alist I φ p xs r := by
  obtain ⟨ptr, len, cap, h⟩ := h
  obtain ⟨⟨-, h1⟩, h⟩ := sep_lift.mp h
  exact ⟨ptr, len, cap, sep_lift.mpr ⟨h1, h⟩⟩

omit [Ext] in
theorem cap_of_alist {p : Ptr} {xs : List (BitVec 32)} {r : Res} (h : alist I φ p xs r) :
    ∃ c, alistCap I φ p xs c r := by
  obtain ⟨ptr, len, cap, h⟩ := h
  obtain ⟨h1, h⟩ := sep_lift.mp h
  exact ⟨cap.toNat, ptr, len, cap, sep_lift.mpr ⟨⟨rfl, h1⟩, h⟩⟩

omit [Ext] in
theorem appended_of_cap {p : Ptr} {xs : List (BitVec 32)} {v : BitVec 32} {c : Nat} {r : Res} :
    ∀ {x : Except ErrName Unit}, appendedCap I φ p xs v c x r → appended I φ p xs v x r
  | .ok _, h => by simp only [appendedCap] at h; exact alist_of_with I φ h
  | .error _, h => by
    simp only [appendedCap] at h
    exact sep_mono_right (fun _ h => alist_of_with I φ h) h

attribute [local fsym_arith] growTo

/-- `append` to a list with a granted buffer, with the capacity it retains. -/
theorem append_pos_cap (p ptr : Ptr) (len cap : BitVec 64) (xs : List (BitVec 32))
    (v : BitVec 32) (hlen : len.toNat = xs.length) (hle : xs.length ≤ cap.toNat)
    (hc4 : 4 * cap.toNat < 2 ^ 64) (hcap : cap.toNat ≠ 0)
    (hfit : I.fits (4 * growTo (xs.length + 1)) 2)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ ((up (pts p 8 (hdrVal ptr len cap)) ⋆ buf I φ ptr cap xs) ⋆
        vtR vtp fns.toList)))
      (array_list_Aligned_u32_null_append p ⟨ctx, vtp⟩ v)
      (fun r => I.own ⋆ (I.fee φ ⋆ (appendedCap I φ p xs v cap.toNat r ⋆ vtR vtp fns.toList))) := by
  simp only [buf, hcap, ↓reduceIte]
  unfold array_list_Aligned_u32_null_append array_list_Aligned_u32_null_addOne
    array_list_Aligned_u32_null_ensureTotalCapacity
  fsym [precise_pos ctx vtp fns I e φ (h := h)]
  all_goals (apply ItemsOk.push v <;> first | assumption | fsym_arith)

/-- `append` to a list with a granted buffer. -/
theorem append_pos (p ptr : Ptr) (len cap : BitVec 64) (xs : List (BitVec 32))
    (v : BitVec 32) (hlen : len.toNat = xs.length) (hle : xs.length ≤ cap.toNat)
    (hc4 : 4 * cap.toNat < 2 ^ 64) (hcap : cap.toNat ≠ 0)
    (hfit : I.fits (4 * growTo (xs.length + 1)) 2)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ ((up (pts p 8 (hdrVal ptr len cap)) ⋆ buf I φ ptr cap xs) ⋆
        vtR vtp fns.toList)))
      (array_list_Aligned_u32_null_append p ⟨ctx, vtp⟩ v)
      (fun r => I.own ⋆ (I.fee φ ⋆ (appended I φ p xs v r ⋆ vtR vtp fns.toList))) :=
  (append_pos_cap ctx vtp fns I e φ p ptr len cap xs v hlen hle hc4 hcap hfit h).post
    fun _ _ h => sep_mono_right (fun _ h => sep_mono_right (fun _ h =>
      sep_mono_left (fun _ h => appended_of_cap I φ h) h) h) h

-- the store of `v` at item `0` of a new buffer (not a default rule, `Full/Region.lean`)
attribute [local fsym] FTotalTriple.regionStore0 in
/-- `append` to a list without a buffer, with the capacity it retains. -/
theorem append_zero_cap (p ptr : Ptr) (len cap : BitVec 64) (xs : List (BitVec 32))
    (v : BitVec 32) (hcap : cap.toNat = 0) (hlen : len.toNat = xs.length)
    (hle : xs.length ≤ cap.toNat) (hfit : I.fits (4 * growTo (xs.length + 1)) 2)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ ((up (pts p 8 (hdrVal ptr len cap)) ⋆ buf I φ ptr cap xs) ⋆
        vtR vtp fns.toList)))
      (array_list_Aligned_u32_null_append p ⟨ctx, vtp⟩ v)
      (fun r => I.own ⋆ (I.fee φ ⋆ (appendedCap I φ p xs v cap.toNat r ⋆ vtR vtp fns.toList))) := by
  simp only [buf, hcap, ↓reduceIte]
  unfold array_list_Aligned_u32_null_append array_list_Aligned_u32_null_addOne
    array_list_Aligned_u32_null_ensureTotalCapacity
  fsym [precise_zero ctx vtp fns I e φ (h := h)]
  all_goals first
    | exact ItemsOk.push v (ItemsOk.of_length (by fsym_arith)) (by fsym_arith) (by fsym_arith)
    | exact ItemsOk.of_length (by fsym_arith)

/-- `append` to a list without a buffer. -/
theorem append_zero (p ptr : Ptr) (len cap : BitVec 64) (xs : List (BitVec 32)) (v : BitVec 32)
    (hcap : cap.toNat = 0) (hlen : len.toNat = xs.length) (hle : xs.length ≤ cap.toNat)
    (hfit : I.fits (4 * growTo (xs.length + 1)) 2)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ ((up (pts p 8 (hdrVal ptr len cap)) ⋆ buf I φ ptr cap xs) ⋆
        vtR vtp fns.toList)))
      (array_list_Aligned_u32_null_append p ⟨ctx, vtp⟩ v)
      (fun r => I.own ⋆ (I.fee φ ⋆ (appended I φ p xs v r ⋆ vtR vtp fns.toList))) :=
  (append_zero_cap ctx vtp fns I e φ p ptr len cap xs v hcap hlen hle hfit h).post
    fun _ _ h => sep_mono_right (fun _ h => sep_mono_right (fun _ h =>
      sep_mono_left (fun _ h => appended_of_cap I φ h) h) h) h

/-- **`append`** takes a fee and gives `xs ++ [v]`, or `error.OutOfMemory` and the same list,
and the fee back, for every allocator that meets the contract and takes the request of the grown
capacity (`growTo`, in every translation). -/
theorem append_spec (p : Ptr) (xs : List (BitVec 32)) (v : BitVec 32)
    (hfit : I.fits (4 * growTo (xs.length + 1)) 2)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ (alist I φ p xs ⋆ vtR vtp fns.toList)))
      (array_list_Aligned_u32_null_append p ⟨ctx, vtp⟩ v)
      (fun r => I.own ⋆ (I.fee φ ⋆ (appended I φ p xs v r ⋆ vtR vtp fns.toList))) := by
  refine CTriple.pre (P := FAssn.ex fun ptr => FAssn.ex fun len : BitVec 64 =>
      FAssn.ex fun cap : BitVec 64 =>
      ⟪len.toNat = xs.length ∧ xs.length ≤ cap.toNat ∧ 4 * cap.toNat < 2 ^ 64⟫ ⋆
      (I.own ⋆ (I.fee φ ⋆ ((up (pts p 8 (hdrVal ptr len cap)) ⋆ buf I φ ptr cap xs) ⋆
        vtR vtp fns.toList))))
    (CTriple.ex fun ptr => CTriple.ex fun len => CTriple.ex fun cap =>
      CTriple.lift fun ⟨hlen, hle, hc4⟩ => ?_) fun _ h => ?_
  · by_cases hcap : cap.toNat = 0
    · exact append_zero ctx vtp fns I e φ p ptr len cap xs v hcap hlen hle hfit h
    · exact append_pos ctx vtp fns I e φ p ptr len cap xs v hlen hle hc4 hcap hfit h
  · obtain ⟨r₁, r₂, hd, rfl, h1, r₃, r₄, hd', rfl, h3, r₅, r₆, hd'', rfl, ⟨ptr, len, cap, h5⟩, h6⟩ := h
    obtain ⟨hf, h5⟩ := Full.sep_lift.mp h5
    exact ⟨ptr, len, cap, Full.sep_lift.mpr ⟨hf, r₁, _, hd, rfl, h1, r₃, _, hd', rfl, h3,
      r₅, r₆, hd'', rfl, h5, h6⟩⟩

/-- **`append` with the capacity it retains** (P06): from the list `xs` in a buffer of `c` items,
`xs ++ [v]` in a buffer of `c` items when there was room and of `growTo (xs.length + 1)` items
when the list was full, or `error.OutOfMemory` and the same list in the same buffer, nothing
else retained; the fee back on both outcomes. For every allocator that meets the contract. -/
theorem append_cap_spec (p : Ptr) (xs : List (BitVec 32)) (v : BitVec 32) (c : Nat)
    (hfit : I.fits (4 * growTo (xs.length + 1)) 2)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ (alistCap I φ p xs c ⋆ vtR vtp fns.toList)))
      (array_list_Aligned_u32_null_append p ⟨ctx, vtp⟩ v)
      (fun r => I.own ⋆ (I.fee φ ⋆ (appendedCap I φ p xs v c r ⋆ vtR vtp fns.toList))) := by
  refine CTriple.pre (P := FAssn.ex fun ptr => FAssn.ex fun len : BitVec 64 =>
      FAssn.ex fun cap : BitVec 64 =>
      ⟪cap.toNat = c ∧ len.toNat = xs.length ∧ xs.length ≤ cap.toNat ∧ 4 * cap.toNat < 2 ^ 64⟫ ⋆
      (I.own ⋆ (I.fee φ ⋆ ((up (pts p 8 (hdrVal ptr len cap)) ⋆ buf I φ ptr cap xs) ⋆
        vtR vtp fns.toList))))
    (CTriple.ex fun ptr => CTriple.ex fun len => CTriple.ex fun cap =>
      CTriple.lift fun ⟨hc, hlen, hle, hc4⟩ => ?_) fun _ h => ?_
  · subst hc
    by_cases hcap : cap.toNat = 0
    · exact append_zero_cap ctx vtp fns I e φ p ptr len cap xs v hcap hlen hle hfit h
    · exact append_pos_cap ctx vtp fns I e φ p ptr len cap xs v hlen hle hc4 hcap hfit h
  · obtain ⟨r₁, r₂, hd, rfl, h1, r₃, r₄, hd', rfl, h3, r₅, r₆, hd'', rfl, ⟨ptr, len, cap, h5⟩, h6⟩ := h
    obtain ⟨hf, h5⟩ := Full.sep_lift.mp h5
    exact ⟨ptr, len, cap, Full.sep_lift.mpr ⟨hf, r₁, _, hd, rfl, h1, r₃, _, hd', rfl, h3,
      r₅, r₆, hd'', rfl, h5, h6⟩⟩

/-! ## A bound on the retained capacity, kept by every `append` -/

omit [Ext] in
/-- A bound on the capacity of a list of `n` items built by `append`s: `n + n / 2 + 33` (a full
list grows by half its length and `init_capacity`, 32 `u32` items, in every translation). -/
def capBound (n : Nat) : Nat := n + n / 2 + 33

omit [Ext] in
/-- **A growth keeps the bound**: the capacity after an `append` to a list of `n` items whose
capacity `c` is within `capBound n` is within `capBound (n + 1)`. -/
theorem grown_le {c n c' : Nat} (hc : c ≤ capBound n)
    (hg : (n < c ∧ c' = c) ∨ (c ≤ n ∧ c' = growTo (n + 1))) : c' ≤ capBound (n + 1) := by
  unfold capBound at *
  unfold growTo at hg
  omega

omit [Ext] in
/-- The list at `p` holds `xs` in a buffer of at most `capBound xs.length` items: it retains one
grant of at most `4 * capBound xs.length` bytes (none for an empty buffer). `.empty` is one. -/
abbrev alistBounded (p : Ptr) (xs : List (BitVec 32)) : FAssn :=
  alistWith I φ (fun c => c ≤ capBound xs.length) p xs

omit [Ext] in
/-- What `append` gives to a list within the bound: the longer list within its bound, or
`error.OutOfMemory` and the same list. -/
def appendedBounded (p : Ptr) (xs : List (BitVec 32)) (v : BitVec 32) :
    Except ErrName Unit → FAssn
  | .ok _ => alistBounded I φ p (xs ++ [v])
  | .error e => ⟪e = "OutOfMemory"⟫ ⋆ alistBounded I φ p xs

omit [Ext] in
theorem alistWith_mono {P Q : Nat → Prop} (hpq : ∀ c, P c → Q c) {p : Ptr}
    {xs : List (BitVec 32)} {r : Res} (h : alistWith I φ P p xs r) : alistWith I φ Q p xs r := by
  obtain ⟨ptr, len, cap, h⟩ := h
  obtain ⟨⟨hp, h1⟩, h⟩ := sep_lift.mp h
  exact ⟨ptr, len, cap, sep_lift.mpr ⟨⟨hpq _ hp, h1⟩, h⟩⟩

omit [Ext] in
theorem bounded_of_cap {p : Ptr} {xs : List (BitVec 32)} {v : BitVec 32} {c : Nat}
    (hc : c ≤ capBound xs.length) {r : Res} :
    ∀ {x : Except ErrName Unit}, appendedCap I φ p xs v c x r → appendedBounded I φ p xs v x r
  | .ok _, h => by
    simp only [appendedCap] at h
    simp only [appendedBounded, alistBounded]
    exact alistWith_mono I φ (fun c' hg => by
      rw [List.length_append, List.length_singleton]; exact grown_le hc hg) h
  | .error _, h => by
    simp only [appendedCap, alistCap] at h
    simp only [appendedBounded, alistBounded]
    exact sep_mono_right (fun _ h => alistWith_mono I φ (fun c' hc' => hc' ▸ hc) h) h

/-- **Every `append` keeps the retained capacity within the bound** (P06): from a list of `xs`
whose capacity is at most `capBound xs.length` items, `append` gives `xs ++ [v]` with capacity at
most `capBound (xs.length + 1)`, or `error.OutOfMemory` and the same list; so a list built from
`.empty` by `append`s, on every outcome of each, retains at most `4 * capBound n` bytes for its
`n` items, for every allocator that meets the contract. -/
theorem append_bounded (p : Ptr) (xs : List (BitVec 32)) (v : BitVec 32)
    (hfit : I.fits (4 * growTo (xs.length + 1)) 2)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ (alistBounded I φ p xs ⋆ vtR vtp fns.toList)))
      (array_list_Aligned_u32_null_append p ⟨ctx, vtp⟩ v)
      (fun r => I.own ⋆ (I.fee φ ⋆ (appendedBounded I φ p xs v r ⋆ vtR vtp fns.toList))) := by
  refine CTriple.pre (P := FAssn.ex fun c => ⟪c ≤ capBound xs.length⟫ ⋆
      (I.own ⋆ (I.fee φ ⋆ (alistCap I φ p xs c ⋆ vtR vtp fns.toList))))
    (CTriple.ex fun c => CTriple.lift fun hc =>
      (append_cap_spec ctx vtp fns I e φ p xs v c hfit h).post fun _ _ h =>
        sep_mono_right (fun _ h => sep_mono_right (fun _ h =>
          sep_mono_left (fun _ h => bounded_of_cap I φ hc h) h) h) h) fun _ h => ?_
  obtain ⟨r₁, r₂, hd, rfl, h1, r₃, r₄, hd', rfl, h3, r₅, r₆, hd'', rfl, ⟨ptr, len, cap, h5⟩, h6⟩ := h
  obtain ⟨⟨hb, hf⟩, h5⟩ := Full.sep_lift.mp h5
  exact ⟨cap.toNat, Full.sep_lift.mpr ⟨hb, r₁, _, hd, rfl, h1, r₃, _, hd', rfl, h3, r₅, r₆, hd'',
    rfl, ⟨ptr, len, cap, Full.sep_lift.mpr ⟨⟨rfl, hf⟩, h5⟩⟩, h6⟩⟩

end Lists.Append
