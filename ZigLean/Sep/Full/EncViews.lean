import ZigLean.Sep.Full.AutoRules
import ZigLean.ReprCast

/-!
# Representation views of typed values (`EncField` beyond a struct's fields)

An access at another element type under a typed cell (engine ledger row `typed-cell-other-elem`)
reads or writes a part of the stored value's bytes as a value of its own type. The field rules
(`FTotalTriple.encField_load`/`_store`, `Typed.lean`) take that part's `EncField`. Here are the
views that hold for a whole family, each proved once:

* **Array items**: `EncField.vectorElem`, item `i` of a `[n]T` (`Vector α n`) for every item type
  `α` with any encoding, every length `n` and every `i < n`. With `EncField.comp`, an item of an
  array inside a struct or an array.

What has no view, and why (fail closed): **a sub-word of an integer** (a `u8` at byte `o` of a
`u32`, a `u32` read from a `[4]u8`). A `Byte.part m x` with `m ≥ 8` is a value of the type `Byte`
(the constructor's comment says `0 < m < 8`, but nothing enforces it), and `byteBits` reads such a
byte only where the integer has at most `m` bits left from it (`n - 8 * i ≤ m`), so the same byte
reads at one position of an integer and not at another. `not_encField_bitVec16_byte0` is the
kernel-checked counterexample: `#[.part 8 1]` decodes as a `u8`, written at byte 0 of a `u16` that
decodes, the `u16` does not decode. So `EncField (BitVec 16) (BitVec 8) 0 get set` is false for
every `get` and `set`; only the most significant sub-word (where both integers have the same bits
left at every byte) is exact. The integer views need the decoding of a byte to be the same at
every position of a whole byte; the ledger row records that as the obstruction.
-/

namespace Zig.Full

/-- A `mapM` into `Result` that succeeds gives each item's value. -/
theorem list_mapM_eq_pure {α β : Type} {f : α → Result β} :
    ∀ {l : List α} {ys : List β}, l.mapM f = pure ys →
      ys.length = l.length ∧ ∀ k (hk : k < l.length) (hk' : k < ys.length), f l[k] = pure ys[k]
  | [], ys, h => by
    rw [List.mapM_nil] at h
    obtain rfl := (Auto.result_pure_inj h).symm
    simp
  | x :: t, ys, h => by
    rw [List.mapM_cons] at h
    obtain ⟨y, hy, h⟩ := result_bind_eq_pure h
    obtain ⟨ys', hys', h⟩ := result_bind_eq_pure h
    obtain rfl := Auto.result_pure_inj h
    obtain ⟨hl, hk⟩ := list_mapM_eq_pure hys'
    refine ⟨by simp [hl], fun k h1 h2 => ?_⟩
    cases k with
    | zero => simpa using hy
    | succ k => simpa using hk k (by simpa using h1) (by simpa using h2)

/-- The items of a `[n]T` that decodes: item `i`'s bytes decode to item `i`. -/
theorem vector_decode_item {α : Type} [Enc α] {n : Nat} {bs : Array Byte} {v : Vector α n}
    (h : (Enc.decode bs : Result (Vector α n)) = pure v) {i : Nat} (hi : i < n) :
    (Enc.decode (bs.extract (i * Enc.size α) (i * Enc.size α + Enc.size α)) : Result α) =
      pure v[i] := by
  change ((Array.range n).mapM (fun i =>
      (Enc.decode (bs.extract (i * Enc.size α) ((i + 1) * Enc.size α)) : Result α)) >>= fun xs =>
      if h : xs.size = n then pure ⟨xs, h⟩ else (throw .unspecified : Result (Vector α n))) =
    pure v at h
  obtain ⟨xs, hxs, h⟩ := result_bind_eq_pure h
  split at h
  · next hs =>
    obtain rfl := Auto.result_pure_inj h
    rw [Array.mapM_eq_mapM_toList, map_eq_pure_bind] at hxs
    obtain ⟨l, hl, e⟩ := result_bind_eq_pure hxs
    obtain rfl := Auto.result_pure_inj e
    obtain ⟨hlen, hk⟩ := list_mapM_eq_pure hl
    have := hk i (by simpa using hi) (by rw [hlen]; simpa using hi)
    simpa [Nat.succ_mul] using this
  · exact nomatch h

/-- **Item `i` of an array** (`[n]T`, any item type, any encoding of it): its bytes are those of
item `i` (`i * Enc.size α` on), and bytes written there that decode to `x` make the array
`v.set i x`. -/
theorem EncField.vectorElem {α : Type} [Enc α] {n i : Nat} (hi : i < n) :
    EncField (Vector α n) α (i * Enc.size α) (fun v => v[i]) (fun v x => v.set i x) where
  fit := by
    show i * Enc.size α + Enc.size α ≤ n * Enc.size α
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
  get_dec _ hd := vector_decode_item hd hi
  set_dec {bs cs s v} hs hd hc hv := by
    have hs : bs.size = n * Enc.size α := hs
    have hle : ∀ j, j < n → j * Enc.size α + Enc.size α ≤ bs.size := fun j hj => by
      rw [hs, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
    have hfit : i * Enc.size α + cs.size ≤ bs.size := hc ▸ hle i hi
    haveI : Inhabited α := ⟨v⟩
    have hm : (Array.range n).mapM (fun j => (Enc.decode ((writeBytes bs (i * Enc.size α) cs).extract
        (j * Enc.size α) ((j + 1) * Enc.size α)) : Result α)) = pure (s.set i v).toArray := by
      have hv' : ((List.range n).map fun j => (s.set i v).toArray[j]!).toArray =
          (s.set i v).toArray := by
        apply Array.ext
        · simp
        · intro j h1 _
          have : j < n := by simpa using h1
          simp [this]
      rw [Array.mapM_eq_mapM_toList, list_mapM_pure_of (g := fun j => (s.set i v).toArray[j]!)]
      · simp only [Array.toList_range, map_pure, hv']
      · intro j hj
        have hj : j < n := by simpa using hj
        rw [Nat.succ_mul]
        have hg : (s.set i v).toArray[j]! = (s.set i v)[j] := by
          rw [getElem!_pos _ _ (by simp [hj])]; rfl
        rw [hg]
        by_cases hij : j = i
        · subst hij
          have e := extract_writeBytes bs (j * Enc.size α) cs hfit
          rw [hc] at e
          rw [e, hv, Vector.getElem_set_self]
        · have hd' : i * Enc.size α + cs.size ≤ j * Enc.size α ∨
              j * Enc.size α + Enc.size α ≤ i * Enc.size α := by
            rw [hc]
            rcases Nat.lt_or_gt_of_ne hij with h | h
            · right; rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h
            · left; rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h
          rw [extract_writeBytes_disjoint bs _ cs _ _ hfit (hle j hj) hd',
            vector_decode_item hd hj, Vector.getElem_set_ne _ _ (Ne.symm hij)]
    show ((Array.range n).mapM _ >>= fun xs =>
      if h : xs.size = n then pure ⟨xs, h⟩ else (throw .unspecified : Result (Vector α n))) = _
    rw [hm]
    simp [bind, ExceptT.bind, pure, ExceptT.pure, ExceptT.mk, ExceptT.bindCont]
    rfl

/-- **No byte view of an integer below its most significant byte**: `#[.part 8 1]` decodes as
the `u8` 1, but written at byte 0 of the `u16` 0 the bytes do not decode, so the `u8` at byte 0 of
a `u16` is no `EncField` (for any `get` and `set`). See the module comment. -/
theorem not_encField_bitVec16_byte0 {get : BitVec 16 → BitVec 8}
    {set : BitVec 16 → BitVec 8 → BitVec 16} : ¬ EncField (BitVec 16) (BitVec 8) 0 get set := by
  intro h
  have := h.set_dec (bs := #[.int 0, .int 0]) (cs := #[.part 8 1]) (s := 0) (v := 1) rfl
    rfl rfl rfl
  have w : writeBytes (#[.int 0, .int 0] : Array Byte) 0 #[.part 8 1] = #[.part 8 1, .int 0] := by
    decide +kernel
  have e : (Enc.decode (#[.part 8 1, .int 0] : Array Byte) : Result (BitVec 16)) =
      throw .unspecified := rfl
  rw [w, e] at this
  exact nomatch this

/-- **No integer view of a byte array**: `#[.part 8 1, 0, 0, 0]` decodes as a `[4]u8` but not as
a `u32`, so a `u32` at byte 0 of a `[4]u8` is no `EncField` (for any `get` and `set`), and a
`u32` load from a `[4]u8` cell can fail. See the module comment. -/
theorem not_encField_bytes4_bitVec32 {get : Vector (BitVec 8) 4 → BitVec 32}
    {set : Vector (BitVec 8) 4 → BitVec 32 → Vector (BitVec 8) 4} :
    ¬ EncField (Vector (BitVec 8) 4) (BitVec 32) 0 get set := by
  intro h
  have := h.get_dec (bs := #[.part 8 1, .int 0, .int 0, .int 0]) (s := #v[1, 0, 0, 0]) rfl
    (ExceptT.ext (by decide +kernel))
  have e : (Enc.decode (#[.part 8 1, .int 0, .int 0, .int 0] : Array Byte) : Result (BitVec 32)) =
      throw .unspecified := rfl
  rw [show Enc.size (BitVec 32) = 4 from rfl, show 0 + 4 = 4 from rfl,
    show (#[.part 8 1, .int 0, .int 0, .int 0] : Array Byte).extract 0 4 =
      #[.part 8 1, .int 0, .int 0, .int 0] from rfl, e] at this
  exact nomatch this

end Zig.Full
