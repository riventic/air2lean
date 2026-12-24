import ZigLean.EndianLemmas
import ZigLean.Sep.Fsym.AutoAll

/-!
# A stored value read and written at another element type

`*u32` as `*[4]u8` and the like: `fsym` finds the part's `EncField` among the registered views
(`@[fsym]` on an `EncField`, `ZigLean/Sep/Mem/EncViews.lean`) and splits an error union or an
optional into its payload's cell and the rest (`@[fsym_view]`, `TryPayload.lean`), joined again at the
return. Engine ledger row `typed-cell-other-elem`; the generated functions are in
`tests/roadmap/try-pointers/lifetimes` (`payloadBytes32`, `payloadHalves64`).
-/

namespace SepAuto.ByteViews

open Zig Zig.FAssn Zig.Auto

/-! ## A sub-word of an integer -/

/-- A `u8` store at byte 0 of a `u32` (`*u32` as `*[4]u8`). -/
theorem store_byte0 (q : Ptr) (x : BitVec 32) (y : BitVec 8) :
    FTotalTriple (up (pts q 4 x)) (Zig.store 1 q y)
      (fun _ => up (pts q 4 (x.extractLsb' 8 24 ++ y : BitVec 32))) := by
  fsym

/-- A `u8` load at byte 1 of a `u32`. -/
theorem load_byte1 (q : Ptr) (x : BitVec 32) :
    FTotalTriple (up (pts q 4 x)) (Zig.load (BitVec 8) 1 (q.add 1))
      (fun r => ⟪r = x.extractLsb' 8 8⟫ ⋆ up (pts q 4 x)) := by
  fsym

/-- One byte written, another one read: the read is of the old value. -/
theorem store1_load3 (q : Ptr) (x : BitVec 32) (y : BitVec 8) :
    FTotalTriple (up (pts q 4 x))
      (do Zig.store 1 (q.add 1) y; Zig.load (BitVec 8) 1 (q.add 3))
      (fun r => ⟪r = x.extractLsb' 24 8⟫ ⋆ up (pts q 4 (putBits x 8 y))) := by
  fsym

/-- The high half of a `u64` written and read back. -/
theorem store_load_high (q : Ptr) (x : BitVec 64) (y : BitVec 32) :
    FTotalTriple (up (pts q 8 x))
      (do Zig.store 4 (q.add 4) y; Zig.load (BitVec 32) 4 (q.add 4))
      (fun r => ⟪r = y⟫ ⋆ up (pts q 8 (y ++ x.extractLsb' 0 32 : BitVec 64))) := by
  fsym

/-- Through item pointers of the cast array, as generated code forms them (`usize` of 64 and of 32
bits). -/
theorem store_load_item_ptr (q : Ptr) (x : BitVec 32) (y : BitVec 8) :
    FTotalTriple (up (pts q 4 x))
      (do let p ← Zig.ptrProject q (·.elem 1 (1 : BitVec 64)); Zig.store 1 p y
          Zig.load (BitVec 8) 1 (q.elem 1 (3 : BitVec 64)))
      (fun r => ⟪r = x.extractLsb' 24 8⟫ ⋆ up (pts q 4 (putBits x 8 y))) := by
  fsym

theorem store_load_item_ptr32 (q : Ptr) (x : BitVec 64) (y : BitVec 32) :
    FTotalTriple (up (pts q 8 x))
      (do let p ← Zig.ptrProject q (·.elemOf 4 (0 : BitVec 32)); Zig.store 4 p y
          Zig.load (BitVec 32) 4 (q.elemOf 4 (1 : BitVec 32)))
      (fun r => ⟪r = x.extractLsb' 32 32⟫ ⋆ up (pts q 8 (putBits x 0 y))) := by
  fsym

/-- Any width of whole bytes and any place in it: the view itself, with its bounds. -/
theorem sub_word {n m o : Nat} (h8 : 8 ∣ n) (hm : 8 * intSize m = m) (ho : 8 * o + m ≤ n) :
    EncField (BitVec n) (BitVec m) o (fun x => x.extractLsb' (8 * o) m)
      (fun x y => putBits x (8 * o) y) :=
  .bitVec h8 hm ho

/-- A byte of an integer in a struct (the length of a slice). -/
theorem load_len_low (q : Ptr) (s : Slice) :
    FTotalTriple (up (pts q 8 s)) (Zig.load (BitVec 32) 4 (q.add 8))
      (fun r => ⟪r = s.len.extractLsb' 0 32⟫ ⋆ up (pts q 8 s)) := by
  fsym

/-! ## Arrays and floats -/

/-- A `u32` load from a `[4]u8`: the item of the lowest address is the lowest byte. -/
theorem load_word_of_bytes (q : Ptr) (v : Vector (BitVec 8) 4) :
    FTotalTriple (up (pts q 4 v)) (Zig.load (BitVec 32) 4 q)
      (fun r => ⟪r = (BitRep.vectorBits v).extractLsb' 0 32⟫ ⋆ up (pts q 4 v)) := by
  fsym

/-- The same through a cell of alignment 1. -/
theorem load_word_of_bytes1 (q : Ptr) (v : Vector (BitVec 8) 4) :
    FTotalTriple (up (pts q 1 v)) (Zig.load (BitVec 32) 1 q)
      (fun r => ⟪r = (BitRep.vectorBits v).extractLsb' 0 32⟫ ⋆ up (pts q 1 v)) := by
  fsym

/-- The bits of an array's items, on a concrete array. -/
example : BitRep.vectorBits (#v[1, 2, 3, 4] : Vector (BitVec 8) 4) = 0x04030201 := by
  decide +kernel

/-- An item of an array by its address, and a byte of an item. -/
theorem load_item (q : Ptr) (v : Vector (BitVec 32) 3) :
    FTotalTriple (up (pts q 4 v)) (Zig.load (BitVec 32) 4 (q.add 4))
      (fun r => ⟪r = v[1]⟫ ⋆ up (pts q 4 v)) := by
  fsym

theorem load_item_byte (q : Ptr) (v : Vector (BitVec 32) 3) :
    FTotalTriple (up (pts q 4 v)) (Zig.load (BitVec 8) 1 (q.add 6))
      (fun r => ⟪r = v[1].extractLsb' 16 8⟫ ⋆ up (pts q 4 v)) := by
  fsym

theorem store_item (q : Ptr) (v : Vector (BitVec 32) 3) (y : BitVec 32) :
    FTotalTriple (up (pts q 4 v)) (Zig.store 4 (q.add 8) y)
      (fun _ => up (pts q 4 (v.set 2 y))) := by
  fsym

/-- The bits of a float. -/
theorem load_float_bits (q : Ptr) (x : Float .f32) :
    FTotalTriple (up (pts q 4 x)) (Zig.load (BitVec 32) 4 q)
      (fun r => ⟪r = x.bits.extractLsb' 0 32⟫ ⋆ up (pts q 4 x)) := by
  fsym

/-! ## The payload of an error union or an optional -/

/-- A `u8` load at the payload of an owned `anyerror!u32` that holds `.ok x`. -/
theorem load_payload_byte (q : Ptr) (x : BitVec 32) :
    FTotalTriple (up (pts q 4 (Except.ok x : Except ErrName (BitVec 32))))
      (Zig.load (BitVec 8) 1 (errPayloadPtr (BitVec 32) q))
      (fun r => ⟪r = x.extractLsb' 0 8⟫ ⋆ up (pts q 4 (Except.ok x : Except ErrName (BitVec 32)))) := by
  fsym

/-- A `u8` store at the payload of an owned `?u32`. -/
theorem store_optional_byte (q : Ptr) (x : BitVec 32) (y : BitVec 8) :
    FTotalTriple (up (pts q 4 (some x))) (Zig.store 1 (q.add 2) y)
      (fun _ => up (pts q 4 (some (putBits x 16 y)))) := by
  fsym

/-- A function that owns a plain `*u32`, called on the payload of a union. -/
theorem call_on_payload (q : Ptr) (x : BitVec 32) (f : Ptr → MemM Unit)
    (hf : ∀ p (v : BitVec 32), FTotalTriple (up (pts p 4 v)) (f p) (fun _ => up (pts p 4 (v + 1)))) :
    FTotalTriple (up (pts q 4 (Except.ok x : Except ErrName (BitVec 32))))
      (f (errPayloadPtr (BitVec 32) q))
      (fun _ => up (pts q 4 (Except.ok (x + 1) : Except ErrName (BitVec 32)))) := by
  fsym [hf]

/-- The error code's bits under `--error-limit 100000`. -/
abbrev WideBits : Nat := 17

/-- The payload under another error width (`pts⟨bits⟩`), a byte stored and another one read. The
load's rules for a region's items (`regionLoadItemOf`) ask that the item is there, which nothing
decides: the walk views the payload as a cell of its own before it splits on that. -/
theorem width_payload_bytes (q : Ptr) (x : BitVec 32) (y : BitVec 8) :
    FTotalTriple (up (pts⟨WideBits⟩ q 4 (Except.ok x : Except ErrName (BitVec 32))))
      (do let _ ← Zig.store 1 ((errPayloadPtrW 17 (BitVec 32) q).elem 1 (1 : BitVec 64)) y
          Zig.load (BitVec 8) 1 ((errPayloadPtrW 17 (BitVec 32) q).elem 1 (3 : BitVec 64)))
      (fun r => ⟪r = x.extractLsb' 24 8⟫ ⋆ up (pts⟨WideBits⟩ q 4
        (Except.ok (x.extractLsb' 16 16 ++ y ++ x.extractLsb' 0 8) : Except ErrName (BitVec 32)))) := by
  fsym

/-! ## A caller's definition of the value (ledger #value-eq-user-def) -/

/-- `f` of the payload; an error stays. -/
def onPayload {α β : Type} (f : α → β) : Except ErrName α → Except ErrName β
  | .ok x => .ok (f x)
  | .error e => .error e

/-- The two values are equal by arithmetic under `.ok`. -/
theorem pure_on_payload (p : Ptr) (x : BitVec 32) (y : BitVec 8) :
    FTotalTriple (up (pts p 4 x))
      (pure (.ok ((putBits x 8 y).extractLsb' 24 8)) : MemM (Except ErrName (BitVec 8)))
      (fun r => ⟪r = onPayload (·.extractLsb' 24 8) (.ok x)⟫ ⋆ up (pts p 4 x)) := by
  fsym

/-- The definition on the left, applied twice. -/
example (x : BitVec 32) (y : BitVec 8) (r : Except ErrName (BitVec 8))
    (h : r = .ok ((putBits x 8 y).extractLsb' 24 8)) (P : FAssn) :
    FTotalTriple P (pure r : MemM (Except ErrName (BitVec 8)))
      (fun r => ⟪onPayload (·.extractLsb' 0 8) (onPayload (·.extractLsb' 24 8) (.ok x)) = r⟫ ⋆ P) := by
  subst h; fsym

/-- An append whose width is the literal `32` once the store's value is a beta step away. -/
theorem store_append_payload (q : Ptr) (x : BitVec 32) (y : BitVec 8) :
    FTotalTriple (up (pts q 4 (Except.ok x : Except ErrName (BitVec 32))))
      (Zig.store 1 ((errPayloadPtr (BitVec 32) q).add 1) y)
      (fun _ => up (pts q 4 (onPayload
        (fun v => (v.extractLsb' 16 16 ++ y ++ v.extractLsb' 0 8 : BitVec 32)) (.ok x)))) := by
  fsym

/-- Another byte, and another constructor. -/
example (p : Ptr) (x : BitVec 32) (y : BitVec 8) : True := by
  fail_if_success
    have : FTotalTriple (up (pts p 4 x))
        (pure (.ok ((putBits x 8 y).extractLsb' 8 8)) : MemM (Except ErrName (BitVec 8)))
        (fun r => ⟪r = onPayload (·.extractLsb' 8 8) (.ok x)⟫ ⋆ up (pts p 4 x)) := by
      fsym
      done
  fail_if_success
    have : FTotalTriple (up (pts p 4 x))
        (pure (.error "Bad") : MemM (Except ErrName (BitVec 8)))
        (fun r => ⟪r = onPayload (·.extractLsb' 8 8) (.ok x)⟫ ⋆ up (pts p 4 x)) := by
      fsym
      done
  trivial

/-! ## Rejected accesses

Each goal has the right shape and `fsym` leaves it: there is no view, or the view's value is
another one. -/

/-- A part that is not inside the cell: a `u64` of a `u32`, a `u16` at the last byte. -/
example (q : Ptr) (x : BitVec 32) : True := by
  fail_if_success
    have : FTotalTriple (up (pts q 8 x)) (Zig.load (BitVec 64) 1 q) (fun _ => up (pts q 8 x)) := by
      fsym
      done
  trivial

example (q : Ptr) (x : BitVec 32) : True := by
  fail_if_success
    have : FTotalTriple (up (pts q 4 x)) (Zig.load (BitVec 16) 1 (q.add 3))
        (fun _ => up (pts q 4 x)) := by
      fsym
      done
  trivial

/-- A place that the cell's alignment does not give: a 2-aligned `u16` at byte 1. -/
example (q : Ptr) (x : BitVec 32) : True := by
  fail_if_success
    have : FTotalTriple (up (pts q 4 x)) (Zig.load (BitVec 16) 2 (q.add 1))
        (fun _ => up (pts q 4 x)) := by
      fsym
      done
  trivial

/-- A cell less aligned than the access. -/
example (q : Ptr) (x : BitVec 32) (y : BitVec 16) : True := by
  fail_if_success
    have : FTotalTriple (up (pts q 1 x)) (Zig.store 2 q y) (fun _ => up (pts q 1 (putBits x 0 y))) := by
      fsym
      done
  trivial

/-- The wrong byte. -/
example (q : Ptr) (x : BitVec 32) : True := by
  fail_if_success
    have : FTotalTriple (up (pts q 4 x)) (Zig.load (BitVec 8) 1 (q.add 1))
        (fun r => ⟪r = x.extractLsb' 0 8⟫ ⋆ up (pts q 4 x)) := by
      fsym
      done
  trivial

/-- A type with invalid byte patterns: a `bool` read from a `u32`. -/
example (q : Ptr) (x : BitVec 32) : True := by
  fail_if_success
    have : FTotalTriple (up (pts q 4 x)) (Zig.load Bool 1 q) (fun _ => up (pts q 4 x)) := by
      fsym
      done
  trivial

/-- A pointer's bytes are not data. -/
example (q p : Ptr) : True := by
  fail_if_success
    have : FTotalTriple (up (pts q 8 p)) (Zig.load (BitVec 64) 8 q) (fun _ => up (pts q 8 p)) := by
      fsym
      done
  trivial

/-- A part with padding: a `u24` stored into a `u32` leaves byte 3 undefined. -/
example (q : Ptr) (x : BitVec 32) (y : BitVec 24) : True := by
  fail_if_success
    have : FTotalTriple (up (pts q 4 x)) (Zig.store 4 q y) (fun _ => up (pts q 4 (putBits x 0 y))) := by
      fsym
      done
  trivial

/-- The payload of a union that holds an error. -/
example (q : Ptr) (e : ErrName) : True := by
  fail_if_success
    have : FTotalTriple (up (pts q 4 (Except.error e : Except ErrName (BitVec 32))))
        (Zig.load (BitVec 8) 1 (errPayloadPtr (BitVec 32) q))
        (fun _ => up (pts q 4 (Except.error e : Except ErrName (BitVec 32)))) := by
      fsym
      done
  trivial

/-! ## Big-endian -/

section BigEndian

open scoped Zig.BigEndian

/-- On a big-endian target byte 0 of a `u32` is its most significant one. -/
theorem big_load_byte0 (q : Ptr) (x : BitVec 32) :
    FTotalTriple (up (pts q 4 x)) (Zig.load (BitVec 8) 1 q)
      (fun r => ⟪r = x.extractLsb' 24 8⟫ ⋆ up (pts q 4 x)) := by
  fsym

theorem big_store_byte3 (q : Ptr) (x : BitVec 32) (y : BitVec 8) :
    FTotalTriple (up (pts q 4 x)) (Zig.store 1 (q.add 3) y)
      (fun _ => up (pts q 4 (x.extractLsb' 8 24 ++ y : BitVec 32))) := by
  fsym

/-- The little-endian value is refused there. -/
example (q : Ptr) (x : BitVec 32) : True := by
  fail_if_success
    have : FTotalTriple (up (pts q 4 x)) (Zig.load (BitVec 8) 1 q)
        (fun r => ⟪r = x.extractLsb' 0 8⟫ ⋆ up (pts q 4 x)) := by
      fsym
      done
  trivial

end BigEndian

end SepAuto.ByteViews
