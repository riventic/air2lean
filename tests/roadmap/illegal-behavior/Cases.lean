import Gen

/-! The generated functions of `ib.zig` (`Gen.lean`) on the input classes of `native.zig`: each
row is illegal behaviour, and the model gives `.illegal` (or, for a NaN `@divExact` quotient
under safety, the safety check's `.panic`). A legal control row per function returns a value.
`check.sh` runs this file on the retained translation and on each mutant of `mutations.py`; a
failing row raises `illegal-behavior case …`. -/

open Zig IllegalBehavior

namespace IllegalCases

def errOf {α : Type} (r : Result α) : Option Error :=
  match r.run with
  | some (.error e) => some e
  | _ => none

def memErr {α : Type} (x : MemM α) : Option Error := errOf ((x.run (mem0 .fresh)).map Prod.fst)

def f64 (bits : Nat) : F64 := Zig.Float.ofBits (BitVec.ofNat 64 bits)
def one : F64 := f64 0x3FF0000000000000
def two : F64 := f64 0x4000000000000000
def three : F64 := f64 0x4008000000000000
def six : F64 := f64 0x4018000000000000
def tiny : F64 := f64 1
def zero : F64 := f64 0
def nan : F64 := f64 0x7FF8000000000000

def check (name : String) (got : Option Error) (want : Option Error) : IO Unit :=
  unless got == want do
    throw (IO.userError s!"illegal-behavior case {name}: got {repr got}, want {repr want}")

def vec2 (a b : F64) : Vec F64 2 := ⟨#v[a, b]⟩

/-- A heap buffer of `n` bytes `0, 1, …`, as a slice. -/
def buffer (n : Nat) : MemM Slice := do
  let p ← alloc .heap n 1
  for i in [0:n] do store 1 (p.add i) (BitVec.ofNat 8 i)
  pure ⟨p, BitVec.ofNat 64 n⟩

def cases : IO Unit := do
  check "divExactSafe 6/3" (errOf (divExactSafe six three)) none
  check "divExactSafe tiny/1" (errOf (divExactSafe tiny one)) (some .illegal)
  check "divExactSafe 3/2" (errOf (divExactSafe three two)) (some .illegal)
  check "divExactSafe 1/0" (errOf (divExactSafe one zero)) (some .illegal)
  check "divExactSafe 0/0 (safety check)" (errOf (divExactSafe zero zero)) (some .panic)
  check "divExactUnsafe 6/3" (errOf (divExactUnsafe six three)) none
  check "divExactUnsafe tiny/1" (errOf (divExactUnsafe tiny one)) (some .illegal)
  check "divExactUnsafe 3/2" (errOf (divExactUnsafe three two)) (some .illegal)
  check "divExactUnsafe 0/0" (errOf (divExactUnsafe zero zero)) (some .illegal)
  check "divExactLanes" (errOf (divExactLanes (vec2 tiny three) (vec2 one two))) (some .illegal)
  check "divExactLanes exact" (errOf (divExactLanes (vec2 six six) (vec2 three two))) none
  check "divExactIntUnsafe 7/2" (errOf (divExactIntUnsafe 7 2)) (some .illegal)
  check "divExactIntUnsafe 6/2" (errOf (divExactIntUnsafe 6 2)) none
  check "shlExactUnsafe 0x80000000<<1" (errOf (shlExactUnsafe 0x80000000 1)) (some .illegal)
  check "shlExactUnsafe 1<<31" (errOf (shlExactUnsafe 1 31)) none
  -- Sema's `shrOverflow` check comes after the op, and ReleaseSafe deletes it (row 13).
  check "shrExactSafe 3>>1" (errOf (shrExactSafe 3 1)) (some .illegal)
  check "shrExactSafe 4>>1" (errOf (shrExactSafe 4 1)) none
  check "shrExactUnsafe 3>>1" (errOf (shrExactUnsafe 3 1)) (some .illegal)
  check "shrExactUnsafe 4>>1" (errOf (shrExactUnsafe 4 1)) none
  check "shl24Unsafe 1<<24" (errOf (shl24Unsafe 1 24)) (some .illegal)
  check "shl24Unsafe 1<<23" (errOf (shl24Unsafe 1 23)) none
  check "shr24Unsafe 0x800000>>31" (errOf (shr24Unsafe 0x800000 31)) (some .illegal)
  check "toIntSafe nan" (errOf (toIntSafe nan)) (some .illegal)
  check "toIntUnsafe nan" (errOf (toIntUnsafe nan)) (some .illegal)
  check "toIntUnsafe 2^31" (errOf (toIntUnsafe (f64 0x41E0000000000000))) (some .illegal)
  check "toIntUnsafe 6" (errOf (toIntUnsafe six)) none
  check "copyOverlapUnsafe 4" (memErr (do let s ← buffer 8; copyOverlapUnsafe s.ptr 4)) (some .illegal)
  check "copyLenUnsafe 4/5"
    (memErr (do let d ← buffer 4; let s ← buffer 5; copyLenUnsafe d s)) (some .illegal)
  check "copyLenUnsafe 4/4"
    (memErr (do let d ← buffer 4; let s ← buffer 4; copyLenUnsafe d s)) none
  let item (i : Nat) : MemM (BitVec 32) := do
    let items ← alloc .heap 16 4
    for k in [0:4] do store 4 (items.elem 4 (BitVec.ofNat 64 k)) (BitVec.ofNat 32 k)
    let sl ← alloc .heap 16 8
    store 8 sl (⟨items, 2⟩ : Slice)
    itemUnsafe sl (BitVec.ofNat 64 i)
  check "itemUnsafe past length, inside block" (memErr (item 3)) (some .illegal)
  check "itemUnsafe in range" (memErr (item 1)) none
  -- Forming `&s[i]` / `&p[i]` past the length is illegal with no access through it; the
  -- sentinel item at the length is an item (`[:0]T`, `*[n:0]T`).
  let block (n : Nat) : MemM Ptr := do
    let items ← alloc .heap (4 * n) 4
    for k in [0:n] do store 4 (items.elem 4 (BitVec.ofNat 64 k)) (BitVec.ofNat 32 k)
    pure items
  let itemPtr (i : Nat) : MemM Ptr := do
    itemPtrUnsafe ⟨← block 4, 2⟩ (BitVec.ofNat 64 i)
  check "itemPtrUnsafe &s[len], inside block" (memErr (itemPtr 2)) (some .illegal)
  check "itemPtrUnsafe &s[len + 1], inside block" (memErr (itemPtr 3)) (some .illegal)
  check "itemPtrUnsafe in range" (memErr (itemPtr 1)) none
  let sentinelPtr (i : Nat) : MemM Ptr := do
    let s ← buffer 8
    sentinelItemPtr ⟨s.ptr, 3⟩ (BitVec.ofNat 64 i)
  check "sentinelItemPtr &s[len] (the sentinel)" (memErr (sentinelPtr 3)) none
  check "sentinelItemPtr &s[len + 1], inside block" (memErr (sentinelPtr 4)) (some .illegal)
  check "arrayItemPtr &a[4] of [4]u32, inside block"
    (memErr (do let a ← block 8; arrayItemPtr a 4)) (some .illegal)
  check "arrayItemPtr &a[3]" (memErr (do let a ← block 8; arrayItemPtr a 3)) none
  check "arrayItem a[4] of [4]u32, inside block"
    (memErr (do let a ← block 8; arrayItem a 4)) (some .illegal)
  check "arrayItem a[3]" (memErr (do let a ← block 8; arrayItem a 3)) none
  check "sentinelArrayItem a[3] of [3:0]u8 (the sentinel)"
    (memErr (do let s ← buffer 8; sentinelArrayItem s.ptr 3)) none
  check "sentinelArrayItem a[4], inside block"
    (memErr (do let s ← buffer 8; sentinelArrayItem s.ptr 4)) (some .illegal)
  -- A many-item pointer has no length: only the allocation bounds it (MM-3).
  check "manyItemPtr &p[5], inside block" (memErr (do let a ← block 8; manyItemPtr a 5)) none
  check "manyItemPtr &p[9], past block" (memErr (do let a ← block 8; manyItemPtr a 9)) (some .illegal)
  -- Slicing past the end; a start after the end overflows the plain (unchecked) length
  -- subtraction first: `.illegal` (row 4).
  let words (n : Nat) : MemM Ptr := do
    let items ← alloc .heap (4 * n) 4
    for k in [0:n] do store 4 (items.elem 4 (BitVec.ofNat 64 k)) (BitVec.ofNat 32 k)
    pure items
  let sliceOf (len : Nat) (cap : Nat) : MemM Ptr := do
    let items ← words cap
    let sl ← alloc .heap 16 8
    store 8 sl (⟨items, BitVec.ofNat 64 len⟩ : Slice)
    pure sl
  check "sliceEnd 1..6 of 4 (inside an 8-item block)"
    (memErr (do let sl ← sliceOf 4 8; sliceEnd sl 1 6)) (some .illegal)
  check "sliceEnd 1..4 of 4" (memErr (do let sl ← sliceOf 4 8; sliceEnd sl 1 4)) none
  check "sliceEnd 3..1" (memErr (do let sl ← sliceOf 4 8; sliceEnd sl 3 1)) (some .illegal)
  check "sliceArray 2..7" (memErr (do let a ← words 8; sliceArray a 2 7)) (some .illegal)
  check "sliceArray 2..4" (memErr (do let a ← words 8; sliceArray a 2 4)) none
  -- 16 bytes of `*[4]u32` as `[*]u8` (the count is not the array's 4).
  check "sliceCastArray 0..16" (memErr (do let a ← words 8; sliceCastArray a 16)) none
  check "sliceCastArray 0..17" (memErr (do let a ← words 8; sliceCastArray a 17)) (some .illegal)
  check "sentinelBytes 0..2 (no 0 at 2)"
    (memErr (do let s ← buffer 4; sentinelBytes s 2)) (some .illegal)
  check "sentinelBytes 0..0 (0 at 0)" (memErr (do let s ← buffer 4; sentinelBytes s 0)) none
  check "sentinelBytes 0..4 of 4" (memErr (do let s ← buffer 4; sentinelBytes s 4)) (some .illegal)
  let arr (n : Nat) : Array (BitVec 32) := (Array.range n).map (BitVec.ofNat 32)
  check "forLen 2/3" (errOf (forLen (arr 2) (arr 3))) (some .illegal)
  check "forLen 3/3" (errOf (forLen (arr 3) (arr 3))) none
  let slicePtr (n : Nat) : MemM Ptr := sliceOf n n
  check "forLenMem 2/3"
    (memErr (do let a ← slicePtr 2; let b ← slicePtr 3; forLenMem a b)) (some .illegal)
  check "forLenMem 3/3"
    (memErr (do let a ← slicePtr 3; let b ← slicePtr 3; forLenMem a b)) none
  -- A range or array operand's length reaches the AIR only through the patched Sema's
  -- `unreach` check (docs/illegal-behavior.md row 27).
  check "forRange 3/5" (errOf (forRange (arr 3) 5)) (some .illegal)
  check "forRange 3/3" (errOf (forRange (arr 3) 3)) none
  check "forRangeFrom 3/1..6" (errOf (forRangeFrom (arr 3) 1 6)) (some .illegal)
  check "forRangeFrom 3/2..5" (errOf (forRangeFrom (arr 3) 2 5)) none
  let slice (n : Nat) : MemM Slice := do pure ⟨← words n, BitVec.ofNat 64 n⟩
  check "forArray 4/3" (memErr (do let a ← slice 4; let b ← words 3; forArray a b)) (some .illegal)
  check "forArray 3/3" (memErr (do let a ← slice 3; let b ← words 3; forArray a b)) none
  check "parentOf lone u32" (memErr (do let x ← alloc .heap 4 4; parentOf x)) (some .illegal)
  -- The parent pointer is in bounds (pointer formation, MM-3, passes), but no 8-byte `S` fits.
  check "parentOf u32 at offset 4 of 6 bytes"
    (memErr (do let x ← alloc .heap 6 4; parentOf (x.add 4))) (some .illegal)
  check "parentOf field b of an S"
    (memErr (do let p ← alloc .heap 8 4; parentOf (p.add 4))) none
  -- The model's primitives check their own illegal behaviour (rows 2, 15, 16): out-of-range
  -- index, unwrap of null or of an error (without the Sema check before them).
  check "Zig.index #[1] 1" (errOf (Zig.index #[(1 : Nat)] (1 : BitVec 64))) (some .illegal)
  check "Zig.index #[1] 0" (errOf (Zig.index #[(1 : Nat)] (0 : BitVec 64))) none
  check "Zig.optPayload none" (errOf (Zig.optPayload (none : Option Nat))) (some .illegal)
  check "Zig.optPtrUnwrap none" (errOf (Zig.optPtrUnwrap none)) (some .illegal)
  check "Zig.ptrRequireNonNull null" (memErr (Zig.ptrRequireNonNull Ptr.null)) (some .illegal)
  check "Zig.unwrapPayload error"
    (errOf (Zig.unwrapPayload (.error "E" : Except ErrName Nat))) (some .illegal)
  check "Zig.unwrapErr ok" (errOf (Zig.unwrapErr (.ok 1 : Except ErrName Nat))) (some .illegal)

end IllegalCases

def main : IO Unit := do
  IllegalCases.cases
  IO.println "illegal-behavior cases: all rows match"
