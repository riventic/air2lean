import ZigLean

/-!
The copy of a value with undefined parts from memory (`Zig.Bytes.Copy`, `ZigLean/Mem/RawValue.lean`) and the parts
of such a value, on concrete bytes. A copy in Zig is a copy of the value: the padding, the payload of `null`, of
an error and of an inactive variant are undefined in it whatever memory holds there, and a part whose bytes are no
value of its type is what a load of that part alone gives.
-/

open Zig

namespace UndefValues

/-- The bytes `xs`; `none` is an undefined one. -/
def mem (xs : List (Option Nat)) : Array Byte :=
  (xs.map fun x => match x with | some n => .int (BitVec.ofNat 8 n) | none => .undef).toArray

def copied (c : Bytes.Copy) (xs : List (Option Nat)) : Option (Except Error (Array Byte)) := (c #[] (mem xs)).run

def gives (c : Bytes.Copy) (xs ys : List (Option Nat)) : Bool := copied c xs == some (.ok (mem ys))

abbrev byte : Bytes.Copy := .leaf (BitVec 8)

/-- `struct { a: u8, b: u16 }`: byte 1 is padding. -/
abbrev padded : Bytes.Copy := .fields 4 [(0, 1, byte), (2, 2, .leaf (BitVec 16))]

#guard gives padded [some 1, some 2, some 3, some 4] [some 1, none, some 3, some 4]
#guard gives padded [none, some 2, some 3, some 4] [none, none, some 3, some 4]
-- A part copied as one value is undefined as a whole.
#guard gives padded [some 1, some 2, some 3, none] [some 1, none, none, none]
-- `[2]u8` with one undefined item, and a `bool` whose byte is no `bool`.
#guard gives (.items 2 1 byte) [some 1, none] [some 1, none]
#guard copied (.items 2 1 (.leaf Bool)) [some 1, some 2] == copied (.leaf Bool) [some 2]
#guard !(gives (.items 2 1 (.leaf Bool)) [some 1, some 2] [some 1, some 2])

/-- `?struct { a: u8, b: u16 }`: the flag is at 4, and byte 5 is padding. -/
abbrev optional : Bytes.Copy := .option 6 4 padded

#guard gives optional [some 1, some 2, some 3, some 4, some 1, some 6] [some 1, none, some 3, some 4, some 1, none]
#guard gives optional [some 1, some 2, some 3, some 4, some 0, some 6] [none, none, none, none, some 0, none]
#guard gives optional [some 1, some 2, some 3, some 4, none, some 6] [none, none, none, none, none, none]
#guard copied optional [some 1, some 2, some 3, some 4, some 2, some 6] == some (.error .illegal)

/-- `error{Big}!u8`, 16-bit codes: the code is at 0, the payload at 2. -/
def domain : ErrorDomain := ⟨#["Big"], by decide, by decide⟩

def failed : Array Byte := errBytesW 16 (some "Big") ++ mem [some 7, some 8]
def worked : Array Byte := errBytesW 16 none ++ mem [some 7, some 8]
abbrev union : Bytes.Copy := .errUnion 16 (some domain) 4 1 1 byte

#guard (union #[] failed).run == some (.ok (errBytesW 16 (some "Big") ++ mem [none, none]))
#guard (union #[] worked).run == some (.ok (errBytesW 16 none ++ mem [some 7, none]))
#guard (union #[] (mem [none, none, some 7, some 8])).run == some (.ok (mem [none, none, none, none]))

/-- `union(enum(u8)) { a: u16 = 0, b: u8 = 1 }`: the payload is at 0, the tag at 2. -/
abbrev tagged : Bytes.Copy := .tagged (BitVec 8) 4 2 0 fun t =>
  if t = 0 then (2, .leaf (BitVec 16)) else if t = 1 then (1, byte) else (0, .fields 0 [])

#guard gives tagged [some 1, some 2, some 0, some 4] [some 1, some 2, some 0, none]
#guard gives tagged [some 1, some 2, some 1, some 4] [some 1, none, some 1, none]
#guard gives tagged [some 1, some 2, none, some 4] [none, none, none, none]

/-! The parts. -/

#guard (Bytes.option (α := BitVec 8) 1 (mem [none, some 1])).run == some (.ok (some (mem [none])))
#guard (Bytes.option (α := BitVec 8) 1 (mem [none, some 0])).run == some (.ok none)
#guard (Bytes.option (α := BitVec 8) 1 (mem [some 1, none])).run == some (.error .unspecified)
#guard (Bytes.item (BitVec 8) (α := Unit) (mem [some 1, none]) 2 1 (1 : BitVec 64)).run == some (.ok (mem [none]))
#guard (Bytes.item (BitVec 8) (α := Unit) (mem [some 1, none]) 2 1 (2 : BitVec 64)).run == some (.error .illegal)
#guard (Bytes.variant (BitVec 8) (α := Unit) (mem [some 1, none, some 1]) (1 : BitVec 8) 2 0 1).run == some (.ok (mem [some 1]))
#guard (Bytes.variant (BitVec 8) (α := Unit) (mem [some 1, none, some 1]) (0 : BitVec 8) 2 0 2).run == some (.error .illegal)
#guard (Bytes.variant (BitVec 8) (α := Unit) (mem [some 1, none, none]) (0 : BitVec 8) 2 0 2).run == some (.error .unspecified)

end UndefValues
