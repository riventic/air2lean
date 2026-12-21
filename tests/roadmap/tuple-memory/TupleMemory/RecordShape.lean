import TupleMemory.V0_17_1.Gen
import Proofs.Threadsync.Gen

/-! The translator emits a struct's encoding as `Zig.Enc.record` (`Air2Lean/Emit.lean`, `recordEnc`;
`ZigLean/Mem/Tuple.lean`). Each instance below equals, definitionally, the literal instance the
translator wrote before: the same `size` and `align`; `encode` as `Zig.Enc.fields` over the
fields in declaration order at their offsets; and `decode` as the `do` block that reads each field
at its offset with its storage dictionary. So every encoding, `.unspecified` and `.illegal`
outcome is the old one. The structs are real translations (`Holder` of Zig 0.17.1, the others
of the public threadsync translation):

- `Thread_WaitGroup` (std): padding at 12..16, and a nested struct field (`Thread_ResetEvent`).
- `Tally` (`Proofs/Threadsync`): nested structs (`Thread_WaitGroup`, `Thread_Mutex`) and an integer.
- `Holder` (`tuple_memory.zig`): fields out of offset order (`tag` at 8, `pair` at 0), padding at
  9..12, and a tuple field read through its storage dictionary (`Zig.Enc.tupleCons`).
- `Box` (`Proofs/Threadsync`): a `bool` field (`ready`, stored as 0.15.2 stores it,
  `boolEncLoose`; its byte 2 is `.illegal`), fields out of
  offset order (`ready` at 20, `done` at 12) and padding at 21..24.

The concrete results are kernel-checked: padding bytes encode as `.undef`, fields sit at their
offsets, a non-`bool` byte reads as `.illegal` and an undefined one as `.unspecified`. -/

namespace TupleMemory.RecordShape

open Zig

theorem waitGroup_shape : (inferInstance : Enc Threadsync.Thread_WaitGroup) =
    { size := 16, align := 8
      encode := fun v => Enc.fields 16 [(0, Enc.encode v.state), (8, Enc.encode v.event)]
      decode := fun bs => do pure { state := ← Enc.decodeAt bs 0, event := ← Enc.decodeAt bs 8 } } :=
  rfl

theorem tally_shape : (inferInstance : Enc Threadsync.Tally) =
    { size := 24, align := 8
      encode := fun v => Enc.fields 24
        [(0, Enc.encode v.wg), (16, Enc.encode v.m), (20, Enc.encode v.n)]
      decode := fun bs => do
        pure { wg := ← Enc.decodeAt bs 0, m := ← Enc.decodeAt bs 16, n := ← Enc.decodeAt bs 20 } } :=
  rfl

/-- The tuple field's storage dictionary. -/
abbrev pairEnc : Enc (BitVec 16 × BitVec 32) :=
  Enc.tupleCons 0 (inferInstance : Enc (BitVec 16)) (Enc.tupleLast 8 4 4 (inferInstance : Enc (BitVec 32)))

theorem holder_shape : (inferInstance : Enc TupleMemory.V0_17_1.Holder) =
    { size := 12, align := 4
      encode := fun v => Enc.fields 12 [(8, Enc.encode v.tag), (0, @Enc.encode _ pairEnc v.pair)]
      decode := fun bs => do
        pure { tag := ← Enc.decodeAt bs 8, pair := ← @Enc.decodeAt _ pairEnc bs 0 } } :=
  rfl

theorem box_shape : (inferInstance : Enc Threadsync.Box) =
    { size := 24, align := 4
      encode := fun v => Enc.fields 24
        [(0, Enc.encode v.m), (4, Enc.encode v.c), (20, @Enc.encode _ boolEncLoose v.ready),
          (12, Enc.encode v.done), (16, Enc.encode v.v)]
      decode := fun bs => do
        pure { m := ← Enc.decodeAt bs 0, c := ← Enc.decodeAt bs 4,
               ready := ← @Enc.decodeAt _ boolEncLoose bs 20,
               done := ← Enc.decodeAt bs 12, v := ← Enc.decodeAt bs 16 } } :=
  rfl

/-- A `Tally` value: every field defined. -/
def tally : Threadsync.Tally :=
  { wg := { state := { raw := 0x0102030405060708 }, event := { impl := { state := { raw := 9 } } } }
    m := { impl := { state := { raw := 0x0a } } }, n := 0x0b0c0d0e }

/-- The padding of the nested `Thread_WaitGroup` (bytes 12..16) encodes as undefined bytes, and the
fields sit at their offsets. -/
theorem tally_encode : Enc.encode tally =
    #[.int 8, .int 7, .int 6, .int 5, .int 4, .int 3, .int 2, .int 1, .int 9, .int 0, .int 0, .int 0,
      .undef, .undef, .undef, .undef, .int 0x0a, .int 0, .int 0, .int 0,
      .int 0x0e, .int 0x0d, .int 0x0c, .int 0x0b] := by
  decide +kernel

theorem tally_roundtrip : (Enc.decode (Enc.encode tally)).run = some (.ok tally) := by
  decide +kernel

/-- Undefined padding is not read: a decode ignores it. -/
theorem tally_decode_padding :
    (Enc.decode (α := Threadsync.Tally) ((Enc.encode tally).set! 12 (.int 0xff))).run =
      some (.ok tally) := by
  decide +kernel

/-- An undefined field byte is `.unspecified`. -/
theorem tally_decode_undef :
    (Enc.decode (α := Threadsync.Tally) ((Enc.encode tally).set! 21 .undef)).run =
      some (.error .unspecified) := by
  decide +kernel

/-- `tag` at 8, `pair.0` at 0, `pair.1` at 4. -/
theorem holder_encode : Enc.encode ({ tag := 0x11, pair := (0x2233, 0x44556677) } : TupleMemory.V0_17_1.Holder) =
    #[.int 0x33, .int 0x22, .undef, .undef, .int 0x77, .int 0x66, .int 0x55, .int 0x44,
      .int 0x11, .undef, .undef, .undef] := by
  decide +kernel

/-- A `Box` value: `ready` set. -/
def box : Threadsync.Box :=
  { m := { impl := { state := { raw := 1 } } }
    c := { impl := { state := { raw := 2 }, epoch := { raw := 3 } } }
    ready := true, done := { impl := { state := { raw := 4 } } }, v := 5 }

/-- `ready` at 20 after `done` at 12 and `v` at 16, as the 0.15.2 translation stores a `bool`
(`boolEncLoose`: bit 0 defined); the tail 21..24 undefined. -/
theorem box_encode : Enc.encode box =
    #[.int 1, .int 0, .int 0, .int 0, .int 2, .int 0, .int 0, .int 0, .int 3, .int 0, .int 0, .int 0,
      .int 4, .int 0, .int 0, .int 0, .int 5, .int 0, .int 0, .int 0,
      .mask 1 1, .undef, .undef, .undef] := by
  decide +kernel

theorem box_roundtrip : (Enc.decode (Enc.encode box)).run = some (.ok box) := by
  decide +kernel

/-- Byte 20 (`ready`) is 2: not a `bool`, `.illegal`; undefined: `.unspecified`. -/
theorem box_decode_illegal :
    (Enc.decode (α := Threadsync.Box) ((Enc.encode box).set! 20 (.int 2))).run =
      some (.error .illegal) := by
  decide +kernel
theorem box_decode_unspecified :
    (Enc.decode (α := Threadsync.Box) ((Enc.encode box).set! 20 .undef)).run =
      some (.error .unspecified) := by
  decide +kernel

end TupleMemory.RecordShape
