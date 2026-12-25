import ZigLean.ReprCast
import ZigLean.Sep.Fsym.AutoRules
import ZigLean.Sep.Mem.Parts

/-!
# The sizes of a program's start globals

`Mem.GlobalsFit globals0` asks only for the sizes of the start values. `decide +kernel` alone computes
their bytes, and a struct with a large array or with `undefined` parts (`writeBytes` of `.undef` over
the encoding) then costs the kernel gigabytes: `std.Io.Threaded` needs 8 GiB. These rules give the size
of a start value from the sizes of its fields, without the bytes:

* `size_splice`: of a store into bytes, in bounds or not (`undefined` parts);
* `Enc.size_record`, with `Enc.partSizes_cons` and `Enc.partSizes_last`: of a struct, nested structs
  included, from the dictionary that the translator registers;
* `Enc.size_vector`: of an array. `LawfulEnc.size_encode` gives the other types.

A program's proof takes `Mem.GlobalsFit.of_sizes`, rewrites the sizes with them and leaves numbers and
the encodings of enums and errors to the kernel (`IoThreaded.Client.globals_fit`). They hold for every
struct, also one whose fields overlap or have no lawful encoding, where `fields_size` and
`reduceStructSize` do not apply.
-/

namespace Zig

/-- The size of `n` bytes after a store of `k` bytes at `o`. As a function of numbers it names `n`
once, so that nested stores stay small terms. -/
def spliceSize (n o k : Nat) : Nat := if o + k ≤ n then n else Nat.min o n + k

theorem size_splice (a : Array Byte) (o : Nat) (bs : Array Byte) :
    (writeBytes a o bs).size = spliceSize a.size o bs.size := by
  rw [size_writeBytes, spliceSize]
  have : Nat.min o a.size = Min.min o a.size := rfl
  split <;> omega

theorem size_foldl_writePart (ps : List (Nat × Array Byte)) : ∀ a : Array Byte,
    (ps.foldl writePart a).size = (partSizes ps).foldl (fun n p => spliceSize n p.1 p.2) a.size := by
  induction ps with
  | nil => exact fun _ => rfl
  | cons p ps ih => intro a; rw [List.foldl_cons, ih, writePart, size_splice]; rfl

/-- **The size of a struct's encoding from its fields' sizes**, whatever their layout. -/
theorem Enc.size_record {σ τ : Type} {size align : Nat} {toFields : σ → τ} {ofFields : τ → σ}
    {ps : Enc.Parts τ} (v : σ) : ((Enc.record size align toFields ofFields ps).encode v).size =
      (partSizes (ps.parts (toFields v))).foldl (fun n p => spliceSize n p.1 p.2) size := by
  rw [Enc.record_encode, fields_eq, size_foldl_writePart, Array.size_replicate]

theorem Enc.partSizes_cons {α β : Type} (off : Nat) (enc : Enc α) (rest : Enc.Parts β) (a : α)
    (b : β) : partSizes ((Enc.Parts.cons off enc rest).parts (a, b)) =
      (off, (enc.encode a).size) :: partSizes (rest.parts b) := rfl

theorem Enc.partSizes_last {α : Type} (off : Nat) (enc : Enc α) (a : α) :
    partSizes ((Enc.Parts.last off enc).parts a) = [(off, (enc.encode a).size)] := rfl

theorem Enc.size_vector {α : Type} [Enc α] [LawfulEnc α] {n : Nat} (v : Vector α n) :
    (Enc.encode v).size = n * Enc.size α :=
  vector_size_encode_of v fun x _ => LawfulEnc.size_encode x

/-- **The globals fit by their sizes `ns`.** The sizes are a list of their own: the kernel evaluates a
start value's bytes as soon as its size stands in a sum. -/
theorem Mem.GlobalsFit.of_sizes {gs : List (Array Byte × Nat × BlockKind)} {ns : List Nat}
    (h : gs.map (fun g => g.1.size) = ns)
    (hn : 4096 + (gs.length + 1) * (ns.sum + (gs.map fun g => g.2.1).sum) ≤ 2 ^ 63) :
    Mem.GlobalsFit gs := by
  subst h
  have hs : ∀ gs : List (Array Byte × Nat × BlockKind), (gs.map fun g => g.1.size + g.2.1).sum =
      (gs.map fun g => g.1.size).sum + (gs.map fun g => g.2.1).sum := fun gs => by
    induction gs with
    | nil => rfl
    | cons g gs ih => simp only [List.map_cons, List.sum_cons, ih]; omega
  rw [Mem.GlobalsFit, hs]
  exact hn

end Zig
