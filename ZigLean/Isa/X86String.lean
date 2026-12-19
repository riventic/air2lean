import ZigLean.Isa.X86
import ZigLean.Mem.Basic

/-!
# x86_64 `rep` string instructions (A02 phase 5, premise ASM-07)

`rep stos{b,w,l,q}` and `rep movs{b,w,l,q}`: the instructions that store or copy a run of
elements through the pointer registers `rdi` (destination) and `rsi` (source), `rcx` elements
long. An allowlisted block of one of them is a defined function (`airIsaFx_<hash>`), like a
register block (`ZigLean/Isa/X86.lean`); its memory is the entry's regions (`Air2Lean/
AsmAllowlist.lean`'s `AsmRegion`): the generated wrapper reads the source region (`movs`) before
the block and writes the destination region with the bytes the block computes
(`Zig.Asm.readRegion`, `Zig.Asm.writeRegion`), each as the model's checked access.

## Semantics (Intel SDM vol. 2B "REP/REPE/REPZ/REPNE/REPNZ", "STOS", "MOVS"; AMD APM vol. 3)

`rep` repeats the string instruction while `rcx ≠ 0`:

    WHILE rcx ≠ 0:  [rdi] := element;  rdi ±= s;  (movs: rsi ±= s);  rcx -= 1

where `s` is the operand size in bytes, the pointers move up when the direction flag is clear
(DF = 0) and down when it is set, and the element is the accumulator's low `s` bytes (`stos`:
`al`, `ax`, `eax`, `rax`, little-endian) or the `s` bytes at `rsi` (`movs`). `StrBlock.stores`
is that loop in both directions, one iteration per step. With DF = 0 iteration `k` writes the
destination bytes `[k·s, (k+1)·s)` (`stores_forward_offsets`), so after `rcx = n` iterations the
declared region holds `n·s` new bytes, `rdi` (and `rsi`) moved by `n·s`, and `rcx = 0`; `rcx = 0`
accesses no memory at all. With DF = 1 the stores leave that region (`stores_backward_below`).
The generated block is the instance at the entry direction flag `entryDF`, which is clear (the
ABIs keep DF clear at every call and return, and the translator rejects an asm block that
leaves it set); `run_stos` and `run_movs` are its closed forms.

A `movs` source that overlaps its destination is read before it is written only for a
backward-safe distance; the wrapper refuses an overlap before any access (`Zig.Asm.guard`,
`.unspecified`), a conservative over-approximation: the model reads the source region once,
before the block. With disjoint regions every iteration reads the source as it was on entry.

Flags: `rep stos`/`rep movs` read only DF and write no flag. The `rep` prefix with `cmps`, `scas`
(`repe`/`repne`, a flag-dependent exit) and `lods` is not modelled: such a block is not covered.
-/

namespace Zig.Isa.X86

def Width.bytes (w : Width) : Nat := w.bits / 8

inductive StrOp where
  | stos | movs
  deriving DecidableEq, Repr


/-- A `rep` string block with its declared operands. The pointer operands (`rdi`, `rsi`) are
the regions' bases: the generated function sees only their offsets, never an address. -/
structure StrBlock where
  op : StrOp
  w : Width
  /-- The register of each `BitVec` parameter of the generated function, in order: the
  non-pointer inputs, then the old values of the non-pointer read-write outputs. -/
  params : List (Fin 16)
  /-- The register of each output, in output order. -/
  outputs : List (Fin 16)
  deriving Repr

namespace StrBlock

/-- The string registers (the numbering of `Loc.reg`). -/
def rcx : Fin 16 := 1
def rsi : Fin 16 := 6
def rdi : Fin 16 := 7

/-- The entry value of register `r`: the parameter that holds it (0 if none, never read by a
block that passes `check`). -/
def arg (b : StrBlock) (vals : List (BitVec 64)) (r : Fin 16) : BitVec 64 :=
  (((b.params.zip vals).find? (·.1 = r)).map (·.2)).getD 0

/-- The element count `rcx`. -/
def count (b : StrBlock) (vals : List (BitVec 64)) : Nat := (b.arg vals rcx).toNat

/-- Where iteration `k` stores (and, `movs`, loads) its element: the offset from the entry
value of `rdi` (`rsi`). The pointers move by `s` per iteration: up with DF = 0, down with
DF = 1. -/
def offset (b : StrBlock) (df : Bool) (k : Nat) : Int :=
  if df then -((k * b.w.bytes : Nat) : Int) else ((k * b.w.bytes : Nat) : Int)

/-- Byte `j` of the element that the iteration at offset `o` stores: the accumulator's byte `j`
(`stos`, little-endian), or the source byte at offset `o + j` from the entry `rsi` as it was on
entry (`movs`; `src` is the source memory around `rsi`, disjoint from the destination). -/
def elemByte (b : StrBlock) (acc : BitVec 64) (src : Int → Byte) (o : Int) (j : Nat) : Byte :=
  match b.op with
  | .stos => .int (acc.extractLsb' (8 * j) 8)
  | .movs => src (o + j)

/-- The loop of the module comment in either direction: the stores of the first `n`
iterations, in order, each as (offset from the entry `rdi`, byte). -/
def stores (b : StrBlock) (df : Bool) (acc : BitVec 64) (src : Int → Byte) : Nat → List (Int × Byte)
  | 0 => []
  | n + 1 => b.stores df acc src n ++ (List.range b.w.bytes).map fun (j : Nat) =>
      (b.offset df n + (j : Int), b.elemByte acc src (b.offset df n) j)

/-- Enumerate each iteration once. Appending to the full prefix on every
iteration in the defining recurrence takes quadratic time. -/
private def storesImpl (b : StrBlock) (df : Bool) (acc : BitVec 64) (src : Int → Byte)
    (n : Nat) : List (Int × Byte) :=
  (List.range n).flatMap fun i =>
    let o := b.offset df i
    (List.range b.w.bytes).map fun (j : Nat) => (o + (j : Int), b.elemByte acc src o j)

@[csimp] private theorem stores_eq_impl : stores = storesImpl := by
  funext b df acc src n
  unfold storesImpl
  induction n with
  | zero => rfl
  | succ n ih => simp only [stores, ih, List.range_succ, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- A region's bytes as the source memory around its base (`undef` outside it). -/
def srcAt (src : Array Byte) (o : Int) : Byte := if o < 0 then .undef else src.getD o.toNat .undef

/-- The direction flag on entry to an asm block: clear. The System V and Windows x64 ABIs keep
DF clear at every call and return, the compiler emits no `std`, and the translator rejects an
asm block that leaves DF set (`asmLeavesDirectionFlagSet`, `Air2Lean/AsmFeatures.lean`). This
entry fact is premise ASM-06 (`docs/premises.md`, "the direction flag is clear"); every
generated string block is the instance of `stores` at it. -/
def entryDF : Bool := false

/-- The bytes that the loop stores with DF = 0, in order. `stores_forward_offsets`: they go to
the offsets `0, 1, …, n·s - 1` of the destination, one each, so this is the declared region's
new content. -/
def run (b : StrBlock) (acc : BitVec 64) (src : Array Byte) (n : Nat) : List Byte :=
  (b.stores entryDF acc (srcAt src) n).map (·.2)

/-- The destination region's bytes after the block, on the parameter values `vals` and the
source region `src` (empty for `stos`). The generated wrapper is the instance at the block's
entry direction flag, which is clear (`entryDF`). -/
def written (b : StrBlock) (vals : List (BitVec 64)) (src : Array Byte) : Array Byte :=
  (b.run (b.arg vals 0) src (b.count vals)).toArray

/-- Output `k` after the block: `rcx` is 0; a pointer register (`rdi`, `rsi`) is its offset,
its final offset after `rcx` iterations, `offset` (the wrapper moves the old pointer by it,
`Zig.Asm.movePtr`). -/
def out (b : StrBlock) (vals : List (BitVec 64)) (k : Nat) : BitVec 64 :=
  match b.outputs[k]? with
  | some r => if r = rdi || r = rsi then BitVec.ofInt 64 (b.offset entryDF (b.count vals)) else 0
  | none => 0

/-- The declared operands match the instruction: `rcx` is a read-write operand (the count,
which the block zeroes), `rdi` a read-write pointer, `rsi` one exactly for `movs`, the
accumulator an input exactly for `stos`, and no other register is an operand. The `rax` input
of `stos` holds at least `s` bytes: the translator passes it at its operand width, which it
checks equals `s`. -/
def check (b : StrBlock) : Bool :=
  b.params.contains rcx && b.outputs.contains rcx && b.outputs.contains rdi &&
  (b.outputs.contains rsi == (b.op == .movs)) &&
  (b.params.contains 0 == (b.op == .stos)) &&
  b.outputs.all (fun r => r = rcx || r = rdi || r = rsi) &&
  b.params.all (fun r => r = rcx || r = 0) &&
  b.outputs.Nodup && b.params.Nodup

/-- A string block never faults on its registers; a bad address is the wrapper's checked
access (`.illegal`), as the CPU's #GP/#PF. -/
def mayFault (_ : StrBlock) : Bool := false

/-! ## Closed forms -/

theorem stores_length (b : StrBlock) (df : Bool) (acc : BitVec 64) (src : Int → Byte) (n : Nat) :
    (b.stores df acc src n).length = n * b.w.bytes := by
  induction n with
  | zero => simp [stores]
  | succ n ih => simp [stores, ih, Nat.succ_mul]

/-- With DF = 0 the loop stores to the offsets `0, 1, …, n·s - 1` from the entry `rdi`, in
order, each once: exactly the declared region (`AsmRegion`: base `rdi`, `rcx·s` bytes). -/
theorem stores_forward_offsets (b : StrBlock) (acc : BitVec 64) (src : Int → Byte) (n : Nat) :
    (b.stores false acc src n).map (·.1) = (List.range (n * b.w.bytes)).map (fun (o : Nat) => (o : Int)) := by
  induction n with
  | zero => simp [stores]
  | succ n ih =>
    rw [stores, List.map_append, ih, Nat.succ_mul, List.range_add, List.map_append, List.map_map,
      List.map_map]
    simp [offset, Function.comp_def]

/-- With DF = 1 the second iteration already stores below the entry `rdi`: outside the region
`[rdi, rdi + rcx·s)`, which is why the generated wrapper is the instance at `entryDF`. -/
theorem stores_backward_below (b : StrBlock) (hs : 0 < b.w.bytes) : b.offset true 1 < 0 := by
  simp [offset]; omega

theorem run_length (b : StrBlock) (acc : BitVec 64) (src : Array Byte) (n : Nat) :
    (b.run acc src n).length = n * b.w.bytes := by
  simp [run, stores_length]

/-- `rep stos`: the accumulator's low `s` bytes, `n` times. -/
theorem run_stos (b : StrBlock) (h : b.op = .stos) (acc : BitVec 64) (src : Array Byte)
    (n : Nat) : b.run acc src n =
      (List.replicate n ((List.range b.w.bytes).map fun j => Byte.int (acc.extractLsb' (8 * j) 8))).flatten := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [run, entryDF] at ih ⊢
    rw [stores, List.map_append, ih, List.replicate_succ', List.flatten_append, List.map_map]
    simp [elemByte, h, Function.comp_def]

/-- `rep movs`: the source bytes `[0, n·s)` in order. -/
theorem run_movs (b : StrBlock) (h : b.op = .movs) (acc : BitVec 64) (src : Array Byte)
    (n : Nat) : b.run acc src n = (List.range (n * b.w.bytes)).map (src.getD · .undef) := by
  induction n with
  | zero => simp [run, stores]
  | succ n ih =>
    simp only [run, entryDF] at ih ⊢
    rw [stores, List.map_append, ih, Nat.succ_mul, List.range_add, List.map_append, List.map_map]
    congr 1
    simp only [List.map_map]
    apply List.map_congr_left
    intro j _
    have hn : ¬ ((n : Int) * (b.w.bytes : Int) + (j : Int) < 0) := by
      have := Int.natCast_nonneg (n * b.w.bytes); push_cast at this; omega
    have ht : ((n : Int) * (b.w.bytes : Int) + (j : Int)).toNat = n * b.w.bytes + j := by
      have e : (n : Int) * (b.w.bytes : Int) + (j : Int) = ((n * b.w.bytes + j : Nat) : Int) := by
        simp
      rw [e]
      exact Int.toNat_natCast _
    simp [elemByte, h, offset, srcAt, hn, ht]

/-- `rep movs` copies its source region: the written bytes are the bytes read, whenever the
source region is the `rcx·s` bytes that the wrapper read. -/
theorem written_movs (b : StrBlock) (h : b.op = .movs) (vals : List (BitVec 64))
    (src : Array Byte) (hs : src.size = b.count vals * b.w.bytes) :
    b.written vals src = src := by
  apply Array.ext
  · simp [written, run_length, hs]
  · intro i h1 h2
    simp only [written, List.getElem_toArray, run_movs b h]
    simp [Array.getD, h2]

end StrBlock

end Zig.Isa.X86
