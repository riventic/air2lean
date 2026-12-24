import ZigLean.Sep.Fsym.Auto
import ZigLean.Sep.Mem.Local
import ZigLean.Sep.Mem.StructSize
import ZigLean.Sep.Alloc.Region

/-!
# Structs as their fields (`StructLayout`, engine ledger #78, #79)

A struct that the translator generates (its `Enc` is `Enc.record` over its fields' parts, which
writes `Enc.fields N [(o, Enc.encode x), …]` and decodes `do pure { f := ← Enc.decodeAt bs o, … }`;
an instance written in that literal shape is analysed the same way, `Swapped` below) has a
layout (`ZigLean/Sep/Mem/Struct.lean`),
which `fsym` derives from the decoding (`structLayoutOf?`): its `LawfulEnc` (`lawfulEncOf?`, so
owned bytes that are its encoding fold into its `pts`), its `pts` split into its fields' `pts` and
its padding's bytes, and those joined back (views at a stuck step, `viewAtoms`). The structs below
are written as the translator writes them (`tests/roadmap/alloc-fba/AllocFba/Gen.lean`). A packed
struct, an encoding that does not write each field where its decoding reads it, and a wrong value
get nothing (fail closed).
-/

namespace SepAuto.Structs

open Zig Zig.FAssn

/-- Two words (the `FixedBufferAllocator`'s struct). -/
structure Fba where
  end_index : BitVec 64
  buffer : Zig.Slice
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Fba :=
  Zig.Enc.record 24 8 (fun (v : Fba) => (v.end_index, v.buffer))
    (fun t => ({ end_index := t.1, buffer := t.2 } : Fba))
    (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (BitVec 64)) (Zig.Enc.Parts.last 8 (inferInstance : Zig.Enc (Zig.Slice))))

/-- First-field nesting provides distinct intermediate states for the view-retry control. -/
structure NestedFba where
  inner : Fba
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc NestedFba :=
  Zig.Enc.record 24 8 (fun (v : NestedFba) => (v.inner))
    (fun t => ({ inner := t } : NestedFba))
    (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (Fba)))

structure TwiceNestedFba where
  inner : NestedFba
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc TwiceNestedFba :=
  Zig.Enc.record 24 8 (fun (v : TwiceNestedFba) => (v.inner))
    (fun t => ({ inner := t } : TwiceNestedFba))
    (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (NestedFba)))

/-- A byte, 7 bytes of padding and a word; the fields in another order than their bytes. -/
structure Pad where
  w : BitVec 64
  b : BitVec 8
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Pad :=
  Zig.Enc.record 16 8 (fun (v : Pad) => (v.w, v.b))
    (fun t => ({ w := t.1, b := t.2 } : Pad))
    (Zig.Enc.Parts.cons 8 (inferInstance : Zig.Enc (BitVec 64)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (BitVec 8))))

/-- A struct with a struct field. -/
structure Outer where
  tag : BitVec 64
  fba : Fba
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Outer :=
  Zig.Enc.record 32 8 (fun (v : Outer) => (v.tag, v.fba))
    (fun t => ({ tag := t.1, fba := t.2 } : Outer))
    (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (BitVec 64)) (Zig.Enc.Parts.last 8 (inferInstance : Zig.Enc (Fba))))

/-- A packed struct (`Packed` bits): no layout. -/
structure Q where
  lo : BitVec 4
  hi : BitVec 4
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Packed Q 8 where
  toBits v := ((Zig.Packed.toBits v.lo).setWidth 8 <<< 0) ||| ((Zig.Packed.toBits v.hi).setWidth 8 <<< 4)
  ofBits b := { lo := Zig.Packed.get b 0, hi := Zig.Packed.get b 4 }

instance : Zig.Enc Q where
  size := 1
  align := 1
  encode v := Zig.Enc.encode (Zig.Packed.toBits v)
  decode bs := do
    let b : BitVec 8 ← Zig.Enc.decode bs
    Zig.Packed.ofBits? b

/-- A mutated encoding: it writes the fields where the decoding does not read them. -/
structure Swapped where
  x : BitVec 64
  y : BitVec 32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Swapped where
  size := 16
  align := 8
  encode v := Zig.Enc.fields 16 [(8, Zig.Enc.encode v.x), (0, Zig.Enc.encode v.y)]
  decode bs := do pure { x := ← Zig.Enc.decodeAt bs 0, y := ← Zig.Enc.decodeAt bs 8 }

/-! ## A stored struct's bytes are its `pts` (`LawfulEnc`, ledger #78) -/

theorem fold (p : Ptr) (A : Nat) (v : Fba) (ha : (A + p.off.toNat) % 8 = 0) :
    EUpd (up (bytesAt p A 24 .stack (Enc.encode v))) (up (pts p 8 v)) := by
  fsym_entail

/-- The post of a store into a block (`FTotalTriple.storeBlock`). -/
theorem fold_write (p : Ptr) (A : Nat) (v : Fba) (ha : (A + p.off.toNat) % 8 = 0) :
    EUpd (up (bytesAt p A 24 .stack (writeBytes (Array.replicate 24 .undef) 0 (Enc.encode v))))
      (up (pts p 8 v)) := by
  fsym_entail

/-- A store of a whole struct: the rule's `LawfulEnc` is the struct's derived one. -/
theorem store_whole (q : Ptr) (v w : Fba) :
    FTotalTriple (up (pts q 8 v)) (Zig.store 8 q w) (fun _ => up (pts q 8 w)) := by
  fsym

/-- A `bool` field as Zig up to 0.16 stores it (`boolEncLoose`), and a struct that holds one. The law
comes from the fields' own dictionaries (`Enc.record_lawful`); no layout is derived. -/
structure LooseFlag where
  on : Bool
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc LooseFlag :=
  Zig.Enc.record 1 1 (fun (v : LooseFlag) => (v.on)) (fun t => ({ on := t } : LooseFlag))
    (Zig.Enc.Parts.last 0 (Zig.boolEncLoose))

structure LooseFile where
  handle : BitVec 32
  flag : LooseFlag
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc LooseFile :=
  Zig.Enc.record 8 4 (fun (v : LooseFile) => (v.handle, v.flag))
    (fun t => ({ handle := t.1, flag := t.2 } : LooseFile))
    (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (BitVec 32)) (Zig.Enc.Parts.last 4 (inferInstance : Zig.Enc (LooseFlag))))

theorem fold_loose (p : Ptr) (A : Nat) (v : LooseFile) (ha : (A + p.off.toNat) % 4 = 0) :
    EUpd (up (bytesAt p A 8 .stack (writeBytes (Array.replicate 8 .undef) 0 (Enc.encode v))))
      (up (pts p 4 v)) := by
  fsym_entail

/-- Two fields at one offset: the record does not read back what it writes, and gets no law. -/
structure Overlap where
  x : BitVec 32
  y : BitVec 32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Overlap :=
  Zig.Enc.record 8 4 (fun (v : Overlap) => (v.x, v.y)) (fun t => ({ x := t.1, y := t.2 } : Overlap))
    (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (BitVec 32)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (BitVec 32))))

set_option linter.unusedVariables false in
example (p : Ptr) (A : Nat) (v : Overlap) (ha : (A + p.off.toNat) % 4 = 0) : True := by
  fail_if_success
    have : EUpd (up (bytesAt p A 8 .stack (Enc.encode v))) (up (pts p 4 v)) := by
      fsym_entail
      done
  trivial

theorem fold_nested (p : Ptr) (A : Nat) (v : Outer) (ha : (A + p.off.toNat) % 8 = 0) :
    EUpd (up (bytesAt p A 32 .stack (Enc.encode v))) (up (pts p 8 v)) := by
  fsym_entail

/-- The bytes of a global as its fields (a fold at the type's alignment, then a split). -/
theorem fold_split (p : Ptr) (b : BlockId) (hb : p.block = some b) (A : Nat) (v : Fba)
    (ha : A % 8 = 0) (h0 : p.off = 0) :
    EUpd (up (bytesAt p A 24 .global (Enc.encode v)))
      (up (pts p 8 v.end_index) ⋆ up (pts (p.add 8) 8 v.buffer)) := by
  fsym_entail

/-- A real store followed by typed folding and field splitting retains the actual address
needed by an invariant, even though the typed points themselves hide byte metadata. The extent of
the store is the struct's size, from its layout (`reduceStructSize`). -/
theorem store_fields_keep_address (p : Ptr) (b : BlockId) (hb : p.block = some b)
    (A : Nat) (v : Fba) (ha : (A + p.off.toNat) % 8 = 0) :
    FTotalTriple
      (up (bytesAt p A 24 .stack (Array.replicate 24 .undef)) ⋆ bext b 24 .stack)
      (do Zig.store 8 p v; pure ())
      (fun _ => (up (pts p 8 v.end_index) ⋆ up (pts (p.add 8) 8 v.buffer) ⋆
        bext b 24 .stack) ⋆ known b A) := by
  fsym

/-- The caller's contract needs the innermost word, so three distinct first-field views must
remain eligible at the same command. An opaque command excludes the direct field-load rule. -/
theorem view_chain_three (p : Ptr) (v : TwiceNestedFba) (op : MemM Unit)
    (hStep : FTotalTriple (up (pts p 8 v.inner.inner.end_index)) op
      (fun _ => up (pts p 8 v.inner.inner.end_index))) :
    FTotalTriple (up (pts p 8 v)) op (fun _ => Junk) := by
  fsym [hStep]

/-- Reopening an existential address must find the knowledge committed before typed views. -/
theorem store_fields_known_exists (p : Ptr) (b : BlockId) (hb : p.block = some b)
    (A : Nat) (v : Fba) (ha : (A + p.off.toNat) % 8 = 0) :
    FTotalTriple
      (up (bytesAt p A 24 .stack (Array.replicate 24 .undef)) ⋆ bext b 24 .stack)
      (do Zig.store 8 p v; pure ())
      (fun _ => FAssn.ex fun A' =>
        (up (pts p 8 v.end_index) ⋆ up (pts (p.add 8) 8 v.buffer) ⋆
          bext b 24 .stack) ⋆ known b A') := by
  fsym

/-- A committed knowledge update may need a region view while leaving an ordinary quantified
pure fact. That fact must not be dispatched as a direct update retry. -/
theorem return_known_quantified_update_side (p : Ptr) (b : BlockId) (hb : p.block = some b)
    (A S : Nat) (bs : Array Byte) (hn : 0 < bs.size) (R : Nat → FAssn) :
    FTotalTriple (up (bytesAt p A S .stack bs)) (pure ())
      (fun _ => (up (regionIn p A S .stack 1 bs) ⋆ known b A) ⋆
        ⟪∀ n : Nat, EUpd (R n) (R n)⟫) := by
  fsym <;> exact fun _ => EUpd.of_imp (fun _ h => h)

theorem known_bytes_requested (p : Ptr) (b : BlockId) (hb : p.block = some b)
    (A S : Nat) (K : BlockKind) (bs : Array Byte) (hn : 0 < bs.size) :
    EUpd (up (bytesAt p A S K bs)) (up (bytesAt p A S K bs) ⋆ known b A) := by
  fsym_entail

/-- Distinct requested copies exercise knowledge indices and bounded retries. -/
theorem known_bytes_requested_twice (p : Ptr) (b : BlockId) (hb : p.block = some b)
    (A S : Nat) (K : BlockKind) (bs : Array Byte) (hn : 0 < bs.size) :
    EUpd (up (bytesAt p A S K bs))
      (up (bytesAt p A S K bs) ⋆ (known b A ⋆ known b A)) := by
  fsym_entail

/-- Existing knowledge satisfies a fresh address witness without adding another atom. -/
theorem known_bytes_existing_exists (p : Ptr) (b : BlockId)
    (A S : Nat) (K : BlockKind) (bs : Array Byte) :
    EUpd (up (bytesAt p A S K bs) ⋆ known b A)
      (FAssn.ex fun A' => up (bytesAt p A S K bs) ⋆ known b A') := by
  fsym_entail

/-- Region planning must determine the requested address before unrelated existing knowledge
can cover it speculatively. -/
theorem known_region_existing_exists (p : Ptr) (b : BlockId) (hb : p.block = some b)
    (A A₀ S : Nat) (K : BlockKind) (bs : Array Byte) (hn : 0 < bs.size) :
    EUpd (up (regionIn p A S K 1 bs) ⋆ known b A₀)
      (FAssn.ex fun A' => up (regionIn p A' S K 1 bs) ⋆ known b A') := by
  fsym_entail

/-- An existential block stays for ordinary matching; an unrelated earlier region must not
choose the shared address witness before the retained region determines it. -/
theorem known_regions_existing_block_exists (p q : Ptr) (b c : BlockId)
    (hp : p.block = some b) (hq : q.block = some c) (A B S T : Nat) (K L : BlockKind)
    (xs ys : Array Byte) (hx : 0 < xs.size) (hy : 0 < ys.size) :
    EUpd (up (regionIn p A S K 1 xs) ⋆ up (regionIn q B T L 1 ys) ⋆ known c B)
      (FAssn.ex fun b' => FAssn.ex fun A' =>
        up (regionIn p A S K 1 xs) ⋆ up (regionIn q A' T L 1 ys) ⋆ known b' A') := by
  fsym_entail

/-- No knowledge request retains the exact public store result. -/
theorem store_no_known_request (p : Ptr) (b : BlockId) (hb : p.block = some b)
    (A : Nat) (v : Fba) (ha : (A + p.off.toNat) % 8 = 0) :
    FTotalTriple
      (up (bytesAt p A 24 .stack (Array.replicate 24 .undef)) ⋆ bext b 24 .stack)
      (Zig.store 8 p v)
      (fun _ => up (bytesAt p A 24 .stack
        (writeBytes (Array.replicate 24 .undef) 0 (Enc.encode v))) ⋆ bext b 24 .stack) := by
  fsym

theorem free_fields (p : Ptr) (b : BlockId) (hb : p.block = some b) (h0 : p.off = 0)
    (e : BitVec 64) (sl : Slice) :
    FTotalTriple
      ((up (pts p 8 e) ⋆ up (pts (p.add 8) 8 sl)) ⋆ bext b 24 .stack)
      (Zig.free p) (fun _ => emp) := by
  fsym

theorem free_fields_stack (p : Ptr) (b : BlockId) (hb : p.block = some b) (h0 : p.off = 0)
    (e : BitVec 64) (sl : Slice) (t S D c : Nat) :
    FTotalTriple
      (((up (pts p 8 e) ⋆ up (pts (p.add 8) 8 sl)) ⋆ bext b 24 .stack) ⋆
        (ent t (some b) D c ⋆ sp t S (D + c)))
      (Zig.free p) (fun _ => sp t S D) := by
  fsym

/-- A rule demanding all 24 bytes must reject the first 8-byte candidate and join the adjacent
16-byte region, at an arbitrary alignment. -/
theorem free_regions_8_16 (p : Ptr) (b : BlockId) (hb : p.block = some b) (h0 : p.off = 0)
    (A S a : Nat) (bs₈ bs₁₆ : Array Byte) (h₈ : bs₈.size = 8) (h₁₆ : bs₁₆.size = 16) :
    FTotalTriple
      ((up (regionIn p A S .stack a bs₈) ⋆ up (regionIn (p.add 8) A S .stack a bs₁₆)) ⋆
        bext b 24 .stack)
      (Zig.free p) (fun _ => emp) := by
  fsym

/-- A late state branch substitutes the demanded size; matching data must follow the same
recorded substitutions as caller terms, while the original size premise is proved normally. -/
theorem free_regions_state_if_size (c : Prop) [Decidable c] (p : Ptr) (b : BlockId)
    (hb : p.block = some b) (h0 : p.off = 0) (A S a len : Nat)
    (bs₈ bs₁₆ : Array Byte) (h₈ : bs₈.size = 8) (h₁₆ : bs₁₆.size = 16)
    (hlen : len + 0 = 24) :
    FTotalTriple
      (if c then
        ⟪len = 24⟫ ⋆ ((up (regionIn p A S .stack a bs₈) ⋆
          up (regionIn (p.add 8) A S .stack a bs₁₆)) ⋆ bext b 24 .stack)
      else
        (up (regionIn (p.add 8) A S .stack a bs₁₆) ⋆ up (regionIn p A S .stack a bs₈)) ⋆
          (⟪len = 24⟫ ⋆ bext b 24 .stack))
      (Zig.free p) (fun _ => emp) := by
  fsym [FTotalTriple.free_region (Sz := len)]

/-- Expected failure, ledger `carve-size-probes`: carving excludes case facts. Trying an ordinary
size proof here regresses the existing partial-header `n = 24` large-state control. The positive
goal is retained unchanged until a general solution preserves that protected search boundary. -/
example (p : Ptr) (b : BlockId) (hb : p.block = some b) (h0 : p.off = 0)
    (A S a x y : Nat) (bs : Array Byte)
    (h : (bs.size + x = 24 ∧ x = 0) ∨ (bs.size + y = 24 ∧ y = 0)) : True := by
  fail_if_success
    have : FTotalTriple (up (regionIn p A S .stack a bs) ⋆ bext b 24 .stack)
        (Zig.free p) (fun _ => emp) := by
      fsym
  trivial

/-- An unresolved rule size must let the token determine its byte and size witnesses. -/
theorem region_size_from_token (p : Ptr) (b : BlockId) (hb : p.block = some b) (A S : Nat)
    (tok : Array Byte → Nat → FAssn) (op : MemM Unit)
    (hRule : ∀ (cs : Array Byte) (k : Nat), cs.size = k + 1 →
      FTotalTriple (up (regionIn p A S .stack 1 cs) ⋆ tok cs k) op (fun _ => emp))
    (bs : Array Byte) (k : Nat) (hsize : bs.size = k + 1) :
    FTotalTriple (up (regionIn p A S .stack 8 bs) ⋆ tok bs k) op (fun _ => emp) := by
  fsym [hRule]

/-- Two tokens of one head must still be matched distinctly while the size is unresolved. -/
theorem region_size_from_two_tokens (p : Ptr) (b : BlockId) (hb : p.block = some b) (A S : Nat)
    (tok : Array Byte → Nat → FAssn) (op : MemM Unit)
    (hRule : ∀ (cs ds : Array Byte) (k j : Nat), cs.size = k + 1 →
      FTotalTriple (up (regionIn p A S .stack 1 cs) ⋆ (tok cs k ⋆ tok ds j)) op (fun _ => emp))
    (bs ds : Array Byte) (k j : Nat) (hsize : bs.size = k + 1) :
    FTotalTriple (up (regionIn p A S .stack 8 bs) ⋆ (tok bs k ⋆ tok ds j)) op (fun _ => emp) := by
  fsym [hRule]

/-! ## A struct's `pts` is its fields' and its padding's (ledger #79) -/

theorem split (s : Ptr) (b : BlockId) (hb : s.block = some b) (v : Fba) :
    EUpd (up (pts s 8 v)) (up (pts s 8 v.end_index) ⋆ up (pts (s.add 8) 8 v.buffer)) := by
  fsym_entail

theorem join (s : Ptr) (b : BlockId) (hb : s.block = some b) (e : BitVec 64) (sl : Slice) :
    EUpd (up (pts s 8 e) ⋆ up (pts (s.add 8) 8 sl))
      (up (pts s 8 ({ end_index := e, buffer := sl } : Fba))) := by
  fsym_entail

theorem split_pad (s : Ptr) (b : BlockId) (hb : s.block = some b) (v : Pad) :
    EUpd (up (pts s 8 v)) (up (pts s 1 v.b) ⋆ up (padBytes (s.add 1) 7) ⋆ up (pts (s.add 8) 8 v.w)) := by
  fsym_entail

theorem join_pad (s : Ptr) (b : BlockId) (hb : s.block = some b) (v : Pad) :
    EUpd (up (pts s 1 v.b) ⋆ up (padBytes (s.add 1) 7) ⋆ up (pts (s.add 8) 8 v.w)) (up (pts s 8 v)) := by
  fsym_entail

/-- A field of a field (two splits). -/
theorem split_nested (s : Ptr) (b : BlockId) (hb : s.block = some b) (v : Outer) :
    EUpd (up (pts s 8 v))
      (up (pts s 8 v.tag) ⋆ up (pts (s.add 8) 8 v.fba.end_index) ⋆ up (pts (s.add 16) 8 v.fba.buffer)) := by
  fsym_entail

/-! ## Fail closed -/

set_option linter.unusedVariables false in
/-- Eight owned bytes do not meet the complete 24-byte release rule. Inverse region/byte views
must stop at a repeated retry state, so this failure is bounded at the ordinary heartbeat cap. -/
example (p : Ptr) (b : BlockId) (hb : p.block = some b) (h0 : p.off = 0)
    (A S a : Nat) (bs : Array Byte) (h₈ : bs.size = 8) : True := by
  fail_if_success
    have bad : FTotalTriple (up (regionIn p A S .stack a bs) ⋆ bext b 24 .stack)
        (Zig.free p) (fun _ => emp) := by fsym; done
  trivial

set_option linter.unusedVariables false in
example (p : Ptr) (b b' : BlockId) (hb : p.block = some b) (hne : b' ≠ b)
    (A S : Nat) (K : BlockKind) (bs : Array Byte) (hn : 0 < bs.size) : True := by
  fail_if_success
    have bad : EUpd (up (bytesAt p A S K bs))
        (up (bytesAt p A S K bs) ⋆ known b' A) := by fsym_entail
  trivial

set_option linter.unusedVariables false in
example (p : Ptr) (b : BlockId) (hb : p.block = some b)
    (A S : Nat) (K : BlockKind) (bs : Array Byte) (hn : 0 < bs.size) : True := by
  fail_if_success
    have bad : EUpd (up (bytesAt p A S K bs))
        (up (bytesAt p A S K bs) ⋆ known b (A + 1)) := by fsym_entail
  trivial

set_option linter.unusedVariables false in
example (p : Ptr) (b : BlockId) (hb : p.block = some b)
    (A S : Nat) (K : BlockKind) : True := by
  fail_if_success
    have bad : EUpd (up (bytesAt p A S K #[]))
        (up (bytesAt p A S K #[]) ⋆ known b A) := by fsym_entail
  trivial

set_option linter.unusedVariables false in
/-- A packed struct has no layout: its `pts` is not split. -/
example (s : Ptr) (b : BlockId) (hb : s.block = some b) (v : Q) : True := by
  fail_if_success
    have : EUpd (up (pts s 1 v)) (up (pts s 1 v.lo) ⋆ up (pts s 1 v.hi)) := by
      fsym_entail; done
  trivial

set_option linter.unusedVariables false in
/-- An encoding that does not write each field where its decoding reads it gets no `LawfulEnc`:
its bytes do not fold. -/
example (p : Ptr) (A : Nat) (v : Swapped) (ha : (A + p.off.toNat) % 8 = 0) : True := by
  fail_if_success
    have : EUpd (up (bytesAt p A 16 .stack (Enc.encode v))) (up (pts p 8 v)) := by
      fsym_entail; done
  trivial

set_option linter.unusedVariables false in
/-- A split gives the struct's own fields, not other values. -/
example (s : Ptr) (b : BlockId) (hb : s.block = some b) (v : Fba) (e : BitVec 64)
    (he : e ≠ v.end_index) : True := by
  fail_if_success
    have : EUpd (up (pts s 8 v)) (up (pts s 8 e) ⋆ up (pts (s.add 8) 8 v.buffer)) := by
      fsym_entail; done
  trivial

set_option linter.unusedVariables false in
/-- A join needs every piece: without the padding's bytes there is no struct. -/
example (s : Ptr) (b : BlockId) (hb : s.block = some b) (v : Pad) : True := by
  fail_if_success
    have : EUpd (up (pts s 1 v.b) ⋆ up (pts (s.add 8) 8 v.w)) (up (pts s 8 v)) := by
      fsym_entail; done
  trivial

/-! ## No failure cached under a limit (`limitedRun`)

A struct nested deeper than the nesting budget of a field's derivation (`encFieldOf?`, 8) gets no
field; the structs inside it, queried after it in the same run, still get theirs (the failures
under the limit are not cached). -/

/-- A word, then structs of one struct field each. -/
structure N0 where
  w : BitVec 64

instance : Zig.Enc N0 :=
  Zig.Enc.record 8 8 (fun (v : N0) => (v.w))
    (fun t => ({ w := t } : N0))
    (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (BitVec 64)))

structure N1 where
  x : N0

instance : Zig.Enc N1 :=
  Zig.Enc.record 8 8 (fun (v : N1) => (v.x))
    (fun t => ({ x := t } : N1))
    (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (N0)))

structure N2 where
  x : N1

instance : Zig.Enc N2 :=
  Zig.Enc.record 8 8 (fun (v : N2) => (v.x))
    (fun t => ({ x := t } : N2))
    (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (N1)))

structure N3 where
  x : N2

instance : Zig.Enc N3 :=
  Zig.Enc.record 8 8 (fun (v : N3) => (v.x))
    (fun t => ({ x := t } : N3))
    (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (N2)))

structure N4 where
  x : N3

instance : Zig.Enc N4 :=
  Zig.Enc.record 8 8 (fun (v : N4) => (v.x))
    (fun t => ({ x := t } : N4))
    (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (N3)))

structure N5 where
  x : N4

instance : Zig.Enc N5 :=
  Zig.Enc.record 8 8 (fun (v : N5) => (v.x))
    (fun t => ({ x := t } : N5))
    (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (N4)))

structure N6 where
  x : N5

instance : Zig.Enc N6 :=
  Zig.Enc.record 8 8 (fun (v : N6) => (v.x))
    (fun t => ({ x := t } : N6))
    (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (N5)))

structure N7 where
  x : N6

instance : Zig.Enc N7 :=
  Zig.Enc.record 8 8 (fun (v : N7) => (v.x))
    (fun t => ({ x := t } : N7))
    (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (N6)))

structure N8 where
  x : N7

instance : Zig.Enc N8 :=
  Zig.Enc.record 8 8 (fun (v : N8) => (v.x))
    (fun t => ({ x := t } : N8))
    (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (N7)))

structure N9 where
  x : N8

instance : Zig.Enc N9 :=
  Zig.Enc.record 8 8 (fun (v : N9) => (v.x))
    (fun t => ({ x := t } : N9))
    (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (N8)))

open Lean Meta Zig.Auto in
/-- **No field failure cached under the nesting budget** (`encFieldOf?`): `N9`'s word is past
the budget; `N2`'s, queried next in the same run, is found. -/
example : True := by
  run_tac withRunCaches do
    let w := mkApp (mkConst ``BitVec) (mkNatLit 64)
    let word (T : Name) := do
      let enc (U : Expr) := synthInstance (mkApp (mkConst ``Zig.Enc) U)
      encFieldOf? (mkConst T) w (← enc (mkConst T)) (← enc w) 0
    if (← word ``N9).isSome then
      throwError "N9's word within the nesting budget: deepen the chain"
    if (← word ``N2).isNone then
      throwError "N2's word: the failure under the nesting budget was cached"
  trivial

/-! ## Requested knowledge across a successful raw-to-typed view -/

theorem fba_encode_size (v : Fba) : (Enc.encode v).size = 24 := by
  change (Enc.fields 24 [(0, Enc.encode v.end_index), (8, Enc.encode v.buffer)]).size = 24
  apply fields_size
  simp only [partSizes, List.map_cons, List.map_nil, LawfulEnc.size_encode]
  decide

/-- An opaque command needs both exact fields and address knowledge after folding. Every
unrelated resource remains in the explicit frame; the command cannot be solved by inlining. -/
theorem view_step_known_frame (p : Ptr) (b : BlockId) (hb : p.block = some b)
    (A : Nat) (v : Fba) (ha : (A + p.off.toNat) % 8 = 0) (R : FAssn) (op : MemM Unit)
    (hStep : FTotalTriple
      ((up (pts p 8 v.end_index) ⋆ up (pts (p.add 8) 8 v.buffer)) ⋆ known b A)
      op (fun _ =>
        (up (pts p 8 v.end_index) ⋆ up (pts (p.add 8) 8 v.buffer)) ⋆ known b A)) :
    FTotalTriple (up (bytesAt p A 24 .stack (Enc.encode v)) ⋆ R) op
      (fun _ => ((up (pts p 8 v.end_index) ⋆ up (pts (p.add 8) 8 v.buffer)) ⋆
        known b A) ⋆ R) := by
  have hsize := fba_encode_size v
  fsym [hStep]

/-- Repeated knowledge remains repeated inside one combined demand. The heap fields and
arbitrary exclusive frame are each retained once, without contracting their occurrences. -/
theorem view_step_known_twice (p : Ptr) (b : BlockId) (hb : p.block = some b)
    (A : Nat) (v : Fba) (ha : (A + p.off.toNat) % 8 = 0) (R : FAssn) (op : MemM Unit)
    (hStep : FTotalTriple
      ((up (pts p 8 v.end_index) ⋆ up (pts (p.add 8) 8 v.buffer)) ⋆ (known b A ⋆ known b A))
      op (fun _ =>
        (up (pts p 8 v.end_index) ⋆ up (pts (p.add 8) 8 v.buffer)) ⋆
          (known b A ⋆ known b A))) :
    FTotalTriple (up (bytesAt p A 24 .stack (Enc.encode v)) ⋆ R) op
      (fun _ => ((up (pts p 8 v.end_index) ⋆ up (pts (p.add 8) 8 v.buffer)) ⋆
        (known b A ⋆ known b A)) ⋆ R) := by
  have hsize := fba_encode_size v
  fsym [hStep]

/-- Existing knowledge is counted once against the FULL requested multiplicity. The view
must derive one missing copy; it must not cover an additional request with the old copy twice. -/
theorem view_step_existing_known_twice (p : Ptr) (b : BlockId) (hb : p.block = some b)
    (A : Nat) (v : Fba) (ha : (A + p.off.toNat) % 8 = 0) (R : FAssn) (op : MemM Unit)
    (hStep : FTotalTriple
      ((up (pts p 8 v.end_index) ⋆ up (pts (p.add 8) 8 v.buffer)) ⋆ (known b A ⋆ known b A))
      op (fun _ =>
        (up (pts p 8 v.end_index) ⋆ up (pts (p.add 8) 8 v.buffer)) ⋆
          (known b A ⋆ known b A))) :
    FTotalTriple ((up (bytesAt p A 24 .stack (Enc.encode v)) ⋆ known b A) ⋆ R) op
      (fun _ => ((up (pts p 8 v.end_index) ⋆ up (pts (p.add 8) 8 v.buffer)) ⋆
        (known b A ⋆ known b A)) ⋆ R) := by
  have hsize := fba_encode_size v
  fsym [hStep]

/-- A rejected update's other block must not choose closePre's structural view or supply
its knowledge. Only the successful update's local combined demand is used. -/
theorem return_update_known_frame (p q : Ptr) (b c : BlockId)
    (hb : p.block = some b) (hq : q.block = some c) (hne : b ≠ c)
    (A B : Nat) (v w : Fba) (ha : (A + p.off.toNat) % 8 = 0) (R T : FAssn)
    (bad : EUpd
      ((up (pts q 8 w.end_index) ⋆ up (pts (q.add 8) 8 w.buffer)) ⋆ known c B) T)
    (good : EUpd
      ((up (pts p 8 v.end_index) ⋆ up (pts (p.add 8) 8 v.buffer)) ⋆ known b A) T) :
    FTotalTriple (up (bytesAt p A 24 .stack (Enc.encode v)) ⋆ R)
      (pure ()) (fun _ => T ⋆ R) := by
  have hsize := fba_encode_size v
  fsym [bad, good]

/-- closePre can view a residual precondition after committing a real knowledge update.
Its actual state already has both copies, so the full demand must not add either again. -/
theorem return_update_known_existing_twice (p : Ptr) (b : BlockId) (hb : p.block = some b)
    (A : Nat) (v : Fba) (ha : (A + p.off.toNat) % 8 = 0) (R T : FAssn)
    (update : EUpd
      ((up (pts p 8 v.end_index) ⋆ up (pts (p.add 8) 8 v.buffer)) ⋆ (known b A ⋆ known b A)) T) :
    FTotalTriple ((up (bytesAt p A 24 .stack (Enc.encode v)) ⋆ known b A) ⋆ R)
      (pure ()) (fun _ => T ⋆ R) := by
  have hsize := fba_encode_size v
  fsym [update]

/-- A zero-sized lawful encoding still folds without a knowledge request or a new
positive-size premise on the successful view. -/
theorem zero_view_no_request {T : Type} [Enc T] [LawfulEnc T] (v : T)
    (hz : Enc.size T = 0) (p : Ptr) (A S a : Nat)
    (ha : (A + p.off.toNat) % a = 0) (R : FAssn) (op : MemM Unit)
    (hStep : FTotalTriple (up (pts p a v)) op (fun _ => up (pts p a v))) :
    FTotalTriple (up (bytesAt p A S .stack (Enc.encode v)) ⋆ R)
      op (fun _ => up (pts p a v) ⋆ R) := by
  fsym [hStep]

set_option linter.unusedVariables false in
/-- The first address can be preserved, but the actual last known-only failure is not
reclassified as a hint or silently dropped from the demand. -/
example (p : Ptr) (b : BlockId) (hb : p.block = some b)
    (A S : Nat) (K : BlockKind) (bs : Array Byte) (hn : 0 < bs.size) : True := by
  fail_if_success
    have : EUpd (up (bytesAt p A S K bs))
        (up (bytesAt p A S K bs) ⋆ (known b A ⋆ known b (A + 1))) := by
      fsym_entail
  trivial

open Lean Meta Zig.Auto in
/-- The consumer contract retains the true target, including a known-only, opaque or
multi-atom target. Prefix multiplicity is distinct from request deduplication. -/
example (b : BlockId) (A : Nat) (X R : FAssn) : True := by
  run_tac do
    let b := (← getLocalDeclFromUserName `b).toExpr
    let A := (← getLocalDeclFromUserName `A).toExpr
    let X := (← getLocalDeclFromUserName `X).toExpr
    let R := (← getLocalDeclFromUserName `R).toExpr
    let k ← mkAppM ``Zig.known #[b, A]
    let lastTarget ← mkAppM ``Zig.known #[b, ← mkAppM ``Nat.add #[A, mkNatLit 1]]
    let (target, hints) := viewDemand lastTarget
    unless target == lastTarget && hints.isEmpty do
      throwError "known-only failure became a hint"
    let (target, hints) := viewDemand (mkSep (mkSep k k) lastTarget)
    unless target == lastTarget && hints == #[k, k] do
      throwError "combined demand lost its true target or repeated knowledge"
    let (target, hints) := viewDemand (mkSep k X)
    unless target == X && hints == #[k] do
      throwError "opaque failed target was unfolded"
    let multiple := mkSep X R
    let (target, hints) := viewDemand (mkSep k multiple)
    unless target == multiple && hints == #[k] do
      throwError "multi-atom failed target was reduced to its last leaf"
    let (target, hints) := viewDemand multiple
    unless target == multiple && hints.isEmpty do
      throwError "ordinary multi-atom request changed"
  trivial

/-! ## The `LawfulEnc` of a type stored as an integer (`LawfulEnc.ofTag`)

The shapes the translator emits for enums and packed structs (`Air2Lean/Emit.lean`), with no
`LawfulEnc` instance: `fsym` derives it (`bitsLawfulEnc?`). An exhaustive enum: a tag of every
width, signed or not, with padding bits zero (`Pent`, the `u3` tag Zig gives five items) or the
extension (`Ext6`, `Zig.intEncExt`), at either byte order (`Wide`) and under an alignment cap
(`Cap`). A non-exhaustive enum (`Loose`, a structure of its bits; `LooseBig`, padded, big-endian).
A packed struct (`PFlags`, an enum field, padding bits and a cap; `PNest`, nested).
Fail closed: `Skew` decodes the tag of `.b` as `.a`; `Mixed` writes its padding sign-extended and
reads it zero-extended (the tag `4` of `.e` does not read back, kernel-checked below); `LooseOff`
reads its bits as another value; `PSwap` reads its fields at each other's offsets; `PFloat` has a
float field, whose NaN has no bits. None gets the law, and the stores of the first two fail. -/

inductive Tri where
  | a
  | b
  | c
  deriving Repr, Inhabited, DecidableEq

def Tri.toBits : Tri → BitVec 8
  | .a => (0 : BitVec 8)
  | .b => (1 : BitVec 8)
  | .c => (2 : BitVec 8)

def Tri.tags : Zig.TagTree Tri :=
  (.node (.node .nil 0 .a .nil) 1 .b (.node .nil 2 .c .nil))

def Tri.ofInt? (v : Int) : Option Tri := Zig.TagTree.find? Tri.tags v

instance : Zig.Enc Tri where
  size := 1
  align := 1
  encode v := Zig.Enc.encode v.toBits
  decode bs := do
    let b : BitVec 8 ← Zig.Enc.decode bs
    match Tri.ofInt? (Zig.val false b) with
    | some v => pure v
    | none => throw .illegal

theorem store_enum (q : Ptr) (v w : Tri) :
    FTotalTriple (up (pts q 1 v)) (Zig.store 1 q w) (fun _ => up (pts q 1 w)) := by
  fsym

/-- `enum(i8) { m = -1, z, p }`. -/
inductive Sign where
  | m
  | z
  | p
  deriving Repr, Inhabited, DecidableEq

def Sign.toBits : Sign → BitVec 8
  | .m => (-(1 : BitVec 8))
  | .z => (0 : BitVec 8)
  | .p => (1 : BitVec 8)

def Sign.tags : Zig.TagTree Sign :=
  (.node (.node .nil (-1) .m .nil) 0 .z (.node .nil 1 .p .nil))

def Sign.ofInt? (v : Int) : Option Sign := Zig.TagTree.find? Sign.tags v

instance : Zig.Enc Sign where
  size := 1
  align := 1
  encode v := Zig.Enc.encode v.toBits
  decode bs := do
    let b : BitVec 8 ← Zig.Enc.decode bs
    match Sign.ofInt? (Zig.val true b) with
    | some v => pure v
    | none => throw .illegal

theorem store_enum_signed (q : Ptr) (v w : Sign) :
    FTotalTriple (up (pts q 1 v)) (Zig.store 1 q w) (fun _ => up (pts q 1 w)) := by
  fsym

/-- `enum { a, b, c, d, e }`: Zig's tag `u3`, five padding bits zero. -/
inductive Pent where
  | a
  | b
  | c
  | d
  | e
  deriving Repr, Inhabited, DecidableEq

def Pent.toBits : Pent → BitVec 3
  | .a => (0 : BitVec 3)
  | .b => (1 : BitVec 3)
  | .c => (2 : BitVec 3)
  | .d => (3 : BitVec 3)
  | .e => (4 : BitVec 3)

def Pent.tags : Zig.TagTree Pent :=
  (.node (.node (.node .nil 0 .a .nil) 1 .b .nil) 2 .c (.node (.node .nil 3 .d .nil) 4 .e .nil))

def Pent.ofInt? (v : Int) : Option Pent := Zig.TagTree.find? Pent.tags v

instance : Zig.Enc Pent where
  size := 1
  align := 1
  encode v := Zig.Enc.encode v.toBits
  decode bs := do
    let b : BitVec 3 ← Zig.Enc.decode bs
    match Pent.ofInt? (Zig.val false b) with
    | some v => pure v
    | none => throw .illegal

theorem store_enum_padded (q : Ptr) (v w : Pent) :
    FTotalTriple (up (pts q 1 v)) (Zig.store 1 q w) (fun _ => up (pts q 1 w)) := by
  fsym

/-- `enum(i6) { m = -1, z, p }` of a dialect that stores the padding bits extended. -/
inductive Ext6 where
  | m
  | z
  | p
  deriving Repr, Inhabited, DecidableEq

def Ext6.toBits : Ext6 → BitVec 6
  | .m => (-(1 : BitVec 6))
  | .z => (0 : BitVec 6)
  | .p => (1 : BitVec 6)

def Ext6.tags : Zig.TagTree Ext6 :=
  (.node (.node .nil (-1) .m .nil) 0 .z (.node .nil 1 .p .nil))

def Ext6.ofInt? (v : Int) : Option Ext6 := Zig.TagTree.find? Ext6.tags v

instance : Zig.Enc Ext6 where
  size := 1
  align := 1
  encode v := (Zig.intEncExt .little true 6).encode v.toBits
  decode bs := do
    let b : BitVec 6 ← (Zig.intEncExt .little true 6).decode bs
    match Ext6.ofInt? (Zig.val true b) with
    | some v => pure v
    | none => throw .illegal

theorem store_enum_extended (q : Ptr) (v w : Ext6) :
    FTotalTriple (up (pts q 1 v)) (Zig.store 1 q w) (fun _ => up (pts q 1 w)) := by
  fsym

section
open scoped Zig.BigEndian

/-- `enum(u16) { a = 1, b = 0x100 }` of a big-endian translation. -/
inductive Wide where
  | a
  | b
  deriving Repr, Inhabited, DecidableEq

def Wide.toBits : Wide → BitVec 16
  | .a => (1 : BitVec 16)
  | .b => (256 : BitVec 16)

def Wide.tags : Zig.TagTree Wide :=
  (.node (.node .nil 1 .a .nil) 256 .b .nil)

def Wide.ofInt? (v : Int) : Option Wide := Zig.TagTree.find? Wide.tags v

instance : Zig.Enc Wide where
  size := 2
  align := 2
  encode v := Zig.Enc.encode v.toBits
  decode bs := do
    let b : BitVec 16 ← Zig.Enc.decode bs
    match Wide.ofInt? (Zig.val false b) with
    | some v => pure v
    | none => throw .illegal

theorem store_enum_big (q : Ptr) (v w : Wide) :
    FTotalTriple (up (pts q 2 v)) (Zig.store 2 q w) (fun _ => up (pts q 2 w)) := by
  fsym

end

inductive Skew where
  | a
  | b
  deriving Repr, Inhabited, DecidableEq

def Skew.toBits : Skew → BitVec 8
  | .a => (0 : BitVec 8)
  | .b => (1 : BitVec 8)

def Skew.tags : Zig.TagTree Skew :=
  (.node (.node .nil 0 .a .nil) 1 .a .nil)

def Skew.ofInt? (v : Int) : Option Skew := Zig.TagTree.find? Skew.tags v

instance : Zig.Enc Skew where
  size := 1
  align := 1
  encode v := Zig.Enc.encode v.toBits
  decode bs := do
    let b : BitVec 8 ← Zig.Enc.decode bs
    match Skew.ofInt? (Zig.val false b) with
    | some v => pure v
    | none => throw .illegal

example (q : Ptr) (v w : Skew) : True := by
  fail_if_success
    have bad : FTotalTriple (up (pts q 1 v)) (Zig.store 1 q w) (fun _ => up (pts q 1 w)) := by
      fsym
  trivial

inductive Mixed where
  | a
  | b
  | c
  | d
  | e
  deriving Repr, Inhabited, DecidableEq

def Mixed.toBits : Mixed → BitVec 3
  | .a => (0 : BitVec 3)
  | .b => (1 : BitVec 3)
  | .c => (2 : BitVec 3)
  | .d => (3 : BitVec 3)
  | .e => (4 : BitVec 3)

def Mixed.tags : Zig.TagTree Mixed :=
  (.node (.node (.node .nil 0 .a .nil) 1 .b .nil) 2 .c (.node (.node .nil 3 .d .nil) 4 .e .nil))

def Mixed.ofInt? (v : Int) : Option Mixed := Zig.TagTree.find? Mixed.tags v

instance : Zig.Enc Mixed where
  size := 1
  align := 1
  encode v := (Zig.intEncExt .little true 3).encode v.toBits
  decode bs := do
    let b : BitVec 3 ← (Zig.intEncExt .little false 3).decode bs
    match Mixed.ofInt? (Zig.val false b) with
    | some v => pure v
    | none => throw .illegal

/-- `Mixed` is not lawful: `.e` is written `0xfc` and reads back as no value. -/
example : ((Zig.Enc.decode (Zig.Enc.encode Mixed.e) : Zig.Result Mixed)).run =
    some (.error .unspecified) := by
  decide +kernel

example (q : Ptr) (v w : Mixed) : True := by
  fail_if_success
    have bad : FTotalTriple (up (pts q 1 v)) (Zig.store 1 q w) (fun _ => up (pts q 1 w)) := by
      fsym
  trivial

/-- A non-exhaustive `enum(u8) { a, _ }`. -/
structure Loose where
  bits : BitVec 8
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Loose where
  size := 1
  align := 1
  encode v := Zig.Enc.encode v.bits
  decode bs := do
    let b : BitVec 8 ← Zig.Enc.decode bs
    pure ⟨b⟩

/-- `enum(u16) { a = 1, b = 0x100 }` under an alignment cap of 1 (`Zig.intEncOf … (some 1)`). -/
inductive Cap where
  | a
  | b
  deriving Repr, Inhabited, DecidableEq

def Cap.toBits : Cap → BitVec 16
  | .a => (1 : BitVec 16)
  | .b => (256 : BitVec 16)

def Cap.tags : Zig.TagTree Cap :=
  (.node (.node .nil 1 .a .nil) 256 .b .nil)

def Cap.ofInt? (v : Int) : Option Cap := Zig.TagTree.find? Cap.tags v

instance : Zig.Enc Cap where
  size := 2
  align := 1
  encode v := (Zig.intEncOf .little 16 (some 1)).encode v.toBits
  decode bs := do
    let b : BitVec 16 ← (Zig.intEncOf .little 16 (some 1)).decode bs
    match Cap.ofInt? (Zig.val false b) with
    | some v => pure v
    | none => throw .illegal

/-- A non-exhaustive `enum(u12)`, stored big-endian. -/
structure LooseBig where
  bits : BitVec 12
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc LooseBig where
  size := 2
  align := 2
  encode v := (Zig.intEncOf .big 12).encode v.bits
  decode bs := do
    let b : BitVec 12 ← (Zig.intEncOf .big 12).decode bs
    pure ⟨b⟩

/-- A non-exhaustive enum that reads its bits as the next value. -/
structure LooseOff where
  bits : BitVec 8
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc LooseOff where
  size := 1
  align := 1
  encode v := Zig.Enc.encode v.bits
  decode bs := do
    let b : BitVec 8 ← Zig.Enc.decode bs
    pure ⟨b + 1⟩

instance : Zig.Packed Cap 16 where
  toBits := Cap.toBits
  ofBits b := (Cap.ofInt? (Zig.val false b)).getD default
  valid b := (Cap.ofInt? (Zig.val false b)).isSome

/-- `packed struct(u23) { on: bool, cap: Cap, n: i6 }` under an alignment cap of 1. -/
structure PFlags where
  on : Bool
  cap : Cap
  n : BitVec 6
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Packed PFlags 23 where
  toBits v := ((Zig.Packed.toBits v.on).setWidth 23 <<< 0) ||| ((Zig.Packed.toBits v.cap).setWidth 23 <<< 1) ||| ((Zig.Packed.toBits v.n).setWidth 23 <<< 17)
  ofBits b := { on := Zig.Packed.get b 0, cap := Zig.Packed.get b 1, n := Zig.Packed.get b 17 }
  valid b := Zig.Packed.validAt (Cap) b 1

instance : Zig.Enc PFlags where
  size := 3
  align := 1
  encode v := (Zig.intEncOf .little 23 (some 1)).encode (Zig.Packed.toBits v)
  decode bs := do
    let b : BitVec 23 ← (Zig.intEncOf .little 23 (some 1)).decode bs
    Zig.Packed.ofBits? b

/-- `packed struct(u32) { a: PFlags, b: u9 }`. -/
structure PNest where
  a : PFlags
  b : BitVec 9
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Packed PNest 32 where
  toBits v := ((Zig.Packed.toBits v.a).setWidth 32 <<< 0) ||| ((Zig.Packed.toBits v.b).setWidth 32 <<< 23)
  ofBits b := { a := Zig.Packed.get b 0, b := Zig.Packed.get b 23 }
  valid b := Zig.Packed.validAt (PFlags) b 0

instance : Zig.Enc PNest where
  size := 4
  align := 4
  encode v := Zig.Enc.encode (Zig.Packed.toBits v)
  decode bs := do
    let b : BitVec 32 ← Zig.Enc.decode bs
    Zig.Packed.ofBits? b

/-- Two `u8` fields read at each other's offsets. -/
structure PSwap where
  a : BitVec 8
  b : BitVec 8
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Packed PSwap 16 where
  toBits v := ((Zig.Packed.toBits v.a).setWidth 16 <<< 0) ||| ((Zig.Packed.toBits v.b).setWidth 16 <<< 8)
  ofBits b := { a := Zig.Packed.get b 8, b := Zig.Packed.get b 0 }

instance : Zig.Enc PSwap where
  size := 2
  align := 2
  encode v := Zig.Enc.encode (Zig.Packed.toBits v)
  decode bs := do
    let b : BitVec 16 ← Zig.Enc.decode bs
    Zig.Packed.ofBits? b

/-- `packed struct(u32) { x: f32 }`: a NaN's bits are undetermined. -/
structure PFloat where
  x : Float .f32
  deriving Inhabited

instance : Zig.Packed PFloat 32 where
  toBits v := ((Zig.Packed.toBits v.x).setWidth 32 <<< 0)
  ofBits b := { x := Zig.Packed.get b 0 }
  mask v := ((Zig.Packed.mask v.x).setWidth 32 <<< 0)

instance : Zig.Enc PFloat where
  size := 4
  align := 4
  encode v := Zig.Packed.encodeOf .little v
  decode bs := do
    let b : BitVec 32 ← Zig.Enc.decode bs
    Zig.Packed.ofBits? b

/-- A store and a load of a packed struct and of a non-exhaustive enum. -/
theorem store_load_packed (q : Ptr) (v w : PNest) :
    FTotalTriple (up (pts q 4 v)) (do Zig.store 4 q w; Zig.load PNest 4 q)
      (fun r => ⟪r = w⟫ ⋆ up (pts q 4 w)) := by
  fsym

theorem store_load_open (q : Ptr) (v w : Loose) :
    FTotalTriple (up (pts q 1 v)) (do Zig.store 1 q w; Zig.load Loose 1 q)
      (fun r => ⟪r = w⟫ ⋆ up (pts q 1 w)) := by
  fsym

open Lean Meta Zig.Auto in
/-- Exactly the types whose integer names each value get their law, a proof without `sorry` of the
law at the type's own encoding. -/
example : True := by
  run_tac do
    for (n, lawful) in [(``Tri, true), (``Sign, true), (``Pent, true), (``Ext6, true),
        (``Wide, true), (``Cap, true), (``Skew, false), (``Mixed, false), (``Loose, true),
        (``LooseBig, true), (``LooseOff, false), (``PFlags, true), (``PNest, true),
        (``PSwap, false), (``PFloat, false)] do
      let U := mkConst n
      let inst ← synthInstance (mkApp (mkConst ``Zig.Enc) U)
      let r ← bitsLawfulEnc? U inst
      unless r.isSome == lawful do throwError "bitsLawfulEnc? {n}: expected {lawful}"
      if let some pf := r then
        unless !pf.hasSorry && (← isDefEq (← inferType pf) (mkApp2 (mkConst ``LawfulEnc) U inst)) do
          throwError "bitsLawfulEnc? {n}: not a proof of its law"
  trivial

end SepAuto.Structs
