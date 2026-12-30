import Air2Lean.Sem
import ZigLean.Isa.Core

/-!
# Certificates of functions with inline assembly

The certificate's program answers its assembly blocks by a table (`AsmRun.table`): one row per block, the
site as the AIR has it and the generated definition `airIsa_<hash>` that the generated code calls there. The
generator writes the rows and one equation per row (`asm_<k>`), so the file of a certificate says which definition
answers which site. A site without a row is stuck, and a step of a stuck run equals no generated step: a missing row
fails the proof, and so does the row of another definition.

The step of a block is the wrapper of `Air2Lean/SemAsm.lean`, which `simp` unfolds to the emitted code's steps
(`ZigLean/Asm.lean`). What reads strings (the allowlist entry, whether an output is read-write) is a fact that the
kernel evaluates once per block.

This module names no instruction model: a certificate rests on the premise ASM-07 of an architecture through
the definitions of its own rows only. The rules of a block's fault (`Sem.afterFault`) are simp rules only where
this module is imported, that is in certificates with a block.
-/

open Zig

namespace Air2Lean

deriving instance ReflBEq, LawfulBEq for AsmSemantics
deriving instance ReflBEq, LawfulBEq for AsmLen
deriving instance ReflBEq, LawfulBEq for AsmAccess
deriving instance ReflBEq, LawfulBEq for AsmRegion
deriving instance ReflBEq for Endian
deriving instance ReflBEq for FloatSemantics
deriving instance ReflBEq for ZigVersion
deriving instance ReflBEq for Dialect

/-! ## The answers of a program -/

/-- Are `a` and `b` one block? The operands' values are no part of a site. What differs between two blocks
of a program comes first: the dialect is the program's. -/
def AsmSite.same (a b : AsmSite) : Bool :=
  let shape (os : Array AsmOperand) := os.map fun o => (o.constraint, o.name)
  a.outBits == b.outBits && (a.inBits == b.inBits && (a.source == b.source && (shape a.outputs == shape b.outputs &&
    (shape a.inputs == shape b.inputs && (a.clobbers == b.clobbers && (a.regions == b.regions && a.dialect == b.dialect))))))

theorem AsmSite.same_self (s : AsmSite) : s.same s = true := by
  simp only [AsmSite.same, BEq.rfl, Bool.and_self]

/-- A block and the function that answers for it. -/
abbrev AsmRow := AsmSite × (List (BitVec 128) → List (Array Zig.Byte) → Zig.Result AsmResult)

/-- The functions of a program's blocks: the first row of the site, and stuck without one. -/
def AsmRun.table : List AsmRow → AsmRun
  | [] => .none
  | r :: rest => fun s => if r.1.same s then r.2 else table rest s

theorem AsmRun.table_here (r : AsmRow) (rest : List AsmRow) : AsmRun.table (r :: rest) r.1 = r.2 := by
  simp only [AsmRun.table, AsmSite.same_self, ite_true]

theorem AsmRun.table_next {r : AsmRow} {rest : List AsmRow} {s : AsmSite} (h : r.1.same s = false) :
    AsmRun.table (r :: rest) s = AsmRun.table rest s := by
  simp only [AsmRun.table, h, Bool.false_eq_true, ite_false]

/-- What the program answers at the site `s` of the row `r` (`h`: no row before `r` is of its site). Each step is an
argument: the unifier would unfold the table and compare the sites' strings. -/
theorem AsmRun.answer {p : Program} {rows : List AsmRow} {r : AsmRow} {s : AsmSite} (hp : p.asm = .table rows)
    (hs : r.1 = s) (h : AsmRun.table rows r.1 = r.2) (regs : List (BitVec 128)) (bytes : List (Array Zig.Byte)) :
    p.asm s regs bytes = r.2 regs bytes := by
  rw [hp, ← hs, h]

namespace Sem

/-! ## The allowlist entry of a block -/

/-- What the wrapper reads of an allowlist entry. -/
def asmEntryOf (sem : AsmSemantics) (regions : List AsmRegion) (os : List String) : AsmAllowEntry :=
  { template := "", constraints := [], clobbers := [], target := "", semantics := sem, fault := .never, regions, os
    reason := "", reviewerNote := "" }

/-- Has `op` an allowlist entry with these semantics, regions and systems? -/
def asmEntryIs (arch : String) (op : Op) (sem : AsmSemantics) (regions : List AsmRegion) (os : List String) : Bool :=
  (op.asmAllowEntry? arch).any fun e => e.semantics == sem && (e.regions == regions && e.os == os)

/-- `evalAsm` with the entry's three fields. -/
def evalAsmAs (run : AsmRun) (f : Func) (env : Env) (ty : TyId) (sem : AsmSemantics) (regions : List AsmRegion)
    (os : List String) (source : String) (clobbers : Array String) (outputs inputs : Array AsmOperand) : MemM Value := do
  let outs ← StateT.lift (outputs.toList.mapM (asmOutput f env ty))
  let ins ← StateT.lift (inputs.toList.mapM (asmInput f env))
  runAsm (asmOps f) run f.types f.dialect (asmEntryOf sem regions os) source clobbers outs ins

theorem evalAsm_entry {f : Func} {ty : TyId} {source : String} {vol : Bool} {clobbers : Array String}
    {outputs inputs : Array AsmOperand} (sem : AsmSemantics) (regions : List AsmRegion) (os : List String)
    (h : asmEntryIs f.dialect.arch (.asm source vol clobbers outputs inputs) sem regions os = true)
    (run : AsmRun) (env : Env) (id : InstId) :
    evalAsm run f env ⟨id, ty, .asm source vol clobbers outputs inputs⟩ =
      evalAsmAs run f env ty sem regions os source clobbers outputs inputs := by
  unfold asmEntryIs at h
  simp only [evalAsm, evalAsmAs]
  cases he : (Op.asm source vol clobbers outputs inputs).asmAllowEntry? f.dialect.arch with
  | none => rw [he] at h; cases h
  | some e =>
    obtain ⟨_, _, _, _, sem', _, regions', os', _, _⟩ := e
    rw [he] at h
    simp only [Option.any_some, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl

/-! ## The values of a block's operands -/

variable (f : Func)

theorem asmOps_load : (asmOps f).load = loadAs f := rfl
theorem asmOps_ptr? : (asmOps f).ptr? = ptrOf? := rfl
theorem asmOps_ofPtr : (asmOps f).ofPtr = .ptr := rfl
theorem asmOps_void : (asmOps f).void = .void := rfl
theorem asmOps_nat?_int (s : Bool) (w : Nat) (x : BitVec w) : (asmOps f).nat? (.int s w x) = some x.toNat := rfl
theorem asmOps_store_int (t : TyId) (p : Zig.Ptr) (a : Nat) (s : Bool) (w : Nat) (x : BitVec w) :
    (asmOps f).store t p a (.int s w x) = storeInt f s x p a := rfl
theorem asmOps_store_ptr (t : TyId) (p : Zig.Ptr) (a : Nat) (q : Zig.Ptr) :
    (asmOps f).store t p a (.ptr q) = withPtrEnc f (StateT.lift stuck) fun e => @Zig.store Zig.Ptr e a p q := rfl

theorem asmDict?_int {f : Func} {t : TyId} {s : Bool} {w : Nat} (ht : f.types[t]? = some (.int s w))
    (h : (decide (0 < w) && decide (w ≤ 64)) = true) : asmDict? f t = some (intPacked s w) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hb : asmTyBits f.types t = w := by simp only [asmTyBits, ht]
  have h0 : (asmTyBits f.types t == 0) = false := by rw [hb]; exact beq_eq_false_iff_ne.2 (by omega)
  have h1 : decide (asmTyBits f.types t > 64) = false := by rw [hb]; exact decide_eq_false (by omega)
  simp only [asmDict?, h0, h1, Bool.false_and, Bool.or_self, Bool.false_eq_true, ite_false]
  simp only [packable?, packedOf, Func.noBody, ht]

/-- The register of an integer operand. -/
theorem asmOps_bits_int {f : Func} {t : TyId} {s : Bool} {w : Nat} (x : BitVec w)
    (ht : f.types[t]? = some (.int s w)) (h : (decide (0 < w) && decide (w ≤ 64)) = true) :
    (asmOps f).bits t (.int s w x) = pure (x.setWidth 128) := by
  show (match asmDict? f t with | some d => _ | none => _) = _
  rw [asmDict?_int ht h]
  show (if _ then pure ((if h : w = w then x.cast h else 0).setWidth 128) else _) = _
  simp [intPacked]

/-- The integer in the register of an output. -/
theorem asmOps_ofBits (t : TyId) (x : BitVec 128) : (asmOps f).ofBits t x = match f.types[t]? with
    | some (.int s w) => if (decide (0 < w) && decide (w ≤ 64)) = true then pure (.int s w (x.setWidth w)) else
        (match asmDict? f t with | some d => pure (@Zig.Packed.ofBits Value d.bits d.inst (x.setWidth d.bits)) | none => stuck)
    | _ => match asmDict? f t with | some d => pure (@Zig.Packed.ofBits Value d.bits d.inst (x.setWidth d.bits)) | none => stuck := by
  cases ht : f.types[t]? with
  | none => rfl
  | some ty =>
    cases ty with
    | int s w =>
      simp only
      split
      · next h =>
        show (match asmDict? f t with | some d => _ | none => _) = _
        rw [asmDict?_int ht h]; rfl
      · rfl
    | _ => rfl

/-- The run `r` after a block with the fault `c`. Two runs of one block reach it with their own `r`, so a run after a
fault has this one form (`isaFault_eq`), and what follows moves into `r`. -/
def afterFault {α : Type} (c : Option Zig.Isa.Fault) (r : Result α) : Result α :=
  match c with
  | none => r
  | some .trap => throw .trap
  | some .unspecified => throw .unspecified

theorem isaFault_eq {α : Type} (c : Option Zig.Isa.Fault) (x : α) : Zig.Asm.isaFault c x = afterFault c (pure x) := by
  match c with
  | none | some .trap | some .unspecified => rfl

theorem afterFault_bind {α β : Type} (c : Option Zig.Isa.Fault) (r : Result α) (k : α → Result β) :
    afterFault c r >>= k = afterFault c (r >>= k) := by
  match c with
  | none | some .trap | some .unspecified => rfl

theorem afterFault_map {α β : Type} (c : Option Zig.Isa.Fault) (r : Result α) (g : α → β) :
    g <$> afterFault c r = afterFault c (g <$> r) := by
  match c with
  | none | some .trap | some .unspecified => rfl

/-- A block that writes no memory location or one has nothing to compare. -/
theorem guard_nil : Zig.Asm.guard [] = pure () := rfl
theorem guard_one (l : Zig.Ptr × Nat) : Zig.Asm.guard [l] = pure () := rfl

/-- A value in a register and back. -/
theorem setWidth_register {w : Nat} (x : BitVec w) (h : decide (w ≤ 128) = true) : (x.setWidth 128).setWidth w = x := by
  rw [BitVec.setWidth_setWidth_of_le _ (of_decide_eq_true h), BitVec.setWidth_eq]

attribute [air_sem] evalAsmAs asmEntryOf asmOutput asmInput runAsm asmBlock asmFinish asmGuard asmOld asmNew asmStore
  asmRegionAt asmWriteRegions asmEnv asmTyBits asmOps_load asmOps_ptr? asmOps_ofPtr asmOps_void asmOps_nat?_int
  asmOps_store_int asmOps_store_ptr asmOps_bits_int asmOps_ofBits setWidth_register guard_nil guard_one ptrOf?
  List.filter_cons List.filter_nil List.map_cons List.map_nil List.zip_cons_cons List.zip_nil_right List.zip_nil_left
  List.length_cons List.length_nil List.isEmpty_cons List.isEmpty_nil List.append_nil List.find?_nil Option.elim_some
  Option.elim_none Option.isNone_some Option.join_some Option.join_none isaFault_eq afterFault_bind afterFault_map

end Sem

end Air2Lean
