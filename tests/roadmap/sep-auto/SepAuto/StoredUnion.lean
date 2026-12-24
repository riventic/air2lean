import ZigLean.Sep.Fsym.AutoAll

/-!
# Stored values whose encoding is lawful for some values only (`Enc.ReadsBack`)

std's wrappers of `Io.operate` keep a result `Cancelable!Operation.Result` in a stack slot and read
its parts back. The payload is a tagged union with error unions of declared sets in its arms, so it
has no `LawfulEnc`: its dictionary reads the errors of the sets only. The library's rules ask that
the dictionary of the read gives *this value* back (`Enc.ReadsBack`), and prove it from the shape:
error unions (`errorUnion`, `errorUnionW`, every width), optionals, structs (`Enc.record`) and
tagged unions (`Enc.tagged`), nested in any way (engine-ledger row stored-union-payload).

`takeCount` is the shape of std's `Io.File.writeStreaming`. Rejected: an error outside the set
of its arm, an arm that another arm's read claims, and a result claimed for another value.
-/

namespace SepAuto.StoredUnion

open Zig Zig.FAssn

/-- The outer and the inner error set. -/
abbrev outer : ErrorDomain := ⟨#["Canceled"], by decide, by decide⟩
abbrev inner : ErrorDomain := ⟨#["BrokenPipe", "DiskQuota"], by decide, by decide⟩

/-! ## A struct payload -/

/-- A payload with an error of a declared set in it: no `LawfulEnc`. -/
structure Outcome where
  n : Except ErrName (BitVec 64)

instance : Enc Outcome :=
  Enc.record 16 8 (fun v : Outcome => v.n) (fun t => ({ n := t } : Outcome))
    (Enc.Parts.last 0 (errorUnionEnc inner (inferInstance : Enc (BitVec 64))))

/-- The goal of the row: the payload's address, for a stored value. -/
theorem payloadPtr_ok (p : Ptr) (b : BlockId) (hb : p.block = some b) (A : Nat) (h0 : p.off = 0)
    (ha : A % 8 = 0) (v : BitVec 64) :
    FTotalTriple
      (up (bytesAt p A 24 .stack (Array.replicate 24 .undef)) ⋆ bext b 24 .stack)
      (do @Zig.store _ (errorUnionEnc outer inferInstance) 8 p
            (.ok ⟨.ok v⟩ : Except ErrName Outcome)
          let _ ← Zig.finiteTryPayloadPtr outer Outcome 8 p)
      (fun _ => up (pts p 8 (.ok ⟨.ok v⟩ : Except ErrName Outcome)) ⋆ bext b 24 .stack) := by
  fsym

/-- The payload's value through that address. -/
def through (p : Ptr) (v : Except ErrName Outcome) : MemM (Except ErrName Outcome) := do
  @Zig.store _ (errorUnionEnc outer inferInstance) 8 p v
  match ← Zig.finiteTryPayloadPtr outer Outcome 8 p with
  | .error _ => pure (.error (← Zig.finiteErrCodeAt outer Outcome 8 p))
  | .ok q => pure (.ok (← Zig.load Outcome 8 q))

/-- Every value that the dictionary reads back comes back. -/
theorem through_spec (p : Ptr) (b : BlockId) (hb : p.block = some b) (A : Nat) (h0 : p.off = 0)
    (ha : A % 8 = 0) (v : BitVec 64) (e : ErrName) (he : inner.names.contains e = true)
    (w : Except ErrName Outcome)
    (hw : w = .error "Canceled" ∨ w = .ok ⟨.ok v⟩ ∨ w = .ok ⟨.error e⟩) :
    FTotalTriple
      (up (bytesAt p A 24 .stack (Array.replicate 24 .undef)) ⋆ bext b 24 .stack)
      (through p w)
      (fun r => ⟪r = w⟫ ⋆ up (pts p 8 w) ⋆ bext b 24 .stack) := by
  fsym

/-! ## A tagged union payload, as generated -/

inductive Tag where | none | count | code
  deriving DecidableEq, Inhabited, Repr

def Tag.toBits : Tag → BitVec 2
  | .none => 0 | .count => 1 | .code => 2

def Tag.tags : TagTree Tag := .node (.node .nil 0 .none .nil) 1 .count (.node .nil 2 .code .nil)

def Tag.ofInt? (v : Int) : Option Tag := TagTree.find? Tag.tags v

instance : Packed Tag 2 where
  toBits := Tag.toBits
  ofBits b := (Tag.ofInt? (Zig.val false b)).getD default
  valid b := (Tag.ofInt? (Zig.val false b)).isSome

instance : Enc Tag where
  size := 1
  align := 1
  encode v := (intEncExt .little false 2).encode v.toBits
  decode bs := do
    let b : BitVec 2 ← (intEncExt .little false 2).decode bs
    match Tag.ofInt? (Zig.val false b) with
    | some v => pure v
    | none => throw .illegal

/-- `union(enum) { none, count: E!u64, code: u32 }`. -/
inductive Res where
  | none
  | count (v : Except ErrName (BitVec 64))
  | code (v : BitVec 32)
  | undef_code (v : BitVec 32) (written : List String)

def Res.tag : Res → Tag
  | .none => .none
  | .count _ => .count
  | .code _ => .code
  | .undef_code _ _ => .code

@[instance_reducible] def Res.encArms (d₀ : Enc (Except ErrName (BitVec 64))) (d₁ : Enc (BitVec 32)) :
    Enc.Arms Res Tag where
  parts v := match v with
    | .none => []
    | .count x₀ => [(0, d₀.encode x₀)]
    | .code x₀ => [(0, d₁.encode x₀)]
    | .undef_code _ _ => []
  decode t bs := match t with
    | .none => pure .none
    | .count => do pure (.count (← @Enc.decodeAt _ d₀ bs 0))
    | .code => do pure (.code (← @Enc.decodeAt _ d₁ bs 0))

instance : Enc Res :=
  Enc.tagged 24 8 16 (inferInstance : Enc Tag) Res.tag
    (Res.encArms (errorUnionEnc inner (inferInstance : Enc (BitVec 64))) (inferInstance : Enc (BitVec 32)))

/-- std's `writeStreaming` in the small: store the result of an operation, take the payload's
address, check the tag, read the arm. -/
def takeCount (p : Ptr) (r : Except ErrName Res) : MemM (Except ErrName (BitVec 64)) := do
  @Zig.store _ (errorUnionEnc outer inferInstance) 8 p r
  Zig.loadDiscardBytes 32 8 p
  match ← Zig.finiteTryPayloadPtr outer Res 8 p with
  | .error _ => pure (.error (← Zig.finiteErrCodeAt outer Res 8 p))
  | .ok q => do
    let u ← Zig.load Res 8 q
    if u.tag == .count then
      @Zig.load (Except ErrName (BitVec 64)) (errorUnionEnc inner inferInstance) 8 q
    else throw .panic

/-- The three outcomes as one hypothesis: the walk takes its cases where a side condition needs the
value, and each result comes back. -/
theorem takeCount_spec (p : Ptr) (b : BlockId) (hb : p.block = some b) (A : Nat) (h0 : p.off = 0)
    (ha : A % 8 = 0) (r : Except ErrName Res)
    (hr : r = .error "Canceled" ∨ (∃ n : BitVec 64, r = .ok (.count (.ok n))) ∨
      ∃ e, r = .ok (.count (.error e)) ∧ inner.names.contains e = true) :
    FTotalTriple
      (up (bytesAt p A 32 .stack (Array.replicate 32 .undef)) ⋆ bext b 32 .stack)
      (takeCount p r)
      (fun s => ⟪(s = .error "Canceled" ∧ r = .error "Canceled") ∨ r = .ok (.count s)⟫ ⋆
        up (pts p 8 r) ⋆ bext b 32 .stack) := by
  fsym

/-- The slot goes back after the read: `free` takes the whole block, whose union the read had split
into the payload's cell and the rest. -/
theorem takeCount_free (p : Ptr) (b : BlockId) (hb : p.block = some b) (A : Nat) (h0 : p.off = 0)
    (ha : A % 8 = 0) (n : BitVec 64) :
    FTotalTriple
      (up (bytesAt p A 32 .stack (Array.replicate 32 .undef)) ⋆ bext b 32 .stack)
      (do let r ← takeCount p (.ok (.count (.ok n)))
          Zig.free p
          pure r)
      (fun s => ⟪s = .ok n⟫) := by
  fsym

/-- The same in a thread's step (`CTriple`, as std's code runs): the store is local to the thread,
since its bytes are the block's (`ThreadLocal.store_readsBack`). -/
theorem takeCount_thread {Tgt : Type} (p : Ptr) (b : BlockId) (hb : p.block = some b) (A : Nat)
    (h0 : p.off = 0) (ha : A % 8 = 0) (n : BitVec 64) :
    CTriple (Tgt := Tgt)
      (up (bytesAt p A 32 .stack (Array.replicate 32 .undef)) ⋆ bext b 32 .stack)
      (ConcM.liftMem (takeCount p (.ok (.count (.ok n)))))
      (fun s => ⟪s = .ok n⟫ ⋆ up (pts p 8 (.ok (.count (.ok n)) : Except ErrName Res)) ⋆
        bext b 32 .stack) := by
  fsym

/-- An arm without a payload. -/
theorem void_arm (p : Ptr) (b : BlockId) (hb : p.block = some b) (A : Nat) (h0 : p.off = 0)
    (ha : A % 8 = 0) :
    FTotalTriple
      (up (bytesAt p A 32 .stack (Array.replicate 32 .undef)) ⋆ bext b 32 .stack)
      (do @Zig.store _ (errorUnionEnc outer inferInstance) 8 p (.ok .none : Except ErrName Res)
          @Zig.load (Except ErrName Res) (errorUnionEnc outer inferInstance) 8 p)
      (fun s => ⟪s = .ok .none⟫ ⋆ up (pts p 8 (.ok .none : Except ErrName Res)) ⋆ bext b 32 .stack) := by
  fsym

/-! ## Other shapes: error codes of another width, `anyerror`, an optional -/

/-- Every width of the error code (`--error-limit`), and a payload that is an error union itself. -/
theorem readsBack_width (bits : Nat) (hb : ValidErrBits bits) (v : BitVec 64) :
    FTotalTriple emp (pure () : MemM Unit) fun _ =>
      ⟪Enc.ReadsBack (Enc.errorUnionWithW bits (inferInstance : Enc (BitVec 64))).encode
        (errorUnionEncW bits outer (inferInstance : Enc (BitVec 64))) (.ok v)⟫ := by
  fsym

theorem readsBack_nested (v : BitVec 64) :
    FTotalTriple emp (pure () : MemM Unit) fun _ =>
      ⟪Enc.ReadsBack
        (Enc.errorUnionWith (Enc.errorUnionWith (inferInstance : Enc (BitVec 64)))).encode
        (errorUnionEnc outer (errorUnionEnc inner (inferInstance : Enc (BitVec 64)))) (.ok (.ok v))⟫ := by
  fsym

/-- An optional whose payload is an error union of a set. -/
theorem readsBack_optional (v : BitVec 64) :
    FTotalTriple emp (pure () : MemM Unit) fun _ =>
      ⟪Enc.ReadsBack (Enc.optionWith (Enc.errorUnionWith (inferInstance : Enc (BitVec 64)))).encode
        (Enc.optionWith (errorUnionEnc inner (inferInstance : Enc (BitVec 64)))) (some (.ok v))⟫ := by
  fsym

/-! ## An error set of the size std declares

A fact about membership in the set stays one atom: a goal beside it costs what it costs without. -/

/-- The errors of `Io.Operation.FileWriteStreaming`. -/
abbrev writing : ErrorDomain := ⟨#["AccessDenied", "BrokenPipe", "DeviceBusy", "DiskQuota",
  "FileBusy", "FileTooBig", "InputOutput", "LockViolation", "NoDevice", "NoSpaceLeft",
  "NotOpenForWriting", "PermissionDenied", "SystemResources", "Unexpected", "WouldBlock"],
  by decide, by decide⟩

theorem load_large_set (p : Ptr) (e : ErrName) (h : writing.names.contains e = true) :
    FTotalTriple (up (pts p 8 (.error e : Except ErrName (BitVec 64))))
      (@Zig.load (Except ErrName (BitVec 64)) (errorUnionEnc writing inferInstance) 8 p)
      (fun r => ⟪r = .error e⟫ ⋆ up (pts p 8 (.error e : Except ErrName (BitVec 64)))) := by
  fsym

/-! ## Rejected -/

set_option linter.unusedVariables false in
/-- An error that the set of its arm does not name: the encoding is undefined bytes. -/
example (p : Ptr) (b : BlockId) (hb : p.block = some b) (A : Nat) (h0 : p.off = 0)
    (ha : A % 8 = 0) (e : ErrName) : True := by
  fail_if_success
    have : FTotalTriple
        (up (bytesAt p A 32 .stack (Array.replicate 32 .undef)) ⋆ bext b 32 .stack)
        (takeCount p (.ok (.count (.error e))))
        (fun s => ⟪s = .error e⟫ ⋆ up (pts p 8 (.ok (.count (.error e)) : Except ErrName Res)) ⋆
          bext b 32 .stack) := by
      fsym
      done
  trivial

set_option linter.unusedVariables false in
/-- A wrong payload read: the arm `code` was stored, and its bytes are read as the arm `count`. -/
example (p : Ptr) (b : BlockId) (hb : p.block = some b) (A : Nat) (h0 : p.off = 0)
    (ha : A % 8 = 0) (c : BitVec 32) : True := by
  fail_if_success
    have : FTotalTriple
        (up (bytesAt p A 32 .stack (Array.replicate 32 .undef)) ⋆ bext b 32 .stack)
        (do @Zig.store _ (errorUnionEnc outer inferInstance) 8 p (.ok (.code c) : Except ErrName Res)
            match ← Zig.finiteTryPayloadPtr outer Res 8 p with
            | .error _ => throw .panic
            | .ok q => @Zig.load (Except ErrName (BitVec 64)) (errorUnionEnc inner inferInstance) 8 q)
        (fun _ => FAssn.ex fun bs => up (bytesAt p A 32 .stack bs) ⋆ bext b 32 .stack) := by
      fsym
      done
  trivial

set_option linter.unusedVariables false in
/-- A wrong value: the count that comes back is the stored one, not the next. -/
example (p : Ptr) (b : BlockId) (hb : p.block = some b) (A : Nat) (h0 : p.off = 0)
    (ha : A % 8 = 0) (n : BitVec 64) : True := by
  fail_if_success
    have : FTotalTriple
        (up (bytesAt p A 32 .stack (Array.replicate 32 .undef)) ⋆ bext b 32 .stack)
        (takeCount p (.ok (.count (.ok n))))
        (fun s => ⟪s = .ok (n + 1)⟫ ⋆ up (pts p 8 (.ok (.count (.ok n)) : Except ErrName Res)) ⋆
          bext b 32 .stack) := by
      fsym
      done
  trivial

end SepAuto.StoredUnion
