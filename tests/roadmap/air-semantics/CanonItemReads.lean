import Air2Lean.CanonCertificate
import Air2Lean.Air.Normalize

/-!
What `Raw.itemReads` changes when it makes one item read of two instructions
(docs/architecture-audit/2026-12-24-narrowed-reads.md). Kernel-checked for every program in which
`canon.f` is no frame function and every call oracle; each statement gives the function before the
fold and the one after it on one memory:

* `whole_race`: a whole-array `load` through a parameter, then item 0, while another thread wrote item
  1 without synchronisation. Before the fold it is a data race (`.illegal`), after it the function
  returns item 0. The rewrite did fold this pair; `main` checks that it now leaves it alone.
* `local_undef`: the same pair on a local array of which only item 0 is defined. No other thread has
  the address, so the rewrite folds the pair. Before the fold the model stops at the load, because it
  decodes every item (`.unspecified`); after it the function returns item 0, as natively.
* `aligned_item`: an item pointer of alignment 4 and its `load`, at an address that is not aligned to
  4. Before the fold the load is `.illegal`; the item read loads with the item's own alignment and
  returns. The rewrite folded this pair too; `main` checks that it now leaves it alone
  (`itemPtrAligned`, the condition of the certificate's `Drop.foldOk`).
-/

namespace CanonItemReads

open Air2Lean Air2Lean.Sem

def tVoid : TyId := 0
def tNoret : TyId := 1
def tU8 : TyId := 2
def tPU8 : TyId := 3
def tU64 : TyId := 4
def tArr : TyId := 5
def tPArr : TyId := 6
/-- `*align(4) u8` and `*align(4) [4]u8`. -/
def tPU8A4 : TyId := 7
def tPArrA4 : TyId := 8

def types : Array Ty := #[
  .void, .noreturn, .int false 8, .ptr "one" false tU8, .int false 64, .array 4 tU8 false,
  .ptr "one" false tArr, .ptr "one" false tU8, .ptr "one" false tArr]

def ptrLayout : Layout := { size := some 8, align := some 8, ptrAlign := some 1 }

def layouts : Array Layout := #[
  { size := some 0, align := some 1 }, {}, { size := some 1, align := some 1 }, ptrLayout,
  { size := some 8, align := some 8 }, { size := some 4, align := some 1 }, ptrLayout,
  { ptrLayout with ptrAlign := some 4 }, { ptrLayout with ptrAlign := some 4 }]

def profile : BuildProfile :=
  { name := "abi64-le-v1", schema := 12, zigVersion := ZigVersion.v0_15_2.toString }

def fn (params : Array TyId) (body : Array Inst) : Func :=
  { dialect := .ofVersion .v0_15_2, name := "canon.f", params, ret := tU8, body, types, layouts,
    globals := #[], libmKey := profile.libmKey }

/-- `p.*[0]` of a `*[4]u8` as 0.15.2 emits it: the whole array, then the item. -/
def wholeBefore : Func :=
  fn #[tPArr] #[⟨0, tPArr, .arg 0⟩, ⟨1, tArr, .load (.inst 0)⟩,
    ⟨2, tU8, .arrayElemVal (.inst 1) (.int tU64 0)⟩, ⟨3, tNoret, .ret (.inst 2)⟩]

/-- `wholeBefore` with the pair folded. -/
def wholeAfter : Func :=
  fn #[tPArr] #[⟨0, tPArr, .arg 0⟩, ⟨2, tU8, .ptrElemVal (.inst 0) (.int tU64 0)⟩,
    ⟨3, tNoret, .ret (.inst 2)⟩]

/-- `var a: [4]u8 = undefined; a[0] = x; return a[0];` as 0.15.2 emits it. -/
def localBefore : Func :=
  fn #[tU8] #[⟨0, tU8, .arg 0⟩, ⟨1, tPArr, .alloc⟩, ⟨2, tPU8, .elemPtr (.inst 1) (.int tU64 0)⟩,
    ⟨3, tVoid, .store (.inst 2) (.inst 0)⟩, ⟨4, tArr, .load (.inst 1)⟩,
    ⟨5, tU8, .arrayElemVal (.inst 4) (.int tU64 0)⟩, ⟨6, tNoret, .ret (.inst 5)⟩]

/-- `localBefore` with the pair folded. -/
def localAfter : Func :=
  fn #[tU8] #[⟨0, tU8, .arg 0⟩, ⟨1, tPArr, .alloc⟩, ⟨2, tPU8, .elemPtr (.inst 1) (.int tU64 0)⟩,
    ⟨3, tVoid, .store (.inst 2) (.inst 0)⟩, ⟨5, tU8, .ptrElemVal (.inst 1) (.int tU64 0)⟩,
    ⟨6, tNoret, .ret (.inst 5)⟩]

/-- `p[0]` of a `*align(4) [4]u8` as 0.16.0 emits it: the item pointer has alignment 4. -/
def alignedBefore : Func :=
  fn #[tPArrA4] #[⟨0, tPArrA4, .arg 0⟩, ⟨1, tPU8A4, .elemPtr (.inst 0) (.int tU64 0)⟩,
    ⟨2, tU8, .load (.inst 1)⟩, ⟨3, tNoret, .ret (.inst 2)⟩]

/-- `alignedBefore` with the pair folded. -/
def alignedAfter : Func :=
  fn #[tPArrA4] #[⟨0, tPArrA4, .arg 0⟩, ⟨2, tU8, .ptrElemVal (.inst 0) (.int tU64 0)⟩,
    ⟨3, tNoret, .ret (.inst 2)⟩]

/-- Four defined bytes at the address `addr`. The main thread runs next to thread 1, which is not
joined; `fp`: the accesses so far. -/
def memAt (addr : Nat) (fp : Array Zig.FootprintEntry := #[]) : Zig.Mem :=
  { blocks := #[{ bytes := #[.int 7, .int 7, .int 7, .int 7], align := 1, kind := .heap, live := true,
                  addr }]
    clocks := #[#[1, 0], #[0, 1]]
    threads := #[{ spawner := 0, joined := true }, { spawner := 0, joined := false }]
    footprint := fp }

/-- Thread 1 wrote item 1, with no synchronisation after it. -/
def racing : Zig.Mem :=
  memAt 4096 #[{ tid := 1, clock := #[0, 1], block := 0, off := 1, len := 1, kind := .write }]

/-- What `x` does on the memory `m`: stuck (`none`), an error, or its value. -/
def outcome (x : Zig.MemM Value) (m : Zig.Mem) : Option (Except Zig.Error Value) :=
  match (x.run m).run with
  | none => none
  | some (.error e) => some (.error e)
  | some (.ok (v, _)) => some (.ok v)

theorem whole_race (prog : Prog) (hf : prog.framed "canon.f" = false) (o : Oracle) :
    outcome (execFunc prog o wholeBefore [.ptr ⟨some 0, 0⟩]) racing = some (.error .illegal) ∧
      outcome (execFunc prog o wholeAfter [.ptr ⟨some 0, 0⟩]) racing = some (.ok (.int false 8 7)) := by
  constructor <;> cases ht : prog.entryTicked "canon.f" <;>
    simp only [outcome, execFunc, wholeBefore, wholeAfter, fn, argsOk, ht, hf, air_sem, types, layouts, ptrLayout,
      tNoret, tU8, tU64, tArr, tPArr] <;>
    decide +kernel

theorem local_undef (prog : Prog) (hf : prog.framed "canon.f" = false) (o : Oracle) :
    outcome (execFunc prog o localBefore [.int false 8 9]) (memAt 4096) = some (.error .unspecified) ∧
      outcome (execFunc prog o localAfter [.int false 8 9]) (memAt 4096) = some (.ok (.int false 8 9)) := by
  constructor <;> cases ht : prog.entryTicked "canon.f" <;>
    simp only [outcome, execFunc, localBefore, localAfter, fn, argsOk, ht, hf, air_sem, types, layouts, ptrLayout,
      tVoid, tNoret, tU8, tPU8, tU64, tArr, tPArr] <;>
    decide +kernel

theorem aligned_item (prog : Prog) (hf : prog.framed "canon.f" = false) (o : Oracle) :
    outcome (execFunc prog o alignedBefore [.ptr ⟨some 0, 0⟩]) (memAt 4097) = some (.error .illegal) ∧
      outcome (execFunc prog o alignedAfter [.ptr ⟨some 0, 0⟩]) (memAt 4097) =
        some (.ok (.int false 8 7)) := by
  constructor <;> cases ht : prog.entryTicked "canon.f" <;>
    simp only [outcome, execFunc, alignedBefore, alignedAfter, fn, argsOk, ht, hf, air_sem, types, layouts, ptrLayout,
      tNoret, tU8, tU64, tArr, tPU8A4, tPArrA4] <;>
    decide +kernel

/-! ## The rewrite's own inputs -/

open Air2Lean.Raw

def inst (id : InstId) (tag : String) (ty : TyId) (args : Array Val := #[]) : RawInst :=
  { id, tag, ty := some ty, args, body := #[], thenBody := #[], elseBody := #[], cases := #[],
    target := none, param := none, callee := none, index := none, name := none, line := none,
    order := none, rmwOp := none, successOrder := none, failureOrder := none, op := none,
    mask := #[], asm := none, unsupported := false }

def raw (params : Array TyId) (body : Array RawInst) : RawFunc :=
  { schema := 12, version? := some .v0_15_2, profile, name := "canon.f", params, ret := tU8, body,
    types, layouts, globals := #[] }

def arg (ty : TyId) : RawInst := { inst 0 "arg" ty with param := some 0 }

def rawWhole : RawFunc :=
  raw #[tPArr] #[arg tPArr, inst 1 "load" tArr #[.inst 0],
    inst 2 "array_elem_val" tU8 #[.inst 1, .int tU64 0], inst 3 "ret" tNoret #[.inst 2]]

def rawLocal : RawFunc :=
  raw #[tU8] #[arg tU8, inst 1 "alloc" tPArr, inst 2 "ptr_elem_ptr" tPU8 #[.inst 1, .int tU64 0],
    inst 3 "store" tVoid #[.inst 2, .inst 0], inst 4 "load" tArr #[.inst 1],
    inst 5 "array_elem_val" tU8 #[.inst 4, .int tU64 0], inst 6 "ret" tNoret #[.inst 5]]

def rawAligned : RawFunc :=
  raw #[tPArrA4] #[arg tPArrA4, inst 1 "ptr_elem_ptr" tPU8A4 #[.inst 0, .int tU64 0],
    inst 2 "load" tU8 #[.inst 1], inst 3 "ret" tNoret #[.inst 2]]

end CanonItemReads

open Air2Lean CanonItemReads

def main : IO Unit := do
  let expect (what : String) (f : Func) (r : Raw.RawFunc) : IO Unit := do
    unless CanonCertificate.sameFunction f (← IO.ofExcept (normalizeCanonical r)) do
      throw (IO.userError s!"canon item reads: {what} decodes otherwise")
  expect "the whole-array load through a parameter" wholeBefore rawWhole
  unless Raw.itemReads rawWhole == rawWhole do
    throw (IO.userError "canon item reads: a whole-array load that can race is folded")
  expect "the local array" localBefore rawLocal
  expect "the local array after the rewrite" localAfter (Raw.itemReads rawLocal)
  expect "the aligned item" alignedBefore rawAligned
  unless Raw.itemReads rawAligned == rawAligned do
    throw (IO.userError "canon item reads: an item pointer that is more aligned than the item read is folded")
  IO.println "canon-item-reads: a whole-array load stays where another thread can write the array"
  IO.println "canon-item-reads: an item pointer more aligned than the item read stays"
