import Air2Lean.CanonCertificate
import Air2Lean.OpTable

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

A whole-array `load` of a local and its item may have instructions between them that only read
(`Raw.readPassable`); the item read takes the item's place.

* `evalMem_keeps`: an operation of that class (`readsOnly`) leaves every block of the memory as it was
  wherever it returns, for every function, environment and memory. `main` decodes every tag and checks
  that the rewrite's tags are the tags of these operations.
* `checked_undef`: the bounds check of the index between the two, and only item 0 defined. As
  `local_undef`: `.unspecified` before the fold, item 0 after it.
* `check_fails`: the same function with an index that the check rejects. Before the fold the model stops
  at the load, after it the function panics at the check, as natively. With every item defined both panic
  (`check_fails_defined`): the check is not lost.
* `write_between`, `call_between`: a store to the item, or a call whose oracle writes the memory, in the
  place of the check. The function before the fold returns the old item and the one after it the new one,
  so the fold is wrong there; `main` checks that the rewrite leaves both alone.
-/

namespace CanonItemReads

open Air2Lean Air2Lean.Sem

/-! ## An operation of the class keeps the blocks -/

section Keeps
open Zig

/-- Where `x` returns, every block of the memory is what it was. -/
structure Keeps {α : Type} (x : MemM α) : Prop where
  run : ∀ m a m', (x.run m).run = some (.ok (a, m')) → m'.blocks = m.blocks

namespace Keeps

theorem still {α : Type} {x : MemM α} (h : StillM x) : Keeps x := ⟨fun m a m' hr => by
  rcases h m with h | ⟨e, h⟩ | ⟨b, h⟩ <;> rw [h] at hr <;> cases hr
  rfl⟩

theorem lift {α : Type} (x : Result α) : Keeps (StateT.lift x : MemM α) := still (StillM.lift x)

theorem pure {α : Type} (a : α) : Keeps (Pure.pure a : MemM α) := still (StillM.pure a)

theorem throw {α : Type} (e : Zig.Error) : Keeps (MonadExcept.throw e : MemM α) := ⟨fun _ _ _ hr => by cases hr⟩

theorem get : Keeps (MonadState.get : MemM Mem) := ⟨fun _ _ _ hr => by cases hr; rfl⟩

theorem bind {α β : Type} {x : MemM α} {k : α → MemM β} (hx : Keeps x) (hk : ∀ a, Keeps (k a)) :
    Keeps (x >>= k) := ⟨fun m b m' hr => by
  rw [StateT.run_bind, Result.run_bind'] at hr
  rcases h : (x.run m).run with _ | (e | ⟨a, m₁⟩) <;> simp only [h] at hr
  · cases hr
  · cases hr
  · exact ((hk a).run m₁ b m' hr).trans (hx.run m a m₁ h)⟩

theorem map {α β : Type} (g : α → β) {x : MemM α} (hx : Keeps x) : Keeps (g <$> x) := by
  rw [← bind_pure_comp]
  exact hx.bind fun _ => .pure _

theorem ite {α : Type} {c : Prop} [Decidable c] {x y : MemM α} (hx : Keeps x) (hy : Keeps y) :
    Keeps (if c then x else y) := by split <;> assumption

/-- A read adds its record to the footprint and moves its thread's clock. -/
theorem loadBytes (p : Ptr) (n al : Nat) : Keeps (Zig.loadBytes p n al .read) := by
  refine .bind .get fun m => .bind (.lift _) fun ⟨b, blk, o⟩ => .bind ?_ fun _ => .pure _
  refine .ite (.pure _) ⟨fun m a m' hr => ?_⟩
  simp only [Zig.recordAccess, StateT.run_bind, StateT.run_get, pure_bind] at hr
  split at hr <;> cases hr
  rfl

theorem load {α : Type} [Enc α] (al : Nat) (p : Ptr) : Keeps (Zig.load α al p) :=
  (loadBytes ..).bind fun _ => .bind .get fun _ => .lift _

theorem loadAs (f : Func) (t : TyId) (p : Ptr) (al : Nat) : Keeps (Sem.loadAs f t p al) := by
  have enc : Keeps (Sem.loadEnc f t p al) := by
    unfold Sem.loadEnc
    split
    · exact .load ..
    · exact .lift _
  unfold Sem.loadAs
  split
  · unfold Sem.loadInt
    split
    · exact (load ..).bind fun _ => .pure _
    · exact .lift _
  · unfold Sem.withBoolEnc
    have loose (e : Enc Bool) : Keeps (@Zig.load Bool e al p) := @load Bool e al p
    split <;> exact (loose _).bind fun _ => .pure _
  · exact .ite (withPtrEnc_ind (motive := Keeps) (.lift _) fun w =>
      (@load _ (Zig.ptrEnc w) ..).bind fun _ => .pure _) enc
  · exact enc

theorem checkSentinelIndex {n : Nat} (a b : BitVec n) : Keeps (Zig.checkSentinelIndex a b) :=
  .ite (.pure _) (.throw _)

theorem checkIndex {n : Nat} (a b : BitVec n) : Keeps (Zig.checkIndex a b) := .ite (.pure _) (.throw _)

theorem checkBound (f : Func) (t : TyId) (k : BitVec 64) : Keeps (Sem.checkBound f t k) := by
  unfold Sem.checkBound
  split
  · exact .ite (checkSentinelIndex ..) (checkIndex ..)
  · exact .pure _

theorem checkCount (f : Func) (t : TyId) (k : BitVec 64) : Keeps (Sem.checkCount f t k) :=
  .ite (checkBound ..) ((checkBound ..).bind fun _ => .lift _)

theorem ptrAddr (p : Ptr) : Keeps (Zig.ptrAddr p) := .still (ptrAddr_still p)

theorem checkAlign (b : Nat) (p : Ptr) : Keeps (Zig.checkAlign b p) :=
  .ite (.pure _) ((ptrAddr p).bind fun _ => .ite (.throw _) (.pure _))

theorem ptrFromAddr (n : Nat) : Keeps (Zig.ptrFromAddr n) := by
  refine .bind .get fun m => ?_
  dsimp only
  repeat' split
  all_goals exact .pure _

/-- A cast reads the memory at most: the address of a block. -/
theorem bitcast (f : Func) (env : Sem.Env) (id : InstId) (ty : TyId) (s : Bool) (a : Val) :
    Keeps (evalMem f env ⟨id, ty, .bitcast s a⟩) := by
  simp only [evalMem]
  repeat' first
    | exact .lift _
    | exact .pure _
    | exact .throw _
    | exact ptrAddr _
    | exact checkAlign _ _
    | exact ptrFromAddr _
    | exact .map _ (ptrFromAddr _)
    | exact .still (.of_silent (ptrRequireNonNull_silent _))
    | exact .still (ptrIsNull_still _)
    | with_reducible refine .bind ?_ fun _ => ?_
    | with_reducible refine .ite ?_ ?_
    | split
    | exact checkBound _ _ _
    | unfold lanePtrAt | unfold nullCast | unfold nullConv | unfold nullPtrOfAddr | unfold ptrOfAddr | unfold castPtr
    | unfold alignTo | unfold addrOf | unfold Zig.ptrAddrOf | unfold Zig.ptrFromAddrNullable
    | unfold Zig.optPtrAddr | unfold Zig.optPtrAddrOf | unfold optPtrOfAddr
    | unfold Zig.optPtrFromAddr | unfold sliceCast
    | unfold Zig.ptrToOptional | unfold Zig.checkAddr | unfold Option.forM

end Keeps

/-- The operations that `Raw.readPassable` passes by their tag: those that change no memory
(`DupCheck.stillOp`), casts and plain reads. -/
def readsOnly : Op → Bool
  | .bitcast .. | .load .. | .ptrElemVal .. | .sliceElemVal .. => true
  | op => DupCheck.stillOp op

theorem evalMem_keeps (f : Func) (env : Sem.Env) (id : InstId) (ty : TyId) {op : Op}
    (h : readsOnly op = true) : Keeps (evalMem f env ⟨id, ty, op⟩) := by
  cases op
  case bitcast s a => exact .bitcast ..
  case load p =>
    simp only [evalMem]
    split
    · refine .bind (.lift _) fun ⟨q, a⟩ => .bind (.loadBytes ..) fun bs => ?_
      split
      · exact .lift _
      · exact .throw _
    · exact .bind (.lift _) fun ⟨q, a⟩ => .loadAs ..
  case ptrElemVal p k =>
    simp only [evalMem]
    refine .bind (.lift _) fun ⟨q, a⟩ => .bind (.lift _) fun j => ?_
    split
    · exact .bind (.checkCount ..) fun _ => .loadAs ..
    · exact .lift _
  case sliceElemVal p k =>
    simp only [evalMem]
    refine .bind (.lift _) fun ⟨q, a⟩ => .bind (.lift _) fun j => ?_
    split
    · exact .bind (.ite (.checkSentinelIndex ..) (.checkIndex ..)) fun _ => .loadAs ..
    · exact .lift _
  all_goals exact .still (DupCheck.evalMem_stillOp f env id ty h)

end Keeps

/-! ## Functions before and after the fold -/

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
def tBool : TyId := 9
/-- `[1]u8` and `*[1]u8`. -/
def tArr1 : TyId := 10
def tPArr1 : TyId := 11

def types : Array Ty := #[
  .void, .noreturn, .int false 8, .ptr "one" false tU8, .int false 64, .array 4 tU8 false,
  .ptr "one" false tArr, .ptr "one" false tU8, .ptr "one" false tArr, .bool, .array 1 tU8 false,
  .ptr "one" false tArr1]

def ptrLayout : Layout := { size := some 8, align := some 8, ptrAlign := some 1 }

def layouts : Array Layout := #[
  { size := some 0, align := some 1 }, {}, { size := some 1, align := some 1 }, ptrLayout,
  { size := some 8, align := some 8 }, { size := some 4, align := some 1 }, ptrLayout,
  { ptrLayout with ptrAlign := some 4 }, { ptrLayout with ptrAlign := some 4 },
  { size := some 1, align := some 1 }, { size := some 1, align := some 1 }, ptrLayout]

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

/-- `var a: [4]u8 = undefined; a[0] = x; return a[i];` for the parameters `x` and `i` (with `one`, of a
`[1]u8`, which is then all defined): the whole array, `between`, the item; with `fold`, one item read in
the item's place. -/
def itemAfter (fold one : Bool) (between : Array Inst) : Func :=
  fn #[tU8, tU64] (#[⟨0, tU8, .arg 0⟩, ⟨1, tU64, .arg 1⟩, ⟨2, if one then tPArr1 else tPArr, .alloc⟩,
      ⟨3, tPU8, .elemPtr (.inst 2) (.int tU64 0)⟩, ⟨4, tVoid, .store (.inst 3) (.inst 0)⟩] ++
    (if fold then #[] else #[⟨11, if one then tArr1 else tArr, .load (.inst 2)⟩]) ++ between ++
    #[⟨20, tU8, if fold then .ptrElemVal (.inst 2) (.inst 1) else .arrayElemVal (.inst 11) (.inst 1)⟩,
      ⟨21, tNoret, .ret (.inst 20)⟩])

/-- Sema's check of the index: `i < 4`, or a panic. -/
def bounds : Array Inst := #[⟨12, tBool, .cmp .lt (.inst 1) (.int tU64 4)⟩,
  ⟨13, tVoid, .block #[⟨14, tNoret, .condBr (.inst 12) #[⟨15, tNoret, .br 13 .void⟩] #[⟨16, tNoret, .unreach⟩]⟩]⟩]

/-- `a[0] = 5`. -/
def write : Array Inst := #[⟨12, tVoid, .store (.inst 3) (.int tU8 5)⟩]

def callG : Array Inst := #[⟨12, tVoid, .call (.func "canon.g" false) #[]⟩]

/-- An oracle whose every call fills every block with 5s. -/
def fill : Oracle := fun _ _ => do
  modify fun m => { m with blocks := m.blocks.map fun b => { b with bytes := b.bytes.map fun _ => .int 5 } }
  pure .void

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

/-- What the function returns for the item 9 and the index `i`. -/
def result (prog : Prog) (o : Oracle) (f : Func) (i : BitVec 64) : Option (Except Zig.Error Value) :=
  outcome (execFunc prog o f [.int false 8 9, .int false 64 i]) (memAt 4096)

set_option maxHeartbeats 400000 in
theorem checked_undef (prog : Prog) (hf : prog.framed "canon.f" = false) (o : Oracle) :
    result prog o (itemAfter false false bounds) 0 = some (.error .unspecified) ∧
      result prog o (itemAfter true false bounds) 0 = some (.ok (.int false 8 9)) := by
  constructor <;> cases ht : prog.entryTicked "canon.f" <;>
    simp only [result, List.append_toArray, List.cons_append, List.nil_append, ↓reduceIte, Bool.false_eq_true,
      outcome, execFunc, itemAfter, bounds, fn, argsOk, ht, hf, air_sem, types, layouts,
      ptrLayout, tVoid, tNoret, tU8, tPU8, tU64, tArr, tPArr, tArr1, tBool] <;>
    decide +kernel

set_option maxHeartbeats 400000 in
theorem check_fails (prog : Prog) (hf : prog.framed "canon.f" = false) (o : Oracle) :
    result prog o (itemAfter false false bounds) 7 = some (.error .unspecified) ∧
      result prog o (itemAfter true false bounds) 7 = some (.error .unreachable) := by
  constructor <;> cases ht : prog.entryTicked "canon.f" <;>
    simp only [result, List.append_toArray, List.cons_append, List.nil_append, ↓reduceIte, Bool.false_eq_true,
      outcome, execFunc, itemAfter, bounds, fn, argsOk, ht, hf, air_sem, types, layouts,
      ptrLayout, tVoid, tNoret, tU8, tPU8, tU64, tArr, tPArr, tArr1, tBool] <;>
    decide +kernel

set_option maxHeartbeats 400000 in
theorem check_fails_defined (prog : Prog) (hf : prog.framed "canon.f" = false) (o : Oracle) :
    result prog o (itemAfter false true bounds) 7 = some (.error .unreachable) ∧
      result prog o (itemAfter true true bounds) 7 = some (.error .unreachable) := by
  constructor <;> cases ht : prog.entryTicked "canon.f" <;>
    simp only [result, List.append_toArray, List.cons_append, List.nil_append, ↓reduceIte, Bool.false_eq_true,
      outcome, execFunc, itemAfter, bounds, fn, argsOk, ht, hf, air_sem, types, layouts,
      ptrLayout, tVoid, tNoret, tU8, tPU8, tU64, tArr, tArr1, tPArr1, tBool] <;>
    decide +kernel

theorem write_between (prog : Prog) (hf : prog.framed "canon.f" = false) (o : Oracle) :
    result prog o (itemAfter false true write) 0 = some (.ok (.int false 8 9)) ∧
      result prog o (itemAfter true true write) 0 = some (.ok (.int false 8 5)) := by
  constructor <;> cases ht : prog.entryTicked "canon.f" <;>
    simp only [result, List.append_toArray, List.cons_append, List.nil_append, ↓reduceIte, Bool.false_eq_true,
      outcome, execFunc, itemAfter, write, fn, argsOk, ht, hf, air_sem, types, layouts,
      ptrLayout, tVoid, tNoret, tU8, tPU8, tU64, tArr1, tPArr1] <;>
    decide +kernel

theorem call_between (prog : Prog) (hf : prog.framed "canon.f" = false) :
    result prog fill (itemAfter false true callG) 0 = some (.ok (.int false 8 9)) ∧
      result prog fill (itemAfter true true callG) 0 = some (.ok (.int false 8 5)) := by
  constructor <;> cases ht : prog.entryTicked "canon.f" <;>
    simp only [result, List.append_toArray, List.cons_append, List.nil_append, ↓reduceIte, Bool.false_eq_true,
      outcome, execFunc, itemAfter, callG, fill, callValue_memM, fn, argsOk, ht, hf, air_sem, types, layouts,
      ptrLayout, tVoid, tNoret, tU8, tPU8, tU64, tArr1, tPArr1] <;>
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

/-- `itemAfter false false` as raw AIR. -/
def rawBetween (between : Array RawInst) : RawFunc :=
  raw #[tU8, tU64] (#[arg tU8, { inst 1 "arg" tU64 with param := some 1 }, inst 2 "alloc" tPArr,
      inst 3 "ptr_elem_ptr" tPU8 #[.inst 2, .int tU64 0], inst 4 "store" tVoid #[.inst 3, .inst 0],
      inst 11 "load" tArr #[.inst 2]] ++ between ++
    #[inst 20 "array_elem_val" tU8 #[.inst 11, .inst 1], inst 21 "ret" tNoret #[.inst 20]])

def rawBounds : Array RawInst := #[inst 12 "cmp_lt" tBool #[.inst 1, .int tU64 4],
  { inst 13 "block" tVoid with body := #[{ inst 14 "cond_br" tNoret #[.inst 12] with
      thenBody := #[{ inst 15 "br" tNoret #[.void] with target := some 13 }],
      elseBody := #[inst 16 "unreach" tNoret] }] }]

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
  expect "the index checked after the load" (itemAfter false false bounds) (rawBetween rawBounds)
  expect "the index checked after the load, after the rewrite" (itemAfter true false bounds)
    (Raw.itemReads (rawBetween rawBounds))
  for (what, model, between) in [("a store", write, inst 12 "store" tVoid #[.inst 3, .int tU8 5]),
      ("a call", callG, { inst 12 "call" tVoid with callee := some (.func "canon.g" false) })] do
    let f := rawBetween #[between]
    expect s!"{what} after the load" (itemAfter false false model) f
    unless Raw.itemReads f == f do
      throw (IO.userError s!"canon item reads: a load is folded with its item past {what}")
  -- The tags that the rewrite passes are those of the operations that keep the memory's blocks.
  let passed := Raw.sinkPassTags ++ Raw.valueTags ++ Raw.readTags
  let keeps := decodedTags.filter fun t => (probeTag t).any readsOnly
  unless passed.all keeps.contains && keeps.all passed.contains do
    throw (IO.userError s!"canon item reads: the passed tags are not the operations that keep the memory: \
      {passed.filter (!keeps.contains ·)}, {keeps.filter (!passed.contains ·)}")
  IO.println s!"canon-item-reads: the {passed.size} passed tags are the operations that keep the memory"
  IO.println "canon-item-reads: a whole-array load stays where another thread can write the array"
  IO.println "canon-item-reads: an item pointer more aligned than the item read stays"
