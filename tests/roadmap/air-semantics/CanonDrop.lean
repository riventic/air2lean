import Air2Lean.CanonCertificate
import Air2Lean.SemItem
import Air2Lean.Air.Normalize

/-!
The boundaries of the drop theorems of `Air2Lean/SemDrop.lean` (V02) and the causal controls of
their native binding (`CanonCertificate.dropBound`).

Kernel-checked, for every program in which `canon.f` charges no stack frame (`Program.framed`: a
recursive memory function's frame, which the rewrites leave alone and which can overflow before
the body runs), call oracle and memory:

* `placeholder_not_equal`: dropping Sema's dead address-0 placeholder
  (`Raw.dropDeadAllocPlaceholders`) is no equality of `Sem.execFunc`. `Sem` gives the placeholder
  no meaning, so the function before the drop is stuck and the function after returns. The
  theorem for this rewrite is therefore the refinement `Drop.execFunc_drop_le`.
* `lanePtr_not_refined`: dropping a dead runtime lane pointer (`Raw.dropDeadRuntimeLanePtrs`) is
  not even that refinement. `Sem` checks the index of an item pointer against the vector's
  count where the pointer is formed, so the function before the drop is `.illegal` for an index
  past the count, and the function after returns. What holds is `≼` (`lanePtr_ub`, an instance
  of `Drop.execFunc_drop_ub`).
* `lanePtr_in_range`, `lanePtrPlain_in_range`: for an index inside the count, the function before
  the drop is stuck, both when the lane pointer type is a bit-pointer (`host_size` is the vector
  length, as the compiler exports it) and when the type entry has no `host_size`: the `bool`
  lanes have no byte of their own (`Sem.byteLanes`), so `Sem.checkCount` gives no item pointer
  into them whatever the pointer's type. `≼` holds in both (`lanePtr_ub`, `lanePtrPlain_ub`):
  the theorem asks nothing of the dropped pointer's type.

* `adj_ub`, `slice_ub`: what holds for `Raw.itemReads` on a pointer pair and on a slice pair is
  `≼` (`Drop.execFunc_drop_ub`), whose obligation `Drop.dropOk .ub` is satisfiable.

These are statements about `Sem`, not native miscompilations: the compiler generates no code
for either dropped instruction.

`main` (`lean --run`) checks that a dead placeholder and a dead runtime lane pointer decode as
nothing (`Raw.decodeRaw`), binds the drop of a placeholder that `Sem` runs to the refinement and checks that everything else stays unbound.
-/

namespace CanonDrop

open Air2Lean Air2Lean.Sem

def types : Array Ty := #[
  .void, .noreturn, .int false 8, .ptr "one" false 2, .int false 64, .bool, .vector 4 5,
  .ptr "one" false 6, .ptr "one" false 5, .array 4 2 false, .ptr "one" false 9,
  .ptr "slice" false 2, .ptr "one" false 5, .ptr "c" false 2, .ptr "one" false 2]

def ptrLayout : Layout := { size := some 8, align := some 8, ptrAlign := some 1 }

/-- Type 8 is the runtime lane pointer as Zig 0.14.1/0.15.2 export it (`host_size` is the vector
length); type 12 is the same entry without a `host_size`; 13 is `[*c]u8` and 14 its item pointer,
`*allowzero u8`. -/
def layouts : Array Layout := #[
  { size := some 0, align := some 1 }, {}, { size := some 1, align := some 1 }, ptrLayout,
  { size := some 8, align := some 8 }, { size := some 1, align := some 1 },
  { size := some 1, align := some 1 }, ptrLayout,
  { ptrLayout with runtimeLane := true, hostSize := 4 },
  { size := some 4, align := some 1 }, ptrLayout,
  { size := some 16, align := some 8, ptrAlign := some 1 }, { ptrLayout with runtimeLane := true },
  { ptrLayout with allowzero := true }, { ptrLayout with allowzero := true }]

/-- The raw functions' profile (`rawFn`); the decoder records its libm key in every function. -/
def profile : BuildProfile :=
  { name := "abi64-le-v1", schema := 12, zigVersion := ZigVersion.v0_15_2.toString }

def fn (params : Array TyId) (body : Array Inst) : Func :=
  { dialect := .ofVersion .v0_15_2, name := "canon.f", params, ret := 0, body, types, layouts,
    globals := #[], libmKey := profile.libmKey }

/-- `%0 = bitcast(*u8, @as(usize, 0))`, the placeholder, then `ret void`. -/
def placeholder : Func := fn #[] #[⟨0, 3, .bitcast false (.int 4 0)⟩, ⟨1, 1, .ret .void⟩]

def dropZero : InstId → Bool := (· == 0)

def keepAll : InstId → Bool := fun _ => false

/-- No fold, and no static types (the refinement `⊑` needs none). -/
def noFold : InstId → Option Drop.Fold := fun _ => none

def noTy : InstId → Option TyId := fun _ => none

theorem placeholder_ok : Drop.dropOk .le dropZero noFold noTy placeholder = true := by
  have hs : (slotsOf (Drop.dropFunc dropZero noFold placeholder) == slotsOf placeholder) = true := by
    simp [slotsOf, allocsBody, allocsInst, Drop.dropFunc, Func.withBody, Drop.dropBody, Drop.dropInst, Drop.fused,
      placeholder, fn, dropZero, noFold]
  rw [Drop.dropOk, hs]
  simp only [Drop.okBody, Drop.okInst, Drop.fused, Drop.stuckIn, Drop.isDebug,
    placeholder, fn, dropZero, noFold] <;> rfl

theorem placeholder_before (prog : Prog) (hf : prog.framed "canon.f" = false) (o : Oracle)
    (m : Zig.Mem) : ((execFunc prog o placeholder []).run m).run = none := by
  have hst : evalMem placeholder (fun _ => none) ⟨0, 3, .bitcast false (.int 4 0)⟩ =
      StateT.lift stuck :=
    Drop.evalMem_stuck (D := dropZero) (fun _ _ => rfl) 0 rfl
  have hs : slotsOf placeholder = [] := by simp [slotsOf, allocsBody, allocsInst, placeholder, fn]
  cases ht : prog.entryTicked "canon.f" <;>
    simp only [execFunc, ↓hs, allocSlots, placeholder, fn, argsOk, ht, hf, execBody, execInst] <;>
    simp only [placeholder, fn] at hst <;> simp only [evalStep_memM, hst] <;> rfl

theorem placeholder_after (prog : Prog) (hf : prog.framed "canon.f" = false) (o : Oracle)
    (m : Zig.Mem) :
    ((execFunc prog o (Drop.dropFunc dropZero noFold placeholder) []).run m).run ≠ none := by
  cases ht : prog.entryTicked "canon.f" <;>
    simp only [execFunc, Drop.dropFunc, Func.withBody, Drop.dropBody, Drop.dropInst, Drop.fused,
      placeholder, fn, dropZero, noFold, argsOk, ht, hf, air_sem] <;> simp <;> rfl

/-- Dropping the placeholder is no equality: before the drop the function is stuck. -/
theorem placeholder_not_equal (prog : Prog) (hf : prog.framed "canon.f" = false) (o : Oracle)
    (m : Zig.Mem) :
    (execFunc prog o placeholder []).run m ≠
      (execFunc prog o (Drop.dropFunc dropZero noFold placeholder) []).run m := by
  intro h
  exact placeholder_after prog hf o m (h ▸ placeholder_before prog hf o m)

/-- `%2 = ptr_elem_ptr(%0, %1)` of a `*@Vector(4, bool)` and a runtime index, of the type `t` and
never read, then `ret void`. -/
def lanePtrAt (t : TyId) : Func :=
  fn #[7, 4] #[⟨0, 7, .arg 0⟩, ⟨1, 4, .arg 1⟩, ⟨2, t, .elemPtr (.inst 0) (.inst 1)⟩, ⟨3, 1, .ret .void⟩]

/-- `%2` goes alone: nothing reads it. -/
def lanePtrFold : InstId → Option Drop.Fold := fun id => if id == 2 then some .alone else none

/-- `lanePtrAt t` without `%2`. -/
def lanePtrAfter : Func := fn #[7, 4] #[⟨0, 7, .arg 0⟩, ⟨1, 4, .arg 1⟩, ⟨3, 1, .ret .void⟩]

theorem lanePtrAt_drop (t : TyId) : Drop.dropFunc keepAll lanePtrFold (lanePtrAt t) = lanePtrAfter := by
  simp only [Drop.dropFunc, Func.withBody, Drop.dropBody, Drop.dropInst, Drop.fused, lanePtrAt,
    lanePtrAfter, fn, keepAll, lanePtrFold]
  rfl

/-- The static types of `lanePtrAt t`'s instructions. -/
def lanePtrTy (t : TyId) : InstId → Option TyId := fun id => #[7, 4, t, 1][id]?

theorem lanePtrAt_ok (t : TyId) :
    Drop.dropOk .ub keepAll lanePtrFold (lanePtrTy t) (lanePtrAt t) = true := by
  simp [Drop.dropOk, slotsOf, allocsBody, allocsInst, Drop.okBody, Drop.okInst, Drop.aloneOk, Drop.fused, Drop.dropFunc,
    Func.withBody, Drop.dropBody, Drop.dropInst, formation, freeBody, freeInst, freeOp, opVals,
    clearOf, freeVal,lanePtrAt, fn, keepAll, lanePtrFold, lanePtrTy]

/-- What holds for the dead item pointer is `≼`, whatever its type is: the function before the
drop is stuck, illegal, or has the outcome of the function after, for every program, oracle,
argument list and memory. -/
theorem lanePtrAt_ub (t : TyId) (prog : Prog) (o : Oracle) (args : List Value) :
    UbM (execFunc prog o (lanePtrAt t) args) (execFunc prog o lanePtrAfter args) :=
  lanePtrAt_drop t ▸ Drop.execFunc_drop_ub prog o (lanePtrAt t) args (lanePtrAt_ok t)

/-- `lanePtrAt` typed as the runtime lane pointer that the compiler exports (type 8). -/
def lanePtr : Func := lanePtrAt 8

/-- A vector pointer and the index 9, past the count 4. -/
def lanePtrArgs (p : Zig.Ptr) : List Value := [.ptr p, .int false 64 9]

theorem lanePtr_before (prog : Prog) (hf : prog.framed "canon.f" = false) (o : Oracle) (m : Zig.Mem)
    (p : Zig.Ptr) :
    ((execFunc prog o lanePtr (lanePtrArgs p)).run m).run = some (.error .illegal) := by
  cases ht : prog.entryTicked "canon.f" <;>
    simp only [execFunc, lanePtr, lanePtrAt,lanePtrArgs, fn, argsOk, ht, hf, air_sem] <;> simp <;> rfl

theorem lanePtr_after (prog : Prog) (hf : prog.framed "canon.f" = false) (o : Oracle) (m : Zig.Mem)
    (p : Zig.Ptr) :
    ∃ m', ((execFunc prog o lanePtrAfter (lanePtrArgs p)).run m).run = some (.ok (.void, m')) := by
  cases ht : prog.entryTicked "canon.f" <;>
    simp only [execFunc, lanePtrAfter, lanePtrArgs, fn, argsOk, ht, hf, air_sem] <;> simp <;>
    exact ⟨_, rfl⟩

open Lean.Order in
/-- Dropping the dead lane pointer is no refinement: before the drop an index past the count is
illegal behaviour in `Sem`, after it the function returns. -/
theorem lanePtr_not_refined (prog : Prog) (hf : prog.framed "canon.f" = false) (o : Oracle)
    (m : Zig.Mem) (p : Zig.Ptr) :
    ¬ (execFunc prog o lanePtr (lanePtrArgs p) ⊑ execFunc prog o lanePtrAfter (lanePtrArgs p)) := by
  intro h
  obtain ⟨m', hm'⟩ := lanePtr_after prog hf o m p
  have hb := lanePtr_before prog hf o m p
  have hle : (execFunc prog o lanePtr (lanePtrArgs p)).run m ⊑
      (execFunc prog o lanePtrAfter (lanePtrArgs p)).run m := h m
  have heq := Result.eq_of_le hle fun hs => by rw [hs] at hb; cases hb
  rw [heq, hm'] at hb
  cases hb

/-- What holds for the dead lane pointer is `≼` (`lanePtrAt_ub`). -/
theorem lanePtr_ub (prog : Prog) (o : Oracle) (args : List Value) :
    UbM (execFunc prog o lanePtr args) (execFunc prog o lanePtrAfter args) :=
  lanePtrAt_ub 8 prog o args

/-! ### An index inside the count

After the index check the instruction is stuck whatever the lane pointer's own type: the
vector's `bool` lanes have no byte of their own (`Sem.byteLanes`), so `Sem.checkCount` gives no
item pointer into them, also where the type entry without a `host_size` is a plain pointer to the
lane type. Neither matters to `Drop.execFunc_drop_ub`, which asks nothing of the type of a
pointer formation that goes alone. -/

/-- A vector pointer and the index 0. -/
def laneArgs (p : Zig.Ptr) : List Value := [.ptr p, .int false 64 0]

/-- With the exported type, the function before the drop is stuck at the lane pointer. -/
theorem lanePtr_in_range (prog : Prog) (hf : prog.framed "canon.f" = false) (o : Oracle)
    (m : Zig.Mem) (p : Zig.Ptr) :
    ((execFunc prog o lanePtr (laneArgs p)).run m).run = none := by
  cases ht : prog.entryTicked "canon.f" <;>
    simp only [execFunc, lanePtr, lanePtrAt,laneArgs, fn, argsOk, ht, hf, air_sem] <;> simp <;> rfl

/-- `lanePtr` with the lane pointer typed without a `host_size` (type 12). -/
def lanePtrPlain : Func := lanePtrAt 12

/-- That type is a plain pointer with a pointee layout, although it is marked a runtime lane
pointer. -/
theorem lanePtrPlain_ty : lanePtrPlain.plainPtr 12 = true ∧
    (pointee? lanePtrPlain 12).bind (layoutOf lanePtrPlain) = some (1, 1) :=
  ⟨rfl, rfl⟩

/-- The vector's `bool` lanes have no byte of their own. -/
theorem lanePtrPlain_noBytes : byteLanes lanePtrPlain 7 = false := rfl

/-- So `Sem` gives that lane pointer no value either: the function is stuck at it. -/
theorem lanePtrPlain_in_range (prog : Prog) (hf : prog.framed "canon.f" = false) (o : Oracle)
    (m : Zig.Mem) (p : Zig.Ptr) :
    ((execFunc prog o lanePtrPlain (laneArgs p)).run m).run = none := by
  cases ht : prog.entryTicked "canon.f" <;>
    simp only [execFunc, lanePtrPlain, lanePtrAt, laneArgs, fn, argsOk, ht, hf, air_sem] <;> simp <;> rfl

/-- `≼` holds for the plain-typed lane pointer too (`lanePtrAt_ub`). -/
theorem lanePtrPlain_ub (prog : Prog) (o : Oracle) (args : List Value) :
    UbM (execFunc prog o lanePtrPlain args) (execFunc prog o lanePtrAfter args) :=
  lanePtrAt_ub 12 prog o args

/-! ## `itemReads` folds only a `load` directly after its item pointer

`Raw.itemReads` folds `ptr_elem_ptr` and the `load` that is its only reader into one
`ptr_elem_val` at the load. It used to do so wherever the load was. `Sem` checks the index where
the pointer is formed, so with the load in a branch that does not run, the function before that
fold is `.illegal` for an index past the count and the function after it returns
(`itemReads_not_preserved`). The rewrite now requires the load directly after the pointer, and
`main` checks that it leaves this function alone
(docs/architecture-audit/canon-drop-rewrites.md). -/

/-- `%3 = ptr_elem_ptr(%0, %1)` of a `*[4]u8`, read only in the `then` branch of `%2`. -/
def itemBefore : Func :=
  fn #[10, 4, 5] #[⟨0, 10, .arg 0⟩, ⟨1, 4, .arg 1⟩, ⟨2, 5, .arg 2⟩, ⟨3, 3, .elemPtr (.inst 0) (.inst 1)⟩,
    ⟨4, 1, .condBr (.inst 2) #[⟨5, 2, .load (.inst 3)⟩, ⟨6, 1, .ret (.inst 5)⟩]
      #[⟨7, 1, .ret (.int 2 0)⟩]⟩]

/-- `itemBefore` with the pair folded at the load, as `Raw.itemReads` did before it required the
load directly after the pointer. -/
def itemAfter : Func :=
  fn #[10, 4, 5] #[⟨0, 10, .arg 0⟩, ⟨1, 4, .arg 1⟩, ⟨2, 5, .arg 2⟩,
    ⟨4, 1, .condBr (.inst 2) #[⟨5, 2, .ptrElemVal (.inst 0) (.inst 1)⟩, ⟨6, 1, .ret (.inst 5)⟩]
      #[⟨7, 1, .ret (.int 2 0)⟩]⟩]

def itemArgs (p : Zig.Ptr) : List Value := [.ptr p, .int false 64 9, .bool false]

theorem itemReads_before (prog : Prog) (hf : prog.framed "canon.f" = false) (o : Oracle)
    (m : Zig.Mem) (p : Zig.Ptr) :
    ((execFunc prog o itemBefore (itemArgs p)).run m).run = some (.error .illegal) := by
  cases ht : prog.entryTicked "canon.f" <;>
    simp only [execFunc, itemBefore, itemArgs, fn, argsOk, ht, hf, air_sem] <;> simp <;> rfl

theorem itemReads_after (prog : Prog) (hf : prog.framed "canon.f" = false) (o : Oracle)
    (m : Zig.Mem) (p : Zig.Ptr) :
    ∃ m', ((execFunc prog o itemAfter (itemArgs p)).run m).run =
      some (.ok (.int false 8 0, m')) := by
  cases ht : prog.entryTicked "canon.f" <;>
    simp only [execFunc, itemAfter, itemArgs, fn, argsOk, ht, hf, air_sem] <;> simp <;> exact ⟨_, rfl⟩

/-- Folding a `load` that is not directly after its item pointer does not preserve
`Sem.execFunc`. -/
theorem itemReads_not_preserved (prog : Prog) (hf : prog.framed "canon.f" = false) (o : Oracle)
    (m : Zig.Mem) (p : Zig.Ptr) :
    (execFunc prog o itemBefore (itemArgs p)).run m ≠ (execFunc prog o itemAfter (itemArgs p)).run m := by
  intro h
  obtain ⟨m', hm'⟩ := itemReads_after prog hf o m p
  rw [← h, itemReads_before prog hf o m p] at hm'
  cases hm'

/-! ## `itemReads` on an adjacent pair is still no equality (open finding)

With the load directly after the pointer, the fold still drops the pointer formation itself.
`Zig.ptrProject` is illegal behaviour unless the base and the result are both inside the base's
block (`getelementptr inbounds`); the folded `ptr_elem_val` loads from the item's address
without forming a pointer from the base. For a base one byte before its block and the index 1,
the function before the fold is `.illegal` and the function after it reads byte 0. -/

/-- `%2 = ptr_elem_ptr(%0, %1)` of a `*[4]u8`, then `%3 = load(%2)`. -/
def adjBefore : Func :=
  fn #[10, 4] #[⟨0, 10, .arg 0⟩, ⟨1, 4, .arg 1⟩, ⟨2, 3, .elemPtr (.inst 0) (.inst 1)⟩,
    ⟨3, 2, .load (.inst 2)⟩, ⟨4, 1, .ret (.inst 3)⟩]

/-- `adjBefore` after `Raw.itemReads` (`main` checks that it is). -/
def adjAfter : Func :=
  fn #[10, 4] #[⟨0, 10, .arg 0⟩, ⟨1, 4, .arg 1⟩, ⟨3, 2, .ptrElemVal (.inst 0) (.inst 1)⟩,
    ⟨4, 1, .ret (.inst 3)⟩]

/-- A pointer one byte before block 0. -/
def adjPtr : Zig.Ptr := ⟨some 0, -1⟩

/-- That pointer and the index 1. -/
def adjArgs : List Value := [.ptr adjPtr, .int false 64 1]

/-- One live block of four defined bytes. -/
def adjMem : Zig.Mem :=
  { blocks := #[{ bytes := #[.int 7, .int 7, .int 7, .int 7], align := 1, kind := .heap, live := true,
                  addr := 4096 }] }

theorem adj_before (prog : Prog) (hf : prog.framed "canon.f" = false) (o : Oracle) :
    ((execFunc prog o adjBefore adjArgs).run adjMem).run = some (.error .illegal) := by
  cases ht : prog.entryTicked "canon.f" <;>
    simp only [execFunc, adjBefore, adjArgs, fn, argsOk, ht, hf, air_sem] <;> simp <;> rfl

/-- `x` returns a value on the memory `m`. -/
def returns {α : Type} (x : Zig.MemM α) (m : Zig.Mem) : Bool :=
  match (x.run m).run with
  | some (.ok _) => true
  | _ => false

theorem adj_after (prog : Prog) (hf : prog.framed "canon.f" = false) (o : Oracle) :
    returns (execFunc prog o adjAfter adjArgs) adjMem = true := by
  cases ht : prog.entryTicked "canon.f" <;>
    simp only [returns, execFunc, adjAfter, adjArgs, fn, argsOk, ht, hf, air_sem, types] <;>
    decide +kernel

/-- `itemReads` does not preserve `Sem.execFunc` on an adjacent pair either. -/
theorem itemReads_adjacent_not_preserved (prog : Prog) (hf : prog.framed "canon.f" = false)
    (o : Oracle) :
    (execFunc prog o adjBefore adjArgs).run adjMem ≠ (execFunc prog o adjAfter adjArgs).run adjMem := by
  intro h
  have ha := adj_after prog hf o
  simp only [returns, ← h, adj_before prog hf o] at ha
  cases ha

/-! ## What holds for the adjacent pair: the refinement that admits illegal behaviour before

`Sem.itemRead_ptr_ub` (`Air2Lean/SemItem.lean`) states the fold's step in the relation `≼`
(`Sem.UbM`, `Air2Lean/SemUb.lean`). Its hypotheses are static facts of the function's types.
They hold on `adjBefore`, so the theorem is not vacuous: in every environment that binds `%0` at
its type, the pair `%2`, `%3` is stuck, illegal, or the folded `%3` of `adjAfter`. The run of the
finding above is the illegal case (`adj_before`). -/

/-- The pair of `adjBefore` against the item read of `adjAfter`, in every environment that binds
the base at its type and on every memory. -/
theorem adj_step_ub (env : Env) (h : operandTy env (.inst 0) = some 10) :
    UbM (evalMem adjBefore env ⟨2, 3, .elemPtr (.inst 0) (.inst 1)⟩ >>= fun v =>
          evalMem adjBefore (env.set 2 3 v) ⟨3, 2, .load (.inst 2)⟩)
      (evalMem adjBefore env ⟨3, 2, .ptrElemVal (.inst 0) (.inst 1)⟩) :=
  itemRead_ptr_ub adjBefore env 2 3 3 2 10 (.inst 0) (.inst 1) (size := 1) (a := 1) (al₁ := 1)
    (al₂ := 1) h rfl rfl rfl rfl rfl rfl

/-! ## The whole function: `Drop.execFunc_drop_ub` on the adjacent pair

The body simulation (`Air2Lean/SemDrop.lean`) carries the step through a function. Its
obligation `Drop.dropOk .ub` is decidable and holds for the fold of `adjBefore` and for the same
fold over a slice, so the theorem is not vacuous: for every program, oracle, argument list and
memory, the function before the fold is stuck, illegal, or has the outcome of the function
after. -/

/-- The fold of `%2` with the `load` after it, through a pointer. -/
def adjFold : InstId → Option Drop.Fold := fun id => if id == 2 then some (.pair false) else none

/-- The static types of `adjBefore`'s instructions. -/
def adjTy : InstId → Option TyId := fun id => #[10, 4, 3, 2, 1][id]?

theorem adj_fold : Drop.dropFunc keepAll adjFold adjBefore = adjAfter := by
  simp only [Drop.dropFunc, Func.withBody, Drop.dropBody, Drop.dropInst, Drop.fused, Drop.foldOp,
    adjBefore, adjAfter, fn, keepAll, adjFold]
  rfl

theorem adj_ok : Drop.dropOk .ub keepAll adjFold adjTy adjBefore = true := by
  simp [Drop.dropOk, slotsOf, allocsBody, allocsInst, Drop.okBody, Drop.okInst, Drop.pairOk, Drop.foldOk, Drop.fused,
    Drop.dropFunc,
    Func.withBody, Drop.dropBody, Drop.dropInst, Drop.foldOp, freeBody, freeInst, freeOp, opVals,
    clearOf, freeVal,adjBefore, fn, keepAll, adjFold, adjTy, valTy, Func.sliceTy, Func.plainSlice,
    Func.nullSlice, Func.ptrTy, Func.plainPtr, plainPtrOf, Func.nullPtr,
    itemPtrAligned, pointee?, layoutOf, tyOf, types, layouts, ptrLayout]

/-- `adjBefore` is below `adjAfter` in `≼`, for every program, oracle, argument list and
memory. -/
theorem adj_ub (prog : Prog) (o : Oracle) (args : List Value) :
    UbM (execFunc prog o adjBefore args) (execFunc prog o adjAfter args) :=
  adj_fold ▸ Drop.execFunc_drop_ub prog o adjBefore args adj_ok

/-- `%2 = slice_elem_ptr(%0, %1)` of a `[]u8`, then `%3 = load(%2)`. -/
def sliceBefore : Func :=
  fn #[11, 4] #[⟨0, 11, .arg 0⟩, ⟨1, 4, .arg 1⟩, ⟨2, 3, .elemPtr (.inst 0) (.inst 1)⟩,
    ⟨3, 2, .load (.inst 2)⟩, ⟨4, 1, .ret (.inst 3)⟩]

/-- `sliceBefore` after `Raw.itemReads` (`main` checks that it is). -/
def sliceAfter : Func :=
  fn #[11, 4] #[⟨0, 11, .arg 0⟩, ⟨1, 4, .arg 1⟩, ⟨3, 2, .sliceElemVal (.inst 0) (.inst 1)⟩,
    ⟨4, 1, .ret (.inst 3)⟩]

/-- The fold of `%2` with the `load` after it, over a slice. -/
def sliceFold : InstId → Option Drop.Fold := fun id => if id == 2 then some (.pair true) else none

def sliceTy : InstId → Option TyId := fun id => #[11, 4, 3, 2, 1][id]?

theorem slice_fold : Drop.dropFunc keepAll sliceFold sliceBefore = sliceAfter := by
  simp only [Drop.dropFunc, Func.withBody, Drop.dropBody, Drop.dropInst, Drop.fused, Drop.foldOp,
    sliceBefore, sliceAfter, fn, keepAll, sliceFold]
  rfl

theorem slice_ok : Drop.dropOk .ub keepAll sliceFold sliceTy sliceBefore = true := by
  simp [Drop.dropOk, slotsOf, allocsBody, allocsInst, Drop.okBody, Drop.okInst, Drop.pairOk, Drop.foldOk, Drop.fused,
    Drop.dropFunc,
    Func.withBody, Drop.dropBody, Drop.dropInst, Drop.foldOp, freeBody, freeInst, freeOp, opVals,
    clearOf, freeVal,sliceBefore, fn, keepAll, sliceFold, sliceTy, valTy, Func.sliceTy, Func.plainSlice,
    Func.nullSlice, Func.ptrTy, Func.plainPtr, plainPtrOf, Func.nullPtr,
    itemPtrAligned, pointee?, layoutOf, tyOf, types, layouts, ptrLayout]

/-- `sliceBefore` is below `sliceAfter` in `≼`, for every program, oracle, argument list and
memory. -/
theorem slice_ub (prog : Prog) (o : Oracle) (args : List Value) :
    UbM (execFunc prog o sliceBefore args) (execFunc prog o sliceAfter args) :=
  slice_fold ▸ Drop.execFunc_drop_ub prog o sliceBefore args slice_ok

/-- `%2 = ptr_elem_ptr(%0, %1)` of a `[*c]u8`, a `*allowzero u8`, then `%3 = load(%2)`. -/
def cptrBefore : Func :=
  fn #[13, 4] #[⟨0, 13, .arg 0⟩, ⟨1, 4, .arg 1⟩, ⟨2, 14, .elemPtr (.inst 0) (.inst 1)⟩,
    ⟨3, 2, .load (.inst 2)⟩, ⟨4, 1, .ret (.inst 3)⟩]

/-- `cptrBefore` after `Raw.itemReads` (`main` checks that it is). -/
def cptrAfter : Func :=
  fn #[13, 4] #[⟨0, 13, .arg 0⟩, ⟨1, 4, .arg 1⟩, ⟨3, 2, .ptrElemVal (.inst 0) (.inst 1)⟩,
    ⟨4, 1, .ret (.inst 3)⟩]

def cptrTy : InstId → Option TyId := fun id => #[13, 4, 14, 2, 1][id]?

theorem cptr_fold : Drop.dropFunc keepAll adjFold cptrBefore = cptrAfter := by
  simp only [Drop.dropFunc, Func.withBody, Drop.dropBody, Drop.dropInst, Drop.fused, Drop.foldOp,
    cptrBefore, cptrAfter, fn, keepAll, adjFold]
  rfl

theorem cptr_ok : Drop.dropOk .ub keepAll adjFold cptrTy cptrBefore = true := by
  simp [Drop.dropOk, slotsOf, allocsBody, allocsInst, Drop.okBody, Drop.okInst, Drop.pairOk, Drop.foldOk, Drop.fused,
    Drop.dropFunc,
    Func.withBody, Drop.dropBody, Drop.dropInst, Drop.foldOp, freeBody, freeInst, freeOp, opVals,
    freeVal, cptrBefore, fn, keepAll, adjFold, cptrTy, valTy, Func.sliceTy, Func.plainSlice,
    Func.nullSlice, Func.ptrTy, Func.plainPtr, plainPtrOf, Func.nullPtr,
    itemPtrAligned, pointee?, layoutOf, tyOf, types, layouts, ptrLayout]

/-- An item of a C pointer: `cptrBefore` is below `cptrAfter` in `≼`, for every program, oracle,
argument list and memory. -/
theorem cptr_ub (prog : Prog) (o : Oracle) (args : List Value) :
    UbM (execFunc prog o cptrBefore args) (execFunc prog o cptrAfter args) :=
  cptr_fold ▸ Drop.execFunc_drop_ub prog o cptrBefore args cptr_ok

/-! ## Debug information between the pointer and its `load` (`Drop.execFunc_noDebug`) -/

/-- `adjBefore` with the pointer's name and a source line between `%2` and its `load`. -/
def spacedBefore : Func :=
  fn #[10, 4] #[⟨0, 10, .arg 0⟩, ⟨1, 4, .arg 1⟩, ⟨2, 3, .elemPtr (.inst 0) (.inst 1)⟩,
    ⟨5, 0, .dbg (some "p") (some (.inst 2))⟩, ⟨6, 0, .line 7⟩, ⟨3, 2, .load (.inst 2)⟩,
    ⟨4, 1, .ret (.inst 3)⟩]

/-- `spacedBefore` after `Raw.itemReads` (`main` checks that it is): the name goes with the pointer,
the line stays. -/
def spacedAfter : Func :=
  fn #[10, 4] #[⟨0, 10, .arg 0⟩, ⟨1, 4, .arg 1⟩, ⟨6, 0, .line 7⟩,
    ⟨3, 2, .ptrElemVal (.inst 0) (.inst 1)⟩, ⟨4, 1, .ret (.inst 3)⟩]

def spacedDebug : InstId → Bool := fun id => id == 5 || id == 6

theorem spaced_noDebug : Drop.noDebug spacedDebug spacedBefore = adjBefore ∧
    Drop.noDebug spacedDebug spacedAfter = adjAfter := by
  constructor <;>
    simp only [Func.withBody, Drop.dropBody, Drop.dropInst, Drop.fused, spacedBefore, spacedAfter,
      adjBefore, adjAfter, fn, spacedDebug] <;> rfl

theorem spaced_ok : Drop.noDebugOk spacedDebug spacedBefore = true ∧
    Drop.noDebugOk spacedDebug spacedAfter = true := by
  constructor <;>
    simp [Drop.dropOk, Drop.dropFunc, Func.withBody, Drop.dropBody, Drop.dropInst, slotsOf, allocsBody, allocsInst,
      Drop.okBody, Drop.okInst, Drop.fused, Drop.isDebug, spacedBefore, spacedAfter, fn, spacedDebug]

/-- `spacedBefore` is below `spacedAfter` in `≼`, for every program, oracle, argument list and
memory. -/
theorem spaced_ub (prog : Prog) (o : Oracle) (args : List Value) :
    UbM (execFunc prog o spacedBefore args) (execFunc prog o spacedAfter args) :=
  Drop.execFunc_noDebug (r := .ub) prog o _ _ args args spaced_ok.1 spaced_ok.2
    (spaced_noDebug.1 ▸ spaced_noDebug.2 ▸ adj_ub prog o args)

/-! ## The native binding -/

open Air2Lean.Raw

def inst (id : InstId) (tag : String) (ty : TyId) (args : Array Val := #[]) : RawInst :=
  { id, tag, ty := some ty, args, body := #[], thenBody := #[], elseBody := #[], cases := #[],
    target := none, param := none, callee := none, index := none, name := none, line := none,
    order := none, rmwOp := none, successOrder := none, failureOrder := none, op := none,
    mask := #[], asm := none, unsupported := false }

def rawFn (params : Array TyId) (body : Array RawInst) : RawFunc :=
  { schema := 12, version? := some .v0_15_2,
    profile, name := "canon.f", params, ret := 0, body, types, layouts, globals := #[] }

/-- The placeholder, a pointer `bitcast` of it, a debug instruction that names that, a line, and
`ret void`. -/
def rawPlaceholder : RawFunc :=
  rawFn #[] #[inst 0 "bitcast" 3 #[.int 4 0], inst 1 "bitcast" 3 #[.inst 0],
    { inst 2 "dbg_var_ptr" 0 #[.inst 1] with name := some "x" },
    { inst 3 "dbg_stmt" 0 with line := some 7 }, inst 4 "ret" 1 #[.void]]

/-- Zig 0.14.1's Sema no-op is still a valid integer. -/
def rawBytePlaceholder : RawFunc :=
  { rawFn #[] #[inst 0 "bitcast" 2 #[.int 2 0],
                inst 1 "struct_field_ptr_index_0" 3 #[.inst 0],
                inst 2 "struct_field_ptr_index_1" 3 #[.inst 0],
                inst 3 "ret" 1 #[.inst 0]] with
    version? := some .v0_14_1, ret := 2,
    profile := { profile with zigVersion := ZigVersion.v0_14_1.toString } }

/-- The dead runtime lane pointer of `lanePtr`. -/
def rawLanePtr : RawFunc :=
  rawFn #[7, 4] #[{ inst 0 "arg" 7 with param := some 0 }, { inst 1 "arg" 4 with param := some 1 },
    inst 2 "ptr_elem_ptr" 8 #[.inst 0, .inst 1], inst 3 "ret" 1 #[.void]]

/-- `itemBefore` as raw AIR. -/
def rawItem : RawFunc :=
  rawFn #[10, 4, 5] #[{ inst 0 "arg" 10 with param := some 0 }, { inst 1 "arg" 4 with param := some 1 },
    { inst 2 "arg" 5 with param := some 2 }, inst 3 "ptr_elem_ptr" 3 #[.inst 0, .inst 1],
    { inst 4 "cond_br" 1 #[.inst 2] with
      thenBody := #[inst 5 "load" 2 #[.inst 3], inst 6 "ret" 1 #[.inst 5]],
      elseBody := #[inst 7 "ret" 1 #[.int 2 0]] }]

/-- `adjBefore` as raw AIR. -/
def rawAdj : RawFunc :=
  rawFn #[10, 4] #[{ inst 0 "arg" 10 with param := some 0 }, { inst 1 "arg" 4 with param := some 1 },
    inst 2 "ptr_elem_ptr" 3 #[.inst 0, .inst 1], inst 3 "load" 2 #[.inst 2], inst 4 "ret" 1 #[.inst 3]]

/-- `cptrBefore` as raw AIR. -/
def rawCptr : RawFunc :=
  { rawAdj with params := #[13, 4], body := #[{ inst 0 "arg" 13 with param := some 0 },
    { inst 1 "arg" 4 with param := some 1 }, inst 2 "ptr_elem_ptr" 14 #[.inst 0, .inst 1],
    inst 3 "load" 2 #[.inst 2], inst 4 "ret" 1 #[.inst 3]] }

/-- `spacedBefore` as raw AIR. -/
def rawSpaced : RawFunc :=
  { rawAdj with body := rawAdj.body.extract 0 3 ++
    #[{ inst 5 "dbg_var_val" 0 #[.inst 2] with name := some "p" },
      { inst 6 "dbg_stmt" 0 with line := some 7 }] ++ rawAdj.body.extract 3 5 }

/-- `sliceBefore` as raw AIR. -/
def rawSlice : RawFunc :=
  rawFn #[11, 4] #[{ inst 0 "arg" 11 with param := some 0 }, { inst 1 "arg" 4 with param := some 1 },
    inst 2 "slice_elem_ptr" 3 #[.inst 0, .inst 1], inst 3 "load" 2 #[.inst 2], inst 4 "ret" 1 #[.inst 3]]

def decoded (rewrite : RawFunc → RawFunc) (raw : RawFunc) : Except String (Func × Func) := do
  let pre ← normalizeCanonical raw
  let post ← normalizeCanonical (rewrite raw)
  if CanonCertificate.sameFunction pre post then throw s!"{raw.name}: the rewrite did not fire"
  pure (pre, post)

end CanonDrop

open Air2Lean CanonDrop

def main : IO Unit := do
  let expect (label : String) (want got : Bool) : IO Unit :=
    if want == got then IO.println s!"native-drop-binding: {label}"
    else throw (IO.userError s!"native drop binding: {label}: expected {want}")
  -- What no code is generated for reads as nothing (`Raw.decodeRaw`), so the theorems below bind
  -- decoded functions that no raw one decodes to: what `Sem` says of the instruction itself.
  for (label, rewrite, raw) in [
      ("placeholder", Raw.dropDeadAllocPlaceholders, rawPlaceholder),
      ("byte placeholder", Raw.dropDeadAllocPlaceholders, rawBytePlaceholder),
      ("runtime lane pointer", (Raw.dropDeadRuntimeLanePtrs ·), rawLanePtr)] do
    let pre ← IO.ofExcept (normalizeCanonical raw)
    let post ← IO.ofExcept (normalizeCanonical (rewrite raw))
    expect s!"the rewrite of a dead {label} fires" true (rewrite raw != raw)
    expect s!"a dead {label} decodes as nothing" true (CanonCertificate.sameFunction pre post)
  let without (f : Func) (id : InstId) : Func := { f with body := f.body.filter (·.id != id) }
  let pre : Func := fn #[] #[⟨0, 3, .bitcast false (.int 4 0)⟩, ⟨1, 3, .bitcast false (.inst 0)⟩,
    ⟨2, 0, .dbg (some "x") (some (.inst 1))⟩, ⟨3, 0, .dbg none none⟩, ⟨4, 1, .ret .void⟩]
  let post := without (without (without pre 0) 1) 2
  expect "dead placeholder bound to the refinement" true (CanonCertificate.dropBound .le pre post)
  expect "dead placeholder not bound to the equality" false (CanonCertificate.dropBound .eq pre post)
  -- Debug information alone binds to the equality.
  let lineOnly : Func := { post with body := post.body.filter (·.id != 3) }
  expect "debug line bound to the equality" true (CanonCertificate.dropBound .eq post lineOnly)
  expect "changed operand rejected" false (CanonCertificate.dropBound .le pre
    { post with body := post.body.modify 1 fun i => { i with op := .ret (.bool true) } })
  expect "changed function metadata rejected" false
    (CanonCertificate.dropBound .le pre { post with ret := 1 })
  expect "dropped live instruction rejected" false
    (CanonCertificate.dropBound .le pre { post with body := post.body.filter (·.id != 4) })
  -- A kept `alloc` whose only address-taking use is dropped changes from a block to a register
  -- local, so the drop is rejected.
  let escaping : Func := fn #[] #[⟨0, 3, .alloc⟩, ⟨1, 3, .bitcast false (.int 4 0)⟩,
    ⟨2, 3, .elemPtr (.inst 1) (.inst 0)⟩, ⟨3, 1, .ret .void⟩]
  expect "changed register classification rejected" false
    (CanonCertificate.dropBound .le escaping
      { escaping with body := escaping.body.filter fun i => i.id == 0 || i.id == 3 })
  let raw := rawBytePlaceholder
  let pre : Func := { fn #[] #[⟨0, 2, .bitcast false (.int 2 0)⟩, ⟨1, 3, .fieldPtr (.inst 0) 0⟩,
    ⟨2, 3, .fieldPtr (.inst 0) 1⟩, ⟨3, 1, .ret (.inst 0)⟩] with ret := 2 }
  let post ← IO.ofExcept (normalizeCanonical (Raw.dropDeadAllocPlaceholders raw))
  expect "byte placeholder keeps scalar use" true (post.body.map (·.id) == #[0, 3])
  let post := without (without pre 1) 2
  expect "unread address projections bound to ≼" true (CanonCertificate.dropBound .ub pre post)
  expect "plain byte-rooted projections pass the report's nonvacuity check" true
    (CanonCertificate.ubDropBound pre post)
  let live := { raw with body := raw.body.pop ++
    #[inst 3 "load" 2 #[.inst 1], inst 4 "ret" 1 #[.inst 3]] }
  expect "read field pointer retained" true
    ((Raw.dropDeadAllocPlaceholders live).body.size == live.body.size)
  let cast := { raw with body := raw.body.pop ++
    #[inst 3 "bitcast" 3 #[.inst 1], inst 4 "ret" 1 #[.inst 0]] }
  expect "byte-rooted projection cannot erase an unchecked cast" true
    ((Raw.dropDeadAllocPlaceholders cast).body == cast.body)
  let newer := { raw with version? := some .v0_15_2, profile }
  expect "ordinary u8 on later versions retained" true
    ((Raw.dropDeadAllocPlaceholders newer).body.size == newer.body.size)
  let (pre, post) := (lanePtr, lanePtrAfter)
  expect "dead runtime lane pointer not bound to the refinement" false
    (CanonCertificate.dropBound .le pre post)
  expect "dead runtime lane pointer bound to ≼" true (CanonCertificate.dropBound .ub pre post)
  -- The theorem asks nothing of the dropped pointer's type: an unread item pointer of a plain
  -- type goes under `≼` too, and under nothing stronger.
  let plain : Func := fn #[10, 4] #[⟨0, 10, .arg 0⟩, ⟨1, 4, .arg 1⟩,
    ⟨2, 3, .elemPtr (.inst 0) (.inst 1)⟩, ⟨3, 1, .ret .void⟩]
  expect "unread plain item pointer bound to ≼" true
    (CanonCertificate.dropBound .ub plain (without plain 2))
  expect "unread plain item pointer not bound to the refinement" false
    (CanonCertificate.dropBound .le plain (without plain 2))
  -- A chain of unread formations goes together.
  let chained : Func := fn #[10, 4] #[⟨0, 10, .arg 0⟩, ⟨1, 4, .arg 1⟩,
    ⟨2, 3, .elemPtr (.inst 0) (.inst 1)⟩, ⟨4, 3, .ptrAdd false (.inst 2) (.inst 1)⟩,
    ⟨3, 1, .ret .void⟩]
  expect "chain of unread formations bound to ≼" true
    (CanonCertificate.dropBound .ub chained (without (without chained 2) 4))
  expect "formation dropped under its kept reader rejected" false
    (CanonCertificate.dropBound .ub chained (without chained 2))
  -- A pointer that something after it reads does not go alone.
  let reader : Inst := ⟨4, 2, .load (.inst 2)⟩
  let later : Func := { plain with body := plain.body.insertIdx! 3 reader }
  expect "dropped item pointer with a later reader rejected" false
    (CanonCertificate.dropBound .ub later (without later 2))
  let block : Inst := ⟨4, 1, .block #[⟨5, 2, .load (.inst 2)⟩, ⟨6, 1, .br 4 .void⟩]⟩
  let nested : Func := { plain with body := plain.body.insertIdx! 3 block }
  expect "dropped item pointer with a reader in a nested body rejected" false
    (CanonCertificate.dropBound .ub nested (without nested 2))
  -- Only a pointer formation goes alone: an unread `load` has other behaviour than `.illegal`
  -- (it reads the memory), and stays.
  let loaded : Func := fn #[3] #[⟨0, 3, .arg 0⟩, ⟨1, 2, .load (.inst 0)⟩, ⟨2, 1, .ret .void⟩]
  expect "dropped unread load rejected" false
    (CanonCertificate.dropBound .ub loaded (without loaded 1))
  -- A pointer formation over a base that goes is not typed by the environment: it goes with its
  -- base (`Drop.stuckIn`), under the refinement already.
  let projected : Func := fn #[] #[⟨0, 3, .bitcast false (.int 4 0)⟩,
    ⟨1, 3, .elemPtr (.inst 0) (.int 4 0)⟩, ⟨2, 1, .ret .void⟩]
  expect "placeholder and its item pointer bound to the refinement" true
    (CanonCertificate.dropBound .le projected (without (without projected 0) 1))
  expect "placeholder and its item pointer bound to ≼" true
    (CanonCertificate.dropBound .ub projected (without (without projected 0) 1))
  -- `itemReads` leaves a `load` that is not directly after its item pointer
  -- (`itemReads_not_preserved` is why), and still folds an adjacent pair: the kernel-checked
  -- pair of the open finding (`itemReads_adjacent_not_preserved`) is its input and its output.
  expect "itemReads leaves a load in a branch" true (Raw.itemReads rawItem == rawItem)
  let (pre, post) ← IO.ofExcept (decoded Raw.itemReads rawAdj)
  expect "itemReads adjacent counterexample is the rewrite's input and output" true
    (CanonCertificate.sameFunction pre adjBefore && CanonCertificate.sameFunction post adjAfter)
  -- The fold binds to `≼` (`Drop.execFunc_drop_ub`) and to nothing stronger.
  expect "itemReads pair bound to ≼" true (CanonCertificate.dropBound .ub pre post)
  expect "itemReads pair not bound to the refinement" false (CanonCertificate.dropBound .le pre post)
  let read (f : Func) (op : Op) : Func := { f with body := f.body.modify 2 fun i => { i with op } }
  expect "pointer base read as a slice item rejected" false
    (CanonCertificate.dropBound .ub pre (read post (.sliceElemVal (.inst 0) (.inst 1))))
  expect "changed index rejected" false
    (CanonCertificate.dropBound .ub pre (read post (.ptrElemVal (.inst 0) (.int 4 0))))
  -- `Raw.itemReads` does not compare the loaded type with the pointee: a `load` of another size
  -- is folded by the rewrite and rejected by the binding.
  let wide : Raw.RawFunc :=
    { rawAdj with body := rawAdj.body.modify 3 fun i => { i with ty := some 4 } }
  let (preW, postW) ← IO.ofExcept (decoded Raw.itemReads wide)
  expect "load of another size than the pointee rejected" false
    (CanonCertificate.dropBound .ub preW postW)
  let (preC, postC) ← IO.ofExcept (decoded Raw.itemReads rawCptr)
  expect "itemReads pair of a C pointer is the kernel-checked instance" true
    (CanonCertificate.sameFunction preC cptrBefore && CanonCertificate.sameFunction postC cptrAfter)
  expect "itemReads pair of a C pointer bound to ≼" true (CanonCertificate.boundRel preC postC == some .ub)
  -- `Raw.itemReads` skips debug instructions between the pointer and its `load`: the pair binds
  -- without them (`Drop.execFunc_noDebug`), and only without them.
  let (preS, postS) ← IO.ofExcept (decoded Raw.itemReads rawSpaced)
  expect "itemReads pair with debug information between is the kernel-checked instance" true
    (CanonCertificate.sameFunction preS spacedBefore && CanonCertificate.sameFunction postS spacedAfter)
  expect "pair with debug information between not bound as it is" false
    (CanonCertificate.dropBound .ub preS postS)
  expect "pair with debug information between bound to ≼" true
    (CanonCertificate.boundRel preS postS == some .ub)
  -- What stands between is no debug information: the fold moves the pointer's index check past it.
  let between (f : Func) (at_ : Nat) (i : Inst) : Func := { f with body := f.body.insertIdx! at_ i }
  for (label, i) in [("store", (⟨7, 0, .store (.inst 0) (.undef 2)⟩ : Inst)), ("load", ⟨7, 2, .load (.inst 0)⟩)] do
    expect s!"fold past a {label} rejected" true
      (CanonCertificate.boundRel (between preS 3 i) (between postS 2 i)).isNone
  -- An instruction that only the function before has is no debug information that went.
  expect "live instruction lost beside debug information rejected" true
    (CanonCertificate.boundRel (between preS 5 ⟨7, 0, .store (.inst 0) (.undef 2)⟩) postS).isNone
  -- An ID that a debug and a live instruction share names no debug information.
  let shared := between preS 5 ⟨6, 0, .store (.inst 0) (.undef 2)⟩
  expect "live instruction with a debug instruction's ID is not dropped" true
    (CanonCertificate.noDebug? shared).isNone
  -- A later reader of the folded pointer (not `Raw.itemReads`' output) is rejected.
  let again : Inst := ⟨5, 2, .load (.inst 2)⟩
  expect "later reader of the folded pointer rejected" false
    (CanonCertificate.dropBound .ub { pre with body := pre.body.insertIdx! 4 again }
      { post with body := post.body.insertIdx! 3 again })
  let (pre, post) ← IO.ofExcept (decoded Raw.itemReads rawSlice)
  expect "itemReads slice pair is the kernel-checked instance" true
    (CanonCertificate.sameFunction pre sliceBefore && CanonCertificate.sameFunction post sliceAfter)
  expect "itemReads slice pair bound to ≼" true (CanonCertificate.dropBound .ub pre post)
  expect "slice base read through a pointer rejected" false
    (CanonCertificate.dropBound .ub pre (read post (.ptrElemVal (.inst 0) (.inst 1))))
  -- The same two for a slice's item pointer (the rewrite's other pointer pattern).
  let sliced (f : Raw.RawFunc) : Raw.RawFunc := { f with body := f.body.map fun i =>
    if i.tag == "ptr_elem_ptr" then { i with tag := "slice_elem_ptr" } else i }
  expect "itemReads leaves a slice item's load in a branch" true
    (Raw.itemReads (sliced rawItem) == sliced rawItem)
  expect "itemReads folds a slice item's load directly after the pointer" true
    ((Raw.itemReads (sliced rawAdj)).body == rawAdj.body.extract 0 2 ++
      #[inst 3 "slice_elem_val" 2 #[.inst 0, .inst 1], inst 4 "ret" 1 #[.inst 3]])
  -- A `load` between its item pointer and an `array_elem_val` of it is folded once, with the
  -- pointer: no operand names an instruction that is gone.
  let head := rawAdj.body.extract 0 2
  let chain := rawFn #[10, 4] (head ++ #[inst 2 "ptr_elem_ptr" 3 #[.inst 0, .inst 1],
    inst 3 "load" 2 #[.inst 2], inst 5 "array_elem_val" 2 #[.inst 3, .inst 1],
    inst 4 "ret" 1 #[.inst 5]])
  expect "itemReads folds a load with its item pointer only" true
    ((Raw.itemReads chain).body == head ++ #[inst 3 "ptr_elem_val" 2 #[.inst 0, .inst 1],
      inst 5 "array_elem_val" 2 #[.inst 3, .inst 1], inst 4 "ret" 1 #[.inst 5]])
