import Air2Lean.CanonCertificate
import Air2Lean.SemItem
import Air2Lean.Air.Normalize

/-!
The boundaries of the drop theorems of `Air2Lean/SemDrop.lean` (V02) and the causal controls of
their native binding (`CanonCertificate.dropBound`).

Kernel-checked, for every program, call oracle and memory:

* `placeholder_not_equal`: dropping Sema's dead address-0 placeholder
  (`Raw.dropDeadAllocPlaceholders`) is no equality of `Sem.execFunc`. `Sem` gives the placeholder
  no meaning, so the function before the drop is stuck and the function after returns. The
  theorem for this rewrite is therefore the refinement `Drop.execFunc_drop_le`.
* `lanePtr_not_refined`: dropping a dead runtime lane pointer (`Raw.dropDeadRuntimeLanePtrs`) is
  not even that refinement. `Sem` checks the index of an item pointer against the vector's
  count where the pointer is formed, so the function before the drop is `.illegal` for an index
  past the count, and the function after returns. No drop theorem covers this rewrite.

These are statements about `Sem`, not native miscompilations: the compiler generates no code
for either dropped instruction.

For `Raw.itemReads` the file has the two boundaries (`itemReads_not_preserved`,
`itemReads_adjacent_not_preserved`) and an instance of what does hold (`adj_step_ub`: the step of
`Air2Lean/SemItem.lean` in the refinement that admits illegal behaviour before).

`main` (`lean --run`) binds the actual output of `Raw.dropDeadAllocPlaceholders` to the
refinement and checks that everything else stays unbound.
-/

namespace CanonDrop

open Air2Lean Air2Lean.Sem

def types : Array Ty := #[
  .void, .noreturn, .int false 8, .ptr "one" false 2, .int false 64, .bool, .vector 4 5,
  .ptr "one" false 6, .ptr "one" false 5, .array 4 2 false, .ptr "one" false 9]

def ptrLayout : Layout := { size := some 8, align := some 8, ptrAlign := some 1 }

def layouts : Array Layout := #[
  { size := some 0, align := some 1 }, {}, { size := some 1, align := some 1 }, ptrLayout,
  { size := some 8, align := some 8 }, { size := some 1, align := some 1 },
  { size := some 1, align := some 1 }, ptrLayout, { ptrLayout with runtimeLane := true },
  { size := some 4, align := some 1 }, ptrLayout]

def fn (params : Array TyId) (body : Array Inst) : Func :=
  { dialect := .ofVersion .v0_15_2, name := "canon.f", params, ret := 0, body, types, layouts,
    globals := #[] }

/-- `%0 = bitcast(*u8, @as(usize, 0))`, the placeholder, then `ret void`. -/
def placeholder : Func := fn #[] #[⟨0, 3, .bitcast false (.int 4 0)⟩, ⟨1, 1, .ret .void⟩]

def dropZero : InstId → Bool := (· == 0)

def dropTwo : InstId → Bool := (· == 2)

theorem placeholder_ok : Drop.dropOk false dropZero placeholder = true := by
  simp only [Drop.dropOk, Drop.okBody, Drop.okInst, Drop.stuckIn, Drop.isDebug, placeholder, fn,
    dropZero] <;> rfl

theorem placeholder_before (prog : Prog) (o : Oracle) (m : Zig.Mem) :
    ((execFunc prog o placeholder []).run m).run = none := by
  have hst : evalMem placeholder (fun _ => none) ⟨0, 3, .bitcast false (.int 4 0)⟩ =
      StateT.lift stuck :=
    Drop.evalMem_stuck (D := dropZero) (fun _ _ => rfl) 0 rfl
  cases ht : prog.entryTicked "canon.f" <;>
    simp only [execFunc, placeholder, fn, argsOk, ht, execBody, execInst] <;>
    simp only [placeholder, fn] at hst <;> simp only [hst] <;> rfl

theorem placeholder_after (prog : Prog) (o : Oracle) (m : Zig.Mem) :
    ((execFunc prog o (Drop.dropFunc dropZero placeholder) []).run m).run ≠ none := by
  cases ht : prog.entryTicked "canon.f" <;>
    simp only [execFunc, Drop.dropFunc, Func.withBody, Drop.dropBody, Drop.dropInst, placeholder,
      fn, dropZero, argsOk, ht, air_sem] <;> simp <;> rfl

/-- Dropping the placeholder is no equality: before the drop the function is stuck. -/
theorem placeholder_not_equal (prog : Prog) (o : Oracle) (m : Zig.Mem) :
    (execFunc prog o placeholder []).run m ≠
      (execFunc prog o (Drop.dropFunc dropZero placeholder) []).run m := by
  intro h
  exact placeholder_after prog o m (h ▸ placeholder_before prog o m)

/-- `%2 = ptr_elem_ptr(%0, %1)` of a `*@Vector(4, bool)` and a runtime index, typed as the runtime
lane pointer and never read, then `ret void`. -/
def lanePtr : Func :=
  fn #[7, 4] #[⟨0, 7, .arg 0⟩, ⟨1, 4, .arg 1⟩, ⟨2, 8, .elemPtr (.inst 0) (.inst 1)⟩, ⟨3, 1, .ret .void⟩]

def lanePtrArgs (p : Zig.Ptr) : List Value := [.ptr p, .int false 64 9]

theorem lanePtr_before (prog : Prog) (o : Oracle) (m : Zig.Mem) (p : Zig.Ptr) :
    ((execFunc prog o lanePtr (lanePtrArgs p)).run m).run = some (.error .illegal) := by
  cases ht : prog.entryTicked "canon.f" <;>
    simp only [execFunc, lanePtr, lanePtrArgs, fn, argsOk, ht, air_sem] <;> simp <;> rfl

theorem lanePtr_after (prog : Prog) (o : Oracle) (m : Zig.Mem) (p : Zig.Ptr) :
    ∃ m', ((execFunc prog o (Drop.dropFunc dropTwo lanePtr) (lanePtrArgs p)).run m).run =
      some (.ok (.void, m')) := by
  cases ht : prog.entryTicked "canon.f" <;>
    simp only [execFunc, Drop.dropFunc, Func.withBody, Drop.dropBody, Drop.dropInst, lanePtr,
      lanePtrArgs, fn, dropTwo, argsOk, ht, air_sem] <;> simp <;> exact ⟨_, rfl⟩

open Lean.Order in
/-- Dropping the dead lane pointer is no refinement: before the drop an index past the count is
illegal behaviour in `Sem`, after it the function returns. -/
theorem lanePtr_not_refined (prog : Prog) (o : Oracle) (m : Zig.Mem) (p : Zig.Ptr) :
    ¬ (execFunc prog o lanePtr (lanePtrArgs p) ⊑
      execFunc prog o (Drop.dropFunc dropTwo lanePtr) (lanePtrArgs p)) := by
  intro h
  obtain ⟨m', hm'⟩ := lanePtr_after prog o m p
  have hb := lanePtr_before prog o m p
  have hle : (execFunc prog o lanePtr (lanePtrArgs p)).run m ⊑
      (execFunc prog o (Drop.dropFunc dropTwo lanePtr) (lanePtrArgs p)).run m := h m
  have heq := Result.eq_of_le hle fun hs => by rw [hs] at hb; cases hb
  rw [heq, hm'] at hb
  cases hb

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

theorem itemReads_before (prog : Prog) (o : Oracle) (m : Zig.Mem) (p : Zig.Ptr) :
    ((execFunc prog o itemBefore (itemArgs p)).run m).run = some (.error .illegal) := by
  cases ht : prog.entryTicked "canon.f" <;>
    simp only [execFunc, itemBefore, itemArgs, fn, argsOk, ht, air_sem] <;> simp <;> rfl

theorem itemReads_after (prog : Prog) (o : Oracle) (m : Zig.Mem) (p : Zig.Ptr) :
    ∃ m', ((execFunc prog o itemAfter (itemArgs p)).run m).run =
      some (.ok (.int false 8 0, m')) := by
  cases ht : prog.entryTicked "canon.f" <;>
    simp only [execFunc, itemAfter, itemArgs, fn, argsOk, ht, air_sem] <;> simp <;> exact ⟨_, rfl⟩

/-- Folding a `load` that is not directly after its item pointer does not preserve
`Sem.execFunc`. -/
theorem itemReads_not_preserved (prog : Prog) (o : Oracle) (m : Zig.Mem) (p : Zig.Ptr) :
    (execFunc prog o itemBefore (itemArgs p)).run m ≠ (execFunc prog o itemAfter (itemArgs p)).run m := by
  intro h
  obtain ⟨m', hm'⟩ := itemReads_after prog o m p
  rw [← h, itemReads_before prog o m p] at hm'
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

theorem adj_before (prog : Prog) (o : Oracle) :
    ((execFunc prog o adjBefore adjArgs).run adjMem).run = some (.error .illegal) := by
  cases ht : prog.entryTicked "canon.f" <;>
    simp only [execFunc, adjBefore, adjArgs, fn, argsOk, ht, air_sem] <;> simp <;> rfl

/-- `x` returns a value on the memory `m`. -/
def returns {α : Type} (x : Zig.MemM α) (m : Zig.Mem) : Bool :=
  match (x.run m).run with
  | some (.ok _) => true
  | _ => false

theorem adj_after (prog : Prog) (o : Oracle) :
    returns (execFunc prog o adjAfter adjArgs) adjMem = true := by
  cases ht : prog.entryTicked "canon.f" <;>
    simp only [returns, execFunc, adjAfter, adjArgs, fn, argsOk, ht, air_sem] <;> decide +kernel

/-- `itemReads` does not preserve `Sem.execFunc` on an adjacent pair either. -/
theorem itemReads_adjacent_not_preserved (prog : Prog) (o : Oracle) :
    (execFunc prog o adjBefore adjArgs).run adjMem ≠ (execFunc prog o adjAfter adjArgs).run adjMem := by
  intro h
  have ha := adj_after prog o
  simp only [returns, ← h, adj_before prog o] at ha
  cases ha

/-! ## What holds for the adjacent pair: the refinement that admits illegal behaviour before

`Sem.itemRead_ptr_ub` (`Air2Lean/SemItem.lean`) states the fold's step in the relation `≼`
(`Sem.UbM`, `Air2Lean/SemUb.lean`). Its hypotheses are static facts of the function's types.
They hold on `adjBefore`, so the theorem is not vacuous: in every environment that binds `%0` at
its type, the pair `%2`, `%3` is stuck, illegal, or the folded `%3` of `adjAfter`. The run of the
finding above is an instance: illegal before, a value after. -/

/-- The pair of `adjBefore` against the item read of `adjAfter`, in every environment that binds
the base at its type and on every memory. -/
theorem adj_step_ub (env : Env) (h : operandTy env (.inst 0) = some 10) :
    UbM (evalMem adjBefore env ⟨2, 3, .elemPtr (.inst 0) (.inst 1)⟩ >>= fun v =>
          evalMem adjBefore (env.set 2 3 v) ⟨3, 2, .load (.inst 2)⟩)
      (evalMem adjBefore env ⟨3, 2, .ptrElemVal (.inst 0) (.inst 1)⟩) :=
  itemRead_ptr_ub adjBefore env 2 3 3 2 10 (.inst 0) (.inst 1) (size := 1) (a := 1) (al₁ := 1)
    (al₂ := 1) h rfl rfl rfl rfl rfl rfl

/-- The two runs of the finding are related by `≼`: the function before the fold is illegal. -/
theorem adj_ub (prog : Prog) (o : Oracle) :
    UbR ((execFunc prog o adjBefore adjArgs).run adjMem) ((execFunc prog o adjAfter adjArgs).run adjMem) :=
  .inr (.inl (adj_before prog o))

/-! ## The native binding -/

open Air2Lean.Raw

def inst (id : InstId) (tag : String) (ty : TyId) (args : Array Val := #[]) : RawInst :=
  { id, tag, ty := some ty, args, body := #[], thenBody := #[], elseBody := #[], cases := #[],
    target := none, param := none, callee := none, index := none, name := none, line := none,
    order := none, rmwOp := none, successOrder := none, failureOrder := none, op := none,
    mask := #[], asm := none, unsupported := false }

def rawFn (params : Array TyId) (body : Array RawInst) : RawFunc :=
  { schema := 12, version? := some .v0_15_2,
    profile := { name := "abi64-le-v1", schema := 12, zigVersion := ZigVersion.v0_15_2.toString },
    name := "canon.f", params, ret := 0, body, types, layouts, globals := #[] }

/-- The placeholder, a pointer `bitcast` of it, a debug instruction that names that, a line, and
`ret void`. -/
def rawPlaceholder : RawFunc :=
  rawFn #[] #[inst 0 "bitcast" 3 #[.int 4 0], inst 1 "bitcast" 3 #[.inst 0],
    { inst 2 "dbg_var_ptr" 0 #[.inst 1] with name := some "x" },
    { inst 3 "dbg_stmt" 0 with line := some 7 }, inst 4 "ret" 1 #[.void]]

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
  let (pre, post) ← IO.ofExcept (decoded Raw.dropDeadAllocPlaceholders rawPlaceholder)
  expect "dead placeholder bound to the refinement" true (CanonCertificate.dropBound false pre post)
  expect "dead placeholder not bound to the equality" false (CanonCertificate.dropBound true pre post)
  -- Debug information alone binds to the equality.
  let lineOnly : Func := { post with body := post.body.filter (·.id != 3) }
  expect "debug line bound to the equality" true (CanonCertificate.dropBound true post lineOnly)
  expect "changed operand rejected" false (CanonCertificate.dropBound false pre
    { post with body := post.body.modify 1 fun i => { i with op := .ret (.bool true) } })
  expect "changed function metadata rejected" false
    (CanonCertificate.dropBound false pre { post with ret := 1 })
  expect "dropped live instruction rejected" false
    (CanonCertificate.dropBound false pre { post with body := post.body.filter (·.id != 4) })
  -- A kept `alloc` whose only address-taking use is dropped changes from a block to a register
  -- local, so the drop is rejected.
  let escaping : Func := fn #[] #[⟨0, 3, .alloc⟩, ⟨1, 3, .bitcast false (.int 4 0)⟩,
    ⟨2, 3, .elemPtr (.inst 1) (.inst 0)⟩, ⟨3, 1, .ret .void⟩]
  expect "changed register classification rejected" false
    (CanonCertificate.dropBound false escaping
      { escaping with body := escaping.body.filter fun i => i.id == 0 || i.id == 3 })
  let (pre, post) ← IO.ofExcept (decoded Raw.dropDeadRuntimeLanePtrs rawLanePtr)
  expect "dead runtime lane pointer stays unbound" false (CanonCertificate.dropBound false pre post)
  -- `itemReads` leaves a `load` that is not directly after its item pointer
  -- (`itemReads_not_preserved` is why), and still folds an adjacent pair: the kernel-checked
  -- pair of the open finding (`itemReads_adjacent_not_preserved`) is its input and its output.
  expect "itemReads leaves a load in a branch" true (Raw.itemReads rawItem == rawItem)
  let (pre, post) ← IO.ofExcept (decoded Raw.itemReads rawAdj)
  expect "itemReads adjacent counterexample is the rewrite's input and output" true
    (CanonCertificate.sameFunction pre adjBefore && CanonCertificate.sameFunction post adjAfter)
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
