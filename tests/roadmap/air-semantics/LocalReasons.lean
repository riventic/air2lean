import Air2Lean.Certificate

/-!
Which register locals a certificate has a rule for (`Certificate.localsReason`, docs/air-semantics.md §Locals): the
instructions that set one before it is read, an output of an assembly block among them, the stores of `undefined`, and
the invariant for a local in a nested body or beside a loop (`Certificate.openReason`, Air2Lean/CertLocals.lean).

`lean --run` prints one `check ok <name>` or `check FAILED <name>` line per check and fails when any check failed.
-/

namespace LocalReasons

open Air2Lean

-- `u32`, `*u32`, `void`, `noreturn`, `P { a: u32, b: u32 }`, `*P`.
def types : Array Ty := #[.int false 32, .ptr "one" false 0, .void, .noreturn,
  .struct "P" "auto" #[("a", 0), ("b", 0)], .ptr "one" false 4]

def layouts : Array Layout :=
  let ptr : Layout := { size := some 8, align := some 8, ptrAlign := some 4 }
  #[{ size := some 4, align := some 4 }, ptr, { size := some 0, align := some 1 }, {},
    { size := some 8, align := some 4, offsets := #[0, 4] }, ptr]

def store (id p : InstId) (v : Val) : Inst := ⟨id, 2, .store (.inst p) v⟩
def undef (id p : InstId) (t : TyId := 0) : Inst := store id p (.undef t)
/-- A store through a pointer that is no local's. -/
def toPtr (id : InstId) : Inst := ⟨id, 2, .store (.undef 1) (.bool true)⟩
def load (id p : InstId) : Inst := ⟨id, 0, .load (.inst p)⟩

/-- A block with the outputs `outs`, each a constraint and its place, and the inputs `ins`. -/
def asm (id : InstId) (outs : List (String × InstId)) (ins : List Val := []) : Inst :=
  ⟨id, 2, .asm "" true #[] (outs.map fun (c, p) => AsmOperand.mk c "x" (some (.inst p))).toArray
    (ins.map fun v => AsmOperand.mk "r" "y" (some v)).toArray⟩

/-- The reason for `f(%0: u32)` with the local 1 of the type `u32`, or of `P` with its fields at 2 and 3 (`pair`). -/
def reason (pair : Bool) (body : List Inst) : Option String :=
  let locals : List Inst := if pair then [⟨1, 5, .alloc⟩, ⟨2, 1, .fieldPtr (.inst 1) 0⟩, ⟨3, 1, .fieldPtr (.inst 1) 1⟩]
    else [⟨1, 1, .alloc⟩]
  let f : Func := { dialect := .ofVersion .v0_17_1, name := "f", params := #[0], ret := 0, types, layouts, globals := #[],
                    body := #[⟨0, 0, .arg 0⟩] ++ locals.toArray ++ body.toArray ++ #[⟨99, 3, .ret (.inst 0)⟩] }
  let loops := (Certificate.allInsts f.body).filterMap fun i => if Certificate.isLoop i.op then some (i.id, #[]) else none
  let shape : CertShape := { localsName := "L", exitName := "E", fields := #[], escaping := ((Sem.slotsOf f).map (·.1)).toArray, byteLocals := #[],
                             brT := #[], repT := #[], blockTys := #[], loops, dispatches := #[] }
  match Certificate.localsReason f shape with
  | .ok () => none
  | .error e => some e

def alloc (id : InstId) : Inst := ⟨id, 1, .alloc⟩
def br (id to : InstId) : Inst := ⟨id, 3, .br to .void⟩
def block (id : InstId) (body : List Inst) : Inst := ⟨id, 2, .block body.toArray⟩

/-- A block whose body branches on a constant. -/
def branch (id : InstId) (t e : List Inst) : Inst := block id [⟨id + 100, 3, .condBr (.bool true) t.toArray e.toArray⟩]

/-- The block `b` with a loop: `body`, then the loop is left, or goes on with `again` and repeats. -/
def loopAt (b : InstId) (body again : List Inst) : Inst :=
  let again : List Inst := again ++ [⟨b + 8, 3, .«repeat» (b + 1)⟩]
  let exit : Inst := ⟨b + 6, 3, .condBr (.bool true) #[br (b + 7) b] again.toArray⟩
  block b [⟨b + 1, 3, .loop (body ++ [exit]).toArray⟩]
def loop : List Inst → List Inst → Inst := loopAt 30
/-- The local 50, whose address is stored. -/
def escaping : List Inst := [alloc 50, ⟨51, 2, .store (.undef 1) (.inst 50)⟩]

/-- `n` blocks with a local each. -/
def nestedLocals (n : Nat) : List Inst := store 10 1 (.inst 0) ::
  (List.range n).map fun k => let b := 100 + 10 * k; block b [alloc (b + 2), store (b + 3) (b + 2) (.inst 0), load (b + 4) (b + 2), br (b + 5) b]

def early' (id : Nat) : Option String := some s!"inst {id}: a register local read before it is set"
def early : Option String := early' 1
def afterLoop (id : Nat) : Option String := some s!"inst {id}: a register local set after a loop"
def leaves (id : Nat) : Option String := some s!"inst {id}: a register local without a value where a loop is left or repeated"
def late (id : Nat) : Option String := some s!"inst {id}: `undefined` stored to a register local that is set"

def checks : List (String × Option String × Option String) := [
  ("store", reason false [store 10 1 (.inst 0), load 11 1], none),
  ("asm", reason false [asm 10 [("=r", 1)], load 11 1], none),
  -- `var x: u32 = undefined;` before the block.
  ("undef.asm", reason false [undef 10 1, asm 11 [("=r", 1)], load 12 1], none),
  ("undef.store", reason false [undef 10 1, store 11 1 (.inst 0), load 12 1], none),
  ("undef.read", reason false [undef 10 1, load 11 1], early),
  ("undef.only", reason false [undef 10 1], none),
  -- A block that reads the local first: its value, or its address.
  ("asm.readwrite", reason false [asm 10 [("+r", 1)]], early),
  ("asm.readwrite.undef", reason false [undef 10 1, asm 11 [("+r", 1)]], early),
  ("asm.readwrite.set", reason false [store 10 1 (.inst 0), asm 11 [("+r", 1)], load 12 1], none),
  -- The generated field keeps its value where the cell has none.
  ("undef.after", reason false [asm 10 [("=r", 1)], undef 11 1, load 12 1], late 11),
  ("undef.after.nested", reason false [store 10 1 (.inst 0),
    ⟨11, 2, .block #[undef 12 1, ⟨13, 3, .br 11 .void⟩]⟩, load 14 1], late 12),
  -- By its fields.
  ("fields.asm", reason true [asm 10 [("=r", 2), ("=r", 3)], load 11 3], none),
  ("fields.mixed", reason true [undef 10 1 4, asm 11 [("=r", 2)], store 12 3 (.inst 0), load 13 2], none),
  ("fields.one", reason true [asm 10 [("=r", 2)], load 11 2], early),
  ("fields.undef.one", reason true [store 10 2 (.inst 0), undef 11 2, store 12 3 (.inst 0), load 13 2], early),
  ("fields.undef.whole", reason true [store 10 2 (.inst 0), undef 11 1 4, store 12 3 (.inst 0), load 13 2], early),
  ("fields.undef.after", reason true [asm 10 [("=r", 2), ("=r", 3)], undef 11 3, load 12 2], late 11),
  -- A local in a nested body.
  ("nested", reason false [store 10 1 (.inst 0), block 11 [alloc 12, store 13 12 (.inst 0), load 14 12, br 15 11]], none),
  ("nested.early", reason false [store 10 1 (.inst 0), block 11 [alloc 12, load 13 12, br 14 11]], early' 12),
  -- Any number of them: a step costs each block once (`Air2Lean/SemRun.lean`).
  ("nested.many", reason false (nestedLocals 12), none),
  -- Set in each branch that leaves the block, or in one of them only.
  ("branches", reason false [branch 10 [store 11 1 (.inst 0), br 12 10] [store 13 1 (.inst 0), br 14 10], load 20 1], none),
  ("branches.one", reason false [branch 10 [store 11 1 (.inst 0), br 12 10] [br 14 10], load 20 1], early),
  ("branches.other", reason false [branch 10 [br 14 10] [store 11 1 (.inst 0), br 12 10], load 20 1], early),
  ("branches.noreturn", reason false [branch 10 [store 11 1 (.inst 0), br 12 10] [⟨14, 3, .unreach⟩], load 20 1], none),
  ("branches.fields", reason true [branch 10 [store 11 2 (.inst 0), br 12 10] [store 13 3 (.inst 0), br 14 10],
    store 15 3 (.inst 0), load 20 3], early),
  ("branches.fields.other", reason true [branch 10 [store 11 2 (.inst 0), br 12 10] [store 13 3 (.inst 0), br 14 10],
    store 15 2 (.inst 0), load 20 3], early),
  -- In a loop, and after one.
  ("loop.in", reason false [store 10 1 (.inst 0), loop [alloc 32, store 33 32 (.bool true), load 34 32] []], none),
  ("loop.inner", reason false [store 10 1 (.inst 0),
    loop [alloc 32, block 33 [br 34 33], store 35 32 (.bool true), load 39 32] []], none),
  ("loop.after", reason false [store 10 1 (.inst 0), loop [] [], alloc 40, store 41 40 (.inst 0), load 42 40], none),
  ("loop.before", reason false [loop [] [], store 41 1 (.inst 0), load 42 1], afterLoop 1),
  ("loop.sets", reason false [loop [store 32 1 (.inst 0)] [], load 42 1], afterLoop 1),
  ("loop.repeats", reason false [store 10 1 (.inst 0), loop [] [alloc 32]], leaves 32),
  ("loop.leaves", reason false [store 10 1 (.inst 0), loop [alloc 32] [store 33 32 (.inst 0)]], leaves 32),
  ("loop.block", reason false [store 10 1 (.inst 0), loop [block 32 [alloc 33, br 34 32]] []], leaves 33),
  -- Beside a loop that stores through a pointer, and allocated after it.
  ("loop.late", reason false [store 10 1 (.inst 0), loop [toPtr 32, store 33 1 (.bool true), store 34 1 (.bool true)] [],
    alloc 40, store 41 40 (.inst 0)], none),
  -- Two loops, a loop in a loop, and a loop beside a stack block: a loop's lemma says what it keeps.
  ("loop.twice", reason false [store 10 1 (.inst 0), loop [] [], loopAt 60 [] []], none),
  ("loop.escaping", reason false (store 10 1 (.inst 0) :: escaping ++ [loop [] []]), none),
  ("loop.escaping.in", reason false [store 10 1 (.inst 0), loop escaping []], none),
  ("loop.escaping.after", reason false (store 10 1 (.inst 0) :: loop [] [] :: escaping), none),
  ("loop.twice.escaping", reason false (store 10 1 (.inst 0) :: escaping ++ [loop [] [], loopAt 60 [] []]), none),
  ("loop.nested.escaping", reason false (store 10 1 (.inst 0) :: escaping ++ [loop [loopAt 60 [] []] []]), none),
  ("loop.either.escaping", reason false (store 10 1 (.inst 0) :: escaping ++
    [branch 70 [loop [] [], br 80 70] [loopAt 60 [] [], br 81 70]]), none),
  ("loop.undef", reason false [store 10 1 (.inst 0), loop [undef 32 1] []], late 32)]

def main : IO UInt32 := do
  let mut failed := 0
  for (name, got, want) in checks do
    if got == want then IO.println s!"check ok {name}"
    else
      failed := failed + 1
      IO.println s!"check FAILED {name}"
      IO.println s!"  {got}"
  IO.println s!"checks: {checks.length}, failed: {failed}"
  return if failed == 0 then 0 else 1

end LocalReasons

def main : IO UInt32 := LocalReasons.main
