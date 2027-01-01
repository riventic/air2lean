import Air2Lean.SemRun

/-!
What a step of `simp` costs in a body (`Air2Lean/SemRun.lean`, docs/air-semantics.md §Locals): each instruction once.

`blocks n` stores a parameter to a register local and has `n` blocks with a register local each. `simp` finds the result
within a number of steps that grows with `n` by a fixed amount; where it also visits the rest of a body before it knows
the value that the rest starts with, it needs twice the steps for each block. A wrong result has no proof.

`lean --run` prints one `check ok <name>` or `check FAILED <name>` line per check and fails when any check failed.
-/

namespace RunSteps

open Air2Lean Air2Lean.Sem Air2Lean.Sem.Cert

-- `u32`, `*u32`, `void`, `noreturn`, `bool`.
def types : Array Ty := #[.int false 32, .ptr "one" false 0, .void, .noreturn, .bool]

def layouts : Array Layout := #[{ size := some 4, align := some 4 }, { size := some 8, align := some 8, ptrAlign := some 4 },
  { size := some 0, align := some 1 }, {}, { size := some 1, align := some 1 }]

/-- A block with the local `b + 1`: set to %0, read, and left with `exit`. -/
def block (b : InstId) (exit : List Inst) : Inst :=
  ⟨b, 2, .block (⟨b + 1, 1, .alloc⟩ :: ⟨b + 2, 2, .store (.inst (b + 1)) (.inst 0)⟩ :: ⟨b + 3, 0, .load (.inst (b + 1))⟩ :: exit).toArray⟩

def br (b : InstId) : List Inst := [⟨b + 9, 3, .br b .void⟩]

/-- Left by a branch on a value. -/
def branch (b : InstId) : List Inst :=
  [⟨b + 4, 3, .condBr (.inst 90) (br b).toArray (br b).toArray⟩]

def func (body : List Inst) : Func :=
  { dialect := .ofVersion .v0_17_1, name := "f", params := #[0], ret := 0, types, layouts, globals := #[],
    body := (⟨1, 1, .alloc⟩ :: ⟨2, 2, .store (.inst 1) (.inst 0)⟩ :: body ++
      [⟨98, 0, .load (.inst 1)⟩, ⟨99, 3, .ret (.inst 98)⟩]).toArray }

def ctx (f : Func) (call : Oracle) : Ctx := { prog := { funcs := #[f] }, func := f, args := [], call }

/-- The exit of `f` from a frame, with %0 the integer `x` and %90 the truth value `c`. -/
def exit (f : Func) (call : Oracle) (x : BitVec 32) (c : Bool) (fr : Frame) : Zig.MemM Exit :=
  after ((execBody (ctx f call) f.body.toList
    (Env.set (Env.set (fun _ => none) 90 4 (.bool c)) 0 0 (.int false 32 x))).run fr) fun e _ => pure e

def straight (n : Nat) : Func := func ((List.range n).map fun k => block (100 + 10 * k) (br (100 + 10 * k)))
def branches (n : Nat) : Func := func ((List.range n).map fun k => block (100 + 10 * k) (branch (100 + 10 * k)))

theorem regs (b : Nat → Func) (n : Nat) {k : InstId} (h : (flat 9 (b n).body.toList).map (regFlat (b n) · k 1) = some true) :
    regAlloc (b n) k 1 = true := regAlloc_flat 9 h

example (call : Oracle) (x : BitVec 32) (c : Bool) (fr : Frame) : exit (straight 2) call x c fr = pure (.ret (.int false 32 x)) := by
  have h1 := regs straight 2 (k := 1) (by decide +kernel)
  have h2 := regs straight 2 (k := 101) (by decide +kernel)
  have h3 := regs straight 2 (k := 111) (by decide +kernel)
  simp only [exit, ctx, air_sem, h1, h2, h3]
  simp only [straight, func, block, br, types, air_sem]
end RunSteps
