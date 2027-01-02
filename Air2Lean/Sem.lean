import ZigLean.Bit
import ZigLean.Mem
import ZigLean.Mem.Abi
import ZigLean.Endian
import ZigLean.PackedRepr
import ZigLean.PackedExt
import ZigLean.Float.TargetOps
import ZigLean.Float.CompilerRt
import ZigLean.Float.LibmCall
import ZigLean.Float.Routes
import ZigLean.Conc.Endian
import ZigLean.Conc.PtrAtomic
import ZigLean.Conc.Spawn
import ZigLean.Conc.Future
import ZigLean.Os.Clock
import ZigLean.Os.Mmap
import ZigLean.Os.UnfairLock
import Air2Lean.Air.Op
import Air2Lean.Air.FloatRoutes
import Air2Lean.SemAttr
import Air2Lean.SemFast
import Air2Lean.SemPlace
import Air2Lean.Program
import Air2Lean.SemIndirect

/-!
# Formal semantics of canonical AIR (fragment)

A definitional interpreter for the decoded, canonical AIR that the translator reads
(`Air2Lean.Func`, the output of `Air2Lean.normalize`). It is stated over the translator's own
input datatypes, not over the generated Lean, so a theorem relating the two is a statement
about the translation (`docs/air-semantics.md`).

The fragment:

* values: integers of any width with their signedness, `bool`, `void`, and a single or many
  pointer (`Zig.Ptr`); the SSA environment records each value's AIR type, so an access takes
  its alignment and pointee from the pointer's type;
* integer arithmetic (`add`/`sub`/`mul` checked, wrapping and saturating; division and
  remainder; `min`/`max`; `@abs`; bitwise `and`/`or`/`xor`/`not`; shifts; bit counts and
  permutations; the overflow builtins, whose result is a pair), comparisons,
  `bool_and`/`bool_or`, `intcast` and `trunc`;
* control flow: `block`/`br`, `cond_br`, `switch_br` (§Switches), `loop`/`repeat`, a labeled switch
  (`loop_switch_br`/`switch_dispatch`: a loop over the case chain, whose selector is in the frame),
  `ret`, `unreach`, `trap`, and a call to a safety-panic handler;
* memory, ZigLean's byte-level `Zig.Mem` (`Zig.MemM`): a local whose address is taken is a stack
  block (`Zig.allocStack`), allocated when the function is entered and freed when it returns, and its
  `alloc` gives the block's address (`allocSlots`); `load`/`store` of an integer, `bool` or
  pointer go through `Zig.load`/`Zig.store` at the pointer type's alignment (`store` of
  `undefined`: `Zig.storeUndef`); `struct_field_ptr` of a non-`packed` struct is
  `Zig.ptrProject` by the field's offset; a pointer `bitcast` keeps the pointer (checking a
  stricter alignment), `@intFromPtr` is its address and `@ptrFromInt` the pointer at an address
  (§Pointers and addresses); `==`/`!=` and
  the order of two pointers compare their addresses (`Zig.ptrEqAddr`, `Zig.ptrLt`, `Zig.ptrLe`);
  `@memset`, `@memcpy` and `@memmove` of slices and array pointers, slicing, `@fieldParentPtr`
  and pointers into a slice's fields (§Bulk memory, slicing and parent pointers); globals: the
  memory at program start has a block per global, read-only but for a `var`, and a pointer
  constant points into it (`Air2Lean/SemGlobals.lean`);
* optionals (`?T`, and `?*T`, `?[]T` of plain pointers and slices: `ptrOpt`) and error unions as
  values: `is_null`, `is_non_null`, `optional_payload`, `wrap_optional`, `is_err`, `is_non_err`,
  the two unwraps, the two wraps, `try`; a cast to an optional pointer (`optCast`); optionals in
  memory: `is_null_ptr`, `is_non_null_ptr` and the payload pointers (§Optionals in memory); errors
  and error unions in memory: `is_err_ptr`, `is_non_err_ptr`, the two unwraps through a pointer,
  `errunion_payload_ptr_set` and `try_ptr` (§Error unions in memory);
* tagged unions, and bare unions with their safety tag, as values and in memory (§Tagged unions):
  `get_union_tag`, `union_init`, `set_union_tag`, a field's payload and a pointer to it; `extern`
  and `packed` unions as their bytes (§Extern and packed unions): `union_init`, a field's value,
  `@bitCast` and `==` of a packed one, and a pointer to a field;
* floats (`Zig.Float`, §Floats): arithmetic, the division family, `@mulAdd`, `@sqrt`, rounding,
  comparisons and conversions as the generated code computes them at `--float-semantics ieee`;
* vectors of integer, float and `bool` lanes (`vecLane`, §Vectors): a vector is the aggregate of
  its lanes, lane 0 first; a lane-wise operation is the scalar arm on each lane (`evalLanes`);
  `@splat`, `@select`, `@reduce`, `@shuffle` and the casts between an array and a vector of its
  items have arms of their own; a vector of integers or `bool`s in memory goes through its lanes'
  encoding (`vecEncOf`: packed lanes, or the self-hosted x86_64 backend's strided lanes); an item
  pointer into a vector exists only for lanes with a byte of their own (`byteLanes`), and a pointer
  whose type names a lane is the vector's address (§Bit-pointers and lane pointers);
* direct calls through an oracle (`Ctx.call`); `run` ties the oracle to the program;
* debug instructions have no effect.

`Ctx.view` (none in `execFunc`) is a certificate device for pure-function slices
(`Air2Lean/SemView.lean`), not part of the meaning of AIR.

Every other instruction, value or shape is *stuck*: it denotes `⊥` (no behaviour, `Option`'s
`none`). The arithmetic primitives are ZigLean's (`Zig.add`, `Zig.intCast`, …): this file fixes
the meaning of the AIR *program structure* (SSA dataflow, operand typing, control flow, locals,
calls) over those primitives. The primitives' own fidelity to Zig is a separate premise
(`docs/air-semantics.md` §Trusted base).

There is one memory model: the one the generated code of a memory-using function runs in.
-/

namespace Air2Lean.Sem

open Zig

/-- A runtime value of the fragment. An integer carries its AIR signedness and width. -/
inductive Value where
  | int (signed : Bool) (w : Nat) (v : BitVec w)
  | bool (b : Bool)
  | void
  /-- A single or many pointer. Its alignment and pointee come from its AIR type (`Env`). -/
  | ptr (p : Zig.Ptr)
  /-- The address of a part of the register local `id` (`regAlloc`), whose `alloc` has the type `pt`: the
  field that `path` leads to, the whole local for `[]`. `load` and `store` read and write that part of the
  local's cell in the frame, and `struct_field_ptr` makes the path longer. Every other operation on it is
  stuck. -/
  | cell (id : InstId) (pt : TyId) (path : List Nat)
  /-- A field that is undefined, of a register local that is set field by field. It is in the cell of
  the local only (`cellWrite`): a `load` of it is `.unspecified`, or its one value if its type has no bits
  (`cellRead`), so no instruction has it
  as its value. -/
  | undef
  /-- The address of a read-only copy (`copyAlloc`) that holds no value yet: only the `store` of its
  value takes it. Every other operation on it is stuck. -/
  | refNew
  /-- The address of a read-only copy (`copyAlloc`) that holds the value `v` of the type `t`: a cast
  to a pointer keeps it, and a `load` of the type `t` reads `v`. Every other operation on it is
  stuck. -/
  | ref (t : TyId) (v : Value)
  /-- A slice `[]T`: its item pointer and length (`Zig.Slice`). -/
  | slice (s : Zig.Slice)
  /-- An optional `?T` of a payload that is not a pointer: `null`, or the payload. -/
  | optNone
  | optSome (v : Value)
  /-- An error union `E!T`: the payload, or an error by name (`Zig.ErrName`). -/
  | errOk (v : Value)
  | errErr (name : String)
  /-- An error of an error set, by name. -/
  | errName (name : String)
  /-- A struct, tuple or array is the list of its fields or items in order, `aggCons v₀ (aggCons
  v₁ … aggNil)` (`Value.ofList`, `Value.items?`; an array with a sentinel has the sentinel as its
  last item, as an aggregate constant of the AIR and its bytes have). Its AIR type (`Env`) tells which. The list is part of this type, not
  a `List Value`, so that `Value` is a plain inductive type: equality is decidable by `deriving`
  and a proof goes by `induction`. -/
  | aggNil
  | aggCons (head tail : Value)
  /-- A float of the format `fmt`: its bits (`Zig.Float`), the value the generated code holds.
  A NaN that an operation makes is the model's canonical NaN, whose bits are no native ones:
  only its bytes in memory (undefined) and `@bitCast` of it (`.unspecified`) see them. -/
  | float (fmt : FloatFmt) (x : Zig.Float fmt)
  /-- An `extern` or `packed` union: its bytes, as many as its size, each as ZigLean's memory has
  it (`Zig.Byte`: undefined, a pointer's byte, …), as the generated `structure U where bytes :
  Vector Zig.Byte n` is (§Extern and packed unions). Its AIR type (`Env`) tells which union. -/
  | bytes (bs : Array Zig.Byte)
  /-- A std object that the model owns (`Zig.ModelHandle`): a `std.Thread` by its thread id, `std.Io`, an
  `Io.Group` without tasks (`Io.Group.init`; one with tasks is no value, as in ZigLean), and the task of an
  `Io.Future` (`futureVal`). Only the bound concurrent calls take a thread or an `Io` and make a thread or a
  future (`evalBound`, `callValue`). -/
  | handle (h : Zig.ModelHandle)
  /-- What a region of flagged float operations computes (`Zig.FExpr`, §Flagged floats): its AIR type is
  `Ty.floatExpr`, which only `FastMath.lower` makes. It has no bytes. -/
  | expr (fmt : FloatFmt) (e : Zig.FExpr fmt)
  deriving DecidableEq, Inhabited

/-- The aggregate of the fields or items `vs`. -/
def Value.ofList : List Value → Value
  | [] => .aggNil
  | v :: vs => .aggCons v (Value.ofList vs)

/-- The fields or items of an aggregate; `none` for any other value. -/
def Value.items? : Value → Option (List Value)
  | .aggNil => some []
  | .aggCons v t => (v :: ·) <$> t.items?
  | _ => none

theorem Value.items?_ofList (vs : List Value) : (Value.ofList vs).items? = some vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [Value.ofList, Value.items?, ih, Option.map_eq_map, Option.map_some]

/-- No behaviour: an ill-typed or out-of-fragment step. Distinct from every panic
(`Zig.Error`): it is `Option`'s `none`, the bottom of `Zig.Result`'s order. -/
def stuck {α : Type} : Result α := ExceptT.mk none

/-- SSA environment: the AIR type and the value of each instruction that has run. -/
abbrev Env := InstId → Option (TyId × Value)

/-- The frame of a running function: the contents of its register locals (`none`: undefined), and the
selector of each labeled switch that it has entered, by the `loop_switch_br` (an id of no local). Its
stack blocks do not change while it runs (`Ctx.slots`). -/
structure Frame where
  cells : InstId → Option Value := fun _ => none

def Frame.setCell (fr : Frame) (id : InstId) (v : Option Value) : Frame :=
  { fr with cells := fun j => if j = id then v else fr.cells j }

theorem Frame.setCell_cells (fr : Frame) (id j : InstId) (v : Option Value) :
    (fr.setCell id v).cells j = if j = id then v else fr.cells j := rfl

theorem Frame.setCell_setCell (fr : Frame) (id : InstId) (v w : Option Value) :
    (fr.setCell id v).setCell id w = fr.setCell id w := by
  cases fr; simp only [setCell, mk.injEq]; funext j; split <;> rfl

theorem Frame.setCell_eq (fr : Frame) (id : InstId) (v : Option Value) (h : fr.cells id = v) :
    fr.setCell id v = fr := by
  subst h; cases fr; simp only [setCell, mk.injEq]; funext j; split <;> simp_all

/-- Writes to different cells commute; a certificate orders them by id. `id` (removed by `id_eq`) keeps
`simp` from taking this for a permutation lemma, which it applies only when the result is smaller in its
term order: that depends on the values, not on the ids. -/
theorem Frame.setCell_comm (fr : Frame) (a b : InstId) (v w : Option Value) (h : b < a) :
    (fr.setCell a v).setCell b w = (fr.setCell b w).setCell a (id v) := by
  cases fr; simp only [setCell, mk.injEq]; funext j
  by_cases hb : j = b <;> by_cases ha : j = a <;> simp_all <;> omega

def Env.set (env : Env) (id : InstId) (t : TyId) (v : Value) : Env :=
  fun j => if j = id then some (t, v) else env j

/-- `env` after a `store` through `p`: if the store gave a read-only copy its value, `p` names the
address of the copy that holds it (`w`, of `refStore`). -/
def Env.hold (env : Env) (p : Val) : Option Value → Env
  | none => env
  | some w => match p with
    | .inst a => fun j => if j = a then (env a).map fun q => (q.1, w) else env j
    | _ => env

@[simp] theorem Env.hold_none (env : Env) (p : Val) : env.hold p none = env := rfl

/-- How a body ends: `br` to a block (with its value), `repeat` of a loop (also the next round of a
labeled switch, whose selector `switch_dispatch` has written to the frame), or `ret`. -/
inductive Exit where
  | br (target : InstId) (v : Value)
  | rep (target : InstId)
  | ret (v : Value)
  deriving DecidableEq, Inhabited

/-! ## The monad of a body

The interpreter runs a body in the monad that the generated code of the function runs in:
`Zig.MemM`, or `Zig.ConcM Tgt` for a concurrent function (`Program.concFuncs`: a function that reaches a
sync op, or that concurrent code reaches and that has a step on shared state). An atomic op is
ZigLean's; a step on shared state without an arm here is stuck. There is one interpreter over both
(`BodyMonad`). It differs between them in one place: a step that stops at
a sync op (`BodyMonad.conc`) has no meaning in `Zig.MemM`, so a sequential run of an atomic op is
stuck. The monad defaults to `Zig.MemM` in `Oracle` and `Ctx`.

`Tgt` is the program's type of spawn targets. The atomic ops do not depend on it. A bound
concurrent call (`Thread.spawn`, `Thread.join`, a futex call: `boundFn?`) is a step of the same kind:
the ZigLean operation that the emitted code runs, through `BodyMonad.conc`. A spawn holds its child as
data, a `Tgt`; `SpawnTargets` ties that data to a function of the program and its arguments. -/

/-- The result type of a function as data: the type `ret` with the tables that give it a meaning. A task of `Io.async`
writes its result by it. -/
structure ResultTy where
  dialect : Dialect
  types : Array Ty
  layouts : Array Layout
  ret : TyId
  deriving Repr, Inhabited, BEq

/-- The result type of `f`. -/
def _root_.Air2Lean.Func.resultTy (f : Func) : ResultTy :=
  { dialect := f.dialect, types := f.types, layouts := f.layouts, ret := f.ret }

/-- A function with the result type `r` and nothing else, for the operations that read a type of a function. -/
def ResultTy.func (r : ResultTy) : Func :=
  { dialect := r.dialect, name := "", params := #[], ret := r.ret, body := #[], types := r.types, layouts := r.layouts,
    globals := #[] }

/-- What a spawn target of a program stands for: `task t` is the function of the program and its
captured arguments, `group t` the `Io.Group` that it is a task of (`none`: a thread of its own).
`target?` is the target that a spawn of a function on arguments makes, in a group or not. `task` and
`target?` may be `none` (a capture without a `Value`): the spawn, or the child, is then
stuck. A stuck run is below every other, so a certificate of a spawner is an equation of trees, never only `⊑`.

A task of `Io.async` writes its result into a runtime record: `slot t` is the record (`none`: the result is
dropped), `future?` the target that `Io.async` makes for a record. `worker n` is the result type of the
function `n`, which gives the dictionary of the result.

Where each field is checked:
* `policy` (the program's spawn policy, `--spawn-policy`) and `target?`: by the certificate. The step
  equation of a spawner has the generated spawns on its other side, and holds at no other policy or target.
* `task_target`, `slot_target` and `future_target`: here, by whoever builds the structure (`ofTask` by a check at
  each spawn).
* `worker`: by the interpreter's dispatcher (`Sem.dispatch`), against the program. A task whose result
  type is not the program's is stuck.
* `task`, `group` and `slot`, as what the scheduler runs for `t`: by nothing here. The scheduler runs a dispatcher, and that the
  generated one runs `task t` is a hypothesis of the whole-program theorems (`hd` of `program_le` and
  `program_eq`, `Air2Lean/SemSched.lean`). A certificate proves it (`dispatch_<fn>`). -/
class SpawnTargets (Tgt : Type) where
  policy : Zig.SpawnPolicy
  target? : Option Zig.Ptr → String → List Value → Option Tgt
  task : Tgt → Option (String × List Value)
  group : Tgt → Option Zig.Ptr
  task_target : ∀ {g name args t}, target? g name args = some t → task t = some (name, args) ∧ group t = g
  /-- What the program's run is given of the OS (`Zig.Os.HasEnv` of the generated code: the clocks, the CPU
  mask). `none`: a row that reads it (`OsFn.env`) is stuck. -/
  osEnv : Option Zig.Os.Env := none
  slot : Tgt → Option Zig.Ptr := fun _ => none
  slot_target : ∀ {g name args t}, target? g name args = some t → slot t = none := by exact fun _ => rfl
  future? : Zig.Ptr → String → List Value → Option Tgt := fun _ _ _ => none
  future_target : ∀ {p name args t}, future? p name args = some t →
    task t = some (name, args) ∧ group t = none ∧ slot t = some p := by exact nofun
  worker : String → Option ResultTy := fun _ => none

/-- The targets that decode from a function and its arguments (`dec`, `groupDec` for a task of a group and
`futureDec` for a task of `Io.async` with its record) and stand for exactly them. -/
@[instance_reducible] def SpawnTargets.ofTask {Tgt : Type} (policy : Zig.SpawnPolicy)
    (task : Tgt → Option (String × List Value)) (dec : String → List Value → Option Tgt)
    (group : Tgt → Option Zig.Ptr := fun _ => none)
    (groupDec : Zig.Ptr → String → List Value → Option Tgt := fun _ _ _ => none)
    (osEnv : Option Zig.Os.Env := none) (slot : Tgt → Option Zig.Ptr := fun _ => none)
    (futureDec : Zig.Ptr → String → List Value → Option Tgt := fun _ _ _ => none)
    (worker : String → Option ResultTy := fun _ => none) : SpawnTargets Tgt where
  policy := policy
  osEnv := osEnv
  target? g name args := (g.elim (dec name args) (groupDec · name args)).filter fun t =>
    task t == some (name, args) && group t == g && slot t == none
  task := task
  group := group
  slot := slot
  worker := worker
  future? p name args := (futureDec p name args).filter fun t =>
    task t == some (name, args) && group t == none && slot t == some p
  task_target h := by
    have h := Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Option.filter_eq_some_iff.mp h).2).1
    exact ⟨eq_of_beq h.1, eq_of_beq h.2⟩
  slot_target h := eq_of_beq (Bool.and_eq_true_iff.1 (Option.filter_eq_some_iff.mp h).2).2
  future_target h := by
    have h := Bool.and_eq_true_iff.1 (Option.filter_eq_some_iff.mp h).2
    have h' := Bool.and_eq_true_iff.1 h.1
    exact ⟨eq_of_beq h'.1, eq_of_beq h'.2, eq_of_beq h.2⟩

/-- A program without a spawn has no target. -/
instance : SpawnTargets Empty := .ofTask .available nofun fun _ _ => none

/-- `M` runs function bodies: a step over the memory, a step over the part of it that other threads change
without a race (the address space), and a step of `Zig.ConcM Tgt`, which can stop at sync ops, with the
program's spawn targets. -/
class BodyMonad (M : Type → Type) (Tgt : outParam Type) where
  mem {α : Type} : MemM α → M α
  shared {α : Type} : MemM α → M α
  conc {α : Type} : ConcM Tgt α → M α
  targets : SpawnTargets Tgt

/-- A sequential body: no sync op (stuck). -/
instance : BodyMonad MemM Empty where
  mem x := x
  shared x := x
  conc _ := StateT.lift stuck
  targets := inferInstance

/-- A concurrent body: a step over the memory does not stop, one over its shared part stops first. -/
instance {Tgt : Type} [SpawnTargets Tgt] : BodyMonad (ConcM Tgt) Tgt where
  mem := ConcM.liftMem
  shared := ConcM.shared
  conc x := x
  targets := inferInstance

theorem mem_memM {α : Type} (x : MemM α) : (BodyMonad.mem x : MemM α) = x := rfl
theorem mem_concM {Tgt α : Type} [SpawnTargets Tgt] (x : MemM α) : (BodyMonad.mem x : ConcM Tgt α) = ConcM.liftMem x := rfl
theorem conc_concM {Tgt α : Type} [SpawnTargets Tgt] (x : ConcM Tgt α) :
    (BodyMonad.conc x : ConcM Tgt α) = x := rfl
theorem targets_concM {Tgt : Type} [T : SpawnTargets Tgt] :
    (BodyMonad.targets (ConcM Tgt) : SpawnTargets Tgt) = T := rfl

/-- A call oracle: the meaning of a direct call by fully qualified name. -/
abbrev Oracle (M : Type → Type := MemM) := String → List Value → M Value

/-- The complete original source program. Its execution classification is derived from its
functions and model bindings, never supplied independently of them. -/
abbrev Prog := Program

/-- Everything a body needs besides its environment: the complete original program, the
function (its type table), and a call oracle for direct calls by fully qualified name. -/
structure Ctx (M : Type → Type := MemM) where
  prog : Prog
  func : Func
  /-- The runtime arguments, in parameter order. -/
  args : List Value
  call : Oracle M
  /-- The *view* of a slice: the items that `slice_elem_val` of the instruction `k` reads, instead
  of reading memory. `execFunc` has no view (`fun _ => none`), so it is not part of the meaning
  of AIR; a certificate of a pure function with a slice parameter runs the function with the
  items the caller read (`execFuncV`), and `Air2Lean.SemView` proves once that this agrees with
  `execFunc` up to the reads' footprint (`docs/air-semantics.md` §Pure-function slices). -/
  view : InstId → Option (Array Value) := fun _ => none
  /-- The stack blocks of the function's addressable locals, by the `alloc` (`allocSlots`). -/
  slots : List (InstId × Zig.Ptr) := []

def tyOf (f : Func) (t : TyId) : Ty := f.types[t]?.getD .void

def isBool (f : Func) (t : TyId) : Bool :=
  match tyOf f t with
  | .bool => true
  | _ => false

/-- A constant of an integer type as the bit vector the generated code writes:
`n` for `n ≥ 0`, `-(|n|)` otherwise (both equal `BitVec.ofInt w n`, `litBV_eq_ofInt`). -/
def litBV (w : Nat) (n : Int) : BitVec w :=
  if n < 0 then -(BitVec.ofNat w (-n).toNat) else BitVec.ofNat w n.toNat

theorem litBV_eq_ofInt (w : Nat) (n : Int) : litBV w n = BitVec.ofInt w n := by
  unfold litBV
  split
  · rename_i h
    have : n = -((-n).toNat : Int) := by omega
    conv => rhs; rw [this]
    rw [BitVec.ofInt_neg, BitVec.ofInt_natCast]
  · rename_i h
    have : n = (n.toNat : Int) := by omega
    conv => rhs; rw [this]
    rw [BitVec.ofInt_natCast]

/-- The integer type of an instruction's result, or `none`. -/
def intTy? (f : Func) (t : TyId) : Option (Bool × Nat) :=
  match tyOf f t with
  | .int s w => some (s, w)
  | _ => none

/-- The format of an AIR float type of `n` bits (`Check.lean` admits only these five widths). -/
def floatFmt? : Nat → Option FloatFmt
  | 16 => some .f16
  | 32 => some .f32
  | 64 => some .f64
  | 80 => some .f80
  | 128 => some .f128
  | _ => none

/-- The float format of an instruction's result type, or `none`. -/
def floatTy? (f : Func) (t : TyId) : Option FloatFmt :=
  match tyOf f t with
  | .float n => floatFmt? n
  | _ => none

-- The certificates' `simp` set reduces a float arm's type test as it does `intTy?`'s.
attribute [air_sem] floatTy? floatFmt?

/-- The integer tag type of the enum type `t`: its signedness and width. An enum value is its tag,
a `Value.int` of this type (as its bytes in memory and `@intFromEnum` are); the environment's type
tells the two apart. -/
def enumTag? (f : Func) (t : TyId) : Option (Bool × Nat) :=
  match tyOf f t with
  | .enum _ tag _ _ => intTy? f tag
  | _ => none

/-- The signedness and width at which an integer comparison of operands of the type `t` compares:
an integer type's own, an enum's tag type's. Taken from the static type, as `intBin` takes
arithmetic's, so the value of an operand never chooses it. -/
def cmpTy? (f : Func) (t : TyId) : Option (Bool × Nat) :=
  match tyOf f t with
  | .int s w => some (s, w)
  | .enum _ tag _ _ => intTy? f tag
  | _ => none

/-- Is the integer `v` a tag with a name among `fields` (`is_named_enum_value`)? -/
def Value.named (fields : Array (String × Int)) : Value → Bool
  | .int _ w x => fields.any fun (_, n) => litBV w n == x
  | _ => false

/-- An optional type that is a payload and a flag: the payload is not a pointer, or one whose
address zero is a value (`?[*c]T`, `?*allowzero T`: `Func.nullable`). Any other optional pointer is
an address (`ptrOpt`). -/
def plainOpt (f : Func) (t : TyId) : Bool :=
  match f.types[t]? with
  | some (.optional c) => !(f.types[c]? matches some (.ptr ..)) || f.nullable c
  | _ => false

/-- An optional of a plain pointer or slice (`?*T`, `?[*]T`, `?[]T`): `null` is no address, so
the optional is `Option Zig.Ptr` or `Option Zig.Slice` as in the generated code, `.optNone` or
`.optSome` of the pointer or slice here. An optional C or `allowzero` pointer, whose payload can
be address zero, is `plainOpt`. -/
def ptrOpt (f : Func) (t : TyId) : Bool :=
  match f.types[t]? with
  | some (.optional c) => f.plainPtr c || f.plainSlice c
  | _ => false

/-- An optional with values here: `plainOpt` or `ptrOpt`. -/
def optTy (f : Func) (t : TyId) : Bool := plainOpt f t || ptrOpt f t

/-- The payload type of an optional. -/
def optPayloadTy? (f : Func) (t : TyId) : Option TyId :=
  match f.types[t]? with
  | some (.optional c) => some c
  | _ => none

/-- An optional single, many or C pointer: `==` and `!=` compare the addresses, `null` equal only to
`null` (`Zig.optPtrEqAddr`). -/
def optPtrTy (f : Func) (t : TyId) : Bool :=
  match f.types[t]? with
  | some (.optional c) => f.ptrTy c
  | _ => false

def isErrorUnion (f : Func) (t : TyId) : Bool := f.types[t]? matches some (.errorUnion ..)

/-- Is `name` an error of the error set `s` (any name for `anyerror` or an inferred set)? -/
def errIn (f : Func) (s : TyId) (name : String) : Bool :=
  match f.types[s]? with
  | some (.errorSet (some names)) => names.contains name
  | some (.errorSet none) => true
  | _ => false

/-- Is `name` an error of the error union `t`'s set? -/
def errUnionIn (f : Func) (t : TyId) (name : String) : Bool :=
  match f.types[t]? with
  | some (.errorUnion s _) => errIn f s name
  | _ => false

/-! ## Packed structs

A `packed struct` value is its fields in order (`Value.ofList`), as the generated structure is
(`Emit.lean`'s `emitNamedType`). Its bits are ZigLean's `Zig.Packed` class at a dictionary over
`Value`s built the way `Emit.lean` builds the struct's instance: an integer is its bits, `bool` one
bit, an enum its tag (bits that are no named tag of an exhaustive enum are not `valid`), and a
packed struct its fields' bits, field 0 lowest (`toBits`, `Zig.Packed.get`, `Zig.Packed.validAt`).
`@bitCast`, `==`, a constant, a load and a store and a bit-pointer access then go through
ZigLean's own functions of that class (`Zig.Packed.bitCast`, `Zig.Packed.eq?`,
`Zig.Packed.ofBits`, `Zig.loadBits`, `Zig.storeBits`).

Every packable type has a dictionary (`packedOf`, the instances of `ZigLean/PackedRepr.lean`): also
a float and a packed union, whose bits can be undetermined (`mask`: a NaN's, the undefined bits of a
union's bytes; `@bitCast` and `==` of them are `.unspecified`), `void` without bits, and an array or
vector of packable items at any depth, item 0 lowest. These are the logical bits that Zig 0.17's
`@bitCast` reinterprets. A pointer field (Zig 0.14.1 and 0.15.2) has none: the struct is no value
(stuck). -/

/-- The `Zig.Packed` dictionary of a packable type over `Value`s, and the test that a value is one
of the type (`ok`; the dictionary's `toBits` reads only the parts of such a value). -/
structure PackedDict where
  bits : Nat
  inst : Zig.Packed Value bits
  ok : Value → Bool
  /-- Is every bit of every value determined (`mask` is all ones)? Not a float's or a packed union's
  (`Memory.lean`'s `packedHasMask`). -/
  det : Bool := true

/-- `uN`/`iN`: its bits. -/
def intPacked (s : Bool) (w : Nat) : PackedDict where
  bits := w
  inst := {
    toBits := fun
      | .int _ w' x => if h : w' = w then x.cast h else 0
      | _ => 0
    ofBits := fun b => .int s w b }
  ok := fun
    | .int s' w' _ => s' == s && w' == w
    | _ => false

/-- `bool`: one bit (ZigLean's `Zig.Packed Bool 1`). -/
def boolPacked : PackedDict where
  bits := 1
  inst := {
    toBits := fun
      | .bool b => if b then 1#1 else 0#1
      | _ => 0
    ofBits := fun b => .bool (b == 1#1) }
  ok := fun
    | .bool _ => true
    | _ => false

/-- An enum whose tag is `uN`/`iN`: its tag's bits; the bits of a tag without a name are not
`valid` in an exhaustive enum (the generated instance's `valid`). -/
def enumPacked (s : Bool) (w : Nat) (exhaustive : Bool) (fields : Array (String × Int)) : PackedDict where
  bits := w
  inst := {
    toBits := fun
      | .int _ w' x => if h : w' = w then x.cast h else 0
      | _ => 0
    ofBits := fun b => .int s w b
    valid := fun b => !exhaustive || (Value.int s w b).named fields }
  ok := fun
    | v@(.int s' w' _) => s' == s && w' == w && (!exhaustive || v.named fields)
    | _ => false

/-- `void`: no bits. -/
def voidPacked : PackedDict where
  bits := 0
  inst := { toBits := fun _ => 0, ofBits := fun _ => .void }
  ok := fun
    | .void => true
    | _ => false

/-- `fN`: its IEEE bits, none of a NaN's determined (`Zig.Float.detMask`). -/
def floatPacked (fmt : FloatFmt) : PackedDict where
  bits := fmt.width
  inst := {
    toBits := fun
      | .float fmt' x => if h : fmt' = fmt then (h ▸ x).bits else 0
      | _ => 0
    ofBits := fun b => .float fmt ⟨b⟩
    mask := fun
      | .float fmt' x => if h : fmt' = fmt then Zig.Float.detMask (h ▸ x) else 0
      | _ => 0 }
  ok := fun
    | .float fmt' _ => fmt' == fmt
    | _ => false
  det := false

/-- The byte order of the function's target. -/
def byteOrder (f : Func) : Zig.ByteOrder :=
  match f.dialect.endian with
  | .little => .little
  | .big => .big

/-- A packed struct or packed union of `w` bits in `size` bytes is stored with its padding bytes
first (`Emit.lean`'s `packedPadFirst`): the dialect stores the extended backing integer at a big-endian
target (`Dialect.packedExt`, `ZigLean/PackedExt.lean`), and the integer has padding bytes. -/
def packedPadFirst (f : Func) (w size : Nat) : Bool := f.dialect.packedExt && (w + 7) / 8 < size

/-- The width at which the bytes of a packed union of `w` bits in `size` bytes are put in
little-endian order (`Zig.PackedU.leBytes`; `Emit.lean`'s `packedUWidth`): the union's, or the
stored integer's where the padding comes first. -/
def packedWidth (f : Func) (w size : Nat) : Nat := if packedPadFirst f w size then 8 * size else w

/-- The `Zig.Packed` dictionary of a packed union of `w` bits and `size` bytes at the byte order `o`,
whose bytes are in little-endian order at the width `m` (`packedWidth`; the generated instance,
`ZigLean/PackedRepr.lean`): its bits are the first `w` bits of those bytes, a bit that is undefined
there is not determined (`Zig.PackedU.maskOf`: `@bitCast` and `==` of it are `.unspecified`), and
bits make the backing integer's bytes, the rest undefined. -/
def unionPacked (o : Zig.ByteOrder) (m w size : Nat) : PackedDict where
  bits := w
  inst := {
    toBits := fun
      | .bytes bs => Zig.PackedU.bitsOf w (Zig.PackedU.leBytes o m bs)
      | _ => 0
    ofBits := fun b => .bytes (Zig.Raw.ofArray size
      (Zig.PackedU.leBytes o m (Zig.padTo size (Zig.intBytes b)))).toArray
    mask := fun
      | .bytes bs => Zig.PackedU.maskOf w (Zig.PackedU.leBytes o m bs)
      | _ => 0 }
  ok := fun
    | .bytes bs => bs.size == size
    | _ => false
  det := false

/-- The fields `fts` of a packed struct or packed union have the model's bits at the target's byte
order. At big endian a vector field has not (lane 0 is its highest lane there, and Zig 0.15.2 loses
lanes): `Check.lean`'s `checkBigEndian` rejects it, and it has no dictionary here. -/
def packedFieldsOk (f : Func) (fts : List TyId) : Bool :=
  !f.dialect.bigEndian || fts.all fun t => !(f.types[t]? matches some (.vector ..))

/-- The fields' dictionaries, each with its first bit (the sum of the earlier fields' bits). -/
def packedOffsets : List PackedDict → Nat → List (PackedDict × Nat)
  | [], _ => []
  | d :: ds, o => (d, o) :: packedOffsets ds (o + d.bits)

/-- The `n` bits that `part` gives of each item of the aggregate `v`, each at its field's first bit. -/
def partBits (n : Nat) (offs : List (PackedDict × Nat)) (part : (d : PackedDict) → Value → BitVec d.bits)
    (v : Value) : BitVec n :=
  ((offs.zip (v.items?.getD [])).map fun ((d, o), x) => (part d x).setWidth n <<< o).foldl (· ||| ·) 0

/-- A packed struct of the fields `parts`: field 0 in the lowest bits. An array or a vector is
that of its items. -/
def structPacked (parts : List PackedDict) : PackedDict :=
  let n := (parts.map (·.bits)).sum
  let offs := packedOffsets parts 0
  { bits := n
    inst := {
      toBits := partBits n offs fun d x => @Zig.Packed.toBits Value d.bits d.inst x
      ofBits := fun b => .ofList (offs.map fun (d, o) => @Zig.Packed.get Value d.bits n d.inst b o)
      valid := fun b => offs.all fun (d, o) => @Zig.Packed.validAt Value d.bits n d.inst b o
      mask := fun v => if parts.all (·.det) then BitVec.allOnes n
        else partBits n offs (fun d x => @Zig.Packed.mask Value d.bits d.inst x) v }
    det := parts.all (·.det)
    ok := fun v => match v.items? with
      | some xs => xs.length == parts.length && (parts.zip xs).all fun (d, x) => d.ok x
      | none => false }

/-- The bit width of a packed union of the fields `ds`: its widest field's (every field's from Zig 0.16
on), as `Emit.lean`'s `packedUnionBits`. -/
def widestBits (ds : List PackedDict) : Nat := ds.foldl (fun m d => Nat.max m d.bits) 0

/-- The `Zig.Packed` dictionary of the packable type `t`: an integer, `bool`, a float, `void`, an enum
with an integer tag, a packed struct or packed union of these, or an array (without a sentinel:
`Air2Lean/BitCast.lean`'s `sentinelBitCastFailure`) or vector of these. A packed union has the target's
byte order and the exporter's size, and at big endian none with a field narrower than the union
(up to Zig 0.15.2: no evidence of its place, `checkBigEndian`). The fuel bounds the nesting. -/
def packedOf (f : Func) : Nat → TyId → Option PackedDict
  | 0, _ => none
  | k + 1, t =>
    match f.types[t]? with
    | some (.int s w) => some (intPacked s w)
    | some .bool => some boolPacked
    | some (.float w) => (floatFmt? w).map floatPacked
    | some .void => some voidPacked
    | some (.array n c false) | some (.vector n c) =>
      (packedOf f k c).map fun d => structPacked (List.replicate n d)
    | some (.enum _ tag exhaustive fields) => match f.types[tag]? with
      | some (.int s w) => some (enumPacked s w exhaustive fields)
      | _ => none
    | some (.union _ layout none fields) =>
      if layout == "packed" && packedFieldsOk f (fields.toList.map (·.2)) then
        match fields.toList.mapM fun ft => packedOf f k ft.2, (f.layouts[t]?).bind (·.size) with
        | some ds, some size =>
          let w := widestBits ds
          if f.dialect.bigEndian && ds.any (·.bits != w) then none
          else some (unionPacked (byteOrder f) (packedWidth f w size) w size)
        | _, _ => none
      else none
    | some (.struct _ layout fields) =>
      if layout == "packed" && packedFieldsOk f (fields.toList.map (·.2)) then
        (fields.toList.mapM fun ft => packedOf f k ft.2).map structPacked
      else none
    | _ => none

/-- `f` without its body and the values that this carries as bytes (`Func.raw`): its dialect,
signature, type and layout tables. A definition by recursion on a constant or a type (`constAgg`,
`encOf`) is applied to this, never to `f`: a recursive definition does not unfold on a variable, so
only then are its values at two functions that differ in their bodies (a rewritten function,
`Air2Lean/SemRewrite.lean`) equal by `rfl`. -/
def _root_.Air2Lean.Func.noBody (f : Func) : Func := { f with body := #[], raw := {} }

/-- The dictionary of a packable type `t` (`packedOf`), at `f` without its body (`Func.noBody`):
two functions that differ in their bodies only have equal dictionaries by `rfl`. -/
def packable? (f : Func) (t : TyId) : Option PackedDict :=
  packedOf f.noBody (f.types.size + 1) t

/-- The dictionary of the packed struct type `t`; `none` for every other type, and for a packed
struct with a field that has none. -/
def packedStruct? (f : Func) (t : TyId) : Option PackedDict :=
  match f.types[t]? with
  | some (.struct _ layout _) => if layout == "packed" then packable? f t else none
  | _ => none

/-- An `extern` or `packed` union: no tag, its value is its bytes (`Value.bytes`). Its old AIR's
`set_union_tag` does nothing. -/
def untaggedUnion (f : Func) (u : TyId) : Bool :=
  match tyOf f u with
  | .union _ layout none _ => layout == "extern" || layout == "packed"
  | _ => false

/-- The dictionary of the packed union `t` (`unionPacked`); `none` for every other type. -/
def packedUnion? (f : Func) (t : TyId) : Option PackedDict :=
  match f.types[t]? with
  | some (.union _ layout none _) => if layout == "packed" then packable? f t else none
  | _ => none

/-- The dictionary of a packed struct or packed union `t`: a value whose bits are its meaning
(constants from bits, `==`). -/
def packedVal? (f : Func) (t : TyId) : Option PackedDict :=
  (packedStruct? f t).orElse fun _ => packedUnion? f t

/-- A packed struct or packed union constant: the value of its backing integer's bits
(`Zig.Packed.ofBits`, as the generated constant). -/
def packedConst (f : Func) (t : TyId) (n : Int) : Result Value :=
  match packedVal? f t with
  | some d => pure (@Zig.Packed.ofBits Value d.bits d.inst (litBV d.bits n))
  | none => stuck

/-- `==` of two packed struct values: their bits (`Zig.Packed.eq?`). -/
def packedEq (d : PackedDict) (x y : Value) : Result Bool :=
  if d.ok x && d.ok y then @Zig.Packed.eq? Value d.bits d.inst x y else stuck

/-- `==` of two errors, of any sets: by name (`Zig.ErrName`, as `Zig.errorCodeEnc`'s numbering is injective).
`==` of two optionals: both `null`, or equal payloads, an integer, an enum's tag, a `bool`, `void` or an error;
never a float, a packed value or a pointer (`plainEqTy`). -/
def plainEq : Value → Value → Result Bool
  | .errName m, .errName n => pure (m == n)
  | .optNone, .optNone => pure true
  | .optNone, .optSome _ | .optSome _, .optNone => pure false
  | .optSome (.int s w x), .optSome (.int s' w' y) =>
    if s == s' && w == w' then pure (x.toNat == y.toNat) else stuck
  | .optSome (.bool x), .optSome (.bool y) => pure (x == y)
  | .optSome .void, .optSome .void => pure true
  | .optSome x, .optSome y => plainEq x y
  | _, _ => stuck

/-- The types that `plainEq` compares. The fuel bounds the nesting of optionals. -/
def plainEqTy (f : Func) : Nat → TyId → Bool
  | 0, _ => false
  | n + 1, t => match f.types[t]? with
    | some (.errorSet _) => true
    | some (.optional c) => match f.types[c]? with
      | some (.int ..) | some (.enum ..) | some .bool | some .void => true
      | _ => plainEqTy f n c
    | _ => false

/-- Is `@bitCast` defined on the logical bits (Zig 0.17's; `Dialect.bitCast`)? -/
def logicalCast (f : Func) : Bool := f.dialect.bitCast == .logical

/-- An array, a vector or `void`: a Zig 0.17 `@bitCast` of one, or to one, goes through its logical
bits (`Air2Lean/BitCast.lean`'s `logicalBitCastTy`, with enums); an older one reinterprets its memory. -/
def lanedTy (f : Func) (t : TyId) : Bool :=
  match f.types[t]? with
  | some (.array ..) | some (.vector ..) | some .void => true
  | _ => false

/-- The dictionaries of a `@bitCast` through the bits: between two packable types of the same bit size,
one a packed struct or packed union, or under Zig 0.17's logical `@bitCast` (`logicalCast`) an
array or a vector. An enum is on a side only in the latter semantics. An older cast to or from an array
or a vector reinterprets the bytes (`reprCast`). -/
def packedCast? (f : Func) (src dst : TyId) : Option (PackedDict × PackedDict) :=
  if (packedVal? f src).isSome || (packedVal? f dst).isSome ||
      (logicalCast f && src != dst && (lanedTy f src || lanedTy f dst)) then
    match packable? f src, packable? f dst with
    | some d₁, some d₂ =>
      if (logicalCast f || ((enumTag? f src).isNone && (enumTag? f dst).isNone)) && d₁.bits == d₂.bits then
        some (d₁, d₂)
      else none
    | _, _ => none
  else none

/-- The bits of the value `x` of the dictionary `d` (`Zig.Packed.toBits?`: an undetermined one is
`.unspecified`). -/
def packedBits? (d : PackedDict) (x : Value) : Result (BitVec d.bits) :=
  if d.ok x then @Zig.Packed.toBits? Value d.bits d.inst x else stuck

/-- `@bitCast` of `x` through its bits: `packedBits?`, then `Zig.Packed.ofBits?` (bits that
are no value of the result, an enum tag without a name in it, are illegal behaviour), as the generated
code casts a packed struct to and from its backing integer. -/
def packedBitCast (d₁ d₂ : PackedDict) (x : Value) : Result Value :=
  if h : d₁.bits = d₂.bits then do
    @Zig.Packed.ofBits? Value d₂.bits d₂.inst ((← packedBits? d₁ x).cast h)
  else stuck

/-! ## Tagged unions

A tagged union `union(enum)`, and a bare `union` of a build with safety (its hidden safety tag,
`Json.lean`'s `safety_tag`), is the pair of its tag and its active field's payload,
`Value.ofList [tag, payload]`: the tag a `Value.int` of the tag enum's integer type (as an enum value
is), a `void` payload `.void`. The generated inductive type has a constructor per field (`Emit.lean`'s
`emitNamedType`); the tag selects the field of its name. `get_union_tag` is the tag, `union_init`
the pair, `struct_field_val` the active field's payload (another field: illegal behaviour, the
generated accessor's; with safety Sema checks the tag first). In memory a union is its tag and its
payload at the compiler's offsets (`unionOffsets?`), the rest undefined (`unionEnc`, the generated
`Zig.Enc`); `set_union_tag` writes the tag and keeps the payload's bytes, as the generated code does,
and a field pointer points to the payload. A `noreturn` field is never active (`uninhabitedTy`): it takes no
part in the layout, and bytes with its tag are no value. 0.16.0 stores no tag for a union with one inhabited
field: where the export gives such a union the size of that field, no byte is left for a tag, so the bytes are
the field's and the tag is the field's (`soleUnion?`). A tagged union of any other layout has no memory dictionary
(stuck). An `extern` or `packed` union is its bytes (§Extern and packed
unions); every field pointer of one is its address (`unionFieldOffset?`). -/

/-- The tag of field `idx` of the tagged union `t`: the tag type's signedness and width and the value
of the tag enum's field of the field's name; `none` for every other type, for a tag enum that is not
exhaustive and for a tag that is no integer. -/
def unionTagOf? (f : Func) (t : TyId) (idx : Nat) : Option (Bool × Nat × Int) :=
  match tyOf f t with
  | .union _ _ (some tag) fields =>
    match tyOf f tag, enumTag? f tag, fields[idx]? with
    | .enum _ _ true tagFields, some (s, w), some (name, _) =>
      (tagFields.find? (·.1 == name)).map fun (_, v) => (s, w, v)
    | _, _, _ => none
  | _ => none

/-- The tag value of field `idx` (`unionTagOf?`), a `Value.int`. -/
def unionTagVal? (f : Func) (t : TyId) (idx : Nat) : Option Value :=
  (unionTagOf? f t idx).map fun (s, w, v) => .int s w (litBV w v)

/-- Is `t` a tagged union with a value here: every field has a tag (`unionTagOf?`)? -/
def unionTy (f : Func) (t : TyId) : Bool :=
  match tyOf f t with
  | .union _ _ (some _) fields => (List.range fields.size).all fun k => (unionTagOf? f t k).isSome
  | _ => false

/-- The type of the payload of a value `w` of the tagged union `t`: the type of the field that its
tag selects; an id outside the type table (no value, `valOkIn`) when it selects none. -/
def unionPayloadTy (f : Func) (t : TyId) (w : Value) : TyId :=
  match tyOf f t, w.items? with
  | .union _ _ _ fields, some (tag :: _) =>
    match (List.range fields.size).find? fun k => unionTagVal? f t k == some tag with
    | some k => (fields[k]?.map (·.2)).getD f.types.size
    | none => f.types.size
  | _, _ => f.types.size

/-- The payload of an optional or error-union constant: an integer, an enum, a float, `bool` or
`void`. A float constant is its bits, NaN payloads included, as the generated code writes it
(`Zig.Float.ofBits`). -/
def constVal (f : Func) : Val → Result Value
  | .int t n => match tyOf f t with
    | .int s w => pure (.int s w (litBV w n))
    | _ => packedConst f t n
  | .enumTag t n => match enumTag? f t with
    | some (s, w) => pure (.int s w (litBV w n))
    | none => stuck
  | .float t bits => match floatTy? f t with
    | some fmt => pure (.float fmt (Zig.Float.ofBits (BitVec.ofNat fmt.width bits)))
    | none => stuck
  | .bool b => pure (.bool b)
  | .void => pure .void
  | _ => stuck

/-- Is `t` a struct (a `packed` one with a dictionary, `packedStruct?`) or a tuple: a type with
fields (`struct_field_val`)? -/
def structTy (f : Func) (t : TyId) : Bool :=
  match f.types[t]? with
  | some (.struct _ layout _) => layout != "packed" || (packedStruct? f t).isSome
  | some (.tuple _) => true
  | _ => false

/-- Is `c` a lane type of the vectors here: an integer, `bool` or a float of a Zig format (`floatFmt?`)?
A positive list, the lanes that the checker accepts (`Check.lean`): a lane kind that a scalar arm
admits later reaches no vector arm unreviewed. -/
def vecLane (f : Func) (c : TyId) : Bool :=
  f.types[c]? matches some (.int ..) || f.types[c]? matches some .bool || (floatTy? f c).isSome

/-- Is `t` an array or a vector (of `vecLane` lanes): a type with items (`array_elem_val`)? -/
def arrayTy (f : Func) (t : TyId) : Bool :=
  f.types[t]? matches some (.array ..) ||
    match f.types[t]? with
    | some (.vector _ c) => vecLane f c
    | _ => false

/-- The number of fields or items of a value of an aggregate type, whose values are
`Value.ofList`s: the fields of a struct (a `packed` one with a dictionary, `packedStruct?`) or
tuple, the items of an array (its sentinel included), the lanes of a vector of `vecLane` lanes.
`none` for every other type. -/
def aggCount? (f : Func) (t : TyId) : Option Nat :=
  match f.types[t]? with
  | some (.struct _ layout fields) =>
    if layout != "packed" || (packedStruct? f t).isSome then some fields.size else none
  | some (.tuple fields) => some fields.size
  | some (.array len _ sentinel) => some (len + if sentinel then 1 else 0)
  | some (.vector len c) => if vecLane f c then some len else none
  | _ => none

/-- The size and ABI alignment of a type, from the export's layout table. -/
def layoutOf (f : Func) (t : TyId) : Option (Nat × Nat) := do
  let l ← f.layouts[t]?
  pure (← l.size, ← l.align)

/-- The tag's and the payload's byte offsets in the tagged union `t`, by the compiler's rule
(`Type.unionLayout`): the payload has the largest field size and the largest field alignment; the
more aligned of the two comes first, the tag when they are equal. `none` unless that rule gives the
exporter's size and alignment, and for a tag or a field without a layout. A `noreturn` field adds no
payload bytes (`inhabitedFields`). -/
def unionOffsets? (f : Func) (t : TyId) : Option (Nat × Nat) :=
  match tyOf f t with
  | .union _ _ (some tag) fields =>
    match layoutOf f tag, (inhabitedFields f.types fields).toList.mapM fun ft => layoutOf f ft.2 with
    | some (ts, ta), some ls =>
      let ps := ls.foldl (fun m l => Nat.max m l.1) 0
      let pa := ls.foldl (fun m l => Nat.max m l.2) 1
      let (to, po, size, align) :=
        if ta ≥ pa then (0, Zig.alignUp ts pa, Zig.alignUp (Zig.alignUp ts pa + ps) ta, ta)
        else (Zig.alignUp ps ta, 0, Zig.alignUp (Zig.alignUp ps ta + ts) pa, pa)
      if layoutOf f t == some (size, align) then some (to, po) else none
    | _, _ => none
  | _ => none

/-- `v` holds no address of a register local (`Value.cell`) or of a read-only copy (`Value.ref`), and no
undefined field, at any depth. Only `load`, `store` and `struct_field_ptr` take the first, and `load`, a
cast and `struct_field_ptr` the second (`regUse`, `copyAlloc`), so neither is ever part of another value. -/
def Value.noCell : Value → Bool
  | .cell .. | .refNew | .ref .. | .undef => false
  | .optSome v | .errOk v => v.noCell
  | .aggCons v t => v.noCell && t.noCell
  | _ => true

/-- `v` is an aggregate of `n` fields or items. -/
def Value.hasCount (n : Nat) (v : Value) : Bool := v.items?.map (·.length) == some n

/-- Does `v` have the AIR type `t`? Integers, `bool`, `void`, pointers and slices, and an
aggregate by its shape; the payload types of optionals and error unions and the field and item
types of aggregates are `valOkIn`'s. -/
def valOk (t : Ty) (v : Value) : Bool :=
  match t, v with
  | .int s w, .int s' w' _ => s == s' && w == w'
  | .float n, .float fmt _ => floatFmt? n == some fmt
  | .floatExpr n, .expr fmt _ => floatFmt? n == some fmt
  | .bool, .bool _ => true
  | .void, .void => true
  | .ptr size _ _, .ptr _ => size == "one" || size == "many" || size == "c"
  | .ptr size _ _, .slice _ => size == "slice"
  -- An aggregate by its shape (the field types are `valOkIn`'s): the contents of a register
  -- local, which never hold a register's address.
  | .struct _ _ fields, w => w.hasCount fields.size && w.noCell
  | .tuple fields, w => w.hasCount fields.size && w.noCell
  | .array len _ sentinel, w => w.hasCount (len + if sentinel then 1 else 0) && w.noCell
  | .vector len _, w => w.hasCount len && w.noCell
  -- An optional, an error union and an error by their shape (the payload types are `valOkIn`'s).
  | .optional _, .optNone => true
  | .optional _, .optSome w => w.noCell
  | .errorUnion .., .errOk w => w.noCell
  | .errorUnion .., .errErr _ => true
  | .errorSet names, .errName n => names.all (·.contains n)
  -- A tagged union by its shape: its tag and its payload (`valOkIn` has their types).
  | .union _ _ (some _) _, w => w.hasCount 2 && w.noCell
  -- An `extern` or `packed` union: bytes (`valOkIn` has their number).
  | .union _ layout none _, .bytes _ => layout == "extern" || layout == "packed"
  -- An enum by its tag (the tag type is `valOkIn`'s): a named one if the enum is exhaustive.
  | .enum _ _ exhaustive fields, w@(.int ..) => !exhaustive || w.named fields
  | .thread, .handle (.thread _) => true
  | .io, .handle .io => true
  | .ioGroup, .handle .ioGroup => true
  -- An `Io.Future` by its shape (the result's type is `valOkIn`'s).
  | .future _, .aggCons (.handle (.future _)) (.aggCons .optNone .aggNil) => true
  | .future _, .aggCons (.handle (.future _)) (.aggCons (.optSome w) .aggNil) => w.noCell
  | _, _ => false

/-- The length of a slice is a `usize` of the target (`Value.slice` keeps it as a `u64`). -/
def sliceFits (f : Func) (v : Value) : Bool :=
  f.dialect.ptrBytes == 8 || match v with
    | .slice s => s.len.toNat < 2 ^ (8 * f.dialect.ptrBytes)
    | _ => true

/-! ### The types of values carried as bytes

A value with undefined parts is no value of its type, and an argument that no function reads can have none.
The generated code carries the one as its bytes (`Func.raw`, `Zig.Bytes T`) and gives `Zig.undefArg` for the
other. Here both have a type of their own: the id `carriedId f T`, past the type table, stands for "a `T`
carried as bytes". Which instructions, parameters and results have it is the translator's decision, which
`Sem.carryProgram` writes into the program (`Air2Lean/SemCarry.lean`). No arm for a type of the table takes such
a value.

A value of the carried type is the bytes themselves (`Value.bytes`), as in the generated code: an undefined part
is undefined bytes. The parts are read, made, loaded and stored in §Values carried as bytes. -/

/-- The id of "a value of the type `t` carried as bytes". The id `f.types.size` stays no type at all. -/
def carriedId (f : Func) (t : TyId) : TyId := f.types.size + 1 + t

/-- The type `T` whose values carried as bytes have the type `t` (`carriedId`); `none` for every other id. -/
def carriedTy? (f : Func) (t : TyId) : Option TyId :=
  if f.types.size < t && t ≤ 2 * f.types.size then some (t - f.types.size - 1) else none

/-- `valOk` with the payload types of optionals and error unions: `?T` holds `null` or a `T` (a
pointer payload only a plain pointer or slice: `optTy`); `E!T` a `T` or an error of `E` (any
name if `E` is `anyerror` or inferred). The fuel bounds the nesting; every caller gives one more than
the type table is long, which no type of values exceeds (a type that holds a value of itself has none).
Fuel keeps the certificates' `argsOk` a simp normal form; a structural version leaves overlap side
conditions. An aggregate holds a value of each field or item type. -/
def valOkIn (f : Func) : Nat → TyId → Value → Bool
  | 0, _, _ => false
  | n + 1, t, v =>
    match f.types[t]?, v with
    | some (.optional _), .optNone => optTy f t
    | some (.optional c), .optSome w => optTy f t && valOkIn f n c w
    | some (.errorUnion _ p), .errOk w => valOkIn f n p w
    | some (.errorUnion s _), .errErr name => errIn f s name
    | some (.errorSet _), .errName name => errIn f t name
    -- A packed struct: a value of its dictionary (`PackedDict.ok`), at any nesting, as
    -- `kindReason` admits it; `noCell` follows from `ok` and is stated for `Renumber`'s oracle contract.
    | some (.struct _ layout fields), w =>
      if layout == "packed" then (packedStruct? f t).any (·.ok w) && w.noCell
      else w.hasCount fields.size &&
        (fields.toList.zip (w.items?.getD [])).all fun (ft, x) => valOkIn f n ft.2 x
    | some (.tuple fields), w =>
      w.hasCount fields.size && (fields.toList.zip (w.items?.getD [])).all fun (ft, x) => valOkIn f n ft x
    | some (.array len c sentinel), w =>
      w.hasCount (len + if sentinel then 1 else 0) && (w.items?.getD []).all fun x => valOkIn f n c x
    | some (.vector len c), w =>
      vecLane f c && w.hasCount len && (w.items?.getD []).all fun x => valOkIn f n c x
    -- A tagged union (`unionTy`): a tag of its tag enum, and a payload of the field it selects.
    | some (.union _ _ (some tag) _), w =>
      unionTy f t && (w.hasCount 2 &&
        ([tag, unionPayloadTy f t w].zip (w.items?.getD [])).all fun (pt, x) => valOkIn f n pt x)
    -- An `extern` or `packed` union: as many bytes as its size, whatever they are.
    | some (.union _ _ none _), .bytes bs => untaggedUnion f t && (layoutOf f t).any (·.1 == bs.size)
    -- The tag is an integer of the tag type, checked without fuel: `kindReason` spends none on it.
    | some ty@(.enum _ tag _ _), w => f.types[tag]?.any (valOk · w) && valOk ty w
    -- A slice's length is a `usize` of the target (first: at 64-bit pointers this is `valOk` by `rfl`).
    | some ty@(.ptr ..), w => sliceFits f w && valOk ty w
    -- An `Io.Future`: its task, and no result or one of its result type.
    | some ty@(.future c), w => valOk ty w && match w with
      | .aggCons _ (.aggCons (.optSome x) _) => valOkIn f n c x
      | _ => true
    | some ty, w => valOk ty w
    -- A value carried as bytes (`carriedId`): any bytes. Those of a run are as many as the type has.
    | none, .bytes _ => (carriedTy? f t).isSome
    | none, _ => false

/-! ## Aggregates in memory

The bytes of a value in memory are those of the generated code: a memory dictionary
(`Zig.Enc`) of `Value`s for each AIR type, built from ZigLean's own dictionaries the way
`Emit.lean` builds a named type's instance (`emitEnc`, `emitStorageEnc`): a scalar through its
ZigLean instance, a struct as `Zig.Enc.fields` over the exporter's size and field offsets with
`Zig.Enc.decodeAt` per field, an array as `Zig.Enc.vectorWith`, an optional as
`Zig.Enc.optionWith`. A load and a store are then `Zig.load` and `Zig.store` at that dictionary,
so padding, undefined bytes, pointer bytes read as integers (MM-11) and every access check are
ZigLean's. No layout is restated here.

One definition serves every target: the scalar dictionaries take the profile's pointer width
(`ptrWidth?`), byte order (`byteOrder`), alignment caps (`intCap`, `Layout.alignCap`) and padding rule
(`Dialect.intPadding`), as the generated code's do, and every other kind is built from them. A profile
for which ZigLean has no such dictionary has none here (`hasDicts`: 32-bit pointers at big endian). -/

/-- The pointer width of the function's target (`Zig.PtrWidth`); `none`: a width without a model. -/
def ptrWidth? (f : Func) : Option PtrWidth :=
  match f.dialect.ptrBytes with
  | 8 => some .w64
  | 4 => some .w32
  | _ => none

/-- The target's alignment cap of the integer `uN`/`iN`, or of a packed type with that backing integer,
where it is below the natural alignment (`Emit.lean`'s `alignCapBelow` of `Layout.alignCap`, which
`normalize` sets to `Dialect.intAlignCap`). Every cap is 8 (`Dialect.alignCap8`), so an integer that
is naturally aligned to at most 8 has none at any target (`intCap_eq`). -/
def intCap (f : Func) (w : Nat) : Option Nat :=
  if Zig.intAlign w ≤ 8 then none else f.dialect.intAlignCap

/-- Only s390x, and mips64 under Zig 0.14.1, cap an integer's alignment (`Target.intAlign8`): a certificate
rewrites the cap of any other target with this (`simp` evaluates the hypothesis on the dialect's fields). -/
theorem intAlignCap_none {d : Dialect}
    (h : (d.arch == "s390x" || match d.version with | .v0_14_1 => d.arch == "mips64" | _ => false) = false) :
    d.intAlignCap = none := by
  rw [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
  obtain ⟨hs, hm⟩ := h
  unfold Dialect.intAlignCap Dialect.alignCap8 Dialect.target?
  cases h : Target.find? d.arch d.os with
  | none => rfl
  | some t =>
    unfold Target.find? at h
    have ha : t.arch = d.arch := by
      have := List.find?_some h
      simp only [Bool.and_eq_true, beq_iff_eq] at this
      exact this.1
    have hq : ∀ t ∈ Target.qualified, ∀ v ∈ t.intAlign8, t.arch = "s390x" ∨ t.arch = "mips64" ∧ v = .v0_14_1 := by
      decide
    split
    case isFalse => rfl
    rename_i hc
    simp only [Option.any_some, List.contains_iff_mem] at hc
    exfalso
    rcases hq t (List.mem_of_find?_eq_some h) _ hc with e | e
    · exact hs (ha ▸ e)
    · simp [e.2, ← ha, e.1] at hm

/-- A dictionary of `Value`s from a ZigLean dictionary of the Lean type that the generated code
gives the AIR type: `inj` wraps a decoded value, `proj` unwraps a value of the type (a value of
another kind has no bytes: a store checks the type first, `storeAs`). -/
@[instance_reducible] def encVia {α : Type} (e : Zig.Enc α) (inj : α → Value)
    (proj : Value → Option α) : Zig.Enc Value where
  size := e.size
  align := e.align
  encode v := match proj v with
    | some a => e.encode a
    | none => Array.replicate e.size .undef
  decode bs := inj <$> e.decode bs

/-- A struct or tuple of the exporter's `size` and alignment: each field at its offset through
its dictionary, the rest (padding) undefined; a decode reads the fields in order (the generated
`instance : Zig.Enc S`). -/
@[instance_reducible] def structEnc (size align : Nat) (parts : List (Nat × Zig.Enc Value)) :
    Zig.Enc Value where
  size := size
  align := align
  encode v := match v.items? with
    | some vs => Zig.Enc.fields size ((parts.zip vs).map fun (part, w) => (part.1, part.2.encode w))
    | none => Array.replicate size .undef
  decode bs := do pure (.ofList (← parts.mapM fun part => @Zig.Enc.decodeAt Value part.2 bs part.1))

/-- `structEnc` from the exporter's layout of a type of `n` fields and the fields' dictionaries;
`none` when a part is missing. -/
def structEncOf (l : Option Layout) (n : Nat) (encs : Option (List (Zig.Enc Value))) :
    Option (Zig.Enc Value) :=
  match l, encs with
  | some l, some encs =>
    match l.size, l.align with
    | some size, some align =>
      if l.offsets.size == n then some (structEnc size align (l.offsets.toList.zip encs)) else none
    | _, _ => none
  | _, _ => none

/-- An array of `n` items (`Vector T n`, the sentinel counted). -/
@[instance_reducible] def arrayEnc (n : Nat) (e : Zig.Enc Value) : Zig.Enc Value :=
  encVia (Zig.Enc.vectorWith n e) (fun v => .ofList v.toList) fun w =>
    match w.items? with
    | some vs => if h : vs.length = n then some ⟨vs.toArray, by simpa using h⟩ else none
    | none => none

/-- An optional whose payload is not a pointer (`Option T`). -/
@[instance_reducible] def optEnc (e : Zig.Enc Value) : Zig.Enc Value :=
  encVia (Zig.Enc.optionWith e) (fun | none => .optNone | some v => .optSome v) fun
    | .optNone => some none
    | .optSome v => some (some v)
    | _ => none

/-- The value of an `Io.Future`, ZigLean's `Future` of a result value: its runtime record, and its result if the
task has been consumed or ran in the caller. -/
def futureVal (x : Zig.Future Value) : Value :=
  .aggCons (.handle (.future x.task)) (.aggCons (match x.result with | none => .optNone | some r => .optSome r) .aggNil)

def futureOf? : Value → Option (Zig.Future Value)
  | .aggCons (.handle (.future task)) (.aggCons .optNone .aggNil) => some { task, result := none }
  | .aggCons (.handle (.future task)) (.aggCons (.optSome r) .aggNil) => some { task, result := some r }
  | _ => none

/-- An `Io.Future` of a result with the dictionary `e`: ZigLean's (`Zig.Future.instEnc`), which the generated code uses. -/
@[instance_reducible] def futureEnc (e : Zig.Enc Value) : Zig.Enc Value :=
  encVia (@Zig.Future.instEnc Value e) futureVal futureOf?

/-- `futureEnc` of the type `t`: at 64-bit pointers only (`any_future` is 8 bytes in ZigLean), and only if the
export has its size and alignment. -/
def futureEncOf (f : Func) (t : TyId) (e : Option (Zig.Enc Value)) : Option (Zig.Enc Value) :=
  if f.dialect.ptrBytes == 8 then
    (e.map futureEnc).filter fun d => layoutOf f t == some (d.size, d.align)
  else none

/-! ### Pointers and slices

A pointer's bytes are symbolic, the same at both byte orders, and as many as the target's pointers
have. A slice is its item pointer and then its `usize` length, which has the target's width and byte
order. `Value.slice` keeps the length as a `u64` on every target: on a 32-bit one a load widens it, and
a length that is no `u32` has no bytes (it is no value of the target: `sliceFits`, `valOkIn`). -/

/-- `k` at the memory dictionary of a plain pointer at the target's pointer width, the one the generated
code uses (ZigLean's instance, or a 32-bit target's `Zig.Wasm32.encPtr`); `d` at a width without one. -/
def withPtrEnc {α : Type} (f : Func) (d : α) (k : Zig.Enc Zig.Ptr → α) : α :=
  match ptrWidth? f with
  | some .w64 => k inferInstance
  | some .w32 => k (Zig.ptrEnc .w32)
  | none => d

def ptrOf? : Value → Option Zig.Ptr
  | .ptr p => some p
  | _ => none

/-- A plain pointer. -/
def ptrValEnc (f : Func) : Option (Zig.Enc Value) := withPtrEnc f none fun e => some (encVia e .ptr ptrOf?)

/-- A nullable pointer (`Func.nullPtr`): address zero is the zero bytes, which read back as it. -/
def nullPtrEnc (f : Func) : Option (Zig.Enc Value) :=
  match ptrWidth? f with
  | some .w64 => some (encVia Zig.nullablePtrEnc .ptr ptrOf?)
  | some .w32 => some (encVia (Zig.nullablePtrEncOf .w32) .ptr ptrOf?)
  | none => none

/-- An optional as a value (the encoding of a generated `Option α`), and back: `proj` of its payload. -/
def Value.ofOpt {α : Type} (g : α → Value) : Option α → Value
  | some a => .optSome (g a)
  | none => .optNone

def optProj {α : Type} (proj : Value → Option α) : Value → Option (Option α)
  | .optNone => some none
  | .optSome v => (proj v).map some
  | _ => none

/-- An optional plain pointer (`ptrOpt`): `null` is the address 0. -/
def optPtrEnc (f : Func) : Option (Zig.Enc Value) :=
  match ptrWidth? f with
  | some .w64 => some (encVia (inferInstance : Zig.Enc (Option Zig.Ptr)) (Value.ofOpt .ptr) (optProj ptrOf?))
  | some .w32 => some (encVia (Zig.optPtrEnc .w32) (Value.ofOpt .ptr) (optProj ptrOf?))
  | none => none

/-- A 32-bit target's slice as the interpreter's value: the length widened. -/
def wideSlice (s : Zig.Slice32) : Zig.Slice := ⟨s.ptr, s.len.setWidth 64⟩

/-- The 32-bit target's slice of a slice value; `none` for a length that is no `u32`. -/
def narrowSlice (s : Zig.Slice) : Option Zig.Slice32 :=
  if s.len.toNat < 2 ^ 32 then some ⟨s.ptr, s.len.setWidth 32⟩ else none

def sliceOf? : Value → Option Zig.Slice
  | .slice s => some s
  | _ => none

/-- The dictionary of a slice at the target's profile from ZigLean's: `e64` of the byte order for
64-bit pointers, `e32` for 32-bit pointers at little endian; no other profile has one. -/
def sliceEncBy (f : Func) (e64 : Zig.ByteOrder → Zig.Enc Zig.Slice) (e32 : Zig.Enc Zig.Slice32) :
    Option (Zig.Enc Value) :=
  match ptrWidth? f, byteOrder f with
  | some .w64, o => some (encVia (e64 o) .slice sliceOf?)
  | some .w32, .little => some (encVia e32 (fun s => .slice (wideSlice s)) fun v => (sliceOf? v).bind narrowSlice)
  | _, _ => none

/-- A plain slice, and a nullable one (`Func.nullSlice`: a possibly null item pointer). -/
def sliceValEnc (f : Func) : Option (Zig.Enc Value) := sliceEncBy f Zig.sliceEncOf (Zig.sliceEnc .w32)
def nullSliceEnc (f : Func) : Option (Zig.Enc Value) :=
  sliceEncBy f Zig.nullableSliceEncAt (Zig.nullableSliceEncOf .w32)

/-- An optional plain slice (`ptrOpt`): `null` is a null item pointer. -/
def optSliceEnc (f : Func) : Option (Zig.Enc Value) :=
  match ptrWidth? f, byteOrder f with
  | some .w64, o => some (encVia (Zig.optSliceEncOf o) (Value.ofOpt .slice) (optProj sliceOf?))
  | some .w32, .little => some (encVia (Zig.optSliceEnc .w32) (Value.ofOpt fun s => .slice (wideSlice s))
      (optProj fun v => (sliceOf? v).bind narrowSlice))
  | _, _ => none

/-- An enum whose tag is `uN`/`iN` with the dictionary `e` (`intEnc`): the bytes of its tag. The
bytes of a tag without a name are no value of an exhaustive enum: illegal behaviour, as the
generated `instance : Zig.Enc E` decodes them. -/
@[instance_reducible] def enumEnc (s : Bool) (w : Nat) (e : Zig.Enc (BitVec w)) (exhaustive : Bool)
    (fields : Array (String × Int)) : Zig.Enc Value where
  size := e.size
  align := e.align
  encode v := match v with
    | .int _ w' x => if h : w' = w then e.encode (x.cast h) else Array.replicate e.size .undef
    | _ => Array.replicate e.size .undef
  decode bs := do
    let x ← e.decode bs
    if !exhaustive || (Value.int s w x).named fields then pure (.int s w x) else throw .illegal

/-- How a packed type of `w` bits is stored: the byte order, the alignment cap of its backing integer
and whether that integer's padding bytes come first (`packedPadFirst`). -/
structure PackedStore where
  order : Zig.ByteOrder
  cap : Option Nat
  padFirst : Bool

/-- The storage of the packed type of `w` bits in `size` bytes. -/
def packedStore (f : Func) (w size : Nat) : PackedStore :=
  { order := byteOrder f, cap := intCap f w, padFirst := packedPadFirst f w size }

/-- The `w`-bit backing integer of a packed struct: ZigLean's integer, or the extended one where its
padding comes first (`Zig.backingEncExt`). -/
@[instance_reducible] def backingEnc (s : PackedStore) (w : Nat) : Zig.Enc (BitVec w) :=
  if s.padFirst then Zig.backingEncExt s.order w s.cap else Zig.intEncOf s.order w s.cap

/-- The bytes of the packed value `v`, each bit defined where the value determines it (`Emit.lean`'s
`packedEncode`). -/
def packedImage (s : PackedStore) (d : PackedDict) (v : Value) : Array Zig.Byte :=
  if s.padFirst then @Zig.Packed.encodeExt s.order Value d.bits d.inst v s.cap
  else @Zig.Packed.encodeOf s.order Value d.bits d.inst v s.cap

/-- A packed struct: its backing integer's bytes (`backingEnc` of `toBits`; `packedImage` where bits can
be undetermined, which are then undefined); a decode reads them back with `Zig.Packed.ofBits?` (bits
that are no value, an enum tag without a name, are illegal behaviour): the generated
`instance : Zig.Enc S` of a packed struct (`Emit.lean`'s `emitEnc`). -/
@[instance_reducible] def packedEnc (s : PackedStore) (d : PackedDict) : Zig.Enc Value where
  size := (backingEnc s d.bits).size
  align := (backingEnc s d.bits).align
  encode v := if d.det then (backingEnc s d.bits).encode (@Zig.Packed.toBits Value d.bits d.inst v)
    else packedImage s d v
  decode bs := do
    let b ← (backingEnc s d.bits).decode bs
    @Zig.Packed.ofBits? Value d.bits d.inst b

/-- `packedEnc` of the packed struct `t`; none where the exporter's layout is not its backing integer's
(fail closed). A backing integer with padding bits (`d.bits ≠ 8 * Zig.intSizeAt … d.bits`) at a dialect
whose padding rule is unknown (`Dialect.intPadding`) has none either, as such an integer has none
(`intEnc`). Where the padding comes last its bits are undefined, which is conservative also where the
backend stores the integer extended. -/
def packedEncOf (f : Func) (t : TyId) (d : Option PackedDict) : Option (Zig.Enc Value) :=
  match d, layoutOf f t with
  | some d, some (size, align) =>
    let e := packedEnc (packedStore f d.bits size) d
    if (f.dialect.intPadding != .unknown || d.bits == 8 * size) && (size, align) == (e.size, e.align)
    then some e else none
  | _, _ => none

/-- A tagged union of the exporter's `size` and alignment: its tag at `to` through the tag's
dictionary `te` and the payload at `po` through the dictionary of the field that the tag selects
(`parts`: each field's tag value and dictionary), the rest undefined. A decode reads the tag, then
that field's payload; a tag of no field is illegal behaviour (the tag's own dictionary already makes
a tag without a name so). The generated `instance : Zig.Enc U` (`Emit.lean`'s `emitEnc`). -/
@[instance_reducible] def unionEnc (size align to po : Nat) (te : Zig.Enc Value)
    (parts : List (Value × Zig.Enc Value)) : Zig.Enc Value where
  size := size
  align := align
  -- The tag and the payload of the field the tag names, placed as a struct's fields are.
  encode v := match v.items? with
    | some [tag, _] => match parts.find? (·.1 == tag) with
      | some (_, e) => (structEnc size align [(to, te), (po, e)]).encode v
      | none => Array.replicate size .undef
    | _ => Array.replicate size .undef
  decode bs := do
    let tag ← @Zig.Enc.decodeAt Value te bs to
    match parts.find? (·.1 == tag) with
    | some (_, e) => do pure (.ofList [tag, ← @Zig.Enc.decodeAt Value e bs po])
    | none => throw .illegal

/-- The fields of a tagged union that can be active (no `noreturn` one, `uninhabitedTy`), each with its
index: the parts of its dictionary. -/
def unionParts (f : Func) (fields : Array (String × TyId)) : List ((String × TyId) × Nat) :=
  fields.zipIdx.toList.filter fun x => !uninhabitedTy f.types x.1.2

theorem mem_of_unionParts {f : Func} {fields : Array (String × TyId)} {x : String × TyId} {k : Nat}
    (h : (x, k) ∈ unionParts f fields) : x ∈ fields :=
  Array.fst_mem_of_mem_zipIdx (Array.mem_toList_iff.1 (List.mem_filter.1 h).1)

/-- The tag `tag` that no byte stores: a decode gives it. -/
@[instance_reducible] def soleTagEnc (tag : Value) : Zig.Enc Value :=
  encVia (inferInstance : Zig.Enc Unit) (fun _ => tag) fun _ => some ()

/-- `unionEnc` from the tag's dictionary, the offsets (`unionOffsets?`), the exporter's layout and
the fields' tags and dictionaries; `none` when a part is missing. Without offsets, a union with one inhabited field
that fills it stores no tag (`soleUnion?`). -/
def unionEncOf (te : Option (Zig.Enc Value)) (offs l : Option (Nat × Nat))
    (parts : Option (List (Value × Zig.Enc Value))) : Option (Zig.Enc Value) :=
  match te, offs, l, parts with
  | some te, some (to, po), some (size, align), some parts => some (unionEnc size align to po te parts)
  | _, none, some (size, align), some [(tag, e)] =>
    if e.size == size then some (unionEnc size align 0 0 (soleTagEnc tag) [(tag, e)]) else none
  | _, _, _, _ => none

/-- The tag and the type of the one inhabited field of the tagged union `t`, when the union has the size of that
field and not the layout of a stored tag (`unionOffsets?`): the field is then at offset 0, and its tag, the only one
that a value can have, is in no byte. Both follow from the export's sizes, for every version. -/
def soleUnion? (f : Func) (t : TyId) : Option (Value × TyId) :=
  match tyOf f t, unionOffsets? f t, layoutOf f t with
  | .union _ _ (some _) fields, none, some (size, _) => match unionParts f fields with
    | [((_, ft), k)] =>
      if (layoutOf f ft).map (·.1) == some size then (unionTagVal? f t k).map (·, ft) else none
    | _ => none
  | _, _, _ => none

theorem soleUnion?_field {f : Func} {t c : TyId} {g : Value} {name layout : String} {tag : Option TyId}
    {fields : Array (String × TyId)} (h : soleUnion? f t = some (g, c))
    (ht : f.types[t]? = some (.union name layout tag fields)) : ∃ x ∈ fields, x.2 = c := by
  unfold soleUnion? at h
  simp only [tyOf, ht, Option.getD_some] at h
  split at h
  · next heq _ _ =>
    cases heq
    split at h
    · next hp =>
      split at h
      · obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.1 h
        cases h
        exact ⟨_, mem_of_unionParts (hp ▸ List.mem_singleton.2 rfl), rfl⟩
      · cases h
    · cases h
  · cases h

/-- Is `tag` the constant of the tag that every value of the union `t` has (`soleUnion?`)? -/
def soleTag (f : Func) (t : TyId) (tag : Val) : Bool :=
  (soleUnion? f t).any fun (g, _) => match (constVal f tag).run with
    | some (.ok v) => v == g
    | _ => false

/-- An `extern` or `packed` union of `size` bytes: its bytes as they are, the generated `instance :
Zig.Enc U` (`encode v := v.bytes.toArray`, `decode bs := pure ⟨Zig.Raw.ofArray size bs⟩`). A decode
never fails, so a load keeps a pointer's bytes as they are (no exposure, `Zig.decodeLoad`); a field
read decodes them (§Extern and packed unions). The same bytes at every target. -/
@[instance_reducible] def rawEnc (size align : Nat) : Zig.Enc Value where
  size := size
  align := align
  encode v := match v with
    | .bytes bs => (Zig.Raw.ofArray size bs).toArray
    | _ => Array.replicate size .undef
  decode bs := pure (.bytes (Zig.Raw.ofArray size bs).toArray)

/-- A packed union with padding bits, of `size` bytes: `rawEnc`, but a store writes the union's bits
(`packedImage`), never the padding of the bytes that the value was loaded from. Where the padding comes
first, bytes with another padding than a store's are no value (`Zig.PackedU.decodeExt`). -/
@[instance_reducible] def paddedUnionEnc (s : PackedStore) (d : PackedDict) (size align : Nat) :
    Zig.Enc Value where
  size := size
  align := align
  encode := packedImage s d
  decode bs :=
    if s.padFirst then do pure (.bytes (← Zig.PackedU.decodeExt s.order d.bits size bs).toArray)
    else pure (.bytes (Zig.Raw.ofArray size bs).toArray)

/-- The memory dictionary of the `extern` or `packed` union `t` of the exporter's `size` and
alignment: `rawEnc`, or for a packed union with padding bits `paddedUnionEnc`; `none` for one whose
bits have no dictionary or whose layout is not its backing integer's. -/
def untaggedEnc? (f : Func) (t : TyId) (size align : Nat) : Option (Zig.Enc Value) :=
  match f.types[t]? with
  | some (.union _ "packed" none _) => match packable? f t with
    | some d =>
      let s := packedStore f d.bits size
      if d.bits == 8 * size then some (rawEnc size align)
      else if (size, align) == (Zig.intSizeAt s.cap d.bits, Zig.intAlignAt s.cap d.bits) then
        some (paddedUnionEnc s d size align)
      else none
    | none => none
  | _ => some (rawEnc size align)

/-- `k` at the target's alignment cap of `uN`/`iN` (`intCap`), decided before `k`: a dictionary takes it as an
instance, inside which `simp` does not decide a condition (`air_sem`). -/
def withIntCap {α : Type} (f : Func) (w : Nat) (k : Option Nat → α) : α :=
  match intCap f w with
  | none => k none
  | some c => k (some c)

/-- ZigLean's dictionary of `uN`/`iN` at the function's byte order under the alignment cap `c`: without a
cap the instance that the generated code uses (for a big-endian profile it opens `Zig.BigEndian`). -/
def intEncAt (f : Func) (w : Nat) (c : Option Nat) : Zig.Enc (BitVec w) :=
  match f.dialect.endian, c with
  | .little, none => Zig.instEncBitVec
  | .big, none => Zig.BigEndian.encBitVec
  | _, some c => Zig.intEncOf (byteOrder f) w (some c)

/-- The memory dictionary of the integer type `uN`/`iN` at the function's dialect: the one the
generated code uses (`Emit.lean`'s `intStorageEnc`). An integer without padding bits has `intEncAt`'s.
One with padding bits (`u7`, `u24`: `w ≠ 8 * Zig.intSizeAt … w`) is stored extended where
the dialect does so (`Zig.intEncExt`; `Dialect.intPadding`: LLVM from Zig 0.17.0, the self-hosted
x86_64 backend), with unspecified padding where it does not, and has no dictionary where the
backend's rule is unknown (`Check.lean` rejects such an integer in memory; fail closed). -/
def intEnc (f : Func) (s : Bool) (w : Nat) : Option (Zig.Enc (BitVec w)) :=
  withIntCap f w fun c =>
    if w == 8 * Zig.intSizeAt c w then some (intEncAt f w c)
    else match f.dialect.intPadding with
      | .extended => some (Zig.intEncExt (byteOrder f) s w c)
      | .loose => some (intEncAt f w c)
      | .unknown => none

theorem withIntCap_eq {α : Type} (f : Func) (w : Nat) (k : Option Nat → α) : withIntCap f w k = k (intCap f w) := by
  unfold withIntCap
  split <;> rename_i h <;> rw [h]

/-- `k` at the memory dictionary of `bool` at the function's dialect, the one the generated code uses
(`Emit.lean`'s `emitStorageEnc`): ZigLean's instance where the dialect stores the zero extension
(`Dialect.intPadding` `.extended`), else `store i1`'s (`Zig.boolEncLoose`: bit 0 defined). -/
def withBoolEnc {α : Type} (f : Func) (k : Zig.Enc Bool → α) : α :=
  match f.dialect.intPadding with
  | .extended => k inferInstance
  | _ => k Zig.boolEncLoose

/-- The memory dictionary of `bool` at the function's dialect (`withBoolEnc`). -/
@[instance_reducible] def boolEnc (f : Func) : Zig.Enc Bool := withBoolEnc f id

/-- A profile's alignment cap `c` (`Layout.alignCap`) where it is below the natural alignment
(`Emit.lean`'s `alignCapBelow`). -/
def capBelow (c : Option Nat) (natural : Nat) : Option Nat := c.filter (· < natural)

/-- A float of the format `fmt`. -/
def floatLane (fmt : FloatFmt) : Value → Option (Zig.Float fmt)
  | .float fmt' x => if h : fmt' = fmt then some (h ▸ x) else none
  | _ => none

/-- ZigLean's dictionary of the float type `t` of the format `fmt`: the bits as an integer of the width at
the target's byte order, a NaN's bits undefined, under the profile's alignment cap and in its words
(`Layout.floatWords`, an `f80` at big endian): the encoding the generated code uses
(`emitStorageEnc`; `Zig.floatEncOf .little fmt` is the instance). -/
@[instance_reducible] def floatEncAt (f : Func) (t : TyId) (fmt : FloatFmt) : Zig.Enc (Zig.Float fmt) :=
  let l := f.layouts[t]?.getD {}
  Zig.floatEncOf (byteOrder f) fmt (capBelow l.alignCap (Zig.intAlign fmt.width)) l.floatWords

/-- The memory dictionary of the float type `t` (`floatEncAt`); `none` for one whose layout in the export is
not that integer's (fail closed). -/
def floatEnc (f : Func) (t : TyId) (fmt : FloatFmt) : Option (Zig.Enc Value) :=
  let e := floatEncAt f t fmt
  if layoutOf f t == some (e.size, e.align) then some (encVia e (.float fmt) (floatLane fmt)) else none

/-- The declared errors `names` as ZigLean's finite domain; `none` for a repeated name or more names
than an error integer of any width has codes for. -/
def errDomain? (names : Array String) : Option Zig.ErrorDomain :=
  if h : names.toList.Nodup ∧ names.size ≤ 65535 then some ⟨names, h.1, h.2⟩ else none

/-- How the errors of the error set `s` are stored: the width of the profile's error integer
(`Dialect.errorSetBits`, `--error-limit`) and the declared errors (`none`: `anyerror` or an inferred
set, any name). `none` for a type that is no error set, a width without storage
(`Zig.ValidErrBits`), more declared errors than codes, and a set whose layout in the export is not
that integer's (`Check.lean`'s `modelLayout`; fail closed). -/
def errCodes? (f : Func) (s : TyId) : Option (Nat × Option Zig.ErrorDomain) :=
  let b := f.dialect.errorSetBits
  -- At big endian only the 16-bit error integer has evidence (`checkBigEndian`).
  if 0 < b ∧ b ≤ 32 ∧ (b = 16 ∨ f.dialect.bigEndian = false) ∧
      layoutOf f s = some (Zig.errCodeSize b, Zig.errCodeAlign b) then
    match f.types[s]? with
    | some (.errorSet (some names)) =>
      if names.size ≤ Zig.errCapacity b then (errDomain? names).map fun d => (b, some d) else none
    | some (.errorSet none) => some (b, none)
    | _ => none
  else none

/-- Does the backend load and store a `?E`, and an `E!T` whose `T` has no bits, as it does an `E`?
Not Zig 0.17's LLVM backend at an error width with padding bits, whose access of these is undefined
(`Dialect.errIntReprUndefined`; `Check.lean`'s `checkErrIntStorage` rejects them): they have no
dictionary there. -/
def errIntRepr (f : Func) : Bool :=
  let b := f.dialect.errorSetBits
  !f.dialect.errIntReprUndefined || b == 8 * Zig.intSize b

/-- An error of a declared set in memory: its code (`Zig.errorEncW`), which the model keeps by name. -/
@[instance_reducible] def errSetEnc (b : Nat) (d : Zig.ErrorDomain) : Zig.Enc Value :=
  encVia (Zig.errorEncW b d) .errName fun | .errName n => some n | _ => none

/-- An optional error `?E` in memory: the error's code, 0 for `null` (`Zig.optionalErrorEncW`). -/
@[instance_reducible] def optErrEnc (b : Nat) (d : Zig.ErrorDomain) : Zig.Enc Value :=
  encVia (Zig.optionalErrorEncW b d) (fun | none => .optNone | some n => .optSome (.errName n)) fun
    | .optNone => some none
    | .optSome (.errName n) => some (some n)
    | _ => none

/-- An error union in memory over the payload dictionary `e`: the code and the payload at
`Zig.errUnionOffsetsW`. One of a declared set reads and writes only its errors (`Emit.lean`'s
`emitStorageEnc`). -/
@[instance_reducible] def errUnionEnc (b : Nat) (d : Option Zig.ErrorDomain) (e : Zig.Enc Value) :
    Zig.Enc Value :=
  encVia (match d with
      | some d => Zig.errorUnionEncW b d e
      | none => Zig.Enc.errorUnionWithW b e)
    (fun | .ok v => .errOk v | .error n => .errErr n) fun
    | .errOk v => some (.ok v)
    | .errErr n => some (.error n)
    | _ => none

/-- The dictionary of the error set type `t`. `anyerror`, an inferred set and an empty set have
none on their own (`Check.lean`'s `modelLayout`): the first two have no finite domain to check a
read against, the last has no value. -/
def errSetEncOf (f : Func) (t : TyId) : Option (Zig.Enc Value) :=
  match errCodes? f t with
  | some (b, some d) => if d.names.isEmpty then none else some (errSetEnc b d)
  | _ => none

/-- `noreturn` as a part of a value in memory (`Zig.Enc Empty`): no bytes, no value, and a decode is illegal. -/
@[instance_reducible] def neverEnc : Zig.Enc Value :=
  encVia (inferInstance : Zig.Enc Empty) Empty.elim fun _ => none

/-- The payload's dictionary `e` of the error union type `t`. The payload of an `E!noreturn` is no value in memory,
so `noreturn` has none on its own (`encOf`), and it is `neverEnc` here. -/
def payloadOrNever (f : Func) (t : TyId) (e : Option (Zig.Enc Value)) : Option (Zig.Enc Value) :=
  match e with
  | some e => some e
  | none => match f.types[t]? with
    | some (.errorUnion _ p) => if uninhabitedTy f.types p then some neverEnc else none
    | _ => none

theorem payloadOrNever_some {f : Func} {t : TyId} {e : Option (Zig.Enc Value)} {d : Zig.Enc Value}
    (h : payloadOrNever f t e = some d) : e = some d ∨ d = neverEnc := by
  cases e with
  | some e => exact .inl h
  | none =>
    unfold payloadOrNever at h
    dsimp only at h
    split at h
    · split at h
      · cases h; exact .inr rfl
      · cases h
    · cases h

/-- The dictionary of the error union type `t` of the set `s`, from its payload's (`e`); `none` when
its size or alignment is not the export's (fail closed). -/
def errUnionEncOf (f : Func) (t s : TyId) (e : Option (Zig.Enc Value)) : Option (Zig.Enc Value) :=
  match errCodes? f s, payloadOrNever f t e with
  | some (b, d), some e =>
    if (e.size != 0 || errIntRepr f) &&
        layoutOf f t == some ((errUnionEnc b d e).size, (errUnionEnc b d e).align)
    then some (errUnionEnc b d e) else none
  | _, _ => none

/-- The declared errors of the optional error set type `t` (`?E`) and the width of their codes, when
it has a dictionary (`optErrEnc`): such an optional has no flag byte. -/
def optErr? (f : Func) (t : TyId) : Option (Nat × Zig.ErrorDomain) :=
  match f.types[t]? with
  | some (.optional c) => match errCodes? f c with
    | some (b, some d) =>
      if !d.names.isEmpty && errIntRepr f && layoutOf f t == layoutOf f c then some (b, d) else none
    | _ => none
  | _ => none

/-- `?noreturn` in memory (`Zig.Enc (Option Empty)`): always `null`, and no bytes, not even a flag. -/
@[instance_reducible] def optNeverEnc : Zig.Enc Value :=
  encVia (inferInstance : Zig.Enc (Option Empty)) (fun _ => .optNone) fun | .optNone => some none | _ => none

/-- Is `o` the type `?noreturn`? -/
def optNever (f : Func) (o : TyId) : Bool :=
  match f.types[o]? with
  | some (.optional c) => uninhabitedTy f.types c
  | _ => false

/-- The memory dictionary of the optional type `t` of the payload `c`, from the payload's (`e`):
`Option T` (`optEnc`) for a payload that is no pointer and no error set, the error's code for an
error set (`optErrEnc`), `Option Zig.Ptr` or `Option Zig.Slice` for a plain pointer or slice
(`ptrOpt`). The payload `noreturn` has none (`encOf`): `optNeverEnc`. -/
def optEncOf (f : Func) (t c : TyId) (e : Option (Zig.Enc Value)) : Option (Zig.Enc Value) :=
  if f.plainPtr c then optPtrEnc f
  else if f.plainSlice c then optSliceEnc f
  else if f.types[c]? matches some (.errorSet _) then (optErr? f t).map fun (b, d) => optErrEnc b d
  else if plainOpt f t then
    match e with
    | some e => some (optEnc e)
    | none => if uninhabitedTy f.types c then some optNeverEnc else none
  else none

/-- A dictionary of vectors of `n` lanes from a ZigLean dictionary of `Zig.Vec α n`, the Lean type
the generated code gives the vector: `inj` makes a lane's value, `proj` reads one (a value of
another kind has no bytes, as in `encVia`). -/
@[instance_reducible] def vecEnc {α : Type} (n : Nat) (e : Zig.Enc (Zig.Vec α n)) (inj : α → Value)
    (proj : Value → Option α) : Zig.Enc Value :=
  encVia e (fun v => .ofList (v.lanes.toList.map inj)) fun w =>
    match w.items?.bind (·.mapM proj) with
    | some xs => if h : xs.length = n then some ⟨⟨xs.toArray, by simpa using h⟩⟩ else none
    | none => none

/-- An integer lane of the width `w` (as `encOf`'s integer `proj`). -/
def intLane (w : Nat) : Value → Option (BitVec w)
  | .int _ w' x => if h : w' = w then some (x.cast h) else none
  | _ => none

def boolLane : Value → Option Bool
  | .bool b => some b
  | _ => none

/-- The element-stride rule of a vector layout (`Layout.stridedLanes`): the C backend's array or the
self-hosted x86_64 backend's at the profile CPU (`Check.lean`'s `Layout.vecStride?`, which `Sem` does
not import); `none`: the lanes' bits are packed. -/
def vecStride? (l : Layout) : Option Zig.VecStride :=
  if !l.stridedLanes then none
  else if l.arrayLanes then some .array
  else some (.x86 { avx := l.x86Avx, boolAvx := l.x86BoolAvx, avx512f := l.x86Avx512f })

/-- Is the layout `l` of a vector known, for lanes that fill their size (`fill`) or not? The packed lanes of
a backend other than LLVM only where the lanes fill it; a 32-bit target's only from LLVM; none that no
probe shows (`Check.lean`'s `modelLayout`). -/
def vecKnown (f : Func) (l : Layout) (fill : Bool) : Bool :=
  !l.unprobedLanes && (l.packedLanes || f.dialect.ptrBytes == 8 && (fill || l.stridedLanes))

/-- `vecEncOf`'s dictionary for the vector layout `l`, before the check of its size and alignment. -/
def vecLaneEnc (f : Func) (l : Layout) (n : Nat) (c : TyId) : Option (Zig.Enc Value) :=
  let o := byteOrder f
  match f.types[c]?, vecStride? l with
  | some (.int s w), some r =>
    if w != 0 && vecKnown f l true then (intEnc f s w).map fun le =>
      vecEnc n (@Zig.Vec.stridedEnc (BitVec w) le n (r.align n le.size le.align)) (.int s w) (intLane w)
    else none
  | some (.int s w), none =>
    if w != 0 && vecKnown f l (w == 8 * Zig.intSizeAt (intCap f w) w) then
      some (vecEnc n (Zig.Vec.packedEncOf o n w id id (capBelow l.alignCap (Zig.packedVecLayout n w)))
        (.int s w) (intLane w))
    else none
  | some (.float w), r => (floatFmt? w).bind fun fmt =>
    let le := floatEncAt f c fmt
    match r with
    | some r => if vecKnown f l true then
        some (vecEnc n (@Zig.Vec.stridedEnc _ le n (r.align n le.size le.align)) (.float fmt) (floatLane fmt))
      else none
    | none =>
      -- The lanes of an `f80` vector have no evidence at big endian (`checkBigEndian`).
      if vecKnown f l (w == 8 * le.size) && !(f.dialect.bigEndian && w == 80) then
        some (vecEnc n (Zig.Vec.floatEncOf o fmt n (capBelow l.alignCap (Zig.packedVecLayout n w)))
          (.float fmt) (floatLane fmt))
      else none
  | some .bool, r =>
    if !vecKnown f l true then none
    else match r with
    | some (.x86 cpu) => some (vecEnc n (Zig.Vec.x86BoolEnc n (Zig.x86BoolVecAlign cpu n)) .bool boolLane)
    -- The C backend: a `bool` lane in a byte (`Enc Bool`).
    | some .array => some (vecEnc n (@Zig.Vec.stridedEnc Bool inferInstance n (Zig.VecStride.array.align n 1 1))
        .bool boolLane)
    | none => some (vecEnc n (Zig.Vec.boolEncOf o n (capBelow l.alignCap (Zig.boolVecLayout n))) .bool boolLane)
  | _, _ => none

/-- The memory dictionary of the vector type `t` of `n` lanes of the type `c`, an integer, a float or
`bool`: the generated code's (`Emit.lean`'s `emitStorageEnc`; `Check.lean`'s `modelLayout` gives
its size and alignment). An element-stride vector (`vecStride?`) keeps integer and float lanes
at their ABI stride, each through its own dictionary (`intEnc`, `floatEncAt`), padded to the alignment of
its rule (`Zig.Vec.stridedEnc`, `Zig.VecStride.align`), and packs `bool` lanes into bits
(`Zig.Vec.x86BoolEnc`) or, on the C backend, keeps each in a byte. Elsewhere the lanes' bits are one
integer at the target's byte order (`Zig.Vec.packedEncOf`; at big endian lane 0 is its highest), under
the profile's alignment cap. A dictionary whose size or alignment is not the export's is none here: fail
closed. (Of a vector with float lanes there is a dictionary, and no `Value` yet: `vecLane`.) -/
def vecEncOf (f : Func) (t : TyId) (n : Nat) (c : TyId) : Option (Zig.Enc Value) :=
  (vecLaneEnc f (f.layouts[t]?.getD {}) n c).filter fun e => layoutOf f t == some (e.size, e.align)

/-- The type `t` is a single or many `volatile` pointer, not `allowzero`, no bit-pointer and no pointer to a lane of a
vector. Its value is an address; an access through it is a device's, no memory access. -/
def _root_.Air2Lean.Func.volatileTy (f : Func) (t : TyId) : Bool :=
  match f.types[t]?, f.layouts[t]? with
  | some (.ptr size _ _), some l =>
    (size == "one" || size == "many") && l.isVolatile && !l.allowzero && l.hostSize == 0 && !l.isLanePtr
  | _, _ => false

/-- The type `t` is a pointer whose value is an address that is not the one of its pointee in memory: a single
pointer whose type names the bits or bytes behind it, counted from its address, or a `volatile` one
(`Func.volatileTy`). The first is a bit-pointer into a packed struct (an export that does not tell it from a lane
pointer has none), or a pointer to a comptime-known lane of a vector (`lanePtrTy`), not `volatile` or `allowzero`:
the address of the host or the vector. -/
def _root_.Air2Lean.Func.placeTy (f : Func) (t : TyId) : Bool :=
  f.volatileTy t || match f.types[t]?, f.layouts[t]? with
  | some (.ptr size _ _), some l =>
    size == "one" && !l.isVolatile && !l.allowzero &&
      if l.isLanePtr then l.laneBitPtr || l.laneStridePtr else l.hostSize != 0 && l.vectorIndexExported
  | _, _ => false

/-- The memory dictionary of the AIR type `t`, or `none` for a type that has no value in memory
here. The fuel bounds the nesting of the type. -/
def encOf (f : Func) : Nat → TyId → Option (Zig.Enc Value)
  | 0, _ => none
  | n + 1, t =>
    match f.types[t]? with
    | some (.int s w) => (intEnc f s w).map fun e =>
        encVia e (.int s w) fun
          | .int _ w' x => if h : w' = w then some (x.cast h) else none
          | _ => none
    | some (.float w) => (floatFmt? w).bind (floatEnc f t)
    | some .bool => some (encVia (boolEnc f) .bool fun | .bool b => some b | _ => none)
    | some .void => some (encVia (inferInstance : Zig.Enc Unit) (fun _ => .void) fun | .void => some () | _ => none)
    -- The bytes of a model handle, which no other type reads (`Zig.Byte.handle`). `std.Io` is two pointers
    -- of 8 bytes in ZigLean, so it has none at another pointer width.
    | some .thread => (ptrWidth? f).map fun w => encVia (Zig.threadEnc w) (fun tid => .handle (.thread tid)) fun
        | .handle (.thread tid) => some tid
        | _ => none
    | some .io => if f.dialect.ptrBytes == 8 then
        some (encVia (inferInstance : Zig.Enc Zig.Io) (fun _ => .handle .io) fun
          | .handle .io => some ⟨⟩
          | _ => none)
      else none
    -- `Io.Group`: 16 bytes, at 64-bit pointers only (`Check.lean`'s `modelLayout`). A group with tasks has other
    -- bytes, whose load is `.unspecified` (`Zig.IoGroup`'s dictionary).
    | some .ioGroup => if f.dialect.ptrBytes == 8 then
        some (encVia (inferInstance : Zig.Enc Zig.IoGroup) (fun _ => .handle .ioGroup) fun
          | .handle .ioGroup => some ⟨⟩
          | _ => none)
      else none
    | some (.ptr ..) =>
      if f.plainPtr t then ptrValEnc f
      else if f.plainSlice t then sliceValEnc f
      else if f.nullPtr t then nullPtrEnc f
      else if f.nullSlice t then nullSliceEnc f
      else if f.placeTy t then ptrValEnc f
      else none
    | some (.optional c) => optEncOf f t c (encOf f n c)
    | some (.array len c sentinel) => (encOf f n c).map (arrayEnc (len + if sentinel then 1 else 0))
    | some (.vector len c) => vecEncOf f t len c
    | some (.struct _ layout fields) =>
      if layout == "packed" then packedEncOf f t (packable? f t)
      else structEncOf f.layouts[t]? fields.size (fields.toList.mapM fun ft => encOf f n ft.2)
    | some (.tuple fields) =>
      structEncOf f.layouts[t]? fields.size (fields.toList.mapM fun ft => encOf f n ft)
    | some (.enum _ tag exhaustive fields) => match f.types[tag]? with
      | some (.int s w) => (intEnc f s w).map fun e => enumEnc s w e exhaustive fields
      | _ => none
    -- A tagged union (`unionTy`) at the compiler's offsets (`unionOffsets?`): every field's
    -- dictionary, with its tag.
    | some (.union _ _ (some tag) fields) =>
      if unionTy f t then
        unionEncOf (encOf f n tag) (unionOffsets? f t) (layoutOf f t)
          ((unionParts f fields).mapM fun ((_, ft), k) =>
            (unionTagVal? f t k).bind fun tv => (encOf f n ft).map fun e => (tv, e))
      else none
    -- An `extern` or `packed` union: its bytes (`untaggedEnc?`).
    | some (.union _ _ none _) =>
      if untaggedUnion f t then (layoutOf f t).bind fun (size, align) => untaggedEnc? f t size align
      else none
    | some (.errorSet _) => errSetEncOf f t
    | some (.errorUnion s p) => errUnionEncOf f t s (encOf f n p)
    | some (.future c) => futureEncOf f t (encOf f n c)
    | _ => none

/-- The dictionaries model the function's profile: 64-bit pointers at either byte order, or 32-bit
pointers at little endian (ZigLean has no 32-bit big-endian slice, and no such target is qualified). -/
def hasDicts (f : Func) : Bool :=
  match ptrWidth? f with
  | some .w64 => true
  | some .w32 => !f.dialect.bigEndian
  | none => false

/-- An error set or an error union. -/
def errTy (f : Func) (t : TyId) : Bool :=
  match f.types[t]? with
  | some (.errorSet _) | some (.errorUnion ..) => true
  | _ => false

/-- `std.Thread`, `std.Io` or `Io.Group`, whose value is a model handle (`Value.handle`), or an `Io.Future`, which
has one (`futureVal`). -/
def handleTy (f : Func) (t : TyId) : Bool :=
  match f.types[t]? with
  | some .thread | some .io | some .ioGroup | some (.future _) => true
  | _ => false

/-- The memory dictionary of an aggregate type (`aggCount?`), an optional, a slice, a nullable
pointer, an enum, a float, a union, an error set, an error union or a model handle: the kinds that `loadAs` and `storeAs` read and write
through `encOf`. A profile without dictionaries (`hasDicts`) has none, except for an `extern` or `packed`
union, whose bytes are the same at every target (`rawEnc`). -/
def encFor (f : Func) (t : TyId) : Option (Zig.Enc Value) :=
  if untaggedUnion f t then encOf f.noBody (f.types.size + 1) t
  else if !hasDicts f then none
  else if (aggCount? f t).isSome || optTy f t || f.sliceTy t || f.nullPtr t || (enumTag? f t).isSome ||
      (floatTy? f t).isSome || unionTy f t || errTy f t then
    encOf f.noBody (f.types.size + 1) t
  else if handleTy f t then encOf f.noBody (f.types.size + 1) t
  else none

/-- The memory dictionary of the items of the type `t` of a bulk memory operation, and of a field of
an `extern` union: `encOf`'s, the one through which `loadAs` and `storeAs` read and write one value
of it, at a profile that has dictionaries (`hasDicts`). -/
def itemEnc? (f : Func) (t : TyId) : Option (Zig.Enc Value) :=
  if !hasDicts f then none
  else encOf f.noBody (f.types.size + 1) t

/-! ## Extern and packed unions

An `extern` or `packed` union has no tag: its value is its bytes (`Value.bytes`, the generated
`structure U where bytes : Vector Zig.Byte n`), every field starts at byte 0, and in memory it is
those bytes (`rawEnc`). A field read (`struct_field_val`) and `union_init` are ZigLean's own
functions at the field's dictionary (`ZigLean/Union.lean`, `ZigLean/PackedRepr.lean`):

* `extern`: `Zig.Raw.get` and `Zig.Raw.init` at the field's memory dictionary (`itemEnc?`). A read
  decodes the field's first bytes: an undefined byte, or a pointer's byte read as an integer, is
  `.unspecified` (the decoder's; a value read never exposes an address, as a load does), never a
  value made up. `union_init` makes the bytes after the field undefined.
* `packed`: `Zig.PackedU.getOf` and `Zig.PackedU.initOf` at the target's byte order and the union's
  bit width (`packedWidth`: its stored integer's where the padding comes first) through the field's
  `Zig.Packed` dictionary (`packable?`): every field is the low bits
  of the backing integer. A packed union is also a packed value (`packedUnion?`): `@bitCast` and
  `==` go through its bits, an undefined one `.unspecified`.

A field of an `extern` union at a profile without memory dictionaries (`hasDicts`) has none (stuck), as a
load of it has none. -/

/-- How a field of an `extern` or `packed` union is read and written: through the field's memory
dictionary (`extern`), or through its `Zig.Packed` dictionary at the byte order and the union's bit
width (`packed`). -/
inductive RawField where
  | ext (e : Zig.Enc Value) (ft : TyId)
  | pkd (o : Zig.ByteOrder) (w : Nat) (d : PackedDict)

/-- `t` holds no slice at any depth (the fuel bounds the nesting). Zig admits only extern-compatible
types as the fields of an `extern` union, so no slice: a slice's bytes hold its item pointer, which
a read of another field would make a pointer of. -/
def sliceFree (f : Func) : Nat → TyId → Bool
  | 0, _ => false
  | n + 1, t =>
    match f.types[t]? with
    | some (.ptr ..) => !f.sliceTy t
    | some (.optional c) => sliceFree f n c
    | some (.errorUnion _ p) | some (.future p) => sliceFree f n p
    | some (.array _ c _) => sliceFree f n c
    | some (.struct _ _ fields) => fields.all fun ft => sliceFree f n ft.2
    | some (.tuple fields) => fields.all (sliceFree f n)
    | some (.union _ _ tag fields) => tag.all (sliceFree f n) && fields.all fun ft => sliceFree f n ft.2
    | _ => true

/-- The size of the `extern` or `packed` union `t` and how its field `idx` is read and written;
`none` for every other type and for a field without a dictionary (an `extern` union's field with a
slice, which Zig does not admit, has none: `sliceFree`). -/
def rawField? (f : Func) (t : TyId) (idx : Nat) : Option (Nat × RawField) :=
  match f.types[t]?, layoutOf f t with
  | some (.union _ layout none fields), some (size, _) =>
    match fields[idx]? with
    | some (_, ft) =>
      if layout == "extern" then
        if sliceFree f.noBody (f.types.size + 1) ft then (itemEnc? f ft).map fun e => (size, .ext e ft)
        else none
      else if layout == "packed" then
        -- The union's own dictionary decides what a target admits (`packedOf`).
        match packable? f t, packable? f ft with
        | some u, some d => some (size, .pkd (byteOrder f) (packedWidth f u.bits size) d)
        | _, _ => none
      else none
    | none => none
  | _, _ => none

/-- `struct_field_val` of field `idx` of the `extern` or `packed` union value `v` of the type `t`. -/
def rawFieldVal (f : Func) (t : TyId) (idx : Nat) (v : Value) : Result Value :=
  match rawField? f t idx, v with
  | some (size, .ext e _), .bytes bs => @Zig.Raw.get Value e size (Zig.Raw.ofArray size bs)
  | some (size, .pkd o w d), .bytes bs =>
    @Zig.PackedU.getOf o w Value d.bits d.inst size (Zig.Raw.ofArray size bs)
  | _, _ => stuck

/-- `union_init` of field `idx` of the `extern` or `packed` union type `t` with the value `v`, which
must be a value of the field's type. -/
def rawInit (f : Func) (t : TyId) (idx : Nat) (v : Value) : Result Value :=
  match rawField? f t idx with
  | some (size, .ext e ft) =>
    if valOkIn f.noBody (f.types.size + 1) ft v then pure (.bytes (@Zig.Raw.init Value e size v).toArray)
    else stuck
  | some (size, .pkd o w d) =>
    if d.ok v then pure (.bytes (@Zig.PackedU.initOf o w Value d.bits d.inst size v).toArray) else stuck
  | none => stuck

/-! ## Values carried as bytes

The values of a carried type (`carriedId`): the bytes of the value (`Value.bytes`), of which an undefined part is
undefined bytes. The rules are those of the generated code (`Emit.lean`'s `rawBytes`, `rawPart`, `loadRaw`), and no
layout is restated here:

* a load (`copyOf`, `Zig.loadCopy`) copies part by part. A part whose bytes are no value is undefined in the copy;
* a store and `union_init` of an `extern` union write the bytes;
* a read of a part goes through one dictionary per type, its *shell* (`shell?`): the memory dictionary of the type
  with each part held as its bytes (`heldEnc`). Decoding it opens a value by one level, as `Zig.Bytes.part`, `item`,
  `option`, `errUnion` and `variant` do: an undefined flag, error code or tag is `.unspecified`, and an undefined
  field is no error until it is used. The part is its bytes again if the instruction has a carried type, else the
  decoded value (`settled`), so an undefined byte in it is `.unspecified`;
* `wrap_optional`, `wrap_errunion_payload`, `union_init` and `aggregate_init` encode their operands, each a value or
  its bytes, through the shell.

A type with a slice in it is not carried here (`sliceFree`): the invariant of a view (`Value.PtrsIn`,
`Air2Lean/SemView.lean`) says nothing of a slice's item pointer, which its bytes would hold. -/

/-- The dictionary `e` for a part that can be its bytes: they are written as they are, and a read gives the bytes of
the part (`Zig.Enc (Option α)` decodes the payload from the bytes of the whole optional). `free`: its type has no
slice in it. A value of another type has no bytes here (`partOk` takes none). -/
@[instance_reducible] def heldEnc (free : Bool) (e : Zig.Enc Value) : Zig.Enc Value :=
  { e with
    encode := fun
      | .bytes bs => bs
      | v => if free then e.encode v else #[]
    decode := fun bs => pure (.bytes (bs.extract 0 e.size)) }

/-- The dictionary of the type `t` with each part held as its bytes (`heldEnc`); a tagged union's tag is a value.
`none` for a type without parts (a `packed` struct and a vector too, which are copied and decoded as one value), for
an optional without a flag byte, which is as well, and for a type without a memory dictionary. -/
def shell? (f : Func) (t : TyId) : Option (Zig.Enc Value) :=
  let part (c : TyId) : Option (Zig.Enc Value) :=
    (itemEnc? f c).map (heldEnc (sliceFree f.noBody (f.types.size + 1) c))
  match f.types[t]? with
  | some (.struct _ layout fields) =>
    if layout == "packed" then none
    else structEncOf f.layouts[t]? fields.size (fields.toList.mapM fun ft => part ft.2)
  | some (.tuple fields) => structEncOf f.layouts[t]? fields.size (fields.toList.mapM part)
  | some (.array len c sentinel) => (part c).map (arrayEnc (len + if sentinel then 1 else 0))
  | some (.optional c) =>
    -- A `?noreturn` has no part to hold.
    if ptrOpt f t || (f.types[c]? matches some (.errorSet _)) then none
    else (part c).bind fun e => optEncOf f t c (some e)
  | some (.errorUnion s p) => errUnionEncOf f t s (part p)
  | some (.union _ _ (some tag) fields) =>
    -- A tag has no slice; the condition says so for a type table that Zig does not make.
    if unionTy f t && sliceFree f.noBody (f.types.size + 1) tag then
      unionEncOf (itemEnc? f tag) (unionOffsets? f t) (layoutOf f t)
        ((unionParts f fields).mapM fun ((_, ft), k) =>
          (unionTagVal? f t k).bind fun tv => (part ft).map fun e => (tv, e))
    else none
  | _ => none

/-- The size of the type `t` in the export. -/
def byteSize (f : Func) (t : TyId) : Nat := ((layoutOf f t).map (·.1)).getD 0

/-- The copy of a value of the type `t` from its bytes in memory, part by part, with ZigLean's functions
(`Emit.lean`'s `copyTerm`). A type without a memory dictionary has none. -/
def copyOf (f : Func) : Nat → TyId → Zig.Bytes.Copy
  | 0, _ => fun _ _ => stuck
  | n + 1, t =>
    match itemEnc? f t with
    | none => fun _ _ => stuck
    | some e =>
      let fields (ts : List TyId) : Zig.Bytes.Copy := Zig.Bytes.Copy.fields (byteSize f t)
        (((f.layouts[t]?.getD {}).offsets.toList.zip ts).map fun (off, c) => (off, byteSize f c, copyOf f n c))
      match f.types[t]? with
      | some (.struct _ layout fs) =>
        if layout == "packed" then @Zig.Bytes.Copy.leaf Value e else fields (fs.toList.map (·.2))
      | some (.tuple fs) => fields fs.toList
      | some (.array len c sentinel) =>
        Zig.Bytes.Copy.items (len + if sentinel then 1 else 0) (byteSize f c) (copyOf f n c)
      | some (.optional c) =>
        if ptrOpt f t || (f.types[c]? matches some (.errorSet _)) then @Zig.Bytes.Copy.leaf Value e
        else Zig.Bytes.Copy.option (byteSize f t) (byteSize f c) (copyOf f n c)
      | some (.errorUnion s p) => match errCodes? f s, layoutOf f p with
        | some (b, d), some (size, align) => Zig.Bytes.Copy.errUnion b d (byteSize f t) size align (copyOf f n p)
        | _, _ => fun _ _ => stuck
      | some (.union _ _ (some tag) fs) => match itemEnc? f tag, unionOffsets? f t with
        | some te, some (to, po) => @Zig.Bytes.Copy.tagged Value te (byteSize f t) to po fun tv =>
          -- A tag without a variant has no payload.
          match (List.range fs.size).find? fun k => unionTagVal? f t k == some tv with
          | some k => let c := (fs[k]?.map (·.2)).getD f.types.size; (byteSize f c, copyOf f n c)
          | none => (0, Zig.Bytes.Copy.fields 0 [])
        | _, _ => match soleUnion? f t with
          | some (_, c) => Zig.Bytes.Copy.fields (byteSize f t) [(0, byteSize f c, copyOf f n c)]
          | none => fun _ _ => stuck
      | _ => @Zig.Bytes.Copy.leaf Value e

/-- The value of the type `t` whose bytes the carried value `v` is (`Zig.Bytes.get`): an undefined byte in it is
`.unspecified`. -/
def settled (f : Func) (t : TyId) (v : Value) : Result Value :=
  match v, itemEnc? f t with
  | .bytes bs, some e => @Zig.Bytes.get Value e Value bs 0
  | _, _ => stuck

/-- The carried value `v` of the type `t`, opened by one level (`shell?`). -/
def opened (f : Func) (t : TyId) (v : Value) : Result Value :=
  match v with
  | .bytes bs => match shell? f t with
    | some s => s.decode bs
    | none => pure (.bytes bs)
  | _ => stuck

/-- The bytes `v` of a part as the value of an instruction of the type `rt`: `v` itself for a carried type, else
the value that it is (`settled`). -/
def partVal (f : Func) (rt : TyId) (v : Value) : Result Value :=
  if (carriedTy? f rt).isSome then pure v else settled f rt v

/-- Can a value of the type `t` be carried as bytes: has it a memory dictionary, and no slice in it? -/
def carriable (f : Func) (t : TyId) : Bool :=
  (itemEnc? f t).isSome && sliceFree f.noBody (f.types.size + 1) t

/-- Load a value of the carried type `t`. -/
def loadCarried (f : Func) (t : TyId) (p : Zig.Ptr) (align : Nat) : MemM Value :=
  match (carriedTy? f t).filter (carriable f) with
  | some u => do
    pure (.bytes (← Zig.loadCopy Value (byteSize f u) align p (copyOf f.noBody (f.types.size + 1) u)))
  | none => StateT.lift stuck

/-- Store the value `w` of the carried type `t`: its bytes. -/
def storeCarried (f : Func) (t : TyId) (p : Zig.Ptr) (align : Nat) (w : Value) : MemM Unit :=
  match carriedTy? f t, w with
  | some _, .bytes bs => Zig.storeBytes p align bs
  | _, _ => StateT.lift stuck

/-- The pointer constant `v`, the globals having the blocks `blockOf`: into a global's block, address zero
of a nullable pointer, or an integer's address, which has no block (every access through it is illegal). -/
def ptrInit (f : Func) (blockOf : Nat → Option Nat) : Val → Option Zig.Ptr
  | .ptrConst t g off => if f.ptrTy t || f.placeTy t then (blockOf g).map fun b => ⟨some b, Int.ofNat off⟩ else none
  | .ptrNull t => if f.nullPtr t then some Zig.Ptr.null else none
  | .ptrInt t addr => if f.ptrTy t then some ⟨none, Int.ofNat addr⟩ else none
  | _ => none

/-- The slice constant of the type `t` with the pointer `p` and the length `n`: both are constants. -/
def sliceInit (f : Func) (blockOf : Nat → Option Nat) (t : TyId) (p : Val) : Val → Option Zig.Slice
  | .int _ n => if f.sliceTy t then (ptrInit f blockOf p).map fun q => ⟨q, BitVec.ofInt 64 n⟩ else none
  | _ => none

/-- The block of the global `g` at program start (`Global.block`, `Air2Lean/SemGlobals.lean`). -/
def globalBlock (f : Func) (g : Nat) : Option Nat := (f.globals[g]?).bind Global.block

/-- A constant's value from an `Option`; `none` is stuck. -/
def constOf (v : Option Value) : Result Value :=
  match v with
  | some v => pure v
  | none => stuck

/-- The constant with `n` parts of a type `t` without fields or items: `Io.Group.init`, the one constant of
`Io.Group`, which has no parts in the decoded AIR (`Air/Json.lean`'s `ioGroupInit`). -/
def groupInit (f : Func) (t : TyId) (n : Nat) : Result Value :=
  if f.types[t]? == some .ioGroup && n == 0 then pure (.handle .ioGroup) else stuck

mutual

/-- A constant without an instruction reference: an integer, `bool`, `void`, a pointer or a slice, an
optional (`null` or a payload), an error, an error union (an error or a payload) and an array, struct or
tuple of these (`Val.agg`, the items of an array with a sentinel include the sentinel), or `Io.Group.init`
(`groupInit`). The type of each part is the constant's own. -/
def constAgg (f : Func) : Val → Result Value
  | .int t n => match tyOf f t with
    | .int s w => pure (.int s w (litBV w n))
    | _ => packedConst f t n
  | v@(.enumTag ..) => constVal f v
  | v@(.float ..) => constVal f v
  | .bool b => pure (.bool b)
  | .void => pure .void
  | .optNull t => if optTy f t then pure .optNone else stuck
  | .optSome t v => if optTy f t then do pure (.optSome (← constAgg f v)) else stuck
  | .err t n => if errIn f t n then pure (.errName n) else stuck
  | .errUnionErr t n => if errUnionIn f t n then pure (.errErr n) else stuck
  | .errUnionOk t v => if isErrorUnion f t then do pure (.errOk (← constAgg f v)) else stuck
  | .agg t ⟨elems⟩ =>
    if aggCount? f t == some elems.length then do pure (.ofList (← constAggs f elems))
    else groupInit f t elems.length
  -- A tagged union: its tag and its payload (`unionTy`).
  | .unionVal t idx v => match unionTagVal? f t idx with
    | some tag => if unionTy f t then do pure (.ofList [tag, ← constAgg f v]) else stuck
    -- An `extern` or `packed` union: the bytes of its field's payload (`rawInit`).
    | none => do rawInit f t idx (← constAgg f v)
  | v@(.ptrConst ..) | v@(.ptrNull _) | v@(.ptrInt ..) => constOf ((ptrInit f (globalBlock f) v).map .ptr)
  | .sliceConst t p n => constOf ((sliceInit f (globalBlock f) t p n).map .slice)
  | _ => stuck
termination_by structural v => v

/-- The parts of an aggregate constant, in order. -/
def constAggs (f : Func) : List Val → Result (List Value)
  | [] => pure []
  | e :: es => do pure ((← constAgg f e) :: (← constAggs f es))
termination_by structural l => l

end

/-- The sentinel of the array type `t` (`[n:s]T`), as the value of the constant the exporter
gives for it (`sentinel_value`, `arraySentinel?`); `none` without a sentinel, without that
constant, or for a constant without a value here (`constAgg`). -/
def sentinelValue? (f : Func) (t : TyId) : Option Value :=
  match (arraySentinel? f.types f.layouts t).join with
  | some s => match (constAgg f.noBody s).run with
    | some (.ok v) => some v
    | _ => none
  | none => none

/-- The number of operands of an `aggregate_init` of the type `t`: its fields or items. An array
with a sentinel has its items without the sentinel (the exporter writes `arrayLen` operands,
`zig-patch/air-json/json.zig`); its value is the items, then the sentinel (`sentinelValue?`), as an
aggregate constant has it as its last part (`constAgg`), so without the sentinel's value it has
none. -/
def initCount? (f : Func) (t : TyId) : Option Nat :=
  match f.types[t]? with
  | some (.array n _ true) => (sentinelValue? f t).map fun _ => n
  | _ => aggCount? f t

/-- An operand's value. -/
def operand (f : Func) (env : Env) : Val → Result Value
  | .inst id => match env id with
    | some (_, v) => pure v
    | none => stuck
  | v@(.int ..) | v@(.enumTag ..) | v@(.float ..) | v@(.bool _) | v@.void => constVal f v
  | .optNull t => if optTy f t then pure .optNone else stuck
  | .optSome t v => if optTy f t then do pure (.optSome (← constAgg f.noBody v)) else stuck
  | .err t n => if errIn f t n then pure (.errName n) else stuck
  | .errUnionErr t n => if errUnionIn f t n then pure (.errErr n) else stuck
  | .errUnionOk t v => if isErrorUnion f t then do pure (.errOk (← constAgg f.noBody v)) else stuck
  | v@(.agg ..) | v@(.sliceConst ..) => constAgg f.noBody v
  -- A pointer constant into a global (`Air2Lean/SemGlobals.lean`): byte `off` of the global's block. A
  -- global without a block (`Global.block`) has none.
  | .ptrConst t g off => match f.ptrTy t || f.placeTy t, (f.globals[g]?).bind Global.block with
    | true, some b => pure (.ptr ⟨some b, off⟩)
    | _, _ => stuck
  | v@(.unionVal ..) => constAgg f.noBody v
  -- Address zero, a value of a C or `allowzero` pointer.
  | .ptrNull t => if f.nullPtr t then pure (.ptr Zig.Ptr.null) else stuck
  -- A comptime address (`Check.lean`'s `admitIntPtr`): a pointer without a block, so every access
  -- through it is illegal.
  | .ptrInt t a => if f.ptrTy t then pure (.ptr ⟨none, a⟩) else stuck
  | _ => stuck

/-- An operand's AIR type: an instruction's from the environment, a constant's own. -/
def operandTy (env : Env) : Val → Option TyId
  | .inst id => (env id).map (·.1)
  | v => v.constTy?

/-- An integer operand of width `w`. -/
def Value.asInt (w : Nat) : Value → Result (BitVec w)
  | .int _ w' v => if h : w' = w then pure (v.cast h) else stuck
  | _ => stuck

def Value.asBool : Value → Result Bool
  | .bool b => pure b
  | _ => stuck

def Value.asPtr : Value → Result Zig.Ptr
  | .ptr p => pure p
  | _ => stuck

/-- A float operand of the format `fmt`. -/
def Value.asFloat (fmt : FloatFmt) : Value → Result (Zig.Float fmt)
  | .float fmt' x => if h : fmt' = fmt then pure (h ▸ x) else stuck
  | _ => stuck

/-- An operand of a flagged region of the format `fmt`. -/
def Value.asExpr (fmt : FloatFmt) : Value → Result (Zig.FExpr fmt)
  | .expr fmt' e => if h : fmt' = fmt then pure (h ▸ e) else stuck
  | _ => stuck

/-- The bits of an integer, `bool` or float operand of width `w`, the source of a `@bitCast` to an
integer: a float's through `Zig.Float.toBits?` (a NaN has none: `.unspecified`), a `bool`'s the one bit
of `@intFromBool`. -/
def Value.bitsOf (w : Nat) : Value → Result (BitVec w)
  | .bool b => if h : 1 = w then pure ((if b then 1#1 else 0#1).cast h) else stuck
  | .float fmt x => if h : fmt.width = w then do pure ((← Zig.Float.toBits? x).cast h) else stuck
  | v => v.asInt w

@[air_sem] theorem Value.bitsOf_int (w : Nat) (s : Bool) (n : Nat) (x : BitVec n) :
    (Value.int s n x).bitsOf w = (Value.int s n x).asInt w := rfl

/-! ## Floats

The float operations are those of the generated code (`docs/floats.md`), each the `Zig.Float`
function that `Air2Lean/Emit.lean` writes for the instruction, with the same selections by the
function's dialect: its Zig version and target (`Dialect.floatRules`, `Dialect.f16MulAdd`) and its
`--float-semantics` (`Dialect.floatSemantics`): at the default `ieee` (the semantics that proofs
assume) the IEEE operations, at `compiler-rt` the compiler_rt routines of the reference target
where they differ (`floatRt`, the emitter's `FCtx.rtSuffix`). A transcendental function (`libm`) is
`Zig.Float.libmCall`, an opaque function that a word of the oracle picks (premise MTH-02,
`docs/air-semantics.md` §Floats), so it is `evalMem`'s (`libmScalar`, `libmLanes`). -/

/-- `--float-semantics compiler-rt` (`Dialect.floatSemantics`; the emitter's `FCtx.rtSuffix`). -/
def floatRt (f : Func) : Bool := f.dialect.floatSemantics == .compilerRt

/-- The `f80` of a value that is one. -/
def Value.f80? : Value → Option (Zig.Float .f80)
  | .float .f80 x => some x
  | _ => none

/-- `Zig.Float.softF80Chk` over the `f80` operands among `vs` where `f80` is soft-float
(aarch64, `Dialect.floatRules`): there a float operation reads its `f80` operands through
compiler_rt, and a noncanonical encoding is `.unspecified` (`FCtx.softF80Reads`,
`emitScalarGuarded`). The sign-bit operations (`neg`, `abs`) and the bit reinterpretations read
none. Elsewhere `r`. -/
def softF80 (f : Func) {α : Type} (vs : List Value) (r : Result α) : Result α :=
  if f.dialect.floatRules == .aarch64 then
    Zig.Float.softF80Chk (vs.filterMap Value.f80?) r
  else r

/-- The model's name of a transcendental function. -/
def libmOp : LibmOp → Zig.LibmOp
  | .sin => .sin | .cos => .cos | .tan => .tan | .exp => .exp
  | .exp2 => .exp2 | .log => .log | .log2 => .log2 | .log10 => .log10

/-- What computes the transcendental calls of `f` (premise MTH-02): the generated module's `libmImpl`,
from the profile of the function (`Emit.lean`'s `libmDecl`). -/
def libmImpl? (f : Func) : Option Zig.LibmImpl :=
  f.libmKey.map fun key => { key, folds := f.dialect.libmFolds }

/-- A transcendental function at the float `v` of the type `t`: one call, whose routine the next word of
the oracle picks. -/
def libmScalar (f : Func) (op : LibmOp) (t : TyId) (v : Value) : MemM Value :=
  match libmImpl? f, floatTy? f t with
  | some impl, some fmt => do
    let x ← StateT.lift (v.asFloat fmt)
    StateT.lift (softF80 f [v] (pure ()))
    pure (.float fmt (← Zig.Float.libmCall impl (libmOp op) x))
  | _, _ => StateT.lift stuck

/-- On the lanes `vs` of the lane type `c`: one call for each lane, lane 0 first, after the check of all
operands. -/
def libmLanes (f : Func) (op : LibmOp) (c : TyId) (vs : List Value) : MemM Value :=
  match libmImpl? f, floatTy? f c with
  | some impl, some fmt => do
    let xs ← StateT.lift (vs.mapM (·.asFloat fmt))
    StateT.lift (softF80 f vs (pure ()))
    let ys ← xs.mapM (Zig.Float.libmCall impl (libmOp op))
    pure (.ofList (ys.map (.float fmt)))
  | _, _ => StateT.lift stuck

/-- A unary float operation of the instruction's format `fmt`: the operand must be a float of
the format. -/
def floatUn (f : Func) (env : Env) (fmt : FloatFmt) (a : Val)
    (k : Zig.Float fmt → Result (Zig.Float fmt)) : Result Value := do
  let va ← operand f env a
  let x ← va.asFloat fmt
  pure (.float fmt (← softF80 f [va] (k x)))

/-- A binary float operation whose operands and result have the instruction's format `fmt`. -/
def floatBin (f : Func) (env : Env) (fmt : FloatFmt) (a b : Val)
    (k : Zig.Float fmt → Zig.Float fmt → Result (Zig.Float fmt)) : Result Value := do
  let va ← operand f env a
  let vb ← operand f env b
  let x ← va.asFloat fmt
  let y ← vb.asFloat fmt
  pure (.float fmt (← softF80 f [va, vb] (k x y)))

/-- The build computes `op` on a float of format `fmt` in several ways, so the model has a value
only where they agree (`Dialect.severalRoutes`, `ZigLean/Float/Routes.lean`; the emitter's
`FCtx.severalRoutes`). -/
def floatSeveral (f : Func) (op : HelperOp) (fmt : FloatFmt) : Bool :=
  f.dialect.severalRoutes op fmt.width

/-- `+`, `-`, `*`; at `compiler-rt` the multiply is `Float.mulRt` (soft `f128`). -/
def floatArith (f : Func) (op : ArithOp) {fmt : FloatFmt} (a b : Zig.Float fmt) :
    Result (Zig.Float fmt) :=
  match op with
  | .add => pure (Zig.Float.add a b)
  | .sub => pure (Zig.Float.sub a b)
  | .mul =>
    if floatSeveral f .mul fmt then Zig.Float.mulRoutes a b
    else pure (if floatRt f then Zig.Float.mulRt a b else Zig.Float.mul a b)

def floatCmp (op : CmpOp) {fmt : FloatFmt} (a b : Zig.Float fmt) : Bool :=
  match op with
  | .lt => Zig.Float.lt a b
  | .le => Zig.Float.le a b
  | .gt => Zig.Float.gt a b
  | .ge => Zig.Float.ge a b
  | .eq => Zig.Float.eq a b
  | .ne => Zig.Float.ne a b

/-- `@floor`/`@ceil`/`@trunc`/`@round`. At `compiler-rt` an `f80` operand takes the target's
routine where it differs (the emitter's `.floatRound` arm): before Zig 0.16.0 `@floor`/`@ceil`
through the legacy extension (`floorRtLegacyChk`), on 0.17.1 `@trunc` keeping a pseudo-denormal
(`truncRt017Chk`). -/
def floatRoundFn (f : Func) (op : FloatRoundOp) {fmt : FloatFmt} (x : Zig.Float fmt) :
    Result (Zig.Float fmt) :=
  let rt (v : ZigVersion.CompilerRt) := floatRt f && fmt == .f80 && f.dialect.version.compilerRt == v
  match op with
  | .floor =>
    if floatSeveral f .floor fmt then
      Zig.Float.agree (Zig.Float.floorRtLegacyChk x) [Zig.Float.floorChk x]
    else if rt .legacy then Zig.Float.floorRtLegacyChk x else Zig.Float.floorChk x
  | .ceil =>
    if floatSeveral f .ceil fmt then
      Zig.Float.agree (Zig.Float.ceilRtLegacyChk x) [Zig.Float.ceilChk x]
    else if rt .legacy then Zig.Float.ceilRtLegacyChk x else Zig.Float.ceilChk x
  | .trunc => if rt .v017 then Zig.Float.truncRt017Chk x else Zig.Float.truncChk x
  | .round => Zig.Float.roundChk x

/-- The rounded quotient `a / b` that the division family rounds on (the emitter's
`FCtx.floatDivSuffix`): `Float.div`; at `compiler-rt` compiler_rt's `f128` division before Zig
0.16.0 (`divRt`) and from it (`divRt016`), and aarch64's soft-float `f80` division `__divxf3`
(`divXf3`, every version). -/
def floatQuot (f : Func) : {fmt : FloatFmt} → Zig.Float fmt → Zig.Float fmt → Zig.Float fmt
  | .f80, a, b =>
    if floatRt f && f.dialect.floatRules == .aarch64 then Zig.Float.divXf3 a b else anyFmt a b
  | _, a, b => anyFmt a b
where
  /-- The quotient in every format (`divXf3` is `f80` only). -/
  anyFmt {fmt : FloatFmt} (a b : Zig.Float fmt) : Zig.Float fmt :=
    if !floatRt f then Zig.Float.div a b
    else if f.dialect.version.compilerRt == .legacy then Zig.Float.divRt a b
    else Zig.Float.divRt016 a b

/-- The division family on floats (`docs/floats.md` §Semantics): `div_trunc`, `div_floor` and
`div_ceil` divide once, rounded (`floatQuot`), then round to an integer; `rem` and `mod` are
exact, with group C's guard; `div_exact` (`@divExact` without safety) is illegal behaviour unless
the quotient is exact. A division or remainder that the build computes in several ways has a value
only where they agree (`floatSeveral`). No operation checks its divisor: a zero divisor gives an
infinity or a NaN. `divExactSafe`, the `div_trunc` of a `@divExact` with safety (`markExactDivs`), is illegal
behaviour for an inexact quotient too, but for a NaN one, on which Sema's check after it panics. -/
def floatDivFn (f : Func) (op : DivOp) {fmt : FloatFmt} (a b : Zig.Float fmt) :
    Result (Zig.Float fmt) :=
  match op with
  | .divTrunc => rounded Zig.Float.trunc
  | .divFloor => rounded Zig.Float.floor
  | .divCeil => rounded Zig.Float.ceil
  | .divExact =>
    if floatSeveral f .div fmt then Zig.Float.divExactRoutes Zig.Float.divExactChk (floatQuot f) a b
    else Zig.Float.divExactChk a b (floatQuot f a b)
  | .divExactSafe =>
    if floatSeveral f .div fmt then Zig.Float.divExactRoutes Zig.Float.divExactTrunc (floatQuot f) a b
    else Zig.Float.divExactTrunc a b (floatQuot f a b)
  | .rem =>
    if floatSeveral f .rem fmt then Zig.Float.remRoutes a b
    else if floatRt f then Zig.Float.remRtChk a b else Zig.Float.remChk a b
  -- The self-hosted x86_64 backend has a lowering of its own (`Dialect.floatModLowering?`; `Check` rejects a
  -- backend without one).
  | .mod =>
    if f.dialect.floatModLowering? == some .addOnce then
      if floatSeveral f .rem fmt then Zig.Float.modAddOnceRoutes a b
      else if floatRt f then Zig.Float.modAddOnceRtChk a b else Zig.Float.modAddOnceChk a b
    else if floatSeveral f .rem fmt then Zig.Float.modRoutes a b
    else if floatRt f then Zig.Float.modRtChk a b else Zig.Float.modChk a b
where
  /-- The quotient, rounded to an integer by `round`. -/
  rounded (round : Zig.Float fmt → Zig.Float fmt) : Result (Zig.Float fmt) :=
    if floatSeveral f .div fmt then Zig.Float.divRoutes (floatQuot f) round a b
    else pure (round (floatQuot f a b))

/-- `/`: the rounded quotient (`floatQuot`), or its value on every route. -/
def floatDivide (f : Func) {fmt : FloatFmt} (a b : Zig.Float fmt) : Result (Zig.Float fmt) :=
  if floatSeveral f .div fmt then Zig.Float.divRoutes (floatQuot f) id a b
  else pure (floatQuot f a b)

/-- `@sqrt`: correctly rounded, except before Zig 0.16.0 (`CompilerRt.legacy`) `f128`, and `f80`
on aarch64, which compiler_rt rounds through `f64` (`docs/floats.md` §Per-version differences). -/
def floatSqrt (f : Func) : {fmt : FloatFmt} → Zig.Float fmt → Result (Zig.Float fmt)
  | .f128, x =>
    if f.dialect.version.compilerRt == .legacy then legacy .f128 (Zig.Float.sqrtF128ViaF64 x) x
    else pure (Zig.Float.sqrt x)
  | .f80, x =>
    if f.dialect.version.compilerRt == .legacy && f.dialect.floatRules == .aarch64 then
      legacy .f80 (Zig.Float.sqrtF80ViaF64 x) x
    else pure (Zig.Float.sqrt x)
  | _, x => pure (Zig.Float.sqrt x)
where
  /-- The legacy routine's root `r`, beside the correctly rounded one where the build may compute
  that. -/
  legacy (fmt : FloatFmt) (r x : Zig.Float fmt) : Result (Zig.Float fmt) :=
    if floatSeveral f .sqrt fmt then Zig.Float.agree (pure r) [pure (Zig.Float.sqrt x)] else pure r

/-- `@floatCast`; at `compiler-rt` compiler_rt's `f80` to `f16` conversion (`convRtChk`). -/
def floatConv (f : Func) (fmt₂ : FloatFmt) {fmt : FloatFmt} (x : Zig.Float fmt) :
    Result (Zig.Float fmt₂) :=
  if fmt₂ == .f16 && floatSeveral f .conv16 fmt then Zig.Float.convRoutes fmt₂ x
  else if floatRt f then Zig.Float.convRtChk fmt₂ x else Zig.Float.convChk fmt₂ x

/-- `@mulAdd` (`FCtx.mulAddExpr`, `docs/floats.md` §Targets): where the build has several routes
(`Dialect.mulAddRoutes?`) the value on which they agree; else the fused instruction (aarch64
`f32`/`f64`, an `f16` with `fullfp16`; `fmaFused` leaves aarch64's `f80`/`f128` to compiler_rt), or
the reference rule `fmaChk`. At `compiler-rt` both are compiler_rt's for the formats it computes. -/
def floatMulAdd (f : Func) {fmt : FloatFmt} (a b c : Zig.Float fmt) : Result (Zig.Float fmt) :=
  match f.dialect.mulAddRoutes? fmt.width with
  | some (first, others) => Zig.Float.fmaRoutes (route first) (others.map route) a b c
  | none =>
    if (if fmt == .f16 then f.dialect.f16MulAdd == .fused else f.dialect.floatRules == .aarch64) then
      pure (fused a b c)
    else chk (floatRt f) a b c
where
  /-- The fused instruction (`fmaFused`); at `compiler-rt` with compiler_rt's `f80`/`f128`
  routine, 0.17.1's from it (the emitter's `FCtx.fmaRtSuffix`). -/
  fused {fmt : FloatFmt} (a b c : Zig.Float fmt) : Zig.Float fmt :=
    if !floatRt f then Zig.Float.fmaFused a b c
    else if f.dialect.version.compilerRt == .v017 then Zig.Float.fmaRt017Fused a b c
    else Zig.Float.fmaRtFused a b c
  /-- The reference rule (`fmaChk`); with `rt` compiler_rt's routine, 0.17.1's from it. -/
  chk (rt : Bool) {fmt : FloatFmt} (a b c : Zig.Float fmt) : Result (Zig.Float fmt) :=
    if !rt then Zig.Float.fmaChk a b c
    else if f.dialect.version.compilerRt == .v017 then Zig.Float.fmaRt017Chk a b c
    else Zig.Float.fmaRtChk a b c
  /-- A route (the emitter's `FCtx.mulAddRouteFn`). The `f64` routes are an `f16`'s only
  (`Dialect.mulAddRoutes?`). -/
  route {fmt : FloatFmt} (r : MulAddRoute) (a b c : Zig.Float fmt) : Result (Zig.Float fmt) :=
    match r, fmt, a, b, c with
    | .direct rt, _, a, b, c => chk rt a b c
    | .viaF64 rt, .f16, a, b, c => Zig.Float.viaF64 (chk rt) a b c
    | .viaF64MulAdd, .f16, a, b, c => Zig.Float.viaF64 Zig.Float.mulThenAdd a b c
    | _, _, _, _, _ => stuck

/-- An operand of an error-union type. -/
def errUnionOperand (f : Func) (env : Env) (v : Val) : Result Value :=
  if isErrorUnion f ((operandTy env v).getD 0) then operand f env v else stuck

/-- `is_non_null` of an optional. An optional pointer or slice (`addr`, `ptrOpt`) is null when its
address is 0, so the test observes the pointer (`Zig.optPtrIsSome`); any other optional has a flag. -/
def Value.optIsSome (addr : Bool) : Value → Result Bool
  | .optSome v => match addr, v with
    | false, _ => pure true
    | true, .ptr p => Zig.optPtrIsSome (some p)
    | true, .slice s => Zig.optPtrIsSome (some s.ptr)
    | true, _ => stuck
  | .optNone => pure false
  | _ => stuck

/-- `optional_payload`: the payload; `null` is illegal behaviour (`Zig.optPayload`). -/
def Value.optGet : Value → Result Value
  | .optSome v => pure v
  | .optNone => throw .illegal
  | _ => stuck

/-- `is_err` of an error union (`Zig.isErr`). -/
def Value.errIsErr : Value → Result Bool
  | .errErr _ => pure true
  | .errOk _ => pure false
  | _ => stuck

/-- `unwrap_errunion_payload`: the payload; an error is illegal behaviour (`Zig.unwrapPayload`). -/
def Value.errGet : Value → Result Value
  | .errOk v => pure v
  | .errErr _ => throw .illegal
  | _ => stuck

/-- `unwrap_errunion_err`: the error; a payload is illegal behaviour (`Zig.unwrapErr`). -/
def Value.errGetErr : Value → Result Value
  | .errErr n => pure (.errName n)
  | .errOk _ => throw .illegal
  | _ => stuck

/-- `wrap_errunion_err`: an error union holding the error `v`. -/
def Value.errWrap : Value → Result Value
  | .errName n => pure (.errErr n)
  | _ => stuck

/-- The value of the enum type `t` whose tag is the integer `v` (`@enumFromInt`, a cast to an
enum): `v` must be a named tag of an exhaustive enum, or fit the tag type of a non-exhaustive
one; otherwise Sema's `invalidEnumValue` panic for a cast that checks it (`intcast_safe`,
`bit_cast_safe`), illegal behaviour for one that does not: `Zig.enumOf`, as the generated code. -/
def enumCast (f : Func) (t : TyId) (safe : Bool) (v : Int) : Result Value :=
  match tyOf f t, enumTag? f t with
  | .enum _ _ exhaustive fields, some (s, w) =>
    Zig.enumOf (if (if exhaustive then fields.any (·.2 == v) else Zig.val s (litBV w v) == v) then
      some (.int s w (litBV w v)) else none) safe
  | _, _ => stuck

def arithFn (op : ArithOp) (mode : Mode) (s : Bool) {w : Nat} (a b : BitVec w) : Result (BitVec w) :=
  match op, mode with
  | .add, .checked => Zig.add s a b
  | .add, .unchecked => Zig.add s a b (safe := false)
  | .add, .wrap => pure (Zig.addWrap a b)
  | .add, .sat => pure (Zig.addSat s a b)
  | .sub, .checked => Zig.sub s a b
  | .sub, .unchecked => Zig.sub s a b (safe := false)
  | .sub, .wrap => pure (Zig.subWrap a b)
  | .sub, .sat => pure (Zig.subSat s a b)
  | .mul, .checked => Zig.mul s a b
  | .mul, .unchecked => Zig.mul s a b (safe := false)
  | .mul, .wrap => pure (Zig.mulWrap a b)
  | .mul, .sat => pure (Zig.mulSat s a b)

def divFn (op : DivOp) (s : Bool) {w : Nat} (a b : BitVec w) : Result (BitVec w) :=
  match op with
  | .divTrunc => Zig.divTrunc s a b
  | .divFloor => Zig.divFloor s a b
  | .divExact => Zig.divExact s a b
  | .rem => Zig.rem s a b
  | .mod => Zig.mod s a b
  | .divCeil => Zig.divCeil s a b
  -- Of floats only (`markExactDivs`).
  | .divExactSafe => stuck

def bitFn (op : BitOp) {w : Nat} (a b : BitVec w) : BitVec w :=
  match op with
  | .and => a &&& b
  | .or => a ||| b
  | .xor => a ^^^ b

/-- A shift of a `w`-bit integer by the count `b`, a natural number. A count at or past the width is
illegal behaviour (`Zig.shiftCountOk`) but for `<<|`, which saturates; Sema's check of it
(`shiftRhsTooBig`) is a separate instruction. -/
def shiftFn (op : ShiftOp) (s : Bool) {w m : Nat} (a : BitVec w) (b : BitVec m) : Result (BitVec w) :=
  match op with
  | .shl => Zig.shlChk a b
  | .shr => Zig.shrChk s a b
  | .shlSat => pure (Zig.shlSat s a b)
  | .shlExact => Zig.shlExact s a b
  | .shrExact => Zig.shrExact s a b

/-- `@clz`, `@ctz`, `@popCount`: a count of the operand's bits, whatever its signedness. -/
def countFn (op : BitCountOp) (m : Nat) {w : Nat} (a : BitVec w) : BitVec m :=
  match op with
  | .clz => Zig.clz m a
  | .ctz => Zig.ctz m a
  | .popcount => Zig.popcount m a

/-- `@byteSwap`, of whole bytes only, and `@bitReverse`. -/
def permuteFn (op : BitPermuteOp) {w : Nat} (a : BitVec w) : Result (BitVec w) :=
  match op with
  | .byteSwap => if w % 8 = 0 then pure (Zig.byteSwap a) else stuck
  | .bitReverse => pure (Zig.bitReverse a)

/-- `@addWithOverflow`, `@subWithOverflow`, `@mulWithOverflow`: the wrapped result and the flag. -/
def overflowFn (op : ArithOp) (s : Bool) {w : Nat} (a b : BitVec w) : BitVec w × BitVec 1 :=
  match op with
  | .add => Zig.addWithOverflow s a b
  | .sub => Zig.subWithOverflow s a b
  | .mul => Zig.mulWithOverflow s a b

def cmpFn (op : CmpOp) (s : Bool) {w : Nat} (a b : BitVec w) : Bool :=
  match op with
  | .lt => Zig.lt s a b
  | .le => Zig.le s a b
  | .gt => Zig.gt s a b
  | .ge => Zig.ge s a b
  | .eq => a == b
  | .ne => a != b

/-- A binary integer operation whose operands and result have the instruction's type. -/
def intBin (f : Func) (env : Env) (ty : TyId) (a b : Val)
    (k : Bool → (w : Nat) → BitVec w → BitVec w → Result (BitVec w)) : Result Value :=
  match intTy? f ty with
  | some (s, w) => do
    let x ← (← operand f env a).asInt w
    let y ← (← operand f env b).asInt w
    let r ← k s w x y
    pure (.int s w r)
  | none => stuck

/-- `k` at a shift count: its bits, a natural number. A negative count (the checker admits a signed one
only as a constant that is not negative) has no meaning. -/
def Value.withCount {α : Type} (k : {m : Nat} → BitVec m → Result α) : Value → Result α
  | .int s _ b => if s && b.msb then stuck else k b
  | _ => stuck

/-- The result bits and the flag of an overflow builtin at `x` and the second operand. `none` is
`@shlWithOverflow`. -/
def overflowBits (op : Option ArithOp) (s : Bool) {w : Nat} (x : BitVec w) (b : Value) :
    Result (BitVec w × BitVec 1) :=
  match op with
  | some op => do pure (overflowFn op s x (← b.asInt w))
  | none => b.withCount (Zig.shlWithOverflow s x)

/-- An overflow builtin on two values: the pair of the result and the flag, a `u1`. -/
def overflowVal (op : Option ArithOp) (s : Bool) (w : Nat) (a b : Value) : Result (Value × Value) := do
  let p ← overflowBits op s (← a.asInt w) b
  pure (.int s w p.1, .int false 1 p.2)

/-- The panic of a safety-panic handler, by its generic name: Zig's default panic handler and the
members of `debug.FullPanic(defaultPanic)`. The same classification as the translator's
`panicErrorFor?` (`docs/generated-code.md` §Panics). Stated as a literal table so that a proof can
evaluate it. -/
def panicTable? : String → Option Zig.Error
  | "debug.defaultPanic" => some .panic
  | "debug.FullPanic((function 'defaultPanic')).integerOverflow" => some .overflow
  | "debug.FullPanic((function 'defaultPanic')).integerOutOfBounds" => some .overflow
  | "debug.FullPanic((function 'defaultPanic')).integerPartOutOfBounds" => some .overflow
  | "debug.FullPanic((function 'defaultPanic')).shlOverflow" => some .overflow
  | "debug.FullPanic((function 'defaultPanic')).shrOverflow" => some .overflow
  | "debug.FullPanic((function 'defaultPanic')).shiftRhsTooBig" => some .overflow
  | "debug.FullPanic((function 'defaultPanic')).castTruncatedData" => some .overflow
  | "debug.FullPanic((function 'defaultPanic')).negativeToUnsigned" => some .overflow
  | "debug.FullPanic((function 'defaultPanic')).outOfBounds" => some .outOfBounds
  | "debug.FullPanic((function 'defaultPanic')).startGreaterThanEnd" => some .outOfBounds
  | "debug.FullPanic((function 'defaultPanic')).divideByZero" => some .divByZero
  | "debug.FullPanic((function 'defaultPanic')).reachedUnreachable" => some .unreachable
  | "debug.FullPanic((function 'defaultPanic')).exactDivisionRemainder" => some .panic
  | "debug.FullPanic((function 'defaultPanic')).unwrapNull" => some .panic
  | "debug.FullPanic((function 'defaultPanic')).unwrapError" => some .panic
  | "debug.FullPanic((function 'defaultPanic')).forLenMismatch" => some .panic
  | "debug.FullPanic((function 'defaultPanic')).invalidEnumValue" => some .panic
  | "debug.FullPanic((function 'defaultPanic')).corruptSwitch" => some .panic
  | "debug.FullPanic((function 'defaultPanic')).call" => some .panic
  | "debug.FullPanic((function 'defaultPanic')).sentinelMismatch" => some .panic
  | "debug.FullPanic((function 'defaultPanic')).copyLenMismatch" => some .panic
  | "debug.FullPanic((function 'defaultPanic')).memcpyLenMismatch" => some .panic
  | "debug.FullPanic((function 'defaultPanic')).memcpyAlias" => some .panic
  | "debug.FullPanic((function 'defaultPanic')).invalidErrorCode" => some .panic
  | "debug.FullPanic((function 'defaultPanic')).castToNull" => some .panic
  | "debug.FullPanic((function 'defaultPanic')).incorrectAlignment" => some .panic
  | "debug.FullPanic((function 'defaultPanic')).sliceCastLenRemainder" => some .panic
  | "debug.FullPanic((function 'defaultPanic')).unexpectedErrorCode" => some .panic
  | "debug.FullPanic((function 'defaultPanic')).loadUninstantiableType" => some .panic
  | "debug.FullPanic((function 'defaultPanic')).inactiveUnionField" => some .panic
  | _ => none

/-- The panic of a call to a safety-panic handler, an instance of a generic member included
(`panicHandler`). -/
def panicOf? (name : String) : Option Zig.Error := panicTable? (panicHandler name)

/-- `struct_field_val`: field `idx` of a struct or tuple value. -/
def Value.field : Nat → Value → Result Value
  | 0, .aggCons v _ => pure v
  | idx + 1, .aggCons _ t => t.field idx
  | _, _ => stuck

/-- `struct_field_val` of field `idx` of the tagged union value `v` of type `t`: the payload if `idx`
is the active field (its tag, field 0); another field is illegal behaviour; an index past the
fields is stuck. -/
def unionField (f : Func) (t : TyId) (idx : Nat) (v : Value) : Result Value := do
  let tag ← v.field 0
  match unionTagVal? f t idx with
  | some k => if k == tag then v.field 1 else throw .illegal
  | none => stuck

/-- `array_elem_val`: item `k` of an array value. An index at or past its items is illegal
behaviour (`Zig.index`, the rule of `Zig.vindex`; Sema's bounds check is a separate
instruction). -/
def Value.item (k : BitVec 64) (v : Value) : Result Value :=
  match v.items? with
  | some vs => Zig.index vs.toArray k
  | none => stuck

/-- The alignment that a cast takes for the pointer type `t` (`ptrAlign?`): the exported one, or that of the target's
functions for a pointer to a function without `align`. The one rule for the operand and the result of every pointer
cast, optional or not, as in the generated code (`FCtx.ptrAlignOf`); `none` where it is not known. -/
def castAlignOf (f : Func) (t : TyId) : Option Nat := ptrAlign? f.types f.layouts f.dialect.arch t

/-- The alignment of a plain pointer or slice type `t`, or of its optional's payload (`ptrOpt`),
and whether it is a slice. -/
def castOf? (f : Func) (t : TyId) : Option (Nat × Bool) :=
  let p := match f.types[t]? with
    | some (.optional c) => if ptrOpt f t then some c else none
    | _ => some t
  p.bind fun c =>
    if f.plainPtr c || f.plainSlice c then (castAlignOf f c).map (·, f.plainSlice c)
    else none

/-- `optCast` from the type `s` to the type `t` has a meaning: `t` is an optional plain pointer or
slice, or a slice, and `s` one of these or a pointer (`castOf?`), of the same kind and not an
optional when `t` is a slice, the result no more aligned than the operand. -/
def optCastOk (f : Func) (t s : TyId) : Bool :=
  match castOf? f s, castOf? f t with
  | some (al, sl), some (b, tl) =>
    (ptrOpt f t || (f.plainSlice t && !ptrOpt f s)) && b ≤ al && sl == tl
  | _, _ => false

/-- The cast of the value `v` of the type `s` to the optional pointer or slice type or the slice
type `t` (`*T → ?*U`, `?*T → ?*U`, `[]T → ?[]U`, `[:0]T → []const T`), as the generated code casts
(the `bitcast` arm of `Air2Lean/Emit.lean`): the operand itself, wrapped when only the result is
an optional. A cast to a stricter alignment checks the address (`Zig.checkAlign`), which reads the
memory: it is outside here, as is one between a pointer and a slice. -/
def optCast (f : Func) (t s : TyId) (v : Value) : Result Value :=
  if optCastOk f t s then
    match v with
    | .ptr _ | .slice _ => pure (if ptrOpt f t then .optSome v else v)
    | .optNone | .optSome (.ptr _) | .optSome (.slice _) => pure v
    | _ => stuck
  else stuck

/-! ## Errors: casts and names

A cast between error sets (`@errorCast`, a coercion) keeps the error; to a set that lacks it,
it is illegal behaviour (`Zig.errorIn`). `@intFromError` and `@errorFromInt` go through the
compilation's error numbering (`Func.errorTable`, `Zig.intFromErrorIn`, `Zig.errorFromIntIn`);
without one they have no meaning. -/

/-- Is every error of the declared set `s` one of the set `t`? -/
def errSubset (f : Func) (s t : TyId) : Bool :=
  match f.types[s]? with
  | some (.errorSet (some names)) => names.all (errIn f t)
  | _ => false

/-- The integer type of an error's code: unsigned, of the compilation's error width. -/
def errInt? (f : Func) (t : TyId) : Option Nat :=
  match intTy? f t with
  | some (false, w) => if w == f.errorSetBits then some w else none
  | _ => none

/-- The kinds of a cast that involves errors, from the type `s` to the type `t` (`errCast`). An error union
into one with more errors is a coercion in memory (`coerces`). -/
inductive ErrCast where
  /-- Between two error sets. -/
  | set
  /-- `@intFromError` and `@errorFromInt`: the code's width and the numbering. -/
  | toInt (w : Nat) (table : Array String)
  | ofInt (w : Nat) (table : Array String)

def errCast? (f : Func) (s t : TyId) : Option ErrCast :=
  match tyOf f s, tyOf f t with
  | .errorSet _, .errorSet _ => some .set
  | .errorSet _, .int .. => match errInt? f t, f.errorTable with
    | some w, some table => some (.toInt w table)
    | _, _ => none
  | .int .., .errorSet _ => match errInt? f s, f.errorTable with
    | some w, some table => some (.ofInt w table)
    | _, _ => none
  | _, _ => none

/-- The cast `c` of the value `v` of the type `s` to the type `t`. -/
def errCast (f : Func) (c : ErrCast) (s t : TyId) (v : Value) : Result Value :=
  match c, v with
  | .set, .errName n => if errSubset f s t || errIn f t n then pure v else throw .illegal
  | .toInt w table, .errName n => do pure (.int false w (← Zig.intFromErrorIn w table n))
  | .ofInt w table, v => do
    let n ← Zig.errorFromIntIn table (← v.asInt w)
    if errIn f t n then pure (.errName n) else throw .illegal
  | _, _ => stuck

/-- The slice that names `name`, whose bytes are the block `b` (`withGlobals`): the name's length without
its sentinel. -/
def nameSlice (b : Nat) (name : String) : Zig.Slice := ⟨⟨some b, 0⟩, BitVec.ofNat 64 name.utf8ByteSize⟩

/-- The type `t` holds a name: a plain slice of a target whose pointer width the model has. -/
def nameTy (f : Func) (t : TyId) : Bool := f.plainSlice t && (ptrWidth? f).isSome

/-- The name of the field with the tag `x` among `fields`, whose names are the blocks from `first` on.
A tag without a name (of an enum that is not exhaustive) is illegal behaviour, which with safety the
AIR checks before (`is_named_enum_value`). -/
def tagNameIn {w : Nat} : Nat → List (String × Int) → BitVec w → Result Value
  | _, [], _ => throw .illegal
  | first, (name, n) :: fields, x =>
    if litBV w n == x then pure (.slice (nameSlice first name)) else tagNameIn (first + 1) fields x

/-- The name of the error `e` among `errors`, each with its block. An error that no error set of the
program names (it comes from outside it) has a name that the export does not give: `.unspecified`. -/
def errorNameIn : List (String × Nat) → String → Result Value
  | [], _ => throw .unspecified
  | (name, b) :: errors, e =>
    if e = name then pure (.slice (nameSlice b name)) else errorNameIn errors e

/-- `@tagName` of the tag `v` of the enum type `s`, from the enum's name blocks. -/
def tagNameOf (f : Func) (t s : TyId) (v : Value) : Result Value :=
  match tyOf f s, enumTag? f s with
  | .enum enum _ _ fields, some (_, w) => match f.nameBlocks.tags.find? (·.1 == enum), nameTy f t with
    | some (_, first), true => do tagNameIn first fields.toList (← v.asInt w)
    | _, _ => stuck
  | _, _ => stuck

/-- `@errorName` of the error `v`, from the program's error name blocks (none: no meaning). -/
def errorNameOf (f : Func) (t : TyId) (v : Value) : Result Value :=
  match v, nameTy f t && !f.nameBlocks.errors.isEmpty with
  | .errName e, true => errorNameIn f.nameBlocks.errors.toList e
  | _, _ => stuck

/-! ## Vectors

A vector `@Vector(n, T)` is the list of its `n` lanes, lane 0 first, as an aggregate is
(`Value.ofList`); its AIR type (`Env`) tells it from an array. An operation that acts lane by lane
(`laneOf?`: arithmetic, division, `@min`/`@max`, bit and boolean operations, comparisons, casts)
is the scalar operation on each lane, lane 0 first (`evalLanes`, after `evalPure`); `splat`,
`select`, `@reduce`, `@shuffle` and `array_to_vector` have arms of their own there, a `bitcast`
between an array and a vector is `evalPure`'s (`laneCast`), and an item of a vector is
`array_elem_val`'s. -/

/-- The length and lane type of a vector type of `vecLane` lanes; `none` for every other type. -/
def vecTy? (f : Func) (t : TyId) : Option (Nat × TyId) :=
  match tyOf f t with
  | .vector n c => if vecLane f c then some (n, c) else none
  | _ => none

/-- The `n` lanes of a vector (the parts of an aggregate of `n` parts). -/
def Value.lanes (n : Nat) (v : Value) : Result (List Value) :=
  match v.items? with
  | some vs => if vs.length = n then pure vs else stuck
  | none => stuck

/-- The lanes of the vector operand `v`, as many as its type has. -/
def vecOperand (f : Func) (env : Env) (v : Val) : Result (List Value) :=
  match (operandTy env v).bind (vecTy? f) with
  | some (n, _) => do (← operand f env v).lanes n
  | none => stuck

/-- `@min`/`@max` of floats: a NaN gives way to the number; of `+0` and `-0`, or of a signaling NaN
and a number, `.unspecified`. -/
def floatMinMax (isMax : Bool) {fmt : FloatFmt} (a b : Zig.Float fmt) : Result (Zig.Float fmt) :=
  if isMax then Zig.Float.maxChk a b else Zig.Float.minChk a b

/-- One step of `@reduce`. Over integer lanes `.Add` and `.Mul` wrap (Zig's `@reduce` of integers),
`.Min` and `.Max` go by the lanes' signedness; `bool` lanes take only `.And`, `.Or` and `.Xor`; float
lanes only `.Add`, `.Mul` (`floatArith`: each step rounds), `.Min` and `.Max` (`floatMinMax`). A
flagged reduction (`reduce_optimized`, MTH-09) is no `Op.reduce`: the translator makes it a flagged
region (`FastMath.lean`). -/
def reduceStep (f : Func) (op : ReduceOp) : Value → Value → Result Value
  | .int s w x, .int _ w' y =>
    if h : w' = w then
      let y := y.cast h
      pure (.int s w (match op with
        | .and => x &&& y
        | .or => x ||| y
        | .xor => x ^^^ y
        | .min => Zig.min s x y
        | .max => Zig.max s x y
        | .add => Zig.addWrap x y
        | .mul => Zig.mulWrap x y))
    else stuck
  | .bool x, .bool y => match op with
    | .and => pure (.bool (x && y))
    | .or => pure (.bool (x || y))
    | .xor => pure (.bool (x ^^ y))
    | _ => stuck
  | .float fmt x, y => do
    let y ← y.asFloat fmt
    match op with
    | .add => pure (.float fmt (← floatArith f .add x y))
    | .mul => pure (.float fmt (← floatArith f .mul x y))
    | .min => pure (.float fmt (← floatMinMax false x y))
    | .max => pure (.float fmt (← floatMinMax true x y))
    | _ => stuck
  | _, _ => stuck

/-- `@select`: lane `k` of `a` where lane `k` of the predicate `p` is true, of `b` elsewhere. -/
def selectOf (n : Nat) (p a b : Value) : Result Value := do
  let ps ← p.lanes n
  let xs ← a.lanes n
  let ys ← b.lanes n
  pure (.ofList (← (ps.zip (xs.zip ys)).mapM fun (q, x, y) => do pure (if ← q.asBool then x else y)))

/-- `@reduce`: the lanes folded from lane 0 on (langref §`@reduce`: a float `.Add` or `.Mul` is
sequential), after the check of all soft-float lanes (`softF80`). No Zig vector has no lanes. -/
def reduceLanes (f : Func) (op : ReduceOp) : List Value → Result Value
  | [] => stuck
  | x :: xs => softF80 f (x :: xs) (xs.foldlM (reduceStep f op) x)

/-- One lane of a `@shuffle`: lane `k` of `a` (`xs`) or of `b` (`ys`), or a comptime value. An
`undefined` lane has no value here (stuck). -/
def shuffleLane (f : Func) (env : Env) (xs ys : List Value) : ShuffleLane → Result Value
  | .a k => match xs[k]? with
    | some v => pure v
    | none => stuck
  | .b k => match ys[k]? with
    | some v => pure v
    | none => stuck
  | .undef => stuck
  | .value v => operand f env v

/-- The operand that a `@shuffle` mask's lane reads: a comptime value's. -/
def laneVals : ShuffleLane → List Val
  | .value v => [v]
  | _ => []

/-- `@splat` to the type `t`: `n` copies of `v` for a vector or an array, then an array's sentinel
(`arraySentinel?`; one the export does not give has no value). -/
def splatOf (f : Func) (t : TyId) (v : Value) : Result Value :=
  match tyOf f t with
  | .vector n c => if vecLane f c then pure (.ofList (List.replicate n v)) else stuck
  | .array n _ false => pure (.ofList (List.replicate n v))
  | .array n _ true => match arraySentinel? f.types f.layouts t with
    | some (some s) => do pure (.ofList (List.replicate n v ++ [← constAgg f.noBody s]))
    | _ => stuck
  | _ => stuck

/-- The items of an array value as the lanes of a vector of the same length and item type (Zig
0.17.1's `array_to_vector`, 0.16.0's `bitcast` of `[n]T` to `@Vector(n, T)`) or back (a
`bitcast`): `src` and `dst` are the two types. A sentinel of the array is no lane. -/
def laneCast (f : Func) (src dst : TyId) (v : Value) : Result Value :=
  match tyOf f src, tyOf f dst with
  | .array m c sentinel, .vector n c' =>
    if m = n ∧ c = c' ∧ vecLane f c then do pure (.ofList ((← v.lanes (m + if sentinel then 1 else 0)).take n))
    else stuck
  | .vector n c, .array m c' false =>
    if m = n ∧ c = c' ∧ vecLane f c then do pure (.ofList (← v.lanes n)) else stuck
  | _, _ => stuck

/-- Does `laneCast` cast `src` to `dst` (an array and a vector of the same length and item type)? -/
def laneCastTys (f : Func) (src dst : TyId) : Bool :=
  match tyOf f src, tyOf f dst with
  | .array m c _, .vector n c' => m == n && c == c' && vecLane f c
  | .vector n c, .array m c' false => m == n && c == c' && vecLane f c
  | _, _ => false

/-! ## Coercions in memory

Sema coerces an error union, an array, a tuple or an optional into a type of the same representation (with a
larger error set, or a pointer with fewer rights), at any depth: `return f();` into a larger error set. Up to
Zig 0.16 the AIR writes it as a `bitcast`. The value is the operand's (Sema's `coerceInMemoryAllowed`; the
translator's rule is `inMemoryCoercion?` in `Air2Lean/Air/Op.lean`). -/

/-- Is every value of the type `s`, unchanged, a value of the type `t`? The fuel bounds the nesting. -/
def coercesIn (f : Func) : Nat → TyId → TyId → Bool
  | 0, _, _ => false
  | n + 1, s, t =>
    sameTyUpToIds f.types f.layouts s t ||
    match f.layouts[s]?, f.layouts[t]? with
    | some ls, some lt => { ls with ptrAlign := lt.ptrAlign } == lt &&
      match f.types[s]?, f.types[t]? with
      | some (.errorSet _), some (.errorSet _) => errSubset f s t
      | some (.errorUnion es p), some (.errorUnion et q) => coercesIn f n es et && coercesIn f n p q
      | some (.optional c), some (.optional d) => coercesIn f n c d
      | some (.array k c false), some (.array m d false) => k == m && coercesIn f n c d
      | some (.tuple cs), some (.tuple ds) =>
        cs.size == ds.size && (cs.toList.zip ds.toList).all fun (c, d) => coercesIn f n c d
      | some (.ptr k ro c), some (.ptr k' ro' d) =>
        k == k' && (ro' || !ro) && sameTyUpToIds f.types f.layouts c d &&
          match ls.ptrAlign, lt.ptrAlign with
          | some a, some b => b ≤ a
          | _, _ => false
      | _, _ => false
    | _, _ => false

/-- Does a `bitcast` from the type `s` to the type `t` keep its operand as a coercion in memory: from an
error union, an array, a tuple, an optional that is no pointer or a pointer to bits of a packed struct
(`bitPtr?`), between types whose representation is decided (`decidedValueTy`)? A cast of another pointer, an
optional pointer or an error set has its own rule. -/
def coerces (f : Func) (s t : TyId) : Bool :=
  (match f.types[s]? with
    | some (.errorUnion ..) | some (.array ..) | some (.tuple _) => true
    | some (.optional c) => !(f.types[c]? matches some (.ptr ..))
    | some (.ptr ..) => (f.layouts[s]?).any fun l => l.hostSize != 0 && !l.isLanePtr && l.vectorIndexExported
    | _ => false) &&
  (s != t && decidedValueTy f.types f.layouts s && decidedValueTy f.types f.layouts t &&
    coercesIn f.noBody (f.types.size + 1) s t)

/-! ## Representation casts

Up to Zig 0.16 a `@bitCast` with an array, a vector, an `extern` struct or an `extern` union on a side
reinterprets the value's bytes in memory: `Zig.reprCast` at the memory dictionaries of the two types, as the
generated code makes it (`docs/aggregate-casts.md`). A byte that the source leaves undefined (padding, a
NaN's) and that the result needs is `.unspecified`. Zig 0.14.1 and 0.15.2 also take an array of any items. Two
kinds of item are not decoded as a load of them is (`reprEncOf`):

* an optional's flag byte other than 0 or 1 is `.unspecified` (`Zig.Enc.optionRepr`): any bits can be there;
* an error is its code in the compilation's numbering (`Func.errorTable`, `Zig.errorCodeEnc` and its siblings),
  as its symbolic bytes have no integer.

A type that holds a pointer has no dictionary: the checker rejects such a cast. -/

/-- How the errors of the set `s` are stored in a representation cast: the width of the error integer, the
compilation's numbering and the declared errors. None without the numbering, or for an error integer with
padding bits. -/
def reprErr? (f : Func) (s : TyId) : Option (Nat × Array String × Option Zig.ErrorDomain) :=
  match f.errorTable, errCodes? f s with
  | some names, some (b, d) => if b == 8 * Zig.intSize b then some (b, names, d) else none
  | _, _ => none

def errNameOf? : Value → Option Zig.ErrName
  | .errName n => some n
  | _ => none

/-- An error of a set in a representation cast, at the target's byte order. -/
@[instance_reducible] def reprErrEnc (o : Zig.ByteOrder) (b : Nat) (names : Array String)
    (d : Option Zig.ErrorDomain) : Zig.Enc Value :=
  encVia (Zig.errorCodeEnc b names d o) .errName errNameOf?

/-- An optional error in a representation cast. -/
@[instance_reducible] def reprOptErrEnc (o : Zig.ByteOrder) (b : Nat) (names : Array String)
    (d : Option Zig.ErrorDomain) : Zig.Enc Value :=
  encVia (Zig.optionalErrorCodeEnc b names d o) (Value.ofOpt .errName) (optProj errNameOf?)

/-- An error union over the payload dictionary `e` in a representation cast. -/
@[instance_reducible] def reprErrUnionEnc (o : Zig.ByteOrder) (b : Nat) (names : Array String)
    (d : Option Zig.ErrorDomain) (e : Zig.Enc Value) : Zig.Enc Value :=
  encVia (Zig.errorUnionCodeEnc b names d e o)
    (fun | .ok v => .errOk v | .error n => .errErr n) fun
    | .errOk v => some (.ok v)
    | .errErr n => some (.error n)
    | _ => none

/-- An optional that is no pointer and no error in a representation cast. -/
@[instance_reducible] def reprOptEnc (e : Zig.Enc Value) : Zig.Enc Value :=
  encVia (Zig.Enc.optionRepr e) (Value.ofOpt id) (optProj some)

/-- The dictionary of the type `t` in a representation cast. A type with a guaranteed layout has its memory
dictionary (`encOf`), and so has everything in an `extern` struct or union; the other containers take this
dictionary for their parts. None for a type with a pointer among these parts. The fuel bounds the nesting. -/
def reprEncOf (f : Func) : Nat → TyId → Option (Zig.Enc Value)
  | 0, _ => none
  | n + 1, t =>
    match f.types[t]? with
    | some (.ptr ..) => none
    | some (.errorSet _) => (reprErr? f t).map fun (b, names, d) => reprErrEnc (byteOrder f) b names d
    | some (.optional c) =>
      match f.types[c]? with
      | some (.ptr ..) => none
      | some (.errorSet _) =>
        if layoutOf f t == layoutOf f c then
          (reprErr? f c).map fun (b, names, d) => reprOptErrEnc (byteOrder f) b names d
        else none
      | _ => (reprEncOf f n c).map reprOptEnc
    | some (.errorUnion s p) =>
      match reprErr? f s, reprEncOf f n p with
      | some (b, names, d), some e =>
        if layoutOf f t == some ((reprErrUnionEnc (byteOrder f) b names d e).size,
            (reprErrUnionEnc (byteOrder f) b names d e).align)
        then some (reprErrUnionEnc (byteOrder f) b names d e) else none
      | _, _ => none
    | some (.array len c sentinel) => (reprEncOf f n c).map (arrayEnc (len + if sentinel then 1 else 0))
    | some (.struct _ layout fields) =>
      if layout == "auto" then
        structEncOf f.layouts[t]? fields.size (fields.toList.mapM fun ft => reprEncOf f n ft.2)
      else if sliceFree f (n + 1) t then encOf f (n + 1) t else none
    | some (.tuple fields) =>
      structEncOf f.layouts[t]? fields.size (fields.toList.mapM fun ft => reprEncOf f n ft)
    | some (.union _ _ (some tag) fields) =>
      if unionTy f t then
        unionEncOf (reprEncOf f n tag) (unionOffsets? f t) (layoutOf f t)
          ((unionParts f fields).mapM fun ((_, ft), k) =>
            (unionTagVal? f t k).bind fun tv => (reprEncOf f n ft).map fun e => (tv, e))
      else none
    | _ => if sliceFree f (n + 1) t then encOf f (n + 1) t else none

/-- The dictionary of `t` in a representation cast, at a profile that has dictionaries (`hasDicts`). -/
def reprEnc? (f : Func) (t : TyId) : Option (Zig.Enc Value) :=
  if hasDicts f then reprEncOf f.noBody (f.types.size + 1) t else none

/-- A type whose `@bitCast` up to Zig 0.16 reinterprets its bytes: an array, a vector, an `extern` struct or
an `extern` union. -/
def reprSide (f : Func) (t : TyId) : Bool :=
  match f.types[t]? with
  | some (.array ..) | some (.vector ..) => true
  | some (.struct _ layout _) | some (.union _ layout none _) => layout == "extern"
  | _ => false

/-- Is the `bitcast` from the type `s` to the type `t` a representation cast? One between an array and the
vector of its items is not: its lanes are the items (`laneCast`). -/
def reprApplies (f : Func) (s t : TyId) : Bool :=
  (reprSide f s || reprSide f t) && (!logicalCast f && s != t && !laneCastTys f s t)

/-- The representation cast of the value `v` of the type `s` to the type `t`. -/
def reprCast (f : Func) (s t : TyId) (v : Value) : Result Value :=
  match reprEnc? f s, reprEnc? f t with
  | some e₁, some e₂ =>
    if valOkIn f.noBody (f.types.size + 1) s v then @Zig.reprCast Value Value e₁ e₂ v else stuck
  | _, _ => stuck

/-- A `usize` operand (an index, a length), as a `u64` on every target: a 32-bit one's is widened. -/
def indexOperand (f : Func) (env : Env) (v : Val) : Result (BitVec 64) := do
  let x ← operand f env v
  if f.dialect.ptrBytes == 4 then do pure ((← x.asInt 32).setWidth 64) else x.asInt 64

/-! ### Reading and making values carried as bytes -/

/-- What an instruction reads of a carried value. -/
inductive CarriedPart where
  /-- `is_non_null`, or `is_null` (`neg`). -/
  | isSome (neg : Bool)
  | optPayload
  /-- `is_err`, or `is_non_err` (`neg`). -/
  | isErr (neg : Bool)
  | errPayload
  | errCode
  | tag
  | field (idx : Nat)
  | item (k : Result (BitVec 64))

/-- The part `p` of the operand `a` of the type `ot`, which is a carried one, for an instruction of the type `rt`
(`Emit.lean`'s `rawPart`). -/
def carriedPart (f : Func) (rt : TyId) (ot : Option TyId) (a : Result Value) (p : CarriedPart) : Result Value :=
  match ot.bind (carriedTy? f) with
  | none => stuck
  | some t => do
    let v ← opened f.noBody t (← a)
    match p with
    | .isSome neg => do pure (.bool ((← v.optIsSome (ptrOpt f t)) != neg))
    | .optPayload => do partVal f rt (← v.optGet)
    | .isErr neg => do pure (.bool ((← v.errIsErr) != neg))
    | .errPayload => do partVal f rt (← v.errGet)
    | .errCode => v.errGetErr
    | .tag => if unionTy f t then v.field 0 else stuck
    | .field idx =>
      if unionTy f t then do partVal f rt (← unionField f t idx v)
      else if untaggedUnion f t then
        -- The field's bytes are the union's first ones.
        match (carriedTy? f rt).bind (itemEnc? f), v with
        | some e, .bytes bs => pure (.bytes (bs.extract 0 e.size))
        | _, v => rawFieldVal f t idx v
      else do partVal f rt (← v.field idx)
    | .item k => do partVal f rt (← v.item (← k))

/-- The exact bytes of a NaN constant of the type `t`: its bits, all of them determined, at the order, alignment cap
and words of the type's layout. -/
def nanBytes (f : Func) (t : TyId) (fmt : Zig.FloatFmt) (bits : Nat) : Array Zig.Byte :=
  let l := f.layouts[t]?.getD {}
  (Zig.wordsEncOf (byteOrder f) fmt.width (capBelow l.alignCap (Zig.intAlign fmt.width)) l.floatWords).encode
    (BitVec.ofNat fmt.width bits)

/-- An operand of an instruction that makes a carried value: an `undefined` constant is undefined bytes, none for
a type without a size. `exact`: a NaN constant is its bits, as in `constBytes`. -/
def carriedOperand (f : Func) (env : Env) (exact : Bool) (v : Val) : Result Value :=
  match v with
  | .undef t => pure (.bytes (Array.replicate (((layoutOf f t).map (·.1)).getD 0) .undef))
  | .float t bits => match floatTy? f t, itemEnc? f t with
    | some fmt, some _ =>
      if exact && (Zig.Float.ofBits (BitVec.ofNat fmt.width bits) : Zig.Float fmt).isNaN then
        pure (.bytes (nanBytes f t fmt bits))
      else operand f env v
    | _, _ => operand f env v
  | v => operand f env v

/-- What an instruction makes a carried value of. -/
inductive CarriedMade where
  | optional
  | errUnion
  | union (idx : Nat)
  | aggregate

/-- The types of the fields of the struct or tuple type `t`. `none` for another type, and for a `packed` struct, whose
fields have no bytes of their own. -/
def partTys? (f : Func) (t : TyId) : Option (List TyId) :=
  match f.types[t]? with
  | some (.struct _ layout fields) => if layout == "packed" then none else some (fields.toList.map (·.2))
  | some (.tuple fields) => some fields.toList
  | _ => none

/-- The types of the parts of a value of the type `t` that `aggregate_init` makes: the fields of a struct or tuple
(`partTys?`), the items of an array without its sentinel (`initCount?` says whether that has a value). -/
def aggTys? (f : Func) (t : TyId) : Option (List TyId) :=
  match f.types[t]? with
  | some (.array len c _) => some (List.replicate len c)
  | _ => partTys? f t

/-- Is `v` a part of the type `t` for a value carried as bytes: the bytes of one, or a value of the type? -/
def partOk (f : Func) (t : TyId) (v : Value) : Bool :=
  match v with
  | .bytes _ => true
  | v => sliceFree f.noBody (f.types.size + 1) t && valOkIn f.noBody (f.types.size + 1) t v

/-- The value of the carried type `rt` made of the operands `vs`: their bytes in its place. An optional pointer has
the bytes of its payload. An `extern` union is its field's bytes and undefined ones after them; a pointer among them
is stuck, unless the field is a value (`rawInit`). -/
def carriedMade (f : Func) (rt : TyId) (m : CarriedMade) (vs : Result (List Value)) : Result Value :=
  match carriedTy? f rt with
  | none => stuck
  | some t => do
    let made (v : Value) : Result Value := match shell? f.noBody t with
      | some s => pure (.bytes (s.encode v))
      | none => stuck
    match m, ← vs, f.types[t]? with
    | .optional, [v], some (.optional c) =>
      if !(optTy f t && partOk f c v) then stuck
      else if ptrOpt f t then match v, itemEnc? f t with
        | .bytes bs, _ => pure (.bytes bs)
        | v, some e => pure (.bytes (e.encode (.optSome v)))
        | _, none => stuck
      else made (.optSome v)
    | .errUnion, [v], some (.errorUnion _ c) => if partOk f c v then made (.errOk v) else stuck
    | .union idx, [v], some (.union _ layout _ fields) => match fields[idx]?, unionTagVal? f t idx with
      | some (_, ft), some tag => if unionTy f t && partOk f ft v then made (.ofList [tag, v]) else stuck
      | some (_, ft), none => match v, layoutOf f t with
        | .bytes bs, some (size, _) =>
          if layout != "extern" || !untaggedUnion f t then stuck
          else if valOkIn f.noBody (f.types.size + 1) ft v then rawInit f t idx v
          else if bs.any (·.isPtrFrag) then stuck else pure (.bytes (Zig.Raw.ofArray size bs).toArray)
        | _, _ => if layout == "extern" then rawInit f t idx v else stuck
      | none, _ => stuck
    | .aggregate, vs, _ =>
      -- `initCount?`: as many operands as parts, and the sentinel of an array has a value.
      if initCount? f t == some vs.length &&
          (aggTys? f t).any (fun ts => (ts.zip vs).all fun (c, v) => partOk f c v) then
        made (.ofList (vs ++ (sentinelValue? f t).toList))
      else stuck
    | _, _, _ => stuck

/-- The value of one straight-line instruction (no control flow, memory or calls). The last case of an arm that reads
or makes a part is a value carried as bytes (`carriedPart`, `carriedMade`). -/
def evalPure (f : Func) (env : Env) (i : Inst) : Result Value :=
  match i.op with
  | .arith op mode a b => match floatTy? f i.ty with
    -- A float operation has no overflow mode: it rounds.
    | some fmt => floatBin f env fmt a b (floatArith f op)
    | none => intBin f env i.ty a b fun s _ x y => arithFn op mode s x y
  | .div op a b => match floatTy? f i.ty with
    | some fmt => floatBin f env fmt a b (floatDivFn f op)
    | none => intBin f env i.ty a b fun s _ x y => divFn op s x y
  | .minMax isMax a b => match floatTy? f i.ty with
    | some fmt => floatBin f env fmt a b (floatMinMax isMax)
    | none => intBin f env i.ty a b fun s _ x y =>
      pure (if isMax then Zig.max s x y else Zig.min s x y)
  | .divFloat a b => match floatTy? f i.ty with
    | some fmt => floatBin f env fmt a b (floatDivide f)
    | none => stuck
  | .mulAdd a b c => match floatTy? f i.ty with
    | some fmt => do
      let va ← operand f env a
      let vb ← operand f env b
      let vc ← operand f env c
      let x ← va.asFloat fmt
      let y ← vb.asFloat fmt
      let z ← vc.asFloat fmt
      pure (.float fmt (← softF80 f [va, vb, vc] (floatMulAdd f x y z)))
    | none => stuck
  -- The sign-bit operations: defined on every encoding, NaN included.
  | .neg a => match floatTy? f i.ty with
    | some fmt => do pure (.float fmt (Zig.Float.neg (← (← operand f env a).asFloat fmt)))
    | none => stuck
  | .abs a => match floatTy? f i.ty with
    | some fmt => do pure (.float fmt (Zig.Float.abs (← (← operand f env a).asFloat fmt)))
    -- `@abs` of an integer: by the operand's signedness, to the unsigned integer of its width.
    | none => match (operandTy env a).bind (intTy? f), intTy? f i.ty with
      | some (s, _), some (s', w) => do pure (.int s' w (Zig.absInt s (← (← operand f env a).asInt w)))
      | _, _ => stuck
  | .sqrt a => match floatTy? f i.ty with
    | some fmt => floatUn f env fmt a (floatSqrt f)
    | none => stuck
  | .floatRound op a => match floatTy? f i.ty with
    | some fmt => floatUn f env fmt a (floatRoundFn f op)
    | none => stuck
  -- `@floatCast`: to the result's format, from any format.
  | .floatConv a => match floatTy? f i.ty with
    | some fmt₂ => do
      match ← operand f env a with
      | v@(.float _ x) => pure (.float fmt₂ (← softF80 f [v]
          (floatConv f fmt₂ x)))
      | _ => stuck
    | none => stuck
  -- `@floatFromInt`: rounded to nearest, by the integer's signedness.
  | .floatFromInt a => match floatTy? f i.ty with
    | some fmt => do
      match ← operand f env a with
      | .int s _ x => pure (.float fmt (Zig.Float.ofInt fmt s x))
      | _ => stuck
    | none => stuck
  -- `@intFromFloat`: truncated; out of the result's range a panic when `safe`, else illegal.
  | .intFromFloat safe a => match intTy? f i.ty with
    | some (s, n) => do
      match ← operand f env a with
      | v@(.float _ x) => pure (.int s n (← softF80 f [v] (Zig.Float.toInt s n safe x)))
      | _ => stuck
    | none => stuck
  | .bit op a b => match tyOf f i.ty with
    | .bool => do
      let x ← (← operand f env a).asBool
      let y ← (← operand f env b).asBool
      pure (.bool (match op with | .and => x && y | .or => x || y | .xor => x ^^ y))
    | _ => intBin f env i.ty a b fun _ _ x y => pure (bitFn op x y)
  | .not a => match tyOf f i.ty with
    | .bool => do pure (.bool (!(← (← operand f env a).asBool)))
    | .int s w => do pure (.int s w (~~~(← (← operand f env a).asInt w)))
    | _ => stuck
  -- Shifts, bit counts and bit permutations of integers.
  | .shift op a b => match intTy? f i.ty with
    | some (s, w) => do
      let x ← (← operand f env a).asInt w
      pure (.int s w (← (← operand f env b).withCount (shiftFn op s x)))
    | none => stuck
  | .countBits op a => match (operandTy env a).bind (intTy? f), intTy? f i.ty with
    | some (_, w), some (s, m) => do pure (.int s m (countFn op m (← (← operand f env a).asInt w)))
    | _, _ => stuck
  | .permuteBits op a => match intTy? f i.ty with
    | some (s, w) => do pure (.int s w (← permuteFn op (← (← operand f env a).asInt w)))
    | none => stuck
  -- An integer or enum comparison: at its first operand's static type (`cmpTy?`), else by value.
  | .cmp op a b => match (operandTy env a).bind (cmpTy? f) with
    | some (s, w) => do
      let x ← (← operand f env a).asInt w
      let y ← (← operand f env b).asInt w
      pure (.bool (cmpFn op s x y))
    | none => do
    match ← operand f env a with
    | .bool x => match op with
      | .eq => do pure (.bool (x == (← (← operand f env b).asBool)))
      | .ne => do pure (.bool (x != (← (← operand f env b).asBool)))
      | _ => stuck
    -- A NaN is unordered: every comparison with one is false, but `!=` true.
    | va@(.float fmt x) => do
      let vb ← operand f env b
      let y ← vb.asFloat fmt
      pure (.bool (← softF80 f [va, vb] (pure (floatCmp op x y))))
    -- A packed struct or packed union: its bits (`packedEq`). An error or an optional: `plainEq`.
    | x => match (operandTy env a).bind (packedVal? f), op with
      | some d, .eq => do pure (.bool (← packedEq d x (← operand f env b)))
      | some d, .ne => do pure (.bool (!(← packedEq d x (← operand f env b))))
      | none, .eq => do pure (.bool (← plainEq x (← operand f env b)))
      | none, .ne => do pure (.bool (!(← plainEq x (← operand f env b))))
      | _, _ => stuck
  | .boolAnd a b => do
    let x ← (← operand f env a).asBool
    let y ← (← operand f env b).asBool
    pure (.bool (x && y))
  | .boolOr a b => do
    let x ← (← operand f env a).asBool
    let y ← (← operand f env b).asBool
    pure (.bool (x || y))
  | .intCast safe a => match intTy? f i.ty with
    | some (s₂, m) => do
      match ← operand f env a with
      | .int s₁ _ x => pure (.int s₂ m (← Zig.intCast s₁ s₂ m x safe))
      | _ => stuck
    -- `@enumFromInt`: the integer's value (an enum source is its tag) as a tag of the result.
    | none => do
      match ← operand f env a with
      | .int s₁ _ x => enumCast f i.ty safe (Zig.val s₁ x)
      | _ => stuck
  | .trunc a => match intTy? f i.ty with
    | some (s₂, m) => do
      match ← operand f env a with
      | .int _ _ x => pure (.int s₂ m (Zig.trunc m x))
      | _ => stuck
    | none => stuck
  -- Optionals (`?T`, and optionals of plain pointers and slices) and error unions.
  | .isNonNull a => if optTy f ((operandTy env a).getD 0) then do
      pure (.bool (← (← operand f env a).optIsSome (ptrOpt f ((operandTy env a).getD 0))))
      else carriedPart f i.ty (operandTy env a) (operand f env a) (.isSome false)
  | .isNull a => if optTy f ((operandTy env a).getD 0) then do
      pure (.bool (!(← (← operand f env a).optIsSome (ptrOpt f ((operandTy env a).getD 0)))))
      else carriedPart f i.ty (operandTy env a) (operand f env a) (.isSome true)
  | .optPayload a => if optTy f ((operandTy env a).getD 0) then do
      (← operand f env a).optGet else carriedPart f i.ty (operandTy env a) (operand f env a) .optPayload
  | .wrapOptional a => if optTy f i.ty then do pure (.optSome (← operand f env a))
      else carriedMade f i.ty .optional ([a].mapM (carriedOperand f env false))
  | .isErr a => if isErrorUnion f ((operandTy env a).getD 0) then do
      pure (.bool (← (← operand f env a).errIsErr))
      else carriedPart f i.ty (operandTy env a) (operand f env a) (.isErr false)
  | .isNonErr a => if isErrorUnion f ((operandTy env a).getD 0) then do
      pure (.bool (!(← (← operand f env a).errIsErr)))
      else carriedPart f i.ty (operandTy env a) (operand f env a) (.isErr true)
  | .errPayload a => if isErrorUnion f ((operandTy env a).getD 0) then do
      (← operand f env a).errGet else carriedPart f i.ty (operandTy env a) (operand f env a) .errPayload
  | .errCode a => if isErrorUnion f ((operandTy env a).getD 0) then do
      (← operand f env a).errGetErr else carriedPart f i.ty (operandTy env a) (operand f env a) .errCode
  | .wrapErrPayload a => if isErrorUnion f i.ty then do pure (.errOk (← operand f env a))
      else carriedMade f i.ty .errUnion ([a].mapM (carriedOperand f env false))
  | .wrapErr a => if isErrorUnion f i.ty then do (← operand f env a).errWrap else stuck
  -- `@bitCast` between integers, `bool`, enums and floats of one width: the same bits, read with the
  -- result's signedness (an enum result checks its tag, `enumCast`; a float source has no bits
  -- when it is a NaN, `Value.bitsOf`); any other `bitcast` of a value is outside the fragment (a
  -- pointer `bitcast` is `evalMem`'s).
  -- A packed struct or union, or in Zig 0.17 an array or vector, on a side: its bits
  -- (`packedBitCast`; to an enum, its checked tag, `enumCast`). A cast of
  -- an instruction to an optional pointer or slice or a slice (`optCast`), or between an array and
  -- the vector of its items (`laneCast`). A cast of an error set or error union (`errCast`).
  -- First a coercion in memory (`coerces`), then a cast of the bytes up to Zig 0.16 (`reprCast`).
  | .bitcast safe a =>
    if coerces f ((operandTy env a).getD 0) i.ty then operand f env a
    else if reprApplies f ((operandTy env a).getD 0) i.ty then do
      reprCast f ((operandTy env a).getD 0) i.ty (← operand f env a)
    else match errCast? f ((operandTy env a).getD 0) i.ty with
    | some c => do errCast f c ((operandTy env a).getD 0) i.ty (← operand f env a)
    | none => match packedCast? f ((operandTy env a).getD 0) i.ty with
    | some (d₁, d₂) => match enumTag? f i.ty with
      | some (s, _) => do enumCast f i.ty safe (Zig.val s (← packedBits? d₁ (← operand f env a)))
      | none => do packedBitCast d₁ d₂ (← operand f env a)
    | none => match intTy? f i.ty, enumTag? f i.ty with
      | some (s, w), _ => do pure (.int s w (← (← operand f env a).bitsOf w))
      | none, some (s, w) => do enumCast f i.ty safe (Zig.val s (← (← operand f env a).asInt w))
      | none, none => match floatTy? f i.ty with
        | some fmt => do pure (.float fmt (Zig.Float.ofBits (← (← operand f env a).asInt fmt.width)))
        | none =>
          if isBool f i.ty then do pure (.bool ((← (← operand f env a).asInt 1) == 1#1))
          else if a.constTy?.isNone then do
            let v ← operand f env a
            if ptrOpt f i.ty || f.plainSlice i.ty then optCast f i.ty ((operandTy env a).getD 0) v
            else laneCast f ((operandTy env a).getD 0) i.ty v
          else stuck
  -- `is_named_enum_value`: does the tag have a name?
  | .isNamedEnum a => match tyOf f ((operandTy env a).getD 0), enumTag? f ((operandTy env a).getD 0) with
    | .enum _ _ _ fields, some (_, w) => do
      let v ← operand f env a
      let _ ← v.asInt w
      pure (.bool (v.named fields))
    | _, _ => stuck
  -- `cmp_lt(e)_errors_len`: is the code at most the number of the compilation's errors, the last code?
  | .errorsLenLe a => match errInt? f ((operandTy env a).getD 0), f.errorTable with
    | some w, some table => do pure (.bool (decide ((← (← operand f env a).asInt w).toNat ≤ table.size)))
    | _, _ => stuck
  -- Aggregates as values: structs (a `packed` one with a dictionary, `packedStruct?`), tuples
  -- and arrays.
  | .structFieldVal a idx => if structTy f ((operandTy env a).getD 0) then do
      (← operand f env a).field idx
    -- A tagged union: the active field's payload (`unionField`).
    else if unionTy f ((operandTy env a).getD 0) then do
      unionField f ((operandTy env a).getD 0) idx (← operand f env a)
    -- An `extern` or `packed` union: the field read from its bytes (`rawFieldVal`).
    else if untaggedUnion f ((operandTy env a).getD 0) then do
      rawFieldVal f ((operandTy env a).getD 0) idx (← operand f env a)
    else carriedPart f i.ty (operandTy env a) (operand f env a) (.field idx)
  | .aggregateInit elems => if initCount? f i.ty == some elems.size then do
      pure (.ofList ((← elems.toList.mapM (operand f env)) ++ (sentinelValue? f i.ty).toList))
    else carriedMade f i.ty .aggregate (elems.toList.mapM (carriedOperand f env true))
  | .arrayElemVal a k => if arrayTy f ((operandTy env a).getD 0) then do
      (← operand f env a).item (← indexOperand f env k)
    else carriedPart f i.ty (operandTy env a) (operand f env a) (.item (indexOperand f env k))
  -- Tagged unions (`unionTy`): `get_union_tag` is the tag, `union_init` the tag of field `idx` and
  -- the payload.
  | .unionTag a => if unionTy f ((operandTy env a).getD 0) then do (← operand f env a).field 0
      else carriedPart f i.ty (operandTy env a) (operand f env a) .tag
  | .unionInit idx a => match unionTagVal? f i.ty idx with
    | some tag => if unionTy f i.ty then do pure (.ofList [tag, ← operand f env a]) else stuck
    -- An `extern` or `packed` union: the field's bytes (`rawInit`).
    | none => if untaggedUnion f i.ty then do rawInit f i.ty idx (← operand f env a)
      else carriedMade f i.ty (.union idx) ([a].mapM (carriedOperand f env false))
  | _ => stuck

/-- The operations that act on vectors lane by lane: their operands, and the same operation on
the operands `.inst 0`, `.inst 1`, … (the lanes of one index, `laneEnv`). A transcendental function
reads the oracle on each lane, so it is not here (`libmLanes`). -/
def laneOf? : Op → Option (List Val × Op)
  | .arith op mode a b => some ([a, b], .arith op mode (.inst 0) (.inst 1))
  | .div op a b => some ([a, b], .div op (.inst 0) (.inst 1))
  | .divFloat a b => some ([a, b], .divFloat (.inst 0) (.inst 1))
  | .minMax isMax a b => some ([a, b], .minMax isMax (.inst 0) (.inst 1))
  | .bit op a b => some ([a, b], .bit op (.inst 0) (.inst 1))
  | .shift op a b => some ([a, b], .shift op (.inst 0) (.inst 1))
  | .cmp op a b => some ([a, b], .cmp op (.inst 0) (.inst 1))
  | .boolAnd a b => some ([a, b], .boolAnd (.inst 0) (.inst 1))
  | .boolOr a b => some ([a, b], .boolOr (.inst 0) (.inst 1))
  | .not a => some ([a], .not (.inst 0))
  | .neg a => some ([a], .neg (.inst 0))
  | .abs a => some ([a], .abs (.inst 0))
  | .countBits op a => some ([a], .countBits op (.inst 0))
  | .permuteBits op a => some ([a], .permuteBits op (.inst 0))
  | .intCast safe a => some ([a], .intCast safe (.inst 0))
  | .trunc a => some ([a], .trunc (.inst 0))
  | .floatRound op a => some ([a], .floatRound op (.inst 0))
  | .sqrt a => some ([a], .sqrt (.inst 0))
  | .floatConv a => some ([a], .floatConv (.inst 0))
  | .floatFromInt a => some ([a], .floatFromInt (.inst 0))
  | .intFromFloat safe a => some ([a], .intFromFloat safe (.inst 0))
  | .mulAdd a b c => some ([a, b, c], .mulAdd (.inst 0) (.inst 1) (.inst 2))
  | _ => none

/-- The environment of one lane: the `j`th operand (`.inst j`) is the lane of its lanes `xs`, of
its lane type `c`. -/
def laneEnv (ops : List (TyId × List Value)) (k : Nat) : Env :=
  fun j => (ops[j]?).bind fun (c, xs) => (xs[k]?).map (c, ·)

/-- The lane type and the `n` lanes of the vector operand `v` of a lane-wise operation. -/
def laneOperand (f : Func) (env : Env) (n : Nat) (v : Val) : Result (TyId × List Value) :=
  match (operandTy env v).bind (vecTy? f) with
  | some (m, c) => if m = n then do pure (c, ← (← operand f env v).lanes n) else stuck
  | none => stuck

/-- The operands of an overflow builtin whose result has the type `t`: the length if they are vectors, and
the signedness and width of an integer or a lane. The result is the pair of a value of the operands' type
and its flags (`u1`, a vector of them for vectors). -/
def overflowTy? (f : Func) (t : TyId) : Option (Option Nat × Bool × Nat) :=
  match tyOf f t with
  | .tuple ⟨[r, o]⟩ => match vecTy? f r, vecTy? f o with
    | some (n, c), some (m, d) => match intTy? f c, intTy? f d with
      | some (s, w), some (false, 1) => if n = m then some (some n, s, w) else none
      | _, _ => none
    | none, none => match intTy? f r, intTy? f o with
      | some (s, w), some (false, 1) => some (none, s, w)
      | _, _ => none
    | _, _ => none
  | _ => none

/-- An overflow builtin (`overflowVal`) with the result type `t`, on vectors lane by lane. -/
def overflowOf (f : Func) (env : Env) (t : TyId) (op : Option ArithOp) (a b : Val) : Result Value :=
  match overflowTy? f t with
  | some (none, s, w) => do
    let p ← overflowVal op s w (← operand f env a) (← operand f env b)
    pure (.ofList [p.1, p.2])
  | some (some n, s, w) => do
    let xs ← (← operand f env a).lanes n
    let ys ← (← operand f env b).lanes n
    let rs ← (xs.zip ys).mapM fun p => overflowVal op s w p.1 p.2
    pure (.ofList [.ofList (rs.map (·.1)), .ofList (rs.map (·.2))])
  | none => stuck

/-- The vector arms: `splat`, `select`, `@reduce`, `@shuffle` and `array_to_vector`, and the overflow
builtins, whose result is no vector but a pair. Every other instruction is `evalPure`'s. -/
def evalVec (f : Func) (env : Env) (i : Inst) : Result Value :=
  match i.op with
  | .withOverflow op a b => overflowOf f env i.ty (some op) a b
  | .shlWithOverflow a b => overflowOf f env i.ty none a b
  | .splat a => do splatOf f i.ty (← operand f env a)
  | .select pred a b => match vecTy? f i.ty with
    | some (n, _) => do selectOf n (← operand f env pred) (← operand f env a) (← operand f env b)
    | none => stuck
  | .reduce op a => do reduceLanes f op (← vecOperand f env a)
  | .shuffle a b mask => match vecTy? f i.ty with
    | some (n, _) =>
      if mask.size = n then do
        let xs ← vecOperand f env a
        let ys ← match b with
          | some b => vecOperand f env b
          | none => pure []
        pure (.ofList (← mask.toList.mapM (shuffleLane f env xs ys)))
      else stuck
    | none => stuck
  | .arrayToVector a => do laneCast f ((operandTy env a).getD 0) i.ty (← operand f env a)
  | _ => evalPure f env i

/-- The value of one straight-line instruction: a lane-wise operation (`laneOf?`) of a vector type
is the operation on each lane, lane 0 first, at the lane type, so the first lane that fails gives
the error; each operand must be a vector of the same length. Every other instruction is
`evalVec`'s. -/
def evalLanes (f : Func) (env : Env) (i : Inst) : Result Value :=
  match laneOf? i.op with
  | some (vs, op) => match vecTy? f i.ty with
    | some (n, c) => do
      let ops ← vs.mapM (laneOperand f env n)
      pure (.ofList (← (List.range n).mapM fun k => evalPure f (laneEnv ops k) ⟨i.id, c, op⟩))
    | none => evalPure f env i
  | none => evalVec f env i

/-! ## Flagged floats

A program with flagged float operations is the one that `FastMath.lower` makes of it: a region computes
expressions (`Ty.floatExpr`, `Value.expr`), a float enters it by `FastUn.leaf`, and a use outside reads by
`FastUn.observe` one permitted float, which the words of the oracle pick (`Air2Lean/SemFast.lean`). The arms take
exactly the types that the lowering gives (`fastBinTys?`, `fastUnTys?`); a flagged operation on floats is stuck. On
vectors an operation goes lane by lane, lane 0 first. -/

/-- The number of lanes of the type `t` (`none`: no vector) and its lane type, or `t` itself. -/
def lanedTy? (f : Func) (t : TyId) : Option Nat × TyId :=
  match tyOf f t with
  | .vector n c => (some n, c)
  | _ => (none, t)

/-- The format of an expression type. -/
def exprTy? (f : Func) (t : TyId) : Option FloatFmt :=
  match tyOf f t with
  | .floatExpr n => floatFmt? n
  | _ => none

/-- The lanes and the format of a flagged operation on operands of the types `ta` and `tb` with a result of
the type `t`; `none` if it has no such types. -/
def fastBinTys? (f : Func) (op : FastBin) (ta tb t : TyId) : Option (Option Nat × FloatFmt) :=
  let (n, c) := lanedTy? f ta
  let (n', c') := lanedTy? f tb
  let (m, d) := lanedTy? f t
  (exprTy? f c).bind fun fmt =>
    if n' == n && exprTy? f c' == some fmt && m == n &&
        (match op with
          | .cmp _ => isBool f d
          | _ => exprTy? f d == some fmt)
    then some (n, fmt) else none

/-- As `fastBinTys?`, for one operand: the lanes and the format of the operand. -/
def fastUnTys? (f : Func) (op : FastUn) (ta t : TyId) : Option (Option Nat × FloatFmt) :=
  let (n, c) := lanedTy? f ta
  let (m, d) := lanedTy? f t
  let ok (fmt? : Option FloatFmt) (res : FloatFmt → Bool) : Option (Option Nat × FloatFmt) :=
    (fmt?.filter res).map (n, ·)
  match op with
  | .neg => ok (exprTy? f c) fun fmt => m == n && exprTy? f d == some fmt
  | .leaf => ok (floatTy? f c) fun fmt => m == n && exprTy? f d == some fmt
  | .observe => ok (exprTy? f c) fun fmt => m == n && floatTy? f d == some fmt
  | .toInt _ => ok (exprTy? f c) fun _ => m == n && (intTy? f d).isSome
  | .reduce op => ok (exprTy? f c) fun fmt => n.any (· != 0) && m.isNone && exprTy? f d == some fmt &&
      !(op matches .and | .or | .xor)

/-- `k` on the scalar `v` (`n = none`), or on each of the `n` lanes of `v`, lane 0 first. -/
def onLanes (n : Option Nat) (v : Value) (k : Value → MemM Value) : MemM Value :=
  match n with
  | none => k v
  | some n => do pure (.ofList (← (← StateT.lift (v.lanes n)).mapM k))

/-- `onLanes` for two operands. -/
def onLanes₂ (n : Option Nat) (v w : Value) (k : Value → Value → MemM Value) : MemM Value :=
  match n with
  | none => k v w
  | some n => do
    let xs ← StateT.lift (v.lanes n)
    let ys ← StateT.lift (w.lanes n)
    pure (.ofList (← (xs.zip ys).mapM fun p => k p.1 p.2))

/-- One lane of a flagged operation on two operands. -/
def fastBinLane (fmt : FloatFmt) (op : FastBin) (v w : Value) : MemM Value := do
  let a ← StateT.lift (v.asExpr fmt)
  let b ← StateT.lift (w.asExpr fmt)
  match ← fastBin (fun op => floatCmp op) op a b with
  | .expr e => pure (.expr fmt e)
  | .bool b => pure (.bool b)

/-- One lane of a flagged operation on one operand; `d` is the lane type of the result. A reduction is
`fastReduce`'s. -/
def fastUnLane (f : Func) (fmt : FloatFmt) (op : FastUn) (d : TyId) (v : Value) : MemM Value :=
  match op with
  | .neg => do pure (.expr fmt (← Zig.Float.fastNeg (← StateT.lift (v.asExpr fmt))))
  | .leaf => do pure (.expr fmt (.leaf (← StateT.lift (v.asFloat fmt))))
  | .observe => do pure (.float fmt (← Zig.Float.fastObserve (← StateT.lift (v.asExpr fmt))))
  | .toInt safe => match intTy? f d with
    | some (s, w) => do
      let e ← StateT.lift (v.asExpr fmt)
      pure (.int s w (← if safe then Zig.Float.fastToIntSafe s w e else Zig.Float.fastToInt s w e))
    | none => StateT.lift stuck
  | .reduce _ => StateT.lift stuck

/-- A flagged `@reduce` of the `n` lanes of `v`. -/
def fastReduce (fmt : FloatFmt) (op : ReduceOp) (n : Nat) (v : Value) : MemM Value := do
  match ← StateT.lift (do (← v.lanes n).mapM (·.asExpr fmt)) with
  | [] => StateT.lift stuck
  | e :: es => match fastReduce? op e es with
    | some x => do pure (.expr fmt (← x))
    | none => StateT.lift stuck

/-- A flagged operation on the operands `a` and `b`, with a result of the type `t`. -/
def evalFastBin (f : Func) (env : Env) (t : TyId) (op : FastBin) (a b : Val) : MemM Value :=
  match (operandTy env a).bind fun ta => (operandTy env b).bind fun tb => fastBinTys? f op ta tb t with
  | some (n, fmt) => do
    onLanes₂ n (← StateT.lift (operand f env a)) (← StateT.lift (operand f env b)) (fastBinLane fmt op)
  | none => StateT.lift stuck

/-- A flagged operation on the operand `a`, or a conversion at the border of a region. -/
def evalFastUn (f : Func) (env : Env) (t : TyId) (op : FastUn) (a : Val) : MemM Value :=
  match (operandTy env a).bind (fastUnTys? f op · t) with
  | some (n, fmt) => do
    let v ← StateT.lift (operand f env a)
    match op, n with
    | .reduce op, some n => fastReduce fmt op n v
    | _, _ => onLanes n v (fastUnLane f fmt op (lanedTy? f t).2)
  | none => StateT.lift stuck

/-! ## Switches

A `switch` compares its selector with the items of its cases, as the generated case chain does
(`Emit.lean`'s `lowerSwitchChain`): an integer or an enum (its tag) by its bits, a `bool`, an error by
its name, a packed struct or union by its bits (`Zig.Packed.eq?`: an undetermined bit is
`.unspecified`), a pointer by its address (`Zig.ptrEqAddr`, as `==`). Only an integer has ranges. Zig
has no other selector: a tagged union is switched on its tag. -/

/-- The value of a selector: of a kind that `caseHit` compares, and the address of no register. -/
def Value.selector : Value → Result Value
  | .int s w x => pure (.int s w x)
  | .bool b => pure (.bool b)
  | .errName n => pure (.errName n)
  | .ptr p => pure (.ptr p)
  | .bytes bs => pure (.bytes bs)
  | .aggCons v t => if v.noCell && t.noCell then pure (.aggCons v t) else stuck
  | _ => stuck

/-- The selector `v` of a `switch`, or the one that a `switch_dispatch` replaces it by. -/
def selectorOf (f : Func) (env : Env) (v : Val) : Result Value := do (← operand f env v).selector

/-- Is the item `it` the selector `x`, one that is no integer and no pointer? The item's type tells the
dictionary of a packed struct or union. -/
def itemEq (f : Func) (env : Env) (x : Value) (it : Val) : Result Bool := do
  let y ← operand f env it
  match x, y with
  | .bool a, .bool b => pure (a == b)
  | .errName a, .errName b => pure (a == b)
  | x, y => match (operandTy env it).bind (packedVal? f) with
    | some d => packedEq d x y
    | none => stuck

/-- Does the selector `x` select this case (an item equal, or inside a range)? Every item is
compared, also after an equal one. The comparison of two pointers reads the addresses of their blocks. -/
def caseHit (f : Func) (env : Env) (x : Value) (sc : SwitchCase) : MemM Bool :=
  match x with
  | .int s w x => StateT.lift do
    let items ← sc.items.toList.mapM fun it => do pure (x == (← (← operand f env it).asInt w))
    let ranges ← sc.ranges.toList.mapM fun (lo, hi) => do
      let l ← (← operand f env lo).asInt w
      let h ← (← operand f env hi).asInt w
      pure (Zig.le s l x && Zig.le s x h)
    pure ((items ++ ranges).foldr (· || ·) false)
  | .ptr p =>
    if sc.ranges.isEmpty then do
      let items ← sc.items.toList.mapM fun it => do
        Zig.ptrEqAddr p (← StateT.lift (do (← operand f env it).asPtr))
      pure (items.foldr (· || ·) false)
    else StateT.lift stuck
  | x =>
    if sc.ranges.isEmpty then StateT.lift do
      let items ← sc.items.toList.mapM (itemEq f env x)
      pure (items.foldr (· || ·) false)
    else StateT.lift stuck

/-- Does `e` repeat the loop `id`? -/
def Exit.again (id : InstId) : Exit → Bool
  | .rep t => t == id
  | _ => false

/-- A body runs over the memory, with its stack frame. -/
abbrev SM := Zig.MM Frame

theorem sizeOf_toList {α : Type} [SizeOf α] (a : Array α) : sizeOf a.toList = sizeOf a - 1 := by
  cases a; simp

theorem sizeOf_case_body (sc : SwitchCase) : sizeOf sc.body < sizeOf sc := by
  cases sc; simp; omega

variable {M : Type → Type} {Tgt : Type}

/-- A step over the memory, in a body. -/
def liftMem [Monad M] [BodyMonad M Tgt] {α : Type} (x : MemM α) : StateT Frame M α :=
  StateT.lift (BodyMonad.mem x)

def liftR [Monad M] [BodyMonad M Tgt] {α : Type} (x : Result α) : StateT Frame M α :=
  liftMem (StateT.lift x)

/-- A step that stops at sync ops, in a body. -/
def liftC [BodyMonad M Tgt] {α : Type} (x : Zig.CM Tgt Frame α) : StateT Frame M α :=
  fun fr => BodyMonad.conc (x fr)

theorem run_liftC [Monad M] [BodyMonad M Tgt] {α : Type} (x : Zig.CM Tgt Frame α) (fr : Frame) :
    (liftC x : StateT Frame M α).run fr = BodyMonad.conc (x.run fr) := rfl

theorem liftMem_memM {α : Type} (x : MemM α) : (liftMem x : SM α) = StateT.lift x := rfl
theorem liftR_memM {α : Type} (x : Result α) : (liftR x : SM α) = StateT.lift (StateT.lift x) := rfl

/-- One invocation of a loop body pays one tick in the original program's MM/CM
classification, including the invocation that exits. A pure function and its slice view
pay none. Keeping this prefix separate lets whole-loop and one-body certificates use the
same semantics. -/
def iteration [Monad M] [BodyMonad M Tgt] {α : Type} (c : Ctx M) (body : StateT Frame M α) :
    StateT Frame M α := do
  if c.prog.ticked c.func.name then liftMem Zig.tick
  body

/-- The `align(N)` of a pointer type. -/
def ptrAlignOf (f : Func) (t : TyId) : Option Nat := (f.layouts[t]?).bind (·.ptrAlign)

/-- The pointee type of a pointer type. -/
def pointee? (f : Func) (t : TyId) : Option TyId :=
  match tyOf f t with
  | .ptr _ _ c => some c
  | _ => none

/-- The pointer operand `v`, with the alignment of its type (`Func.ptrTy`). -/
def ptrOperand (f : Func) (env : Env) (v : Val) : Result (Zig.Ptr × Nat) := do
  match operandTy env v with
  | some t =>
    match f.ptrTy t, ptrAlignOf f t, ← operand f env v with
    | true, some a, .ptr p => pure (p, a)
    | _, _, _ => stuck
  | none => stuck

/-- The pointer operand `v` of a comparison, which reads the address only: a pointer to a function has no
alignment in the export. -/
def ptrVal (f : Func) (env : Env) (v : Val) : Result Zig.Ptr := do
  match operandTy env v with
  | some t =>
    match f.ptrTy t, ← operand f env v with
    | true, .ptr p => pure p
    | _, _ => stuck
  | none => stuck

/-- The pointer operand `v` of a cast or of `@intFromPtr`, which use the address only, with the alignment of its
type (`castAlignOf`): any pointer value (`Func.ptrTy`, `Func.placeTy`). An unknown one promises none (1), as in the
generated code (`FCtx.ptrAlignOf`). -/
def castOperand (f : Func) (env : Env) (v : Val) : Result (Zig.Ptr × Nat) := do
  match operandTy env v with
  | some t =>
    match f.ptrTy t || f.placeTy t, ← operand f env v with
    | true, .ptr p => pure (p, (castAlignOf f t).getD 1)
    | _, _ => stuck
  | none => stuck

/-- The slice operand `v`, with the alignment of its type (`Func.sliceTy`). -/
def sliceOperand (f : Func) (env : Env) (v : Val) : Result (Zig.Slice × Nat) := do
  match operandTy env v with
  | some t =>
    match f.sliceTy t, ptrAlignOf f t, ← operand f env v with
    | true, some a, .slice s => pure (s, a)
    | _, _, _ => stuck
  | none => stuck

/-! ### Bit-pointers and lane pointers

A pointer to a field of a packed struct that does not start and end at byte boundaries is a
*bit-pointer* `*align(a:o:h) T`: the address of its host integer (`h` bytes) and the field's first
bit `o` in it. A pointer to a lane of a vector (`&v[i]`, `*align(a:0:n:i) T`) is the address of the
vector, and its type has the lane: the lane's bits are at the bit that `normalize` computes
(`lanePtrLayout`: from the integer's highest lane down at a big-endian target) where the vector is one
integer, and in the item's own bytes where its lanes keep their stride (`laneStrideLayout`). The
type alone gives the *place* (`place?`), and a load and a store go through it at the target's byte
order (`loadPlace`, `storePlace`), as the generated code's do (`Emit.lean`'s `loadMem` and `store`). -/

/-- The host size and bit offset of a bit-pointer type `t` into a packed struct field
(`Func.placeTy`, no lane pointer). `none` for every other type. -/
def bitPtr? (f : Func) (t : TyId) : Option (Nat × Nat) :=
  match f.layouts[t]? with
  | some l => if f.placeTy t && !f.volatileTy t && !l.isLanePtr then some (l.hostSize, l.bitOffset) else none
  | none => none

/-- What an access through a pointer whose type names it (`Func.placeTy`) reads or writes. -/
inductive Place where
  /-- The bits from bit `off` on of the host of `host` bytes at the pointer, of the pointee's
  `Zig.Packed` dictionary `d`. -/
  | bits (r : BitRule) (host off : Nat) (d : PackedDict)
  /-- A value of the type `t` in its own bytes, `off` bytes after the pointer. -/
  | cell (t : TyId) (off : Nat)

/-- The rule of the bits behind a pointer of the type `t` with the layout `l`: a lane's, or a packed field's
in its host or in the host's ABI integer (`extHostSize?`). -/
def bitRule (f : Func) (t : TyId) (l : Layout) : BitRule :=
  if l.isLanePtr then .lane
  else match extHostSize? f.dialect f.layouts t with
    | some size => .padded size
    | none => .field

/-- The place of the pointer type `t` (`Func.placeTy`): the cell of a lane at its stride, or the
pointee's bits when they lie inside the host (Sema checks only that a field's offset does:
`*align(1:6:1) u3` is a type, through which no access is modelled here). -/
def place? (f : Func) (t : TyId) : Option Place :=
  match f.placeTy t && !f.volatileTy t, f.layouts[t]?, pointee? f t with
  | true, some l, some c =>
    if l.isLanePtr && !l.laneBitPtr then
      match l.vectorIndex, layoutOf f c with
      | some k, some (size, _) => some (.cell c (k * size))
      | _, _ => none
    else match packable? f c with
      | some d =>
        if l.bitOffset + d.bits ≤ 8 * l.hostSize then
          some (.bits (bitRule f t l) l.hostSize l.bitOffset d)
        else none
      | none => none
  | _, _, _ => none

/-- A pointer to a value at its address names no place. -/
theorem placeTy_ptrTy {f : Func} {t : TyId} (hp : f.ptrTy t = true) : f.placeTy t = false := by
  unfold Func.ptrTy Func.plainPtr plainPtrOf Func.nullPtr at hp
  unfold Func.placeTy Func.volatileTy
  cases hl : f.layouts[t]? with
  | none => cases f.types[t]? with
    | none => rfl
    | some u => cases u <;> rfl
  | some l =>
    cases ht : f.types[t]? with
    | none => rfl
    | some u =>
      rw [hl, ht] at hp
      cases u <;> try rfl
      cases hi : l.isLanePtr <;> cases hh : l.hostSize == 0 <;> cases ha : l.allowzero <;>
        cases hv : l.isVolatile <;> simp_all

theorem place?_ptrTy {f : Func} {t : TyId} (hp : f.ptrTy t = true) : place? f t = none := by
  simp only [place?, placeTy_ptrTy hp, Bool.false_and]

/-- The bits of a place are those of a packable type. -/
theorem place?_packable {f : Func} {t : TyId} {r : BitRule} {host off : Nat} {d : PackedDict}
    (h : place? f t = some (.bits r host off d)) : ∃ c, packable? f c = some d := by
  unfold place? at h
  split at h
  · split at h
    · split at h <;> cases h
    · split at h
      · rename_i hc
        split at h
        · simp only [Option.some.injEq, Place.bits.injEq] at h
          exact ⟨_, h.2.2.2 ▸ hc⟩
        · cases h
      · cases h
  · cases h

/-- The base of a field pointer or of an access through a place: a pointer (`Func.ptrTy`), a bit-pointer or a
lane pointer (`Func.placeTy`), with its alignment. -/
def fieldBaseOperand (f : Func) (env : Env) (v : Val) : Result (Zig.Ptr × Nat) := do
  match operandTy env v with
  | some t =>
    match f.ptrTy t || f.placeTy t, ptrAlignOf f t, ← operand f env v with
    | true, some a, .ptr p => pure (p, a)
    | _, _, _ => stuck
  | none => stuck

/-- The byte offset of the pointer of type `rt` to field `idx` of the packed struct that a pointer
of type `t` (plain, or a bit-pointer) points to. The field's first bit is the sum of the earlier
fields' bits, plus `t`'s bit offset if `t` is a bit-pointer (the compiler's
`Type.packedStructFieldPtrInfo`). A bit-pointer result is the base's address (offset 0) and must
have that bit offset and a host that holds the field: the base's host, else the struct's bytes
or its ABI size. A plain result points to the field's byte, when the field starts at a byte
boundary and fills its ABI size, at a little-endian target (bit `8k` is in byte `k`). Any other
`rt` is `none` (stuck). -/
def packedFieldOffset? (f : Func) (t : TyId) (idx : Nat) (rt : TyId) : Option Nat := do
  let c ← pointee? f t
  let d ← packedStruct? f c
  let fields ← match f.types[c]? with
    | some (.struct _ _ fields) => some fields
    | _ => none
  let (_, ft) ← fields[idx]?
  let parts ← fields.toList.mapM fun (_, t) => packable? f t
  let (fd, o) ← (packedOffsets parts 0)[idx]?
  let base := bitPtr? f t
  let bit := (base.map (·.2)).getD 0 + o
  match bitPtr? f rt with
  | some (host, off) =>
    let hostOk := match base with
      | some (h, _) => host == h
      | none => host == (d.bits + 7) / 8 || some host == (layoutOf f c).map (·.1)
    if hostOk && off == bit && bit + fd.bits ≤ 8 * host then some 0 else none
  | none =>
    if f.ptrTy rt && !f.dialect.bigEndian && bit % 8 == 0 &&
        (layoutOf f ft).map (8 * ·.1) == some fd.bits
    then some (bit / 8) else none

/-- The byte offset of a `struct_field_ptr` of type `rt` to field `idx` of the union that a pointer
of type `t` points to. Both are `Func.ptrTy`: a tagged union's payload (`unionOffsets?`, `soleUnion?`); byte 0 of an
`extern` union, and of a `packed` one (every field starts at bit 0), at a big-endian target only where
every field has the union's width (`packedOf`: a narrower one is not in the union's first bytes). Or both are
bit-pointers with the same host and bit offset, to a `packed` union inside a packed struct and its
field: the same address (the compiler's `Type.packedStructFieldPtrInfo` for the union, bit 0 for its
field). -/
def unionFieldOffset? (f : Func) (t : TyId) (idx : Nat) (rt : TyId) : Option Nat :=
  if f.ptrTy t && f.ptrTy rt then
    match (pointee? f t).map fun u => (u, tyOf f u) with
    | some (u, .union _ layout tag fields) =>
      if idx < fields.size then
        match tag with
        | some _ => if unionTy f u then ((unionOffsets? f u).map (·.2)).or ((soleUnion? f u).map fun _ => 0) else none
        | none =>
          if layout == "extern" || (layout == "packed" && (!f.dialect.bigEndian || (packable? f u).isSome))
          then some 0 else none
      else none
    | _ => none
  else match bitPtr? f t, bitPtr? f rt, (pointee? f t).map (tyOf f) with
    | some b, some b', some (.union _ "packed" none fields) =>
      if b == b' && idx < fields.size then some 0 else none
    | _, _, _ => none

/-- The byte offset of a `struct_field_ptr` of type `rt` to field `idx` from a base of type `t`:
a field of a struct between pointers (`Func.fieldOffset?`), of a union
(`unionFieldOffset?`), or of a packed struct (`packedFieldOffset?`). `evalMem` and the coverage
classifier both decide by it. -/
def fieldPtrOffset? (f : Func) (t : TyId) (idx : Nat) (rt : TyId) : Option Nat :=
  match f.fieldOffset? t idx with
  | some off => if f.ptrTy t && f.ptrTy rt then some off else none
  | none => (unionFieldOffset? f t idx rt).or (packedFieldOffset? f t idx rt)

/-- The types of the fields of the struct (`packed` or not) or tuple `t`: its value is the list of their values. -/
def cellFields? (f : Func) (t : TyId) : Option (Array TyId) :=
  match f.types[t]? with
  | some (.struct _ _ fields) => some (fields.map (·.2))
  | some (.tuple fields) => some fields
  | _ => none

/-- Is the address `off` bytes after a pointer of the type `t` aligned as the pointer type `rt` says,
wherever the pointer points? Then an access through it is never misaligned, which an address without
a block could not tell. -/
def alignedAt (f : Func) (t rt : TyId) (off : Nat) : Bool :=
  match ptrAlignOf f t, ptrAlignOf f rt with
  | some a, some b => decide (b ≤ a) && off % b == 0
  | _, _ => false

/-- Does a pointer of the type `t` point to a `packed` struct? -/
def toPacked (f : Func) (t : TyId) : Bool :=
  match (pointee? f t).bind (f.types[·]?) with
  | some (.struct _ layout _) => layout == "packed"
  | _ => false

/-- Is `rt` the type of a pointer to the field `idx` of the `packed` struct that a pointer of the type `t` points to,
aligned wherever that points (`alignedAt`)? Not where the field's host is accessed as a longer integer
(`extHostSize?`): a store to a field of undefined bytes leaves all of them undefined there, and a cell would keep
the field (tests/roadmap/air-semantics/PackedLocalCounterexample.lean). -/
def packedCellField (f : Func) (t : TyId) (idx : Nat) (rt : TyId) : Bool :=
  (packedFieldOffset? f t idx rt).any (alignedAt f t rt) && (extHostSize? f.dialect f.layouts rt).isNone

/-- The type of the field `idx` of the struct (also a `packed` one, `packedCellField`) or tuple that a pointer of the
type `t` points to, if `rt` is the type of a pointer to it that the field's offset aligns (`alignedAt`): a
`struct_field_ptr` that a register local may have (`regAlloc`). -/
def cellField? (f : Func) (t : TyId) (idx : Nat) (rt : TyId) : Option TyId :=
  if (if toPacked f t then packedCellField f t idx rt
      else f.ptrTy t && f.ptrTy rt &&
        (((pointee? f t).bind (f.layouts[·]?)).bind (·.offsets[idx]?)).any (alignedAt f t rt)) then
    (((pointee? f t).bind (cellFields? f)).bind (·[idx]?)).filter fun c => pointee? f rt == some c
  else none

/-- The type of the length of the slice that a pointer of the type `t` points to, if it is the target's `usize`
and `rt` is the type of a pointer to it that the length's place aligns (`alignedAt`): a `ptr_slice_len_ptr` that
a read-only copy may have (`copyAlloc`). -/
def lenPart? (f : Func) (t rt : TyId) : Option TyId :=
  if f.ptrTy t && f.ptrTy rt && (pointee? f t).any (fun s => f.sliceTy s && (ptrAlignOf f s).isSome) &&
      alignedAt f t rt f.dialect.ptrBytes then
    (pointee? f rt).filter fun c => intTy? f c == some (false, 8 * f.dialect.ptrBytes)
  else none

/-- The length of the slice `v` as a value of the type `c` (`lenPart?`): a `usize` of the target, as `slice_len`
gives it (`Value.slice` keeps the length as a `u64`). -/
def Value.lenAs (f : Func) (c : TyId) : Value → Result Value
  | .slice s =>
    if intTy? f c == some (false, 64) then pure (.int false 64 s.len)
    else if intTy? f c == some (false, 32) then pure (.int false 32 (s.len.setWidth 32))
    else stuck
  | _ => stuck

/-- The type of the item pointer of the slice that a pointer of the type `t` points to, if `rt` is the type of a
pointer to it that the slice's place aligns: a `ptr_slice_ptr_ptr` that a read-only copy may have (`copyAlloc`). The
item pointer has the slice's items, alignment and address zero. -/
def itemsPart? (f : Func) (t rt : TyId) : Option TyId :=
  if f.ptrTy t && f.ptrTy rt && alignedAt f t rt 0 then
    (pointee? f t).bind fun s => (pointee? f rt).filter fun c =>
      f.sliceTy s && f.ptrTy c && (pointee? f s).isSome && pointee? f c == pointee? f s &&
        (ptrAlignOf f s).isSome && ptrAlignOf f c == ptrAlignOf f s && f.nullable c == f.nullable s
  else none

/-- The type of a part of a slice, its length (`len`) or its item pointer: `lenPart?`, `itemsPart?`. -/
def slicePart? (f : Func) (len : Bool) (t rt : TyId) : Option TyId :=
  if len then lenPart? f t rt else itemsPart? f t rt

/-- A part of the slice `v` as a value of the type `c` (`slicePart?`): its length, or its item pointer as
`slice_ptr` gives it. -/
def Value.slicePart (f : Func) (len : Bool) (c : TyId) (v : Value) : Result Value :=
  if len then v.lenAs f c else match v with
    | .slice s => pure (.ptr s.ptr)
    | _ => stuck

/-- The type of the field `idx` of the struct (`packed` or not), the tuple or the union `t`. -/
def partTy? (f : Func) (t : TyId) (idx : Nat) : Option TyId :=
  match f.types[t]? with
  | some (.struct _ _ fields) | some (.union _ _ _ fields) => (fields[idx]?).map (·.2)
  | some (.tuple fields) => fields[idx]?
  | _ => none

/-- The type of the field `idx` of the struct, `packed` struct, tuple or union that a pointer of the type `t`
points to, if `rt` is the type of a pointer to it that the field's offset aligns (`alignedAt`): a
`struct_field_ptr` that a read-only copy may have (`copyAlloc`). A register local has only `cellField?`: its
parts are places that a `store` writes one by one, which the fields of a union are not. -/
def copyField? (f : Func) (t : TyId) (idx : Nat) (rt : TyId) : Option TyId :=
  if (cellField? f t idx rt).isSome || (fieldPtrOffset? f t idx rt).any (alignedAt f t rt) then
    ((pointee? f t).bind (partTy? f · idx)).filter (pointee? f rt == some ·)
  else none

/-- `struct_field_val` of field `idx` of the value `v` of the struct, tuple or union `t` (`evalPure`). -/
def fieldVal (f : Func) (t : TyId) (idx : Nat) (v : Value) : Result Value :=
  if structTy f t then v.field idx else if unionTy f t then unionField f t idx v else rawFieldVal f t idx v

/-- The value of the field `idx` of the value `v` of the type `t` of a read-only copy: `fieldVal`, where that has
a value. A field without one, an inactive one or one whose bytes are undefined, has no address here
(stuck): Zig makes the pointer, and only a read through it is illegal. -/
def copyPart (f : Func) (t : TyId) (idx : Nat) (v : Value) : Result Value :=
  match (fieldVal f t idx v).run with
  | some (.ok w) => pure w
  | _ => stuck

/-- The item count of a pointer to an array or vector (`*[n]T`, `*@Vector(n, T)`), and whether a
sentinel follows the items (`*[n:s]T`). A many-item pointer has no length. -/
def countOf? (f : Func) (t : TyId) : Option (Nat × Bool) :=
  match f.types[t]? with
  | some (.ptr size _ c) =>
    if size == "one" then
      match f.types[c]? with
      | some (.array n _ sentinel) => some (n, sentinel)
      | some (.vector n _) => some (n, false)
      | _ => none
    else none
  | _ => none

/-- Is lane `k` of the vector that a pointer of the type `t` points to at the byte `k * @sizeOf(T)`
of it, as an item of an array is? Its lanes are integers or floats that the self-hosted x86_64
backend keeps at their ABI stride (`Layout.stridedLanes`), or whose bits fill their size (`u8`, `f32`),
which every backend lays out one after the other. A `bool` lane, and a lane the LLVM backend
packs into bits (`u3`, `u24`, `f80`), has no byte of its own. A pointer to anything else: yes. -/
def byteLanes (f : Func) (t : TyId) : Bool :=
  match pointee? f t with
  | some v => match f.types[v]? with
    | some (.vector _ c) => match f.types[c]? with
      | some (.int _ w) | some (.float w) =>
        (f.layouts[v]?.any (·.stridedLanes)) || w == 8 * Zig.intSize w
      | _ => false
    | _ => true
  | none => true

/-- The bounds check of an item of a pointer to an array or vector: an index at or past its count
is illegal behaviour (`Zig.checkIndex`; `Zig.checkSentinelIndex` with a sentinel). -/
def checkBound (f : Func) (t : TyId) (k : BitVec 64) : MemM Unit :=
  match countOf? f t with
  | some (n, sentinel) =>
    if sentinel then Zig.checkSentinelIndex (BitVec.ofNat 64 n) k else Zig.checkIndex (BitVec.ofNat 64 n) k
  | none => pure ()

/-- The bounds check of an item of a slice of the type `t` and length `len`: an index at or past it
is illegal behaviour (`Zig.checkIndex`); with a sentinel, the sentinel at `len` is an item too
(`Zig.checkSentinelIndex`). -/
def checkSliceIndex (f : Func) (t : TyId) (len k : BitVec 64) : MemM Unit :=
  if f.sentinelTy t then Zig.checkSentinelIndex len k else Zig.checkIndex len k

/-- `checkBound`, then a lane without a byte of its own (`byteLanes`) has no item pointer or item
read here: stuck after the bounds check, which comes first as in Zig. -/
def checkCount (f : Func) (t : TyId) (k : BitVec 64) : MemM Unit :=
  if byteLanes f t then checkBound f t k else do checkBound f t k; StateT.lift stuck

/-- The `usize` index `k` (`indexOperand`) read as signed: on a 32-bit target its sign is bit 31. -/
def signedIndex (f : Func) (k : BitVec 64) : BitVec 64 :=
  if f.dialect.ptrBytes == 4 then (k.setWidth 32).signExtend 64 else k

/-- The pointer to item `k` after a pointer of the type `t` (`sub`: before it), for items of `size`
bytes. The offset of a C pointer is signed (`Zig.Ptr.elemSigned`). -/
def itemPtr (f : Func) (t : TyId) (sub : Bool) (size : Nat) (k : BitVec 64) : Zig.Ptr → Zig.Ptr :=
  if cPtrTy f.types t then
    if sub then (·.elemSubSigned size (signedIndex f k)) else (·.elemSigned size (signedIndex f k))
  else if sub then (·.elemSub size k) else (·.elem size k)

/-- The pointer of the type `rt` that `project` makes from the pointer `q` of the type `t` (or into
the slice `q` of that type): pointer formation (`Zig.ptrProject`, MM-3). From a nullable pointer to a
type without address zero (Zig ≤0.15's `struct_field_ptr`), address zero is illegal behaviour at
every offset (`Zig.ptrProjectNonnull`). -/
def projectTo (f : Func) (t rt : TyId) (q : Zig.Ptr) (project : Zig.Ptr → Zig.Ptr) : MemM Zig.Ptr :=
  if f.nullable t && !f.nullable rt then Zig.ptrProjectNonnull q project else Zig.ptrProject q project

/-- The pointer `q` of the type `t`, with the type `rt` and its address unchanged: from a nullable
pointer to one that is not, address zero is illegal behaviour (`Zig.ptrRequireNonNull`). -/
def sameAddr (f : Func) (t rt : TyId) (q : Zig.Ptr) : MemM Zig.Ptr :=
  if f.nullable t && !f.nullable rt then Zig.ptrRequireNonNull q else pure q

def itemBase (f : Func) (env : Env) (v : Val) (k : BitVec 64) : MemM Zig.Ptr :=
  match operandTy env v with
  | some t =>
    if f.sliceTy t then do
      let (s, _) ← StateT.lift (sliceOperand f env v)
      checkSliceIndex f t s.len k
      pure s.ptr
    else do
      let (q, _) ← StateT.lift (ptrOperand f env v)
      checkCount f t k
      pure q
  | none => StateT.lift stuck

/-- The size of a type, and the alignment of an item of it behind a pointer of alignment `a`
(an item of an `align(8)` pointer to `u32` is only 4-aligned). -/
def itemLayout (f : Func) (t : TyId) (a : Nat) : Option (Nat × Nat) := do
  let (size, align) ← layoutOf f t
  pure (size, Nat.min a align)

/-- The lane that a pointer of the type `rt` points to in the vector that a pointer of the type `t`
points to: `some none` where only the instruction that makes the pointer knows it
(`Layout.runtimeLane`); `none` if `rt` is no type of a pointer to a lane of that vector. -/
def lanePtr? (f : Func) (t rt : TyId) : Option (Option Nat) :=
  match (pointee? f t).map (tyOf f), pointee? f rt, f.layouts[rt]? with
  | some (.vector n c), some d, some l =>
    if !f.ptrTy t || c != d then none
    else match l.vectorIndex with
      | some k => if k < n then some (some k) else none
      | none => if l.runtimeLane then some none else none
  | _, _, _ => none

/-- `idx` is the lane `k`, or `{}`: the type of the pointer names the lane (`Raw.laneElemPtrs`). -/
def laneIdx (k : Nat) : Val → Bool
  | .void => true
  | .int _ n => n == k
  | _ => false

/-- The pointer of the type `rt` to the lane `idx` of the vector that `p` points to: the vector's
address, as natively and in the generated code (`Emit.lean`); the type names the lane. An index past
the lanes is illegal behaviour. An access through such a pointer is one to the lane's place
(`place?`), if the type names the lane. -/
def lanePtrAt (f : Func) (env : Env) (p : Val) (rt : TyId) (idx : Val) : MemM Value :=
  match (operandTy env p).bind (lanePtr? f · rt) with
  | some (some k) => if laneIdx k idx then do pure (.ptr (← StateT.lift (ptrOperand f env p)).1) else StateT.lift stuck
  | some none => do
    let k ← StateT.lift (indexOperand f env idx)
    let (q, _) ← StateT.lift (ptrOperand f env p)
    checkBound f ((operandTy env p).getD 0) k
    pure (.ptr q)
  | none => StateT.lift stuck

/-- `a` cast to the pointer type `ty` is the placeholder that Sema leaves for a comptime-resolved local:
the integer 0 as a pointer that cannot be null (no source code makes one: a comptime address is a
pointer constant). -/
def placeholder (f : Func) (ty : TyId) (a : Val) : Bool :=
  (a matches .int _ 0) && !f.nullPtr ty


/-- Load an integer `uN`/`iN` through its dictionary (`intEnc`). -/
def loadInt (f : Func) (s : Bool) (w : Nat) (p : Zig.Ptr) (align : Nat) : MemM Value :=
  match intEnc f s w with
  | some e => do pure (.int s w (← @Zig.load (BitVec w) e align p))
  | none => StateT.lift stuck

/-! ### The bytes of a constant

The bytes of a constant in memory, part by part (`constBytes`): each part through the memory dictionary of
its type (`itemEnc?`, the one loads and stores use), put together by the dictionary of the type around it
(`structEncOf`, `arrayEnc`, `optEncOf`, `errUnionEncOf`, `unionEncOf`, …), so no layout is restated here. They
are the initial value of a global (`Air2Lean/SemGlobals.lean`), and what a store writes of a constant with an
`undefined` part (`undefIn`, `storeConst`). Two parts have no `Value`, so they are bytes at once:

* an `undefined` part, at any depth, is undefined bytes, or undefined bits in a packed struct, packed
  union or bit-packed vector; the parts around it (an optional's flag, a union's tag) are defined;
* a NaN constant has its exact bits, which the dictionary of a float leaves undefined because an
  operation's NaN has none. As in the generated code, only a NaN that is the value itself, an array item
  or a field of a struct or tuple: elsewhere its bits stay undefined (an over-approximation). -/

/-- The dictionary `e` for a part whose bytes are known already: they are the value (`Value.bytes`). -/
@[instance_reducible] def carry (e : Zig.Enc Value) : Zig.Enc Value :=
  { e with encode := fun
    | .bytes bs => (Zig.Raw.ofArray e.size bs).toArray
    | _ => Array.replicate e.size .undef }

/-- The constant's own type `t'` is the type `t` of its place, possibly under another id. -/
def sameTy (f : Func) (t' t : TyId) : Bool := t' == t || f.types[t']? == f.types[t]?

/-- The value of a constant without parts (`constVal`'s, `null`, an error, a pointer, a slice of a pointer
and a length); `none` for every other one. -/
def scalarInit (f : Func) (blockOf : Nat → Option Nat) : Val → Option Value
  | v@(.ptrConst ..) | v@(.ptrNull _) | v@(.ptrInt ..) => (ptrInit f blockOf v).map .ptr
  | .sliceConst t p n => (sliceInit f blockOf t p n).map .slice
  | .optNull t => if optTy f t then some .optNone else none
  | .err t n => if errIn f t n then some (.errName n) else none
  | .errUnionErr t n => if errUnionIn f t n then some (.errErr n) else none
  | v => match (constVal f v).run with
    | some (.ok w) => some w
    | _ => none

/-- The value `w`, if it is one of the type `t` (`valOkIn`). -/
def ofTy (f : Func) (t : TyId) (w : Value) : Option Value :=
  if valOkIn f (f.types.size + 1) t w then some w else none

/-- The dictionary of the one value `x` of `d`: its bits and which of them are determined. -/
def constPacked (d : PackedDict) (x : Value) : PackedDict where
  bits := d.bits
  inst := {
    toBits := fun _ => @Zig.Packed.toBits Value d.bits d.inst x
    ofBits := fun _ => .void
    mask := fun _ => if d.det then BitVec.allOnes _ else @Zig.Packed.mask Value d.bits d.inst x }
  ok := fun _ => true
  det := d.det

/-- `w` undefined bits. -/
def undefPacked (w : Nat) : PackedDict where
  bits := w
  inst := { toBits := fun _ => 0, ofBits := fun _ => .void, mask := fun _ => 0 }
  ok := fun _ => true
  det := false

/-- The constants `ds` one after the other, the first in the lowest bits (`structPacked`), as one. -/
def packedAgg (ds : List PackedDict) : PackedDict :=
  constPacked (structPacked ds) (.ofList (ds.map fun _ => .void))

/-- The value of the packed union type `t` whose field is the constant `x`: its bits low, those above it
undefined (`rawInit`). -/
def packedUnionVal (f : Func) (t : TyId) (x : PackedDict) : Option Value :=
  match packedUnion? f t, layoutOf f t with
  | some d, some (size, _) =>
    some (.bytes (@Zig.PackedU.initOf (byteOrder f) (packedWidth f d.bits size) Value x.bits x.inst size .void).toArray)
  | _, _ => none

mutual

/-- The logical bits of the constant `v` of the packable type `t` (`packedOf`), an `undefined` part's not
determined: a packed struct's fields and a vector's lanes from the lowest bit up, a packed union's field in
the low bits and the bits above it undefined. `undefOk`: an `undefined` part is admitted. -/
def packedInit (f : Func) (undefOk : Bool) (t : TyId) : Val → Option PackedDict
  | .undef _ => if undefOk then (packable? f t).map (undefPacked ·.bits) else none
  | .agg t' ⟨elems⟩ =>
    if !sameTy f t' t then none else
    match f.types[t]? with
    | some (.struct _ layout fields) =>
      if layout == "packed" && fields.size == elems.length then
        (packedInits f undefOk (fields.toList.map (·.2)) elems).map packedAgg
      else none
    | some (.vector n c) =>
      if n == elems.length then (packedInits f undefOk (List.replicate n c) elems).map packedAgg else none
    | _ => none
  | .unionVal t' k v =>
    if !sameTy f t' t then none else
    match f.types[t]?, packedUnion? f t with
    | some (.union _ _ none fields), some d => match fields[k]? with
      | some ft => ((packedInit f undefOk ft.2 v).bind (packedUnionVal f t)).map (constPacked d)
      | none => none
    | _, _ => none
  | v => match packable? f t, scalarInit f (fun _ => none) v with
    | some d, some x => if d.ok x then some (constPacked d x) else none
    | _, _ => none
termination_by structural v => v

/-- `packedInit` of the constants `vs` of the types `ts`. -/
def packedInits (f : Func) (undefOk : Bool) : List TyId → List Val → Option (List PackedDict)
  | t :: ts, v :: vs => do pure ((← packedInit f undefOk t v) :: (← packedInits f undefOk ts vs))
  | _, _ => some []
termination_by structural _ vs => vs

end

/-- May a packed struct or union constant have an `undefined` part? Not where the type is stored extended
(`Dialect.packedExt`): the padding then depends on the value, and the emitter has no such constant
(`Check.lean`'s `undefParts`). -/
def packedUndefOk (f : Func) : Bool := !f.dialect.packedExt

/-- The bytes of the vector type `t` with lanes of the type `c`, of which one is `undefined`, from the
lanes' own bytes (`parts`) and bits (`bits`), `size` in all: a lane at its stride (`vecStride?`; not a `bool`
lane of the self-hosted x86_64 backend) is its bytes, any other its bits in the vector's integer, lane 0
the highest at big endian (`Zig.Vec.packedEncOf`). -/
def undefLanes (f : Func) (t c : TyId) (size : Nat) (parts : Option (List Value))
    (bits : Option (List PackedDict)) : Option (Array Zig.Byte) :=
  let strided := match vecStride? (f.layouts[t]?.getD {}) with
    | some (.x86 _) => !isBool f c
    | some .array => true
    | none => false
  if strided then
    parts.map fun ps => Zig.padTo size (ps.toArray.flatMap fun | .bytes bs => bs | _ => #[])
  else bits.map fun ds =>
    let d := packedAgg (if f.dialect.bigEndian then ds.reverse else ds)
    Zig.padTo size ((byteOrder f).arrange (@Zig.Packed.bytes Value d.bits d.inst .void))

/-- The bytes of a type of parts with the bytes `parts`, through its dictionary `e` over `carry`. -/
def joined (e : Option (Zig.Enc Value)) (parts : Option Value) : Option (Array Zig.Byte) :=
  match e, parts with
  | some e, some w => some (e.encode w)
  | _, _ => none

mutual

/-- The bytes of the constant `v` in a place of the type `t`; `none`: no bytes here (see above).
`exact`: a NaN here has its exact bits. -/
def constBytes (f : Func) (blockOf : Nat → Option Nat) (exact : Bool) (t : TyId) :
    Val → Option (Array Zig.Byte)
  | .undef _ => (layoutOf f t).map fun l => Array.replicate l.1 .undef
  | .agg t' ⟨elems⟩ =>
    if !sameTy f t' t then none else
    match f.types[t]?, itemEnc? f t with
    | some (.struct _ layout fields), some _ =>
      if fields.size != elems.length then none
      else if layout == "packed" then
        joined (packedEncOf f t ((packedInits f (packedUndefOk f) (fields.toList.map (·.2)) elems).map packedAgg))
          (some .void)
      else joined (structEncOf f.layouts[t]? fields.size
          (fields.toList.mapM fun ft => (itemEnc? f ft.2).map carry))
        ((constParts f blockOf exact (fields.toList.map (·.2)) elems).map .ofList)
    | some (.tuple fields), some _ =>
      if fields.size != elems.length then none
      else joined (structEncOf f.layouts[t]? fields.size (fields.toList.mapM fun ft => (itemEnc? f ft).map carry))
        ((constParts f blockOf exact fields.toList elems).map .ofList)
    | some (.array _ c _), some _ =>
      if aggCount? f t != some elems.length then none
      else joined ((itemEnc? f c).map fun e => arrayEnc elems.length (carry e))
        ((constParts f blockOf exact (List.replicate elems.length c) elems).map .ofList)
    | some (.vector n c), some e =>
      if n != elems.length then none
      else if elems.any Val.isUndef then
        undefLanes f t c e.size (constParts f blockOf false (List.replicate n c) elems)
          (packedInits f true (List.replicate n c) elems)
      else joined (some e) ((elems.mapM fun v => (scalarInit f blockOf v).bind (ofTy f c)).map .ofList)
    -- `Io.Group.init` (`groupInit`).
    | some .ioGroup, e => if elems.length == 0 then joined e (some (.handle .ioGroup)) else none
    | _, _ => none
  | .optSome t' v =>
    if !sameTy f t' t then none else
    match f.types[t]?, itemEnc? f t with
    | some (.optional c), some _ =>
      let payload := constBytes f blockOf false c v
      -- An optional pointer, slice or error has no flag: it is its payload's bytes.
      if ptrOpt f t || (f.types[c]? matches some (.errorSet _)) then payload
      else joined (optEncOf f t c ((itemEnc? f c).map carry)) (payload.map (.optSome <| .bytes ·))
    | _, _ => none
  | .errUnionOk t' v =>
    if !sameTy f t' t then none else
    match f.types[t]?, itemEnc? f t with
    | some (.errorUnion s p), some _ =>
      joined (errUnionEncOf f t s ((itemEnc? f p).map carry))
        ((constBytes f blockOf false p v).map (.errOk <| .bytes ·))
    | _, _ => none
  | .unionVal t' k p =>
    if !sameTy f t' t then none else
    match f.types[t]?, itemEnc? f t with
    | some (.union _ layout tag fields), some e => match fields[k]?, tag with
      | none, _ => none
      | some ft, some tag => match unionTagVal? f t k with
        | some tv => joined (unionEncOf (itemEnc? f tag) (unionOffsets? f t) (layoutOf f t)
            ((unionParts f fields).mapM fun ((_, ft), k) =>
              (unionTagVal? f t k).bind fun tv => (itemEnc? f ft).map fun e => (tv, carry e)))
          ((constBytes f blockOf false ft.2 p).map fun bs => .ofList [tv, .bytes bs])
        | none => none
      | some ft, none =>
        if layout == "packed" then joined (some e) ((packedInit f (packedUndefOk f) ft.2 p).bind (packedUnionVal f t))
        else joined (some e) ((constBytes f blockOf false ft.2 p).map .bytes)
    | _, _ => none
  | .sliceConst t' p n =>
    -- An `undefined` pointer or length is a word of undefined bytes.
    let part (undef : Bool) (off : Nat) (bs : Array Zig.Byte) :=
      if undef then Zig.writeBytes bs off (Array.replicate f.dialect.ptrBytes .undef) else bs
    if p.isUndef || n.isUndef then
      let p' := if p.isUndef then some Zig.Ptr.null else ptrInit f blockOf p
      match p', (match n with | .int _ k => some k | .undef _ => some 0 | _ => none), itemEnc? f t with
      | some q, some k, some e =>
        let v : Value := .slice ⟨q, BitVec.ofInt 64 k⟩
        if f.sliceTy t' && f.sliceTy t && sliceFits f v then
          some (part n.isUndef f.dialect.ptrBytes (part p.isUndef 0 (e.encode v)))
        else none
      | _, _, _ => none
    else joined (itemEnc? f t) ((scalarInit f blockOf (.sliceConst t' p n)).bind (ofTy f t))
  | .float t' bits => match floatTy? f t, itemEnc? f t with
    | some fmt, some e =>
      if exact && sameTy f t' t && (Zig.Float.ofBits (BitVec.ofNat fmt.width bits) : Zig.Float fmt).isNaN then
        some (nanBytes f t fmt bits)
      else joined (some e) ((scalarInit f blockOf (.float t' bits)).bind (ofTy f t))
    | _, _ => none
  | v => joined (itemEnc? f t) ((scalarInit f blockOf v).bind (ofTy f t))
termination_by structural v => v

/-- The bytes of the parts `vs` of the types `ts`, each as a value of `carry`. -/
def constParts (f : Func) (blockOf : Nat → Option Nat) (exact : Bool) :
    List TyId → List Val → Option (List Value)
  | t :: ts, v :: vs => do
    pure (.bytes (← constBytes f blockOf exact t v) :: (← constParts f blockOf exact ts vs))
  | _, _ => some []
termination_by structural _ vs => vs

end

mutual

/-- Has the constant `v` an `undefined` part, itself included, at any depth? -/
def undefIn : Val → Bool
  | .undef _ => true
  | .optSome _ v | .errUnionOk _ v | .unionVal _ _ v => undefIn v
  | .sliceConst _ p n => undefIn p || undefIn n
  | .agg _ ⟨elems⟩ => undefInAny elems
  | _ => false
termination_by structural v => v

/-- `undefIn` of a part of an aggregate constant. -/
def undefInAny : List Val → Bool
  | [] => false
  | v :: vs => undefIn v || undefInAny vs
termination_by structural vs => vs

end

/-- Is the constant `v` not `undefined` but has an `undefined` part? The translator asks the same with
`Val.hasNestedUndef`; this one recurses on the structure, so a certificate evaluates it. -/
def partUndef (v : Val) : Bool := !v.isUndef && undefIn v

mutual

/-- Has the constant `v` a NaN whose exact bits a store of `v` writes: `v` itself, or at any depth an array
item or a field of a struct or tuple? The translator asks the same with `nanConstParts`; this one recurses
on the structure, so a certificate evaluates it. A NaN in any other constant has undefined bits. -/
def nanIn (f : Func) : Val → Bool
  | .float t bits => match tyOf f t with
    | .float w => floatBitsNaN w bits
    | _ => false
  | .agg t ⟨elems⟩ => match tyOf f t with
    | .struct _ layout _ => layout != "packed" && nanInAny f elems
    | .tuple _ | .array .. => nanInAny f elems
    | _ => false
  | _ => false
termination_by structural v => v

/-- `nanIn` of a part of an aggregate constant. -/
def nanInAny (f : Func) : List Val → Bool
  | [] => false
  | v :: vs => nanIn f v || nanInAny f vs
termination_by structural vs => vs

end

/-- Store the constant `v` of the type `t`, which has an `undefined` part or a NaN, by its bytes
(`constBytes`). -/
def storeConst (f : Func) (t : Option TyId) (p : Zig.Ptr) (align : Nat) (v : Val) : MemM Unit :=
  match t.bind fun t => constBytes f.noBody (globalBlock f) true t v with
  | some bs => Zig.storeBytes p align bs
  | none => StateT.lift stuck

/-- Make the bytes of an integer `uN`/`iN` undefined. -/
def storeUndefInt (f : Func) (s : Bool) (w : Nat) (p : Zig.Ptr) (align : Nat) : MemM Unit :=
  match intEnc f s w with
  | some e => @Zig.storeUndef (BitVec w) e align p
  | none => StateT.lift stuck

/-- Store an integer `uN`/`iN` through its dictionary (`intEnc`). -/
def storeInt (f : Func) (s : Bool) {w : Nat} (x : BitVec w) (p : Zig.Ptr) (align : Nat) : MemM Unit :=
  match intEnc f s w with
  | some e => @Zig.store (BitVec w) e align p x
  | none => StateT.lift stuck

/-- Load an aggregate, optional or slice of the type `t` through its dictionary. -/
def loadEnc (f : Func) (t : TyId) (p : Zig.Ptr) (align : Nat) : MemM Value :=
  match encFor f t with
  | some e => @Zig.load Value e align p
  | none => loadCarried f t p align

/-- Make the bytes of an aggregate, optional or slice of the type `t` undefined. -/
def storeUndefEnc (f : Func) (t : TyId) (p : Zig.Ptr) (align : Nat) : MemM Unit :=
  match encFor f t with
  | some e => @Zig.storeUndef Value e align p
  | none => StateT.lift stuck

/-- Store the aggregate, optional or slice `w` of the type `t` through its dictionary. A value
that is not of the type is stuck. -/
def storeEnc (f : Func) (t : Option TyId) (p : Zig.Ptr) (align : Nat) (w : Value) : MemM Unit :=
  match t with
  | some t => match encFor f t with
    | some e =>
      if valOkIn f.noBody (f.types.size + 1) t w then @Zig.store Value e align p w
      else StateT.lift stuck
    | none => storeCarried f t p align w
  | none => StateT.lift stuck

/-- Load a value of the AIR type `t` (a bit-pointer or lane pointer is a `Zig.Ptr` in memory, its
host's or vector's address). -/
def loadAs (f : Func) (t : TyId) (p : Zig.Ptr) (align : Nat) : MemM Value :=
  match tyOf f t with
  | .int s w => loadInt f s w p align
  | .bool => withBoolEnc f fun e => do pure (.bool (← @Zig.load Bool e align p))
  | .ptr .. => if f.plainPtr t || f.placeTy t then
      withPtrEnc f (StateT.lift stuck) fun e => do pure (.ptr (← @Zig.load Zig.Ptr e align p))
    else loadEnc f t p align
  | _ => loadEnc f t p align

/-- Store the operand `v`: an integer, `bool` or pointer through its ZigLean dictionary, an
aggregate, optional or slice through `encFor`'s; `undefined` makes the bytes of its type
undefined, and a constant with an `undefined` part or a NaN is stored by its bytes (`storeConst`). A NaN
that an operation made is a value, whose bits its dictionary leaves undefined; `exact := false` stores a
NaN constant as such a value too. -/
def storeAs (f : Func) (env : Env) (p : Zig.Ptr) (align : Nat) (v : Val) (exact : Bool := true) : MemM Unit :=
  match v with
  | .undef t => match tyOf f t with
    | .int s w => storeUndefInt f s w p align
    | .bool => withBoolEnc f fun e => @Zig.storeUndef Bool e align p
    | .ptr .. => if f.plainPtr t || f.placeTy t then
        withPtrEnc f (StateT.lift stuck) fun e => @Zig.storeUndef Zig.Ptr e align p
      else storeUndefEnc f t p align
    | _ => storeUndefEnc f t p align
  | v => if undefIn v || exact && nanIn f.noBody v then storeConst f (operandTy env v) p align v else do
    match ← StateT.lift (operand f env v) with
    | .int s _ x => storeInt f s x p align
    | .bool b => withBoolEnc f fun e => @Zig.store Bool e align p b
    -- A nullable pointer has a dictionary of its own (`Zig.nullablePtrEnc`).
    | .ptr q =>
      if (operandTy env v).any f.nullPtr then storeEnc f (operandTy env v) p align (.ptr q)
        else withPtrEnc f (StateT.lift stuck) fun e => @Zig.store Zig.Ptr e align p q
    -- An aggregate, optional or slice of the operand's type.
    | w => storeEnc f (operandTy env v) p align w

/-- Load from the place `pl` behind the pointer `q` of alignment `align`: the bits of its host
(`BitRule.load`), or the value in its own cell, whose alignment is what `align` leaves at its offset. -/
def loadPlace (f : Func) (pl : Place) (align : Nat) (q : Zig.Ptr) : MemM Value :=
  match pl with
  | .bits r host off d => @BitRule.load r (byteOrder f) Value d.bits d.inst host align off q
  | .cell t off => loadAs f t (q.add off) (Nat.gcd align off)

/-- Store the operand `v` to the place `pl` behind the pointer `q` of alignment `align`: its bits
(`BitRule.store`; `undefined` makes them undefined), or its bytes in its own cell. A value that is
not of the dictionary's type is stuck. `exact` is `storeAs`'s. -/
def storePlace (f : Func) (env : Env) (pl : Place) (align : Nat) (q : Zig.Ptr) (v : Val) (exact : Bool := true) :
    MemM Unit :=
  match pl with
  | .bits r host off d => match v with
    | .undef _ => r.storeUndef (byteOrder f) d.bits host align off q
    | v => do
      let x ← StateT.lift (operand f env v)
      if d.ok x then @BitRule.store r (byteOrder f) Value d.bits d.inst host align off q x
      else StateT.lift stuck
  | .cell _ off => storeAs f env (q.add off) (Nat.gcd align off) v exact

/-- The place of lane `k`, known at run time, of the vector that a pointer of the type `t` and alignment
`align` points to (`vector_store_elem`, `v[k] = x`), with the alignment of the access: the one that a
pointer to that lane names (`place?`), so its bits in the vector's integer, or its cell at its stride,
at the alignment that every lane has (`Zig.storeLaneAtOf`, `Zig.storeCellAt`). `none` for a vector whose export
gives it neither layout. -/
def laneAt? (f : Func) (t : TyId) (align : Nat) (k : Nat) : Option (Place × Nat) :=
  match pointee? f t with
  | none => none
  | some vt => match f.types[vt]?, f.layouts[vt]? with
    | some (.vector n c), some l =>
      if l.stridedLanes && !(f.types[c]? matches some .bool) then
        (layoutOf f c).map fun (size, _) => (.cell c (k * size), Nat.gcd align size)
      else if l.packedLanes || l.stridedLanes then
        (packable? f c).map fun d =>
          (.bits .lane ((n * d.bits + 7) / 8) (Zig.laneBitOf (byteOrder f) n d.bits k) d, align)
      else none
    | _, _ => none

/-! ## Optionals in memory

`is_null_ptr`, `is_non_null_ptr` and the payload pointers of an optional `?T` behind a pointer,
as the generated code makes them (`Emit.lean`'s `isNullPtr` and `optPayloadPtr` arms): a payload
that is no pointer has a flag byte after it (`Zig.optIsSome`, `Zig.optSetSome`, at the size of
the payload's memory dictionary); an optional plain pointer or slice (`ptrOpt`) is null when its
item pointer is, so it is loaded whole (`loadEnc`), and the store of its payload makes it
non-null; an optional error set is null when its error code is 0 (`Zig.optionalErrorIsSomeW`), and
the store of its payload makes it non-null too. An optional C or `allowzero` pointer has the flag
byte. A `?noreturn` has no bytes and is always null (`optNever`): it is loaded whole, and no payload can be
stored. -/

/-- The memory dictionary of the payload of the optional type `o` with a flag byte, when `o` has one
(`encFor`); an optional error set has no flag byte (`optErrIn?`). -/
def payloadEnc? (f : Func) (o : TyId) : Option (Zig.Enc Value) :=
  match encFor f o, f.types[o]? with
  | some _, some (.optional c) =>
    if f.types[c]? matches some (.errorSet _) then none else encOf f.noBody (f.types.size + 1) c
  | _, _ => none

/-- The stored form of the optional error set type `o` (`optErr?`), when `o` has a memory dictionary
here (`encFor`). -/
def optErrIn? (f : Func) (o : TyId) : Option (Nat × Zig.ErrorDomain) :=
  if (encFor f o).isSome then optErr? f o else none

/-- Is the optional of type `o` at `q` (alignment `a`) non-null? -/
def optIsSomeAt (f : Func) (o : TyId) (q : Zig.Ptr) (a : Nat) : MemM Bool :=
  match optErrIn? f o with
  | some (b, d) => Zig.optionalErrorIsSomeW b d a q
  | none =>
    if plainOpt f o then
      match payloadEnc? f o with
      | some e => @Zig.optIsSome Value e q
      | none => if optNever f o then do
          let v ← loadEnc f o q a
          StateT.lift (v.optIsSome false)
        else StateT.lift stuck
    else if ptrOpt f o then do
      let v ← loadEnc f o q a
      StateT.lift (v.optIsSome true)
    else StateT.lift stuck

/-- `optional_payload_ptr_set`: the flag byte of the optional of type `o` at `q` is set (an
optional pointer, slice or error set has none: the store of the payload makes it non-null); the
payload pointer is `q`, with the result's type `same` (`sameAddr`; the write of a flag byte checks the
address itself). -/
def optSetSomeAt (f : Func) (o : TyId) (q : Zig.Ptr) (same : MemM Zig.Ptr) : MemM Zig.Ptr :=
  if (optErrIn? f o).isSome then same
  else if plainOpt f o then
    match payloadEnc? f o with
    | some e => @Zig.optSetSome Value e q
    | none => if optNever f o then same else StateT.lift stuck
  else if ptrOpt f o then same
  else StateT.lift stuck

/-! ## Error unions in memory

`is_err_ptr`, `is_non_err_ptr`, the two unwraps through a pointer, `errunion_payload_ptr_set` and
`try_ptr` of an error union `E!T` behind a pointer, as the generated code makes them (`Emit.lean`'s
`isErrPtr` and `tryPtr` arms): ZigLean's `errIsErrAtW` & co. at the profile's error width and the
payload's memory dictionary, which read or write only the error code and form the payload's address
(`Zig.ptrProject`), so an undefined payload is no error. An error code outside the declared set is
`.unspecified` (`finiteErrIsErrAtW` & co.). -/

/-- The parts of the error union type `u` in memory: the error width, the declared errors (`none`:
any) and the payload's dictionary; `none` when `u` has no memory dictionary here (`encFor`). -/
def errUnionAt? (f : Func) (u : TyId) : Option (Nat × Option Zig.ErrorDomain × Zig.Enc Value) :=
  match encFor f u, f.types[u]? with
  | some _, some (.errorUnion s p) =>
    match errCodes? f s, payloadOrNever f u (encOf f.noBody (f.types.size + 1) p) with
    | some (b, d), some e => some (b, d, e)
    | _, _ => none
  | _, _ => none

/-- `is_err_ptr`: does the error union of type `u` at `q` (alignment `a`) hold an error? -/
def errIsErrAt (f : Func) (u : TyId) (q : Zig.Ptr) (a : Nat) : MemM Bool :=
  match errUnionAt? f u with
  | some (b, some d, e) => @Zig.finiteErrIsErrAtW b d Value e a q
  | some (b, none, e) => @Zig.errIsErrAtW b Value e a q
  | none => StateT.lift stuck

/-- `unwrap_errunion_err_ptr`: the error of the error union of type `u` at `q`. -/
def errCodeAt (f : Func) (u : TyId) (q : Zig.Ptr) (a : Nat) : MemM Value :=
  match errUnionAt? f u with
  | some (b, some d, e) => do pure (.errName (← @Zig.finiteErrCodeAtW b d Value e a q))
  | some (b, none, e) => do pure (.errName (← @Zig.errCodeAtW b Value e a q))
  | none => StateT.lift stuck

/-- `unwrap_errunion_payload_ptr` of a pointer of the type `t`, with the result type `rt`: the address
of the payload of the error union of type `u` at `q`;
with `set` (`errunion_payload_ptr_set`) the error code is set to 0 first. -/
def errPayloadAt (f : Func) (t rt u : TyId) (set : Bool) (q : Zig.Ptr) (a : Nat) : MemM Zig.Ptr :=
  match errUnionAt? f u with
  | some (b, _, e) =>
    if set then @Zig.errSetOkW b Value e a q else projectTo f t rt q (@Zig.errPayloadPtrW b Value e)
  | none => StateT.lift stuck

/-- `try_ptr`'s test of the error union of type `u` at `q`: its error, or the address of its
payload, as an error union of a pointer. -/
def tryPayloadAt (f : Func) (u : TyId) (q : Zig.Ptr) (a : Nat) : MemM Value :=
  let run (x : MemM (Except Zig.ErrName Zig.Ptr)) : MemM Value := do
    match ← x with
    | .ok r => pure (.errOk (.ptr r))
    | .error n => pure (.errErr n)
  match errUnionAt? f u with
  | some (b, some d, e) => run (@Zig.finiteTryPayloadPtrW b d Value e a q)
  | some (b, none, e) => run (@Zig.tryPayloadPtrW b Value e a q)
  | none => StateT.lift stuck

/-! ## Pointers and addresses

`@intFromPtr`, `@ptrFromInt`, `@ptrCast` and `@alignCast` between plain pointers are `bitcast`s.
Each is the composition of ZigLean primitives that the generated code makes for it (the
`bitcast` arm of `Air2Lean/Emit.lean`): an address is `Zig.ptrAddr`, the address assignment of
the memory (SEM-02, SEM-07); a pointer from an address is `Zig.ptrFromAddr`, the provenance of the
block that covers it (ALC-08), after `Zig.checkAddr`; a stricter alignment is `Zig.checkAlign`. -/

/-- The target's pointer width when `t` is its `usize`, the integer of `@intFromPtr` and
`@ptrFromInt`; `none` for every other type. -/
def usizeOf? (f : Func) (t : TyId) : Option PtrWidth :=
  match intTy? f t with
  | some (false, w) =>
    if w = 64 ∧ f.dialect.ptrBytes = 8 then some .w64
    else if w = 32 ∧ f.dialect.ptrBytes = 4 then some .w32
    else none
  | _ => none

/-- `@intFromPtr` of `p` at the pointer width `w`, as the generated code computes it: on a 64-bit
target the address as a `u64` (`BitVec.ofInt` of `Zig.ptrAddr`), on a 32-bit one
`Zig.ptrAddrOf`, which leaves an address past the 32-bit address space unspecified. -/
def addrOf (p : Zig.Ptr) : PtrWidth → MemM Value
  | .w64 => do pure (.int false 64 (BitVec.ofInt 64 (← Zig.ptrAddr p)))
  | .w32 => do pure (.int false 32 (← Zig.ptrAddrOf .w32 p))

/-- `@ptrFromInt` of the address `n` to a plain pointer of alignment `align`: address zero and a
misaligned address are illegal behaviour that only Sema's checks catch (`Zig.checkAddr`), and the
pointer has the provenance of the block that covers `n`, or none (`Zig.ptrFromAddr`, ALC-08). -/
def ptrOfAddr (align n : Nat) : MemM Value := do
  Zig.checkAddr align true n
  pure (.ptr (← Zig.ptrFromAddr n))

/-- `@ptrFromInt` to a nullable pointer: address zero is a value, without provenance
(`Zig.ptrFromAddrNullable`). -/
def nullPtrOfAddr (align n : Nat) : MemM Value := do
  Zig.checkAddr align false n
  pure (.ptr (← Zig.ptrFromAddrNullable n))

/-- A cast of the pointer `q` of alignment `a` to a pointer type of alignment `b`: to a stricter
alignment (`@alignCast`) a misaligned address is illegal behaviour that only Sema's check catches
(`Zig.checkAlign`); otherwise the pointer is unchanged. -/
def alignTo (a b : Nat) (q : Zig.Ptr) : MemM Value := do
  if a < b then Zig.checkAlign b q
  pure (.ptr q)

/-- The pointer or `?*T` operand `v` of a cast, as the generated code's `Option Zig.Ptr`, with its
alignment (`castAlignOf`): a pointer (`Func.ptrTy`) is `some`. -/
def optPtrOperand (f : Func) (env : Env) (v : Val) : Result (Option Zig.Ptr × Nat) := do
  match operandTy env v with
  | some t =>
    if f.ptrTy t then do
      let (p, a) ← castOperand f env v
      pure (some p, a)
    else match f.types[t]? with
      | some (.optional c) => match f.ptrTy c, castAlignOf f c, ← operand f env v with
        | true, some a, .optSome (.ptr p) => pure (some p, a)
        | true, some a, .optNone => pure (none, a)
        | _, _, _ => stuck
      | _ => stuck
  | none => stuck

/-- The optional pointer operand `v` of a comparison (`ptrVal`). -/
def optPtrVal (f : Func) (env : Env) (v : Val) : Result (Option Zig.Ptr) := do
  match (operandTy env v).bind (f.types[·]?) with
  | some (.optional c) => match f.ptrTy c, ← operand f env v with
    | true, .optSome (.ptr p) => pure (some p)
    | true, .optNone => pure none
    | _, _ => stuck
  | _ => stuck

/-- Is `t` an optional plain pointer: `?*T`, a value `Option Zig.Ptr` whose `none` is address zero? -/
def plainOptPtr (f : Func) (t : TyId) : Bool := ptrOpt f t && optPtrTy f t

/-- The alignment of the pointer in the optional type `t`, for a cast (`castAlignOf`). -/
def optAlignOf (f : Func) (t : TyId) : Option Nat := (optPayloadTy? f t).bind (castAlignOf f)

/-- `@ptrFromInt` to a `?*T` of alignment `align`: address zero is `null` (`Zig.optPtrFromAddr`). -/
def optPtrOfAddr (align n : Nat) : MemM Value := do
  Zig.checkAddr align false n
  pure (match ← Zig.optPtrFromAddr n with
    | some p => .optSome (.ptr p)
    | none => .optNone)

/-- The alignment of the slice or optional slice type `t` when a cast from the type `s`, a slice or
optional slice of a lower alignment, must check it (`sliceCast`); a cast of an optional slice to a
slice is none. -/
def sliceCast? (f : Func) (s t : TyId) : Option Nat :=
  match castOf? f s, castOf? f t with
  | some (a, true), some (b, true) => if a < b && (ptrOpt f t || !ptrOpt f s) then some b else none
  | _, _ => none

/-- The cast of the slice or optional slice `v` to the type `t` of the stricter alignment `b`: a
misaligned address (not `null`) is illegal behaviour that only Sema's check catches (`Zig.checkAlign`);
then the value as `optCast` gives it. -/
def sliceCast (f : Func) (t : TyId) (b : Nat) (v : Value) : MemM Value :=
  match v with
  | .slice s => do
    Zig.checkAlign b s.ptr
    pure (if ptrOpt f t then .optSome (.slice s) else .slice s)
  | .optSome (.slice s) => do
    Zig.checkAlign b s.ptr
    pure (.optSome (.slice s))
  | .optNone => pure .optNone
  | _ => StateT.lift stuck

/-- The casts with a nullable or an optional pointer on one side, from the type `s` to the type `t`
(`nullCast`). -/
inductive NullCast where
  /-- From a pointer or `?*T` to a nullable pointer: `null` is address zero. -/
  | toNull
  /-- To a plain pointer: address zero is illegal behaviour. -/
  | toPlain
  /-- To a `?*T`: address zero is `null`. -/
  | toOpt
  /-- From a `?*T` to a plain pointer: `null` is illegal behaviour. -/
  | unwrap
  /-- From a plain pointer or a `?*T` to a `?*U` of a stricter alignment. -/
  | wrap
  /-- From a `?*T` to `usize` (`@intFromPtr`): the address, 0 for `null`. -/
  | addr (w : PtrWidth)

/-- The kind of the cast from the type `s` to the type `t`, when a nullable pointer or a `?*T` (`ptrOpt`)
is on one side and the other is a pointer, a `?*T` or, of a `?*T`, `usize`, with the alignment of `t`
(0, which checks nothing, for `usize`). A cast to a `?*U` whose alignment is no stricter is `optCast`'s. -/
def nullCast? (f : Func) (s t : TyId) : Option (NullCast × Nat) :=
  let opt := plainOptPtr f
  if f.nullPtr t then
    if f.ptrTy s || opt s then (castAlignOf f t).map (NullCast.toNull, ·) else none
  else if f.nullPtr s then
    if f.plainPtr t then (castAlignOf f t).map (NullCast.toPlain, ·)
    else if opt t then (optAlignOf f t).map (NullCast.toOpt, ·)
    else none
  else if opt t then
    match if opt s then optAlignOf f s else if f.plainPtr s then castAlignOf f s else none, optAlignOf f t with
    | some a, some b => if a < b then some (.wrap, b) else none
    | _, _ => none
  else if opt s then
    if f.plainPtr t then (castAlignOf f t).map (NullCast.unwrap, ·)
    else (usizeOf? f t).map (NullCast.addr ·, 0)
  else none

/-- An error union as a value (the encoding of a generated `Except Zig.ErrName α`). -/
def Value.ofExcept {α : Type} (g : α → Value) : Except Zig.ErrName α → Value
  | .ok a => .errOk (g a)
  | .error n => .errErr n

/-- The conversion of the cast `c` of `q`. -/
def nullConv (c : NullCast) (q : Option Zig.Ptr) : MemM Value :=
  match c, q with
  | .toNull, q => pure (.ptr (Zig.ptrOfOptional q))
  | .toPlain, some q => do pure (.ptr (← Zig.ptrRequireNonNull q))
  | .toOpt, some q => do pure (.ofOpt .ptr (← Zig.ptrToOptional q))
  | .toPlain, none | .toOpt, none => StateT.lift stuck
  | .unwrap, q => do pure (.ptr (← StateT.lift (Zig.optPtrUnwrap q)))
  | .wrap, q => pure (.ofOpt .ptr q)
  | .addr .w64, q => do pure (.int false 64 (BitVec.ofInt 64 (← Zig.optPtrAddr q)))
  | .addr .w32, q => do pure (.int false 32 (← Zig.optPtrAddrOf .w32 q))

/-- The cast `c` of `q` of alignment `a` to a type of alignment `b`, which checks the address of a
pointer (not of `null`) where `b` is stricter, before the conversion. -/
def nullCast (c : NullCast) (a b : Nat) (q : Option Zig.Ptr) : MemM Value := do
  if a < b then q.forM (Zig.checkAlign b)
  nullConv c q

/-! ## Bulk memory, slicing and parent pointers

`@memset`, `@memcpy` and `@memmove` are `Zig.memset`, `Zig.memcpy` and `Zig.memmove` over the
items of a slice, a pointer to an array or a many-item pointer (`itemsOperand`), as the
generated code calls them (the `memset` and `memcpy` arms of `Air2Lean/Emit.lean`): a value is
written through its type's memory dictionary (`itemEnc?`). A slicing is the slice of a pointer
and a length; `@fieldParentPtr` and a pointer into a slice's field are `Zig.ptrProject`s.

Where Sema's safety check is a separate instruction, the operation does not repeat it: the bounds
of a slicing (`outOfBounds`) and, for `@memcpy` and `@memmove` from a many-item pointer, the
source's length (`copyLenMismatch`), which the operand no longer has. The generated code checks
both itself (`Zig.checkSliceEnd`, the source slice's length), so it is illegal behaviour there where an
unchecked AIR slicing past the end is not yet: a run of a safe build never reaches either. -/

/-- The item type of a slice, a pointer to an array or a many-item or C pointer type `t`. A slice and
an array pointer have an item count (`countedTy`), the others have none. -/
def itemsTy? (f : Func) (t : TyId) : Option TyId :=
  if f.sliceTy t then pointee? f t
  else if f.ptrTy t then
    match tyOf f t with
    | .ptr size _ c =>
      if size == "many" || size == "c" then some c
      else match tyOf f c with
        | .array _ item _ => some item
        | _ => none
    | _ => none
  else none

/-- The operand type `t` of `itemsTy?` has an item count: a slice, or a pointer to an array. -/
def countedTy (f : Func) (t : TyId) : Bool := f.sliceTy t || (countOf? f t).isSome

/-- The items of the operand `v` (`itemsTy?`): the item pointer, the item count (the slice's
length, the array's length without its sentinel; a many-item pointer has none), the alignment of
the operand's type and the item type. -/
def itemsOperand (f : Func) (env : Env) (v : Val) :
    Result (Zig.Ptr × Option (BitVec 64) × Nat × TyId) :=
  match operandTy env v with
  | some t =>
    match itemsTy? f t with
    | some c =>
      if f.sliceTy t then do
        let (s, a) ← sliceOperand f env v
        pure (s.ptr, some s.len, a, c)
      else do
        let (q, a) ← ptrOperand f env v
        pure (q, (countOf? f t).map fun (n, _) => BitVec.ofNat 64 n, a, c)
    | none => stuck
  | none => stuck

/-- The new contents of a register local stored `v`, and the item of a `@memset` to `v`:
`undefined` makes it undefined. -/
def cellVal (f : Func) (env : Env) : Val → Result (Option Value)
  | .undef _ => pure none
  | v => some <$> operand f env v

/-- `@memset` of the `n` items of the type `t` at `p` (alignment `a`) to the operand `v`
(`undefined`: every byte undefined), a value of the item type. -/
def memsetAs (f : Func) (env : Env) (t : TyId) (p : Zig.Ptr) (n : BitVec 64) (a : Nat) (v : Val) :
    MemM Unit :=
  match itemEnc? f t with
  | some e => do
    let x ← StateT.lift (cellVal f env v)
    if x.all (valOkIn f.noBody (f.types.size + 1) t) then @Zig.memset Value e a p n x
    else StateT.lift stuck
  | none => StateT.lift stuck

/-- The dictionary of the items of the type `t` with the exact bytes of the float constant `v`, a NaN; `none`
for every other operand. The generated code fills with the exact bits of no NaN that is a part of an
aggregate, so those stay undefined. -/
def nanItem? (f : Func) (t : TyId) (v : Val) : Option (Zig.Enc Value) :=
  match v with
  | .float .. =>
    if nanIn f.noBody v then
      match itemEnc? f t, constBytes f.noBody (globalBlock f) true t v with
      | some e, some bs => some { e with encode := fun _ => bs }
      | _, _ => none
    else none
  | _ => none

/-- `@memset` of the `n` items of the type `t` at `p` to `v`: to a NaN constant's exact bytes (`nanItem?`),
or to the operand (`memsetAs`). -/
def memsetOp (f : Func) (env : Env) (t : TyId) (p : Zig.Ptr) (n : BitVec 64) (a : Nat) (v : Val) :
    MemM Unit :=
  match nanItem? f t v with
  | some e => @Zig.memset Value e a p n (some .void)
  | none => memsetAs f env t p n a v

/-- The parent check of `@fieldParentPtr` to the type `c` (`docs/illegal-behavior.md` row 40):
`some none` for an `extern` struct and an `extern` or `packed` union, which need none; `some (some (size, align))` for a parent
with no defined layout (`parentUnchecked`: an `auto` struct or union, a tuple), which must be a
live, aligned object of its size (`Zig.checkParent`); `none` for a packed struct, whose parent address
the compiler gets wrong (the checker rejects it). -/
def parentCheck? (f : Func) (c : TyId) : Option (Option (Nat × Nat)) :=
  match f.types[c]? with
  | some (.struct _ "extern" _) | some (.union _ "extern" _ _) | some (.union _ "packed" _ _) => some none
  | some t => if parentUnchecked t then (layoutOf f c).map some else none
  | none => none

/-- The parent check of `@fieldParentPtr` to `c` at `r` (`parentCheck?`). -/
def checkParentOf (f : Func) (c : TyId) (r : Zig.Ptr) : MemM Unit :=
  match parentCheck? f c with
  | some none => pure ()
  | some (some (size, align)) => Zig.checkParent size align r
  | none => StateT.lift stuck

/-- Is the operand `a` of a cast to a pointer of the alignment `b` an `undefined` pointer
(`Func.admitsUndefPtr`) of an alignment that is no weaker? To a stricter alignment the generated code writes
the operand twice (`Zig.checkAlign`), so it reads two words: outside. -/
def undefCast (f : Func) (a : Val) (b : Nat) : Bool :=
  match a with
  | .undef t => f.admitsUndefPtr t && (ptrAlignOf f t).any (b ≤ ·)
  | _ => false

/-- The alignment that a cast from the type `src` to the pointer type `t` must check (`castAlignOf`). A pointer type of
unknown alignment has none, nor has a cast of a nullable pointer to a `volatile` one, which no rule tests for null. -/
def castAlign? (f : Func) (src : Option TyId) (t : TyId) : Option Nat :=
  if f.volatileTy t && src.any f.nullable then none else castAlignOf f t

/-- A cast of the pointer `a` to a pointer of the alignment `b`. The address of a read-only copy stays the address of
that copy, and one in a register local (only to a const pointer, `readStep`) stays that. An `undefined` pointer is the
next word of the oracle (`Zig.undefPtr`): the one operand that an instruction reads it for, as `undefPtrProgram` gives
every other one this cast. -/
def castPtr (f : Func) (env : Env) (a : Val) (b : Nat) : MemM Value :=
  if undefCast f a b then do pure (.ptr (← Zig.undefPtr))
  else do
    match ← StateT.lift (operand f env a) with
    | .ref t v => pure (.ref t v)
    | .cell k pt path => pure (.cell k pt path)
    | _ => do
      let (q, al) ← StateT.lift (castOperand f env a)
      alignTo al b q

/-- The key of the `threadlocal` global `g` (`Global.tlsKey`), for a `runtime_nav_ptr` of the type `rt`, a
plain pointer to the global's type; `none` for every other type and global. -/
def navKey? (f : Func) (g : Nat) (rt : TyId) : Option Nat :=
  match f.globals[g]? with
  | some gl => if gl.threadlocal && f.plainPtr rt && pointee? f rt == some gl.ty then gl.tlsKey else none
  | none => none

/-- A field pointer of the type `rt` whose field has no offset (`fieldPtrOffset?`), from the base `q`: a
part of an `undefined` pointer is `undefined`, wherever the field is. Sema leaves such field pointers of
its placeholder (`placeholder`) behind, also one typed as a field of an optional's payload; of any
other base it is stuck. -/
def undefField (f : Func) (rt : TyId) (q : Zig.Ptr) : Result Value :=
  if q.isUndef && (ptrAlignOf f rt).isSome then pure (.ptr q) else stuck

/-- The value of an instruction that may access memory but has no control flow and makes no
call: the straight-line operations (`evalLanes`), `load`, `store`, `struct_field_ptr`, the
pointer `bitcast`s (pointer casts, `@intFromPtr`, `@ptrFromInt`), pointer comparisons, bulk
memory, slicing, parent pointers, names and the address of a `threadlocal` global. -/
def evalMem (f : Func) (env : Env) (i : Inst) : MemM Value :=
  match i.op with
  -- Through a bit-pointer or a lane pointer: the place that its type names (`loadPlace`).
  | .load p => match (operandTy env p).bind (place? f) with
    | some pl => do
      let (q, a) ← StateT.lift (fieldBaseOperand f env p)
      loadPlace f pl a q
    | none => do
      let (q, a) ← StateT.lift (ptrOperand f env p)
      loadAs f i.ty q a
  -- Through a bit-pointer or a lane pointer: the place that its type names (`storePlace`).
  | .store p v => match (operandTy env p).bind (place? f) with
    | some pl => do
      let (q, a) ← StateT.lift (fieldBaseOperand f env p)
      storePlace f env pl a q v
      pure .void
    | none => do
      let (q, a) ← StateT.lift (ptrOperand f env p)
      storeAs f env q a v
      pure .void
  -- A lane at a runtime index: an index past the lanes is illegal behaviour.
  | .vectorStoreElem p idx v => do
    let k ← StateT.lift (indexOperand f env idx)
    let (q, a) ← StateT.lift (ptrOperand f env p)
    let t := (operandTy env p).getD 0
    checkBound f t k
    match laneAt? f t a k.toNat with
    | some (pl, al) => do
      -- The generated code stores the value (`Zig.storeCellAt`): a NaN constant's bits are undefined.
      storePlace f env pl al q v (exact := false)
      pure .void
    | none => StateT.lift stuck
  -- Optionals in memory (§Optionals in memory).
  | .isNullPtr isNull p => do
    let (q, a) ← StateT.lift (ptrOperand f env p)
    match (operandTy env p).bind (pointee? f) with
    | some o => do
      let some' ← optIsSomeAt f o q a
      pure (.bool (if isNull then !some' else some'))
    | none => StateT.lift stuck
  | .optPayloadPtr set p => do
    let (q, _) ← StateT.lift (ptrOperand f env p)
    match (operandTy env p).bind (pointee? f), f.ptrTy i.ty with
    | some o, true =>
      let same := sameAddr f ((operandTy env p).getD 0) i.ty q
      if set then do pure (.ptr (← optSetSomeAt f o q same))
      else if optTy f o then do pure (.ptr (← same)) else StateT.lift stuck
    | _, _ => StateT.lift stuck
  -- Error unions in memory (§Error unions in memory).
  | .isErrPtr isErr p => do
    let (q, a) ← StateT.lift (ptrOperand f env p)
    match (operandTy env p).bind (pointee? f) with
    | some u => do
      let err ← errIsErrAt f u q a
      pure (.bool (if isErr then err else !err))
    | none => StateT.lift stuck
  | .errCodePtr p => do
    let (q, a) ← StateT.lift (ptrOperand f env p)
    match (operandTy env p).bind (pointee? f) with
    | some u => errCodeAt f u q a
    | none => StateT.lift stuck
  | .errPayloadPtr set p => do
    let (q, a) ← StateT.lift (ptrOperand f env p)
    match (operandTy env p).bind (pointee? f), f.ptrTy i.ty with
    | some u, true => do pure (.ptr (← errPayloadAt f ((operandTy env p).getD 0) i.ty u set q a))
    | _, _ => StateT.lift stuck
  -- The test of a `try_ptr` (`tryPayloadAt`); `execInst` runs the branch that it selects.
  | .tryPtr p _ => do
    let (q, a) ← StateT.lift (ptrOperand f env p)
    match (operandTy env p).bind (pointee? f), f.ptrTy i.ty with
    | some u, true => tryPayloadAt f u q a
    | _, _ => StateT.lift stuck
  -- A field of a struct at its offset, or of a packed struct (`packedFieldOffset?`), from a plain
  -- pointer or a bit-pointer.
  | .fieldPtr base idx => do
    match ← StateT.lift (operand f env base) with
    -- A field of a register local is no address in the memory.
    | .cell a pt path =>
      if (operandTy env base).any fun t => (cellField? f t idx i.ty).isSome then pure (.cell a pt (path ++ [idx]))
      else StateT.lift stuck
    -- A field of a read-only copy is the address of that field's value.
    | .ref t v => match (operandTy env base).bind fun u => if pointee? f u == some t then copyField? f u idx i.ty else none with
      | some c => do pure (.ref c (← StateT.lift (copyPart f t idx v)))
      | none => StateT.lift stuck
    | _ => do
      let (q, _) ← StateT.lift (fieldBaseOperand f env base)
      match (operandTy env base).bind (fieldPtrOffset? f · idx i.ty) with
      | some off => do pure (.ptr (← projectTo f ((operandTy env base).getD 0) i.ty q (·.add off)))
      | none => StateT.lift (undefField f i.ty q)
  -- `set_union_tag`: the tag of the tagged union at `p`, at its offset (`unionOffsets?`), the
  -- payload's bytes kept (`Emit.lean`'s `setUnionTag`). A tag that no byte stores (`soleTag`) is no write, and
  -- old AIR's vestigial write to an `extern` or `packed` union, which has no tag, does nothing.
  | .setUnionTag p tag => do
    let (q, a) ← StateT.lift (ptrOperand f env p)
    match (operandTy env p).bind (pointee? f) with
    | some u => match tyOf f u, unionOffsets? f u with
      | .union _ _ (some tt) _, some (to, _) =>
        match unionTy f u, layoutOf f tt with
        | true, some (_, ta) => do storeAs f env (q.add to) (Nat.min a ta) tag; pure .void
        | _, _ => StateT.lift stuck
      | _, _ => if untaggedUnion f u || (unionTy f u && soleTag f u tag) then pure .void else StateT.lift stuck
    | none => StateT.lift stuck
  -- To a pointer: `@ptrFromInt` of a `usize` instruction, or a pointer cast. A `bitcast`
  -- of the integer constant 0 to a pointer is Sema's placeholder for a comptime-known local
  -- (`placeholder`, `Raw.dropDeadAllocPlaceholders`), not `@ptrFromInt` (a comptime address is a
  -- pointer constant): an `undefined` pointer (`Zig.Ptr.isUndef`; which one, nothing can observe). Of
  -- another integer constant it is stuck, as a pointer cast of an integer is.
  | .bitcast _ a =>
    -- Zig 0.17.1's `&v[i]`.
    if f.laneTy i.ty then lanePtrAt f env a i.ty .void
    else match (operandTy env a).bind (nullCast? f · i.ty) with
    -- A cast with a nullable or an optional pointer on one side (`nullCast`).
    | some (c, b) => do
      let (q, al) ← StateT.lift (optPtrOperand f env a)
      nullCast c al b q
    | none =>
    if f.ptrTy i.ty || f.volatileTy i.ty then
      match castAlign? f (operandTy env a) i.ty with
      | none => StateT.lift stuck
      | some b =>
        -- A `usize` that no constant gives (a typed constant has `constTy?`): an instruction.
        match a.constTy?, (operandTy env a).bind (usizeOf? f) with
        | none, some w => do
          let n ← StateT.lift ((← StateT.lift (operand f env a)).asInt w.bits)
          if f.nullPtr i.ty then nullPtrOfAddr b n.toNat else ptrOfAddr b n.toNat
        | _, _ => if placeholder f i.ty a then pure (.ptr ⟨none, -1⟩) else castPtr f env a b
    else
      -- `@intFromPtr` of a pointer.
      match operandTy env a with
      | some t =>
        if f.ptrTy t || f.placeTy t then
          match usizeOf? f i.ty with
          | some w => do addrOf (← StateT.lift (castOperand f env a)).1 w
          | none => StateT.lift (evalPure f env i)
        else match sliceCast? f t i.ty with
        -- A slice or optional slice to one of a stricter alignment.
        | some b => do sliceCast f i.ty b (← StateT.lift (operand f env a))
        | none =>
          if plainOptPtr f i.ty then
            -- `@ptrFromInt` of a `usize` instruction to a `?*T`.
            match a.constTy?, usizeOf? f t, optAlignOf f i.ty with
            | none, some w, some b => do
              optPtrOfAddr b (← StateT.lift ((← StateT.lift (operand f env a)).asInt w.bits)).toNat
            | _, _, _ => StateT.lift (evalPure f env i)
          else StateT.lift (evalPure f env i)
      | none => StateT.lift (evalPure f env i)
  -- Pointer arithmetic is `getelementptr inbounds` (`projectTo`) by items of the result's
  -- pointee.
  | .ptrAdd sub p n => do
    let (q, _) ← StateT.lift (ptrOperand f env p)
    let k ← StateT.lift (indexOperand f env n)
    let t := (operandTy env p).getD 0
    match (pointee? f i.ty).bind (layoutOf f), f.ptrTy i.ty with
    | some (size, _), true => do pure (.ptr (← projectTo f t i.ty q (itemPtr f t sub size k)))
    | _, _ => StateT.lift stuck
  -- `slice_elem_ptr`: an index at or past the length is illegal behaviour, as for
  -- `slice_elem_val` (Sema's bounds check is a separate instruction). To a lane of a vector:
  -- `lanePtrAt`.
  | .elemPtr p idx => if f.laneTy i.ty then lanePtrAt f env p i.ty idx else do
    let k ← StateT.lift (indexOperand f env idx)
    let base ← itemBase f env p k
    let t := (operandTy env p).getD 0
    match (pointee? f i.ty).bind (layoutOf f), f.ptrTy i.ty with
    | some (size, _), true => do pure (.ptr (← projectTo f t i.ty base (itemPtr f t false size k)))
    | _, _ => StateT.lift stuck
  -- An item load reads the item pointer, without a projection of its own.
  | .ptrElemVal p idx => do
    let (q, a) ← StateT.lift (ptrOperand f env p)
    let k ← StateT.lift (indexOperand f env idx)
    match itemLayout f i.ty a with
    | some (size, align) => do
      checkCount f ((operandTy env p).getD 0) k
      loadAs f i.ty (itemPtr f ((operandTy env p).getD 0) false size k q) align
    | none => StateT.lift stuck
  -- An index past the items is illegal behaviour (`checkSliceIndex`).
  | .sliceElemVal sv idx => do
    let (s, a) ← StateT.lift (sliceOperand f env sv)
    let k ← StateT.lift (indexOperand f env idx)
    match itemLayout f i.ty a with
    | some (size, align) => do
      checkSliceIndex f ((operandTy env sv).getD 0) s.len k
      loadAs f i.ty (s.ptr.elem size k) align
    | none => StateT.lift stuck
  -- The length is a `usize` of the target (`Value.slice` keeps it as a `u64`).
  | .sliceLen sv =>
    if intTy? f i.ty == some (false, 64) then do
      pure (.int false 64 (← StateT.lift (sliceOperand f env sv)).1.len)
    else if usizeOf? f i.ty == some .w32 then do
      pure (.int false 32 ((← StateT.lift (sliceOperand f env sv)).1.len.setWidth 32))
    else StateT.lift stuck
  | .slicePtr sv =>
    if f.ptrTy i.ty && (!(operandTy env sv).any f.nullable || f.nullable i.ty) then do
      pure (.ptr (← StateT.lift (sliceOperand f env sv)).1.ptr)
    else StateT.lift stuck
  -- Bulk memory, slicing and parent pointers (§Bulk memory, slicing and parent pointers).
  | .memset dst v => do
    let (p, n, a, t) ← StateT.lift (itemsOperand f env dst)
    match n with
    | some n => do memsetOp f env t p n a v; pure .void
    | none => StateT.lift stuck
  -- The count is the destination's, else the source's; both check the source's, if it has one
  -- (`Zig.checkCopyLen`), and `@memcpy` the overlap (`Zig.memcpy`).
  | .memcpy move dst src => do
    let (dp, dn, da, t) ← StateT.lift (itemsOperand f env dst)
    let (sp, sn, sa, _) ← StateT.lift (itemsOperand f env src)
    match dn.or sn, layoutOf f t with
    | some n, some (size, _) => do
      if move then do Zig.checkCopyLen n (sn.getD n); Zig.memmove size da sa dp sp n
      else Zig.memcpy size da sa dp sp n (sn.getD n)
      pure .void
    | _, _ => StateT.lift stuck
  | .fieldParentPtr fp idx => do
    let (q, _) ← StateT.lift (ptrOperand f env fp)
    match (operandTy env fp).bind (fieldPtrOffset? f i.ty idx), pointee? f i.ty, f.ptrTy i.ty with
    | some off, some c, true => do
      let r ← projectTo f ((operandTy env fp).getD 0) i.ty q (·.add (-(off : Int)))
      checkParentOf f c r
      pure (.ptr r)
    | _, _, _ => StateT.lift stuck
  -- A slice in memory: its item pointer at offset 0, its length after it (`Zig.Enc Slice`).
  | .sliceFieldPtr len p => do
    match ← StateT.lift (operand f env p) with
    -- The pointer to a part of a read-only copy of a slice is the address of that part.
    | .ref t v => match (operandTy env p).bind fun u => if pointee? f u == some t then slicePart? f len u i.ty else none with
      | some c => do pure (.ref c (← StateT.lift (v.slicePart f len c)))
      | none => StateT.lift stuck
    -- The length of a slice in a register local is a part of it (`Value.part`).
    | .cell a pt path =>
      if len && (operandTy env p).any fun t => (lenPart? f t i.ty).isSome then pure (.cell a pt (path ++ [1]))
      else StateT.lift stuck
    | _ => do
      let (q, _) ← StateT.lift (ptrOperand f env p)
      match (operandTy env p).bind (pointee? f), f.ptrTy i.ty with
      | some s, true =>
        if f.sliceTy s then do
          pure (.ptr (← projectTo f ((operandTy env p).getD 0) i.ty q (·.add (if len then (f.dialect.ptrBytes : Int) else 0))))
        else StateT.lift stuck
      | _, _ => StateT.lift stuck
  -- `@ptrCast` of a slice to `?[]T` slices a `?[*]T`: null stays null.
  | .slice p len => if (operandTy env p).any (plainOptPtr f) then do
    let (o, _) ← StateT.lift (optPtrOperand f env p)
    let n ← StateT.lift (indexOperand f env len)
    if (optPayloadTy? f i.ty).any f.plainSlice then pure (Value.ofOpt (fun q => .slice ⟨q, n⟩) o)
    else StateT.lift stuck
  else do
    let (q, _) ← StateT.lift (ptrOperand f env p)
    let n ← StateT.lift (indexOperand f env len)
    if f.sliceTy i.ty then
      -- A slice without address zero, of a nullable pointer.
      if (operandTy env p).any f.nullable && !f.nullable i.ty then do
        let _ ← Zig.ptrNonnull q
        pure (.slice ⟨q, n⟩)
      else pure (.slice ⟨q, n⟩)
    else StateT.lift stuck
  -- The items of an array (or vector) pointer, without a sentinel.
  | .arrayToSlice p => do
    let (q, _) ← StateT.lift (ptrOperand f env p)
    match (operandTy env p).bind (countOf? f), f.sliceTy i.ty with
    | some (n, _), true => do
      let q ← sameAddr f ((operandTy env p).getD 0) i.ty q
      pure (.slice ⟨q, BitVec.ofNat 64 n⟩)
    | _, _ => StateT.lift stuck
  -- A name is a slice of its block (`Air2Lean/SemGlobals.lean`).
  | .tagName a => StateT.lift do tagNameOf f i.ty ((operandTy env a).getD 0) (← operand f env a)
  | .errorName a => StateT.lift do errorNameOf f i.ty (← operand f env a)
  -- The current thread's instance of a `threadlocal` global (`navKey?`).
  | .runtimeNavPtr g => match navKey? f g i.ty with
    | some key => do pure (.ptr (← Zig.tlsPtr key))
    | none => StateT.lift stuck
  -- `@returnAddress`: the next word of the oracle of arbitrary words, at the target's width.
  | .retAddr => match usizeOf? f i.ty with
    | some .w64 => do pure (.int false 64 (← Zig.returnAddress))
    | some .w32 => do pure (.int false 32 (← Zig.returnAddressOf .w32))
    | none => StateT.lift stuck
  -- A transcendental function reads the oracle too: a word per call (`Zig.Float.libmCall`).
  | .libm op a => match vecTy? f i.ty with
    | some (n, c) => do libmLanes f op c (← StateT.lift (laneOperand f env n a)).2
    | none => do libmScalar f op i.ty (← StateT.lift (operand f env a))
  -- A flagged float operation: a use of a region's value reads the oracle (§Flagged floats).
  | .fastBin op a b => evalFastBin f env i.ty op a b
  | .fastUn op a => evalFastUn f env i.ty op a
  -- The null tests and the unwrap of a C or `allowzero` pointer: its address (`Zig.ptrIsNull`).
  | .isNull a =>
    if (operandTy env a).any f.nullPtr then do
      pure (.bool (← Zig.ptrIsNull (← StateT.lift (ptrOperand f env a)).1))
    else StateT.lift (evalLanes f env i)
  | .isNonNull a =>
    if (operandTy env a).any f.nullPtr then do
      pure (.bool (!(← Zig.ptrIsNull (← StateT.lift (ptrOperand f env a)).1)))
    else StateT.lift (evalLanes f env i)
  | .optPayload a =>
    if (operandTy env a).any f.nullPtr then do
      pure (.ptr (← Zig.ptrRequireNonNull (← StateT.lift (ptrOperand f env a)).1))
    else StateT.lift (evalLanes f env i)
  | .cmp op a b =>
    -- Optional pointers: `null` is equal only to `null` (`Zig.optPtrEqAddr`).
    if (operandTy env a).any (optPtrTy f) then do
      let p ← StateT.lift (optPtrVal f env a)
      let q ← StateT.lift (optPtrVal f env b)
      match op with
      | .eq => do pure (.bool (← Zig.optPtrEqAddr p q))
      | .ne => do pure (.bool (!(← Zig.optPtrEqAddr p q)))
      | _ => StateT.lift stuck
    else do
    match ← StateT.lift (operand f env a) with
    | .ptr _ => do
      let p ← StateT.lift (ptrVal f env a)
      let q ← StateT.lift (ptrVal f env b)
      match op with
      | .eq => do pure (.bool (← Zig.ptrEqAddr p q))
      | .ne => do pure (.bool (!(← Zig.ptrEqAddr p q)))
      | .lt => do pure (.bool (← Zig.ptrLt p q))
      | .le => do pure (.bool (← Zig.ptrLe p q))
      | .gt => do pure (.bool (← Zig.ptrLt q p))
      | .ge => do pure (.bool (← Zig.ptrLe q p))
    | _ => StateT.lift (evalLanes f env i)
  | _ => StateT.lift (evalLanes f env i)

/-! ## Register locals

An `alloc` whose address is never taken — every use is the pointer of a `load` or `store`,
debug information, a `struct_field_ptr` of a struct or tuple whose own uses are again only these, or an
address that only reads (`readStep`: a cast to a const pointer, the pointer to a slice's length) —
is a *register local*: a cell of the frame, not a memory block (Clight's
non-addressable temporaries). Its address is unobservable, and a block for it would only shift
the ids and placement proposals of later blocks (`docs/air-semantics.md` §Locals). The test is
on the decoded AIR alone and conservative: an operation not listed in `regUse` counts as taking
the address, so the `alloc` stays a block. -/

mutual

/-- `v` does not name the instruction `a`: it is no reference to `a`, and no part of a composite
constant is one. A constant with a value names no instruction (`clearOf_of_value`, SemFree.lean). -/
def clearOf (a : InstId) : Val → Bool
  | .inst b => b != a
  | .int .. | .bool _ | .void | .undef _ | .func .. | .optNull _ | .err .. | .errUnionErr .. => true
  | .float .. | .enumTag .. | .ptrConst .. | .ptrNull _ | .ptrOther .. | .ptrInt .. => true
  | .optSome _ v | .errUnionOk _ v | .unionVal _ _ v => clearOf a v
  | .agg _ ⟨elems⟩ => clearOfs a elems
  | .sliceConst _ p n => clearOf a p && clearOf a n
termination_by structural v => v

/-- No part of an aggregate constant names `a`. -/
def clearOfs (a : InstId) : List Val → Bool
  | [] => true
  | v :: vs => clearOf a v && clearOfs a vs
termination_by structural l => l

end

/-- The operand `v` is the address of a place and uses `a` at most as that. -/
def placeUse (a : InstId) : Val → Bool
  | .inst _ => true
  | v => clearOf a v

/-- `op` uses `a` (directly, not in its nested bodies) at most as the pointer of `load`/`store`, as an output of an
assembly block or in debug information. Every operation is listed: a new one needs a row here. -/
def regUse (a : InstId) : Op → Bool
  | .arg _ | .alloc | .line _ | .dbg .. | .unreach | .trap | .«repeat» _ | .block _ | .loop _
  | .load _ | .retLoad _ => true
  -- A constant with an `undefined` part is stored by its bytes (`storeConst`), which only a block holds.
  | .store _ v => clearOf a v && !partUndef v
  | .arith _ _ x y | .div _ x y | .minMax _ x y | .bit _ x y | .cmp _ x y | .boolAnd x y
  | .boolOr x y => clearOf a x && clearOf a y
  | .not x | .intCast _ x | .trunc x | .br _ x | .ret x | .bitcast _ x | .fieldPtr x _
  | .condBr x _ _ | .sliceLen x | .slicePtr x | .isNonNull x | .isNull x | .optPayload x
  | .wrapOptional x | .isErr x | .isNonErr x | .errPayload x | .errCode x | .wrapErrPayload x
  | .wrapErr x | .«try» x _ => clearOf a x
  | .ptrAdd _ x y | .elemPtr x y | .ptrElemVal x y | .sliceElemVal x y => clearOf a x && clearOf a y
  | .divFloat x y | .shift _ x y | .withOverflow _ x y | .shlWithOverflow x y => clearOf a x && clearOf a y
  | .countBits _ x | .permuteBits _ x => clearOf a x
  | .mulAdd x y z => clearOf a x && clearOf a y && clearOf a z
  | .neg x | .abs x | .sqrt x | .floatRound _ x | .floatConv x | .floatFromInt x
  | .intFromFloat _ x => clearOf a x
  | .splat x | .reduce _ x | .arrayToVector x => clearOf a x
  | .tagName x | .errorName x | .errorsLenLe x => clearOf a x
  -- A field of a struct value and a struct of values, not of an address (`fieldPtr` is that).
  | .structFieldVal x _ => clearOf a x
  | .aggregateInit elems => elems.toList.all (clearOf a ·)
  | .select p x y => clearOf a p && clearOf a x && clearOf a y
  | .shuffle x y mask => clearOf a x && y.all (clearOf a) && (mask.toList.flatMap laneVals).all (clearOf a)
  | .call c args => clearOf a c && args.toList.all (clearOf a ·)
  | .switchBr v cs _ | .loopSwitchBr v cs _ => clearOf a v && cs.toList.all fun sc =>
      sc.items.toList.all (clearOf a ·) && sc.ranges.toList.all fun (l, h) => clearOf a l && clearOf a h
  | .switchDispatch _ v => clearOf a v
  -- An atomic op through the address itself needs a block.
  | .atomicLoad p _ => clearOf a p
  | .atomicStore p x _ | .atomicRmw _ _ p x => clearOf a p && clearOf a x
  | .cmpxchg _ p x y _ _ => clearOf a p && clearOf a x && clearOf a y
  | .setUnionTag x y | .arrayElemVal x y | .slice x y | .memset x y | .memcpy _ x y | .fastBin _ x y =>
    clearOf a x && clearOf a y
  | .libm _ x | .fastUn _ x | .isNullPtr _ x | .optPayloadPtr _ x | .tryPtr x _ | .isErrPtr _ x
  | .errPayloadPtr _ x | .errCodePtr x | .isNamedEnum x | .unionTag x | .unionInit _ x | .fieldParentPtr x _
  | .arrayToSlice x | .sliceFieldPtr _ x => clearOf a x
  | .vectorStoreElem x y z => clearOf a x && clearOf a y && clearOf a z
  | .runtimeNavPtr _ | .retAddr => true
  -- An output of a block is a place that the block writes, as the pointer of a `store`; an input is a value.
  | .asm _ _ _ outs ins => outs.toList.all (fun o => o.ref.all (placeUse a)) && ins.toList.all fun o => o.ref.all (clearOf a)

mutual

/-- The number of instructions of the body, nested bodies included, for which `P` holds. -/
def cntBody (P : Inst → Bool) : List Inst → Nat
  | [] => 0
  | i :: rest => cntInst P i + cntBody P rest
termination_by l => (sizeOf l, 0)

def cntInst (P : Inst → Bool) (i : Inst) : Nat :=
  (if P i then 1 else 0) + match _h : i.op with
    | .block b | .loop b | .«try» _ b | .tryPtr _ b => cntBody P b.toList
    | .condBr _ t e => cntBody P t.toList + cntBody P e.toList
    | .switchBr _ cs e | .loopSwitchBr _ cs e => cntCases P cs.toList + cntBody P e.toList
    | _ => 0
termination_by (sizeOf i, 1)
decreasing_by
  all_goals
    obtain ⟨id, ty, op⟩ := i
    simp only at _h
    subst _h
    simp_wf
    try simp only [sizeOf_toList]
    omega

def cntCases (P : Inst → Bool) : List SwitchCase → Nat
  | [] => 0
  | sc :: more => cntBody P sc.body.toList + cntCases P more
termination_by l => (sizeOf l, 0)
decreasing_by
  all_goals simp_wf
  all_goals try simp only [sizeOf_toList]
  all_goals (try have := sizeOf_case_body sc); omega

end

/-- The field whose pointer `op` makes from the local `a` (`struct_field_ptr`). -/
def fieldOf (a : InstId) : Op → Option Nat
  | .fieldPtr (.inst b) idx => if b == a then some idx else none
  | _ => none

/-- `i` is the pointer to a field of the local `a`, whose pointers have the type `t`. -/
def cellStep (f : Func) (a : InstId) (t : TyId) (i : Inst) : Bool :=
  (fieldOf a i.op).any fun idx => (cellField? f t idx i.ty).isSome

/-- The part of the slice at `a` whose pointer `op` makes: the length (`ptr_slice_len_ptr`, `true`) or the item
pointer (`ptr_slice_ptr_ptr`). -/
def slicePartOf (a : InstId) : Op → Option Bool
  | .sliceFieldPtr len (.inst b) => if b == a then some len else none
  | _ => none

/-- `i` is the pointer to a part of the slice at `a`, whose pointers have the type `t`. -/
def sliceStep (f : Func) (a : InstId) (t : TyId) (i : Inst) : Bool :=
  (slicePartOf a i.op).any fun len => (slicePart? f len t i.ty).isSome

/-- `i` is the pointer to a field of the read-only copy at `a`, whose pointers have the type `t`. -/
def copyStep (f : Func) (a : InstId) (t : TyId) (i : Inst) : Bool :=
  (fieldOf a i.op).any fun idx => (copyField? f t idx i.ty).isSome

/-- The uses that keep an address out of the memory: the operations `use` of the address itself, the
pointers to the fields of its place (`cellStep`) and, with `copy`, those of a read-only copy: to a field of a
union or a padded `packed` struct too (`copyStep`), and to the length or the item pointer of a slice (`sliceStep`).
With `read`, a pointer to a field of a `packed` struct is one of a place too, and an address may be made into one that
only reads (`readStep`), whose uses are then `reads`. -/
structure Uses where
  use : InstId → Op → Bool
  copy : Bool
  read : Bool

/-- `op` uses `b` at most as the pointer of a `load`, or in debug information: as `regUse`, but for a write
through it, an assembly block's included, and a `ret_load`. -/
def readUse (b : InstId) : Op → Bool
  | .store x y | .setUnionTag x y => clearOf b x && clearOf b y
  | .retLoad x => clearOf b x
  | .asm _ _ _ outs ins => (outs.toList ++ ins.toList).all fun o => o.ref.all (clearOf b)
  | op => regUse b op

/-- The uses of an address that `readStep` makes from one with the uses `u`: none that writes. -/
def Uses.reads (u : Uses) : Uses := { u with use := readUse }

/-- The uses of an address of a register local that is used in place. The item pointer of a slice is no part of a
cell (`Value.part`), nor is a field of a union. -/
def regUses : Uses := ⟨regUse, false, false⟩

/-- `op` uses `a` as `regUse` says, and stores no `undefined` there: the undefined bytes of a place that is a part of
others' bytes (a field of a `packed` struct), or that is read through another pointer, are the memory's. -/
def valueUse (a : InstId) : Op → Bool
  | .store p (.undef _) => clearOf a p
  | op => regUse a op

/-- As `regUses`, for a local that no `undefined` is stored to (`valueUse`): it may be a `packed` struct that is used
field by field, and its address may be read through a const pointer or a pointer to a slice's length. -/
def valueUses : Uses := ⟨valueUse, false, true⟩

/-- `i` is the pointer to a part of the place `a`, whose pointers have the type `t`. -/
def partStep (u : Uses) (f : Func) (a : InstId) (t : TyId) (i : Inst) : Bool :=
  (cellStep f a t i && (u.read || !toPacked f t)) || (u.copy && (copyStep f a t i || sliceStep f a t i))

/-- `op` casts the address `a`. -/
def copyCast (a : InstId) : Op → Bool
  | .bitcast _ (.inst b) => b == a
  | _ => false

/-- The type `t` of a cast of a local's address, of the type `pt`: a const plain pointer
(so neither `volatile` nor a bit-pointer) to the same pointee, of at most the address's alignment: a
cast to a stricter one is illegal at a misaligned address (`alignTo`), which a local that is no block does not have. -/
def copyPtr (f : Func) (pt t : TyId) : Bool :=
  f.plainPtr t && alignedAt f pt t 0 && match tyOf f t, pointee? f pt with
    | .ptr _ true c, some d => c == d
    | _, _ => false

/-- `i` makes from `a`, an address of the type `t`, one that only reads: a cast to a const pointer (`copyPtr`), or the
pointer to the length of a slice (`lenPart?`). -/
def readStep (f : Func) (a : InstId) (t : TyId) (i : Inst) : Bool :=
  (copyCast a i.op && f.plainPtr t && copyPtr f t i.ty) || (slicePartOf a i.op == some true && (lenPart? f t i.ty).isSome)

mutual

/-- No instruction of `f` uses `a`, an address of the type `t`, but as `u` admits, as the base of a pointer
to a part (`partStep`) that is used as `a` is, or of an address that only reads (`readStep`). The fuel bounds the
nesting of these. -/
def onlyUses (u : Uses) (f : Func) : Nat → InstId → TyId → Bool
  | 0, _, _ => false
  | n + 1, a, t => cntBody (fun i => notUse u f n a t i) f.body.toList == 0

/-- The test that `onlyUses` counts, a definition of its own as those of `copyAlloc` are. -/
def notUse (u : Uses) (f : Func) (n : Nat) (a : InstId) (t : TyId) (i : Inst) : Bool :=
  !(u.use a i.op || (partStep u f a t i && onlyUses u f n i.id i.ty) ||
    (u.read && readStep f a t i && onlyUses u.reads f n i.id i.ty))

end

/-- The value of the type `t` without bits: `void`, a zero-bit integer, an enum with a zero-bit tag
(the tag 0, if it is a value), and an array, a vector, a struct or a tuple of these (an array or
vector without items of any type). It is the only value of the type (`unitVal?_unique`). `none` for
every other type, also for a `packed` struct and a union without bits (fail closed). The fuel bounds
the nesting, as in `valOkIn`. -/
def unitVal? (f : Func) : Nat → TyId → Option Value
  | 0, _ => none
  | n + 1, t =>
    let items (len : Nat) (c : TyId) : Option Value :=
      if len == 0 then some .aggNil
      else (unitVal? f n c).map fun v => .ofList (List.replicate len v)
    match f.types[t]? with
    | some .void => some .void
    | some (.int s 0) => some (.int s 0 0)
    | some (.enum _ tag exhaustive fields) => match f.types[tag]? with
      | some (.int s 0) =>
        if !exhaustive || (Value.int s 0 0).named fields then some (.int s 0 0) else none
      | _ => none
    | some (.array len c sentinel) => items (len + if sentinel then 1 else 0) c
    | some (.vector len c) => items len c
    | some (.struct _ layout fields) =>
      if layout == "packed" then none
      else (fields.toList.mapM fun ft => unitVal? f n ft.2).map .ofList
    | some (.tuple fields) => (fields.toList.mapM (unitVal? f n)).map .ofList
    | _ => none

/-- The length of a slice as a `usize` of `ptrBytes` bytes, as `slice_len` gives it (`Value.lenAs`). -/
def lenVal (ptrBytes : Nat) (n : BitVec 64) : Value :=
  if ptrBytes == 8 then .int false 64 n else .int false (8 * ptrBytes) (n.setWidth _)

/-- The part of `v` that `path` leads to: `.undef` below an undefined field, `none` if `v` has no such
part. Of a slice, only its length is one, the part 1 (`lenPart?`). -/
def Value.part (ptrBytes : Nat) : List Nat → Value → Option Value
  | [], v => some v
  | k :: path, v => match v with
    | .undef => some .undef
    | .slice s => if k == 1 && path.isEmpty then some (lenVal ptrBytes s.len) else none
    | v => ((v.items?).bind (·[k]?)).bind (Value.part ptrBytes path)

/-- Is a part of `v`, of the type `t`, undefined that has bits? The fuel bounds the nesting. -/
def Value.undefBits (f : Func) : Nat → TyId → Value → Bool
  | 0, _, _ => false
  | n + 1, t, v => match v with
    -- An expression has bits, though its type has no layout.
    | .undef => (exprTy? f (lanedTy? f t).2).isSome || (layoutOf f t).any fun (size, _) => size != 0
    | v => match cellFields? f t, v.items? with
      | some cs, some vs => (List.zipWith (Value.undefBits f n) cs.toList vs).any id
      | _, _ => false

/-- `v`, of the type `t`, with the one value of its type (`unitVal?`) in the place of each undefined part
without bits, at any depth. Sema emits no store to such a part (`Sema.storePtr2`), and a `load` of it through
the memory reads no byte, so it is never undefined. The fuel bounds the nesting. -/
def Value.withUnits (f : Func) : Nat → TyId → Value → Value
  | 0, _, v => v
  | n + 1, t, v => match v with
    | .undef => (unitVal? f (n + 1) t).getD .undef
    | v => match cellFields? f t, v.items? with
      | some cs, some vs => .ofList (List.zipWith (Value.withUnits f n) cs.toList vs)
      | _, _ => v

/-- A load of the part `path` of a register local, of the type `t`: its value, where a part without bits has
the one value of its type (`Value.withUnits`); `.unspecified` if a part of it with bits is undefined, as undefined
bytes read through `Zig.load`. Stuck at an undefined part without bits that `unitVal?` has no value for (a `packed`
struct): it is not illegal in Zig. -/
def cellRead (f : Func) (t : TyId) (c : Option Value) (path : List Nat) : Result Value :=
  match (c.getD .undef).part f.dialect.ptrBytes path with
  | some w =>
    if valOk (tyOf f t) w then pure w
    else if valOk (tyOf f t) (w.withUnits f.noBody (f.types.size + 1) t) then pure (w.withUnits f.noBody (f.types.size + 1) t)
    else if w.undefBits f.noBody (f.types.size + 1) t then throw .unspecified else stuck
  | none => stuck

/-- `v`, of the type `t`, with `w` in the place of its part `path`. The other fields of an undefined
struct stay undefined. -/
def Value.setPart (f : Func) (w : Value) : List Nat → TyId → Value → Option Value
  | [], _, _ => some w
  | k :: path, t, v =>
    (cellFields? f t).bind fun cs => (cs[k]?).bind fun c =>
      (match v with
        | .undef => some (List.replicate cs.size Value.undef)
        | v => v.items?).bind fun vs => (vs[k]?).bind fun u =>
          (Value.setPart f w path c u).map fun u => .ofList (vs.set k u)

/-- The contents of a register local, whose `alloc` has the type `pt`, after the store of `x` (`none`:
`undefined`) to its part `path`. -/
def cellWrite (f : Func) (pt : TyId) (c x : Option Value) : List Nat → Result (Option Value)
  | [] => pure x
  | k :: path => match (pointee? f pt).bind fun t => Value.setPart f (x.getD .undef) (k :: path) t (c.getD .undef) with
    | some v => pure (some v)
    | none => stuck

/-! ### Read-only copies

Sema lowers `&v` of a constant value `v` to a copy: `alloc`, one `store` of `v`, and casts to const
pointers, which `load`s read. Such a copy's address is unobservable too, and it is no memory block
either (`Value.ref`). The test is on the decoded AIR alone, like `regAlloc`, and conservative: a
use that is not listed leaves the `alloc` a block. -/

/-- The uses of an address of a read-only copy: a `load`, or a pointer to a part of it, the length and the item
pointer of a slice included. -/
def readUses : Uses := ⟨readUse, true, false⟩

/-- `op` gives the copy `a` its value: a `store` to it of an instruction's value. -/
def copyStore (a : InstId) : Op → Bool
  | .store (.inst b) (.inst y) => b == a && y != a
  | _ => false

/-- `op` uses the copy `a` at most in debug information. -/
def otherUse (a : InstId) : Op → Bool
  | .load p => clearOf a p
  | op => readUse a op

/-- `i` is no use of the copy `a` of the type `pt`, or one that a read-only copy may have: the store
of its value, a cast to a const pointer, or debug information. -/
def copyUse (f : Func) (a : InstId) (pt : TyId) (i : Inst) : Bool :=
  copyStore a i.op || (copyCast a i.op && copyPtr f pt i.ty) || otherUse a i.op

/-- The tests that `copyAlloc` counts, each a definition of its own: `simp` unfolds it on an
instruction only, so a certificate evaluates `copyAlloc` one instruction at a time. -/
def givesCopy (a : InstId) (i : Inst) : Bool := copyStore a i.op

def notCopy (f : Func) (a : InstId) (pt : TyId) (i : Inst) : Bool := !copyUse f a pt i

def castUsed (f : Func) (a : InstId) (i : Inst) : Bool :=
  copyCast a i.op && !onlyUses readUses f (f.types.size + 1) i.id i.ty

/-- The `alloc` `a` of the plain pointer type `pt` of `f` is a read-only copy: one `store` in the whole
body gives it its value, that of an instruction; every other use casts it to a const pointer of the
same pointee and no stricter alignment; and such a cast is only the pointer of a `load`, or the base of a
pointer to a field or to a part of a slice that is used as the cast is (`onlyUses`). -/
def copyAlloc (f : Func) (a : InstId) (pt : TyId) : Bool :=
  let l := f.body.toList
  f.plainPtr pt &&
  cntBody (givesCopy a) l == 1 && cntBody (notCopy f a pt) l == 0 && cntBody (castUsed f a) l == 0

/-- The `alloc` `a` of `f`, of the pointer type `t`, is a register local: its address is used in place (`regUses`), or
it is no read-only copy, whose address is a value already, and its address is used in place or read through a const
pointer or a pointer to a slice's length (`valueUses`). -/
def regAlloc (f : Func) (a : InstId) (t : TyId) : Bool :=
  onlyUses regUses f (f.types.size + 1) a t ||
    (!copyAlloc f a t && onlyUses valueUses f (f.types.size + 1) a t)

/-- Is `a` the address of a register local of `f`, or of a part of one (`Value.cell`)? `inst`: the
instruction of each id. The fuel bounds the nesting of the parts. -/
def cellPtr (f : Func) (inst : InstId → Option Inst) : Nat → InstId → Bool
  | 0, _ => false
  | n + 1, a => (inst a).any fun i => match i.op with
    | .alloc => regAlloc f a i.ty
    | .fieldPtr (.inst b) _ | .bitcast _ (.inst b) | .sliceFieldPtr _ (.inst b) => cellPtr f inst n b
    | _ => false

/-- Is `a` an address outside the memory: of a register local or of a part of one (`cellPtr`), or of a read-only
copy, its casts and parts included (`Value.refNew`, `Value.ref`)? No access through it needs a memory dictionary.
`inst` and the fuel: as in `cellPtr`. -/
def noMemPtr (f : Func) (inst : InstId → Option Inst) : Nat → InstId → Bool
  | 0, _ => false
  | n + 1, a => (inst a).any fun i => match i.op with
    | .alloc => regAlloc f a i.ty || copyAlloc f a i.ty
    | .bitcast _ (.inst b) | .fieldPtr (.inst b) _ | .sliceFieldPtr _ (.inst b) => noMemPtr f inst n b
    | _ => false

/-! ### Addressable locals

Every other `alloc` is a stack block. The function allocates all of them when it is entered, in the
order of the `alloc`s in the body, nested bodies included, and an `alloc` gives the address of its
block: native code reserves a frame in one step, and a local in a loop has one place, whose bytes the
next iteration finds. A local that a run does not reach is charged to the stack budget too
(`docs/air-semantics.md` §Locals). -/

mutual

/-- The `alloc`s of the body, nested bodies included, in order. -/
def allocsBody : List Inst → List Inst
  | [] => []
  | i :: rest => allocsInst i ++ allocsBody rest
termination_by l => (sizeOf l, 0)

def allocsInst (i : Inst) : List Inst :=
  match _h : i.op with
    | .alloc => [i]
    | .block b | .loop b | .«try» _ b | .tryPtr _ b => allocsBody b.toList
    | .condBr _ t e => allocsBody t.toList ++ allocsBody e.toList
    | .switchBr _ cs e | .loopSwitchBr _ cs e => allocsCases cs.toList ++ allocsBody e.toList
    | _ => []
termination_by (sizeOf i, 1)
decreasing_by
  all_goals
    obtain ⟨id, ty, op⟩ := i
    simp only at _h
    subst _h
    simp_wf
    try simp only [sizeOf_toList]
    omega

def allocsCases : List SwitchCase → List Inst
  | [] => []
  | sc :: more => allocsBody sc.body.toList ++ allocsCases more
termination_by l => (sizeOf l, 0)
decreasing_by
  all_goals simp_wf
  all_goals try simp only [sizeOf_toList]
  all_goals (try have := sizeOf_case_body sc); omega

end

/-- The block of the `alloc` `i` of `f`: its size, and the alignment of the pointer type, `align(N)`
included (MM-1). `none` for a register local, a read-only copy, and a type without a layout, whose
`alloc` is stuck. -/
def slotOf (f : Func) (i : Inst) : Option (InstId × Nat × Nat) :=
  if regAlloc f i.id i.ty || copyAlloc f i.id i.ty then none
  else match (pointee? f i.ty).bind (layoutOf f), ptrAlignOf f i.ty with
    | some (size, _), some align => some (i.id, size, align)
    | _, _ => none

/-- The stack blocks of `f`, in the order in which it allocates them. -/
def slotsOf (f : Func) : List (InstId × Nat × Nat) := (allocsBody f.body.toList).filterMap (slotOf f)

/-- Allocate the stack blocks `ss`: the frame of a function (`slotsOf`). -/
def allocSlots [Monad M] [BodyMonad M Tgt] : List (InstId × Nat × Nat) → M (List (InstId × Zig.Ptr))
  | [] => pure []
  | (a, size, align) :: ss => do
    let p ← BodyMonad.mem (Zig.allocStack size align)
    let ps ← allocSlots ss
    pure ((a, p) :: ps)

/-- What an `alloc` that is no register local binds: a read-only copy's address, or the address of its
stack block (`none` without one). -/
def allocVal? (f : Func) (slots : List (InstId × Zig.Ptr)) (i : Inst) : Option Value :=
  if copyAlloc f i.id i.ty then some .refNew else (slots.lookup i.id).map .ptr

/-- The address of the read-only copy `p` after the store of `v`: `v`'s value, of the pointee type
of `p`. -/
def refStore (f : Func) (env : Env) (p v : Val) : Result Value := do
  match (operandTy env p).bind (pointee? f), operandTy env v with
  | some t, some t' =>
    let w ← operand f env v
    if t == t' && valOk (tyOf f t) w then pure (.ref t w) else stuck
  | _, _ => stuck

/-- The type that a `ret_load` through a pointer of the type `pt` loads: the pointee, when it has
bits and the export gives its size. No instruction type names it. A result without bits has
none: a backend returns it without a load (LLVM: `ret void`), so an undefined local or an
unreadable pointer is no error there (`retUnit?`). -/
def retLoadTy? (f : Func) (pt : TyId) : Option TyId :=
  (pointee? f pt).filter fun t => match layoutOf f t with
    | some (size, _) => size != 0
    | none => false

/-- The result of a `ret_load` through a pointer of the type `pt` whose pointee has no bits
(size 0 in the export): the one value of the type. -/
def retUnit? (f : Func) (pt : TyId) : Option Value :=
  match pointee? f pt with
  | some t => match layoutOf f t with
    | some (0, _) => unitVal? f.noBody (f.types.size + 1) t
    | _ => none
  | none => none

/-- The value that `ret_load` returns: the value at the return pointer `p`, read as a `load` of
`retLoadTy?` of `p`'s type, from the cell of a register local or from memory; for a result without
bits the one value of its type (`retUnit?`), without an access: neither an undefined local nor an
unreadable pointer is an error there. -/
def retLoadVal [Monad M] [BodyMonad M Tgt] (f : Func) (env : Env) (id : InstId) (p : Val) :
    StateT Frame M Value :=
  match (operandTy env p).bind (retLoadTy? f) with
  | some t => do
    match ← liftR (operand f env p) with
    | .cell k _ path => liftR (cellRead f t ((← get).cells k) path)
    | _ => liftMem (evalMem f env ⟨id, t, .load p⟩)
  | none => match (operandTy env p).bind (retUnit? f) with
    | some v => pure v
    | none => liftR stuck

/-! ## Atomic operations

An atomic op of a concurrent body is the sync op of ZigLean that the generated code calls: the
oracle picks the message or the place (another thread can run first), then the op runs on the
memory (`ZigLean/Conc/Call.lean`, `AtomicWord.lean`, `PtrAtomic.lean`; `Endian.lean` at a
big-endian target). A body over `MemM` or without memory has none (`BodyMonad.conc`). The pointee
type decides which op it is (`atomicKind?`):

* an integer: the op on its bits, `.Max` and `.Min` by its signedness. At a big-endian target the
  value of an integer with padding bits is the low bits of its ABI integer, so a load and a store
  go through that integer (`atomicFor?`); an RMW and a `cmpxchg` have no op there (stuck);
* a `bool`, an enum, a packed struct: the op on its `Zig.Packed` bits; bits that are no value (an
  enum tag without a name) are illegal behaviour when they are read;
* `*T` and `?*T` (one or many items, address zero no value): the message is the pointer, which
  keeps its block; 64-bit targets only.

Stuck, as `Check.lean` rejects them: a `cmpxchg` and `.Max`/`.Min` where the integer has padding
bits, whose native op compares the whole ABI cell, and a load and an RMW there on a backend that
does not mask its result (`checkPaddedAtomic`); `.Max`/`.Min` on a packed struct on a backend other
than LLVM, whose order the export does not determine (`checkPackedMinMax`); any other pointee (a
float, a C pointer, a packed struct with a float or union field); an order that Sema rejects. That a
target has an instruction of the width, and that its lowering is atomic (`checkOutlineAtomic`,
`checkSeqCstLowering`), is no question of the op's meaning and stays with `Check.lean`. -/

/-- The order of an atomic op; `none` for `unordered`, which has ops of its own. -/
def orderOf? : AtomicOrder → Option Zig.AtomicOrder
  | .unordered => none
  | .monotonic => some .relaxed
  | .acquire => some .acquire
  | .release => some .release
  | .acqRel => some .acqRel
  | .seqCst => some .seqCst

/-- An order that Sema gives no load and no failed `cmpxchg` (a read alone). -/
def writeOrder : AtomicOrder → Bool
  | .release | .acqRel => true
  | _ => false

/-- An order that Sema gives no store. -/
def readOrder : AtomicOrder → Bool
  | .acquire | .acqRel => true
  | _ => false

/-- The operation of an `atomic_rmw`. -/
def rmwOf : RmwOp → Zig.RmwOp
  | .xchg => .xchg
  | .add => .add
  | .sub => .sub
  | .and => .and
  | .nand => .nand
  | .or => .or
  | .xor => .xor
  | .max => .max
  | .min => .min

/-- How an atomic op accesses its pointee. -/
inductive AtomicKind where
  /-- `uN`/`iN` whose ABI integer has `cell` bits; in `atomicFor?`'s answer, `cell` is the width of
  the integer that a load and a store access. -/
  | int (s : Bool) (w cell : Nat)
  /-- A `bool` (`cell` = 1, its byte has no undefined bits), an enum or a packed struct (`arith`: an
  RMW other than `.Xchg` exists) through its dictionary. -/
  | bits (d : PackedDict) (cell : Nat) (arith : Bool)
  /-- `*T` (`opt` = false) or `?*T`. -/
  | ptr (opt : Bool)

/-- The kind of the pointee type `t`; `none`: no atomic op on it here. -/
def atomicKind? (f : Func) (t : TyId) : Option AtomicKind :=
  let cell (w : Nat) : Option Nat :=
    (layoutOf f t).bind fun (n, _) => if 0 < w && w ≤ 8 * n then some (8 * n) else none
  match f.types[t]? with
  | some (.int s w) => (cell w).map (.int s w)
  | some .bool => some (.bits boolPacked 1 false)
  | some (.enum ..) => (packable? f t).bind fun d => (cell d.bits).map (.bits d · false)
  | some (.struct ..) => (packedStruct? f t).bind fun d => (cell d.bits).map (.bits d · true)
  | some (.ptr ..) => if f.dialect.ptrBytes == 8 && f.plainPtr t then some (.ptr false) else none
  | some (.optional c) => if f.dialect.ptrBytes == 8 && f.plainPtr c then some (.ptr true) else none
  | _ => none

/-- What an atomic op does with its pointee. -/
inductive AtomicUse where
  | load | store | rmw (op : RmwOp) | cmpxchg

/-- Has the op `u` on the kind `k` the meaning of ZigLean's op on the value's bits? -/
def atomicOk (f : Func) (u : AtomicUse) : AtomicKind → Bool
  | .int _ w cell => cellOk w cell
  | .bits d cell arith => d.det && cellOk d.bits cell && (d.bits ≤ 8 || d.bits == cell || !f.dialect.bigEndian) &&
    match u with
    | .rmw .xchg => true
    | .rmw .max | .rmw .min => arith && f.dialect.llvmLowered
    | .rmw _ => arith
    | _ => true
  | .ptr _ => match u with
    | .rmw .xchg => true
    | .rmw _ => false
    | _ => true
where
  /-- `w` value bits in a cell of `cell` bits. -/
  cellOk (w cell : Nat) : Bool := w == cell || match u with
    | .load => f.dialect.masksPadding
    | .store => true
    | .rmw .max | .rmw .min | .cmpxchg => false
    | .rmw _ => f.dialect.masksPadding && (w ≤ 8 || !f.dialect.bigEndian)

/-- The kind of the pointee type `t` for the op `u`. A load and a store access the value's bits, and
at a big-endian target the whole ABI integer (`Check.lean`'s `atomicCell?`). A certificate states
this answer once for each op. -/
def atomicFor? (f : Func) (u : AtomicUse) (t : TyId) : Option AtomicKind :=
  ((atomicKind? f t).filter (atomicOk f u)).map fun
    | .int s w cell => .int s w (if f.dialect.bigEndian && 8 < w then cell else w)
    | k => k

/-- The kind of the pointee of the pointer operand `p`, for the op `u`, with the pointee type. -/
def atomicAt? (f : Func) (env : Env) (u : AtomicUse) (p : Val) : Option (TyId × AtomicKind) :=
  match (operandTy env p).bind (pointee? f) with
  | some t => (atomicFor? f u t).map (t, ·)
  | none => none

/-- An operand of the dictionary `d`. -/
def packedOperand (f : Func) (env : Env) (d : PackedDict) (v : Val) : Result Value := do
  let x ← operand f env v
  if d.ok x then pure x else stuck

def Value.asOptPtr : Value → Result (Option Zig.Ptr)
  | .optNone => pure none
  | .optSome (.ptr p) => pure (some p)
  | _ => stuck

section Atomic

def atomicLoadInt (o : Zig.ByteOrder) (ord : Option Zig.AtomicOrder) (a : Nat) (p : Zig.Ptr) (n : Nat) :
    Zig.CM Tgt Frame (BitVec n) :=
  match ord with
  | some r => Zig.atomicLoadCOf o r a p
  | none => Zig.atomicLoadUnorderedCOf o a p

def atomicStoreInt (o : Zig.ByteOrder) (ord : Option Zig.AtomicOrder) (a : Nat) (p : Zig.Ptr) {n : Nat}
    (x : BitVec n) : Zig.CM Tgt Frame Unit :=
  match ord with
  | some r => Zig.atomicStoreCOf o r a p x
  | none => Zig.atomicStoreUnorderedCOf o a p x

def atomicLoadBits (o : Zig.ByteOrder) (ord : Option Zig.AtomicOrder) (a : Nat) (p : Zig.Ptr)
    (d : PackedDict) : Zig.CM Tgt Frame Value :=
  have := d.inst
  match o, ord with
  | .little, some r => Zig.atomicLoadAsC Value (n := d.bits) r a p
  | .little, none => Zig.atomicLoadUnorderedAsC Value (n := d.bits) a p
  | .big, some r => Zig.atomicLoadAsCOf .big Value (n := d.bits) r a p
  | .big, none => Zig.atomicLoadUnorderedAsCOf .big Value (n := d.bits) a p

def atomicStoreBits (o : Zig.ByteOrder) (ord : Option Zig.AtomicOrder) (a : Nat) (p : Zig.Ptr)
    (d : PackedDict) (x : Value) : Zig.CM Tgt Frame Unit :=
  have := d.inst
  match o, ord with
  | .little, some r => Zig.atomicStoreAsC (n := d.bits) r a p x
  | .little, none => Zig.atomicStoreUnorderedAsC (n := d.bits) a p x
  | .big, some r => Zig.atomicStoreAsCOf .big (n := d.bits) r a p x
  | .big, none => Zig.atomicStoreUnorderedAsCOf .big (n := d.bits) a p x

def atomicRmwBits (o : Zig.ByteOrder) (op : RmwOp) (r : Zig.AtomicOrder) (a : Nat) (p : Zig.Ptr)
    (d : PackedDict) (x : Value) : Zig.CM Tgt Frame Value :=
  have := d.inst
  match o with
  | .little => Zig.atomicRmwAsC (n := d.bits) (rmwOf op) r a p x
  | .big => Zig.atomicRmwAsCOf .big (n := d.bits) (rmwOf op) r a p x

def cmpxchgInt (o : Zig.ByteOrder) (weak : Bool) (s l : Zig.AtomicOrder) (a : Nat) (p : Zig.Ptr) {n : Nat}
    (x y : BitVec n) : Zig.CM Tgt Frame (Option (BitVec n)) :=
  if weak then Zig.cmpxchgWeakCOf o s l a p x y else Zig.cmpxchgCOf o s l a p x y

def cmpxchgBits (o : Zig.ByteOrder) (weak : Bool) (s l : Zig.AtomicOrder) (a : Nat) (p : Zig.Ptr)
    (d : PackedDict) (x y : Value) : Zig.CM Tgt Frame Value :=
  have := d.inst
  Value.ofOpt id <$> match o, weak with
  | .little, true => Zig.cmpxchgWeakAsC (n := d.bits) s l a p x y
  | .little, false => Zig.cmpxchgAsC (n := d.bits) s l a p x y
  | .big, true => Zig.cmpxchgWeakAsCOf .big (n := d.bits) s l a p x y
  | .big, false => Zig.cmpxchgAsCOf .big (n := d.bits) s l a p x y

variable {α : Type} [Zig.Enc α] [DecidableEq α] [Zig.AtomicPtrVal α]

def atomicLoadPtr (α : Type) [Zig.Enc α] (ord : Option Zig.AtomicOrder) (a : Nat) (p : Zig.Ptr) :
    Zig.CM Tgt Frame α :=
  match ord with
  | some r => Zig.atomicLoadPtrC α r a p
  | none => Zig.atomicLoadUnorderedEncC α a p

def atomicStorePtr (ord : Option Zig.AtomicOrder) (a : Nat) (p : Zig.Ptr) (x : α) : Zig.CM Tgt Frame Unit :=
  match ord with
  | some r => Zig.atomicStorePtrC r a p x
  | none => Zig.atomicStoreUnorderedEncC a p x

def cmpxchgPtr (weak : Bool) (s l : Zig.AtomicOrder) (a : Nat) (p : Zig.Ptr) (x y : α) :
    Zig.CM Tgt Frame (Option α) :=
  if weak then Zig.cmpxchgWeakPtrC s l a p x y else Zig.cmpxchgPtrC s l a p x y

/-- The value of an atomic op. The instruction's type is the pointee type (a `cmpxchg`'s is its
optional); any other is stuck. -/
def evalAtomic (f : Func) (env : Env) (i : Inst) : Zig.CM Tgt Frame Value :=
  let o := byteOrder f
  match i.op with
  | .atomicLoad p ord =>
    if writeOrder ord then Zig.callRC stuck else
    match atomicAt? f env .load p with
    | some (t, k) =>
      if t != i.ty then Zig.callRC stuck else do
      let (q, a) ← Zig.callRC (ptrOperand f env p)
      match k with
      | .int s w cell => do
        pure (.int s w ((← atomicLoadInt o (orderOf? ord) a q cell).setWidth w))
      | .bits d _ _ => atomicLoadBits o (orderOf? ord) a q d
      | .ptr false => do pure (.ptr (← atomicLoadPtr Zig.Ptr (orderOf? ord) a q))
      | .ptr true => do pure (.ofOpt .ptr (← atomicLoadPtr (Option Zig.Ptr) (orderOf? ord) a q))
    | none => Zig.callRC stuck
  | .atomicStore p v ord =>
    if readOrder ord then Zig.callRC stuck else
    match atomicAt? f env .store p with
    | some (_, k) => do
      let (q, a) ← Zig.callRC (ptrOperand f env p)
      match k with
      | .int s w cell => do
        let x ← Zig.callRC (do (← operand f env v).asInt w)
        -- The padding bits of the ABI integer extend the value by its signedness.
        atomicStoreInt o (orderOf? ord) a q
          (if s then x.signExtend cell else x.setWidth cell)
      | .bits d _ _ => do
        atomicStoreBits o (orderOf? ord) a q d (← Zig.callRC (packedOperand f env d v))
      | .ptr false => do
        atomicStorePtr (orderOf? ord) a q (← Zig.callRC (do (← operand f env v).asPtr))
      | .ptr true => do
        atomicStorePtr (orderOf? ord) a q (← Zig.callRC (do (← operand f env v).asOptPtr))
      pure .void
    | none => Zig.callRC stuck
  | .atomicRmw op ord p v =>
    match atomicAt? f env (.rmw op) p, orderOf? ord with
    | some (t, k), some r =>
      if t != i.ty then Zig.callRC stuck else do
      let (q, a) ← Zig.callRC (ptrOperand f env p)
      match k with
      | .int s w _ => do
        let x ← Zig.callRC (do (← operand f env v).asInt w)
        pure (.int s w (← Zig.atomicRmwCOf o (rmwOf op) s r a q x))
      | .bits d _ _ => do atomicRmwBits o op r a q d (← Zig.callRC (packedOperand f env d v))
      | .ptr false => do
        pure (.ptr (← Zig.atomicXchgPtrC r a q (← Zig.callRC (do (← operand f env v).asPtr))))
      | .ptr true => do
        pure (.ofOpt .ptr (← Zig.atomicXchgPtrC r a q (← Zig.callRC (do (← operand f env v).asOptPtr))))
    | _, _ => Zig.callRC stuck
  | .cmpxchg weak p expected new succ fail =>
    if writeOrder fail then Zig.callRC stuck else
    match atomicAt? f env .cmpxchg p, optPayloadTy? f i.ty, orderOf? succ, orderOf? fail with
    | some (t, k), some c, some s, some l =>
      if t != c then Zig.callRC stuck else do
      let (q, a) ← Zig.callRC (ptrOperand f env p)
      match k with
      | .int sg w _ => do
        let x ← Zig.callRC (do (← operand f env expected).asInt w)
        let y ← Zig.callRC (do (← operand f env new).asInt w)
        pure (.ofOpt (.int sg w) (← cmpxchgInt o weak s l a q x y))
      | .bits d _ _ => do
        let x ← Zig.callRC (packedOperand f env d expected)
        let y ← Zig.callRC (packedOperand f env d new)
        cmpxchgBits o weak s l a q d x y
      | .ptr false => do
        let x ← Zig.callRC (do (← operand f env expected).asPtr)
        let y ← Zig.callRC (do (← operand f env new).asPtr)
        pure (.ofOpt .ptr (← cmpxchgPtr weak s l a q x y))
      | .ptr true => do
        let x ← Zig.callRC (do (← operand f env expected).asOptPtr)
        let y ← Zig.callRC (do (← operand f env new).asOptPtr)
        pure (.ofOpt (.ofOpt .ptr) (← cmpxchgPtr weak s l a q x y))
    | _, _, _, _ => Zig.callRC stuck
  | _ => Zig.callRC stuck

end Atomic

/-- Is the operation an atomic one (`evalAtomic`)? -/
def atomicOp : Op → Bool
  | .atomicLoad .. | .atomicStore .. | .atomicRmw .. | .cmpxchg .. => true
  | _ => false

/-! ## Inline assembly (`Air2Lean/SemAsm.lean`) -/

/-- The bits of a type that a register holds: an integer of at most 64 bits, or a vector of integers of 128 bits
(the operands that `Check.lean` admits). -/
def asmDict? (f : Func) (t : TyId) : Option PackedDict :=
  if asmTyBits f.types t == 0 || asmTyBits f.types t > 64 && (asmVecLanes? f.types t).isNone then none
  else packable? f t

/-- The interpreter's values in the wrapper of an assembly block. -/
def asmOps (f : Func) : AsmOps Value where
  load := loadAs f
  store t p a v := match v with
    | .int s _ x => storeInt f s x p a
    | .ptr q => withPtrEnc f (StateT.lift stuck) fun e => @Zig.store Zig.Ptr e a p q
    | w => storeEnc f (some t) p a w
  bits t v := match asmDict? f t with
    | some d => if d.ok v then pure ((@Zig.Packed.toBits Value d.bits d.inst v).setWidth 128) else stuck
    | none => stuck
  ofBits t x := match asmDict? f t with
    | some d => pure (@Zig.Packed.ofBits Value d.bits d.inst (x.setWidth d.bits))
    | none => stuck
  ptr? := ptrOf?
  nat? | .int _ _ x => some x.toNat
       | _ => none
  ofPtr := .ptr
  void := .void

/-- A part of a register local: the local, its pointer type and the path of the part (`Value.cell`). -/
abbrev AsmCell := InstId × TyId × List Nat

/-- The part of a register local that a pointer names, if it names one. -/
def cellOf? (r : Result Value) : Option AsmCell :=
  match r.run with
  | some (.ok (.cell k pt path)) => some (k, pt, path)
  | _ => none

/-- The part of a register local that an output writes. -/
def asmCell? (f : Func) (env : Env) (o : AsmOperand) : Option AsmCell :=
  o.ref.bind fun r => cellOf? (operand f env r)

/-- Is one of two paths the other's beginning? Then the two parts of a local have a part in common. -/
def pathsMeet : List Nat → List Nat → Bool
  | a :: as, b :: bs => a == b && pathsMeet as bs
  | _, _ => true

/-- Do the outputs of a block write parts of locals that have nothing in common? The order of two writes of a
block is not fixed, and the translator refuses a block with two outputs in one local. -/
def asmApart : List AsmCell → Bool
  | [] => true
  | c :: cs => cs.all (fun d => c.1 != d.1 || !pathsMeet c.2.2 d.2.2) && asmApart cs

/-- An output of a block with the result type `rt`: the result, a part of a register local with its value in
`cells` (`cellRead`), or memory. -/
def asmOutput (f : Func) (env : Env) (cells : InstId → Option Value) (rt : TyId) (o : AsmOperand) :
    Result (AsmSlot Value) :=
  match o.ref with
  | none => pure { op := { o with ref := none }, ty := rt }
  | some r => match (operandTy env r).bind (pointee? f) with
    | some t => match asmCell? f env o with
      | some c => pure { op := { o with ref := none }, ty := t, place := .cell (cellRead f t (cells c.1) c.2.2) }
      | none => do
        let (p, a) ← ptrOperand f env r
        match layoutOf f t with
        | some (size, _) => pure { op := { o with ref := none }, ty := t, place := .mem p a size }
        | none => stuck
    | none => stuck

def asmInput (f : Func) (env : Env) (o : AsmOperand) : Result (AsmSlot Value) :=
  match o.ref with
  | some r => match operandTy env r with
    | some t => do pure { op := { o with ref := none }, ty := t, value := some (← operand f env r) }
    | none => stuck
  | none => stuck

/-- An assembly block of the allowlist (`runAsm`), with the function that `run` gives it, and the frame's cells
before it: its value, and the new value of each output. A block without an entry has a meaning only as an event of a
declared device (`envStep?`), and is stuck here. -/
def evalAsm (run : AsmRun) (f : Func) (env : Env) (cells : InstId → Option Value) (i : Inst) :
    MemM (Value × List Value) :=
  match i.op with
  | .asm source _ clobbers outputs inputs => do
    let outs ← StateT.lift (outputs.toList.mapM (asmOutput f env cells i.ty))
    let ins ← StateT.lift (inputs.toList.mapM (asmInput f env))
    match i.op.asmAllowEntry? f.dialect.arch with
    | some entry => runAsm (asmOps f) run f.types f.dialect entry source clobbers outs ins
    | none => StateT.lift stuck
  | _ => StateT.lift stuck

/-- Write the outputs of a block that are parts of register locals, in output order, as a `store` does. -/
def asmWrites [Monad M] [BodyMonad M Tgt] (f : Func) : List (Option AsmCell × Value) → StateT Frame M Unit
  | [] => pure ()
  | (none, _) :: rest => asmWrites f rest
  | (some (k, pt, path), v) :: rest => do
    let w ← (do liftR (cellWrite f pt ((← get).cells k) (some v) path))
    modify (·.setCell k w)
    asmWrites f rest

/-- The parts of register locals that the outputs of a block write, in output order. -/
def asmCells (f : Func) (env : Env) : Op → List (Option AsmCell)
  | .asm _ _ _ outputs _ => outputs.toList.map (asmCell? f env)
  | _ => []

/-- Is `i` the spin hint of the target's allowlist (`std.atomic.spinLoopHint`), an instruction without a value? -/
def spinHint (f : Func) (i : Inst) : Bool :=
  i.op.isSpinHint && f.types[i.ty]? == some .void &&
    (i.op.asmAllowEntry? f.dialect.arch).any (·.semantics == .spinHint)

/-- An assembly block in a body: `evalAsm` on the frame, then the writes of its outputs that are locals. A spin hint
is the stop of the thread model where another thread can run first (`Zig.yieldC`, the definition of the
`Zig.spinLoopHintC` that the generated code calls: `SemArms.spinHint_generated`). In a sequential body it is stuck, as
every sync op is. -/
def asmStep [Monad M] [BodyMonad M Tgt] (run : AsmRun) (f : Func) (env : Env) (i : Inst) :
    StateT Frame M Value :=
  if spinHint f i then liftC (do Zig.yieldC; pure .void)
  else if asmApart ((asmCells f env i.op).filterMap id) then do
    let fr ← get
    let r ← liftMem (evalAsm run f env fr.cells i)
    asmWrites f ((asmCells f env i.op).zip r.2)
    pure r.1
  else liftR stuck

/-- Why a block outside the allowlist has no meaning. -/
def deviceAsmReason : String :=
  "assembly outside the allowlist that no device contract of the program declares as an event (`ProgramEnv.device`)"

def asmOp : Op → Bool
  | .asm .. => true
  | _ => false

/-! ## Steps on the program's device

A `volatile` access and a declared `asm volatile` are events of the device that the program's contract declares
(`ProgramEnv.device`, premise DEV-01): ZigLean's operations on it (`ZigLean/Mem/Device.lean`), the ones that the emitted
code calls. Without a contract such an instruction is `evalMem`'s or `asmStep`'s, where it is stuck. -/

/-- A step on the environment, before it is lifted into a body: on state that every thread shares (`BodyMonad.shared`:
a concurrent body stops first), or not. -/
inductive EnvStep where
  | event (x : MemM Value)
  | address (x : MemM Value)

/-- The step on the memory. -/
def EnvStep.mem : EnvStep → MemM Value
  | .event x | .address x => x

def EnvStep.run [Monad M] [BodyMonad M Tgt] : EnvStep → StateT Frame M Value
  | .event x => StateT.lift (BodyMonad.shared x)
  | .address x => liftMem x

/-- `f` with each `volatile` pointer type as the plain one: the same address, pointee and offsets. -/
def _root_.Air2Lean.Func.unvolatile (f : Func) : Func :=
  { f with layouts := f.layouts.map ({ · with isVolatile := false }) }

/-- The sign and width of the type `t` if a device register has it: the widths that a contract declares. -/
def regTy? (f : Func) (t : TyId) : Option (Bool × Nat) :=
  (intTy? f t).filter fun r => [8, 16, 32, 64].contains r.2

/-- The `volatile` pointer operand `v` of the type `t`, with the alignment of its type. -/
def volatileOperand (f : Func) (env : Env) (t : TyId) (v : Val) : Result (Zig.Ptr × Nat) := do
  match ptrAlignOf f t, ← operand f env v with
  | some a, .ptr q => pure (q, a)
  | _, _ => stuck

/-- The step through the `volatile` pointer `p` (`Func.volatileTy`) on the declared device: `step` gets the device,
the function without `volatile` types, the type of `p`, its address and its alignment. It asks for the device last, so an
access through any other pointer is the same in every program. -/
def deviceStep? (w : ProgramEnv) (f : Func) (env : Env) (p : Val) (mk : MemM Value → EnvStep)
    (step : Zig.Device → Func → TyId → Zig.Ptr → Nat → MemM Value) : Option EnvStep :=
  match operandTy env p with
  | some t =>
    if f.volatileTy t then w.device.map fun c =>
      mk (StateT.lift (volatileOperand f env t p) >>= fun q => step c.toDevice f.unvolatile t q.1 q.2)
    else none
  | none => none

/-- The read of the register of the type `rt` at `q`: one event. -/
def deviceLoad (d : Zig.Device) (f : Func) (rt : TyId) (align : Nat) (q : Zig.Ptr) : MemM Value :=
  match regTy? f rt with
  | some (s, b) => .int s b <$> Zig.vload d b align q
  | none => StateT.lift stuck

/-- The pointer of the `volatile` type `rt` that `project` makes from `q`: inside the declared register window
(`Zig.ptrProjectDevice`), or as any pointer. -/
def deviceProject (d : Zig.Device) (q : Zig.Ptr) (project : Zig.Ptr → Zig.Ptr) : MemM Value :=
  .ptr <$> Zig.ptrProjectDevice d q project

/-- An input of a declared block, as its event records it. -/
def asmWord (f : Func) (env : Env) (o : AsmOperand) : Result Nat :=
  match o.ref with
  | some r => do match ← operand f env r with
    | .int _ _ x => pure x.toNat
    | _ => stuck
  | none => stuck

/-- A declared block: one event with its inputs, and its result, if it has an output. -/
def deviceAsm (d : Zig.Device) (f : Func) (env : Env) (rt : TyId) (source : String)
    (outputs inputs : Array AsmOperand) : MemM Value := do
  let ins ← StateT.lift (inputs.toList.mapM (asmWord f env))
  if outputs.isEmpty then do Zig.vasmEffect d source ins; pure .void
  else match intTy? f rt with
    | some (s, b) => .int s b <$> Zig.vasm d source ins b
    | none => StateT.lift stuck

/-- The step of `i` on the program's device, or `none` if `i` is none: an access through a `volatile` pointer, the
pointer to a field or an item behind one, or a declared assembly block. The operands are read as `evalMem` reads
them. -/
def envStep? (w : ProgramEnv) (f : Func) (env : Env) (i : Inst) : Option EnvStep :=
  match i.op with
  | .load p => deviceStep? w f env p .event fun d g _ q a => deviceLoad d g i.ty a q
  | .store p v => deviceStep? w f env p .event fun d g t q a =>
      match (pointee? g t).bind (regTy? g) with
      | some (_, b) => do
        Zig.vstore d b a q (← StateT.lift (do (← operand f env v).asInt b))
        pure .void
      | none => StateT.lift stuck
  | .ptrElemVal p idx => deviceStep? w f env p .event fun d g t q a => do
      let k ← StateT.lift (indexOperand f env idx)
      match itemLayout g i.ty a with
      | some (size, align) => do
        checkCount g t k
        deviceLoad d g i.ty align (itemPtr g t false size k q)
      | none => StateT.lift stuck
  | .fieldPtr base idx => deviceStep? w f env base .address fun d g t q _ =>
      match fieldPtrOffset? g t idx i.ty, f.volatileTy i.ty with
      | some off, true => deviceProject d q (·.add off)
      | _, _ => StateT.lift stuck
  | .ptrAdd sub p n => deviceStep? w f env p .address fun d g t q _ => do
      let k ← StateT.lift (indexOperand f env n)
      match (pointee? g i.ty).bind (layoutOf g), f.volatileTy i.ty with
      | some (size, _), true => deviceProject d q (itemPtr g t sub size k)
      | _, _ => StateT.lift stuck
  | .elemPtr p idx => if f.laneTy i.ty then none else deviceStep? w f env p .address fun d g t q _ => do
      let k ← StateT.lift (indexOperand f env idx)
      checkCount g t k
      match (pointee? g i.ty).bind (layoutOf g), f.volatileTy i.ty with
      | some (size, _), true => deviceProject d q (itemPtr g t false size k)
      | _, _ => StateT.lift stuck
  | .asm source _ _ outputs inputs => match w.device with
    | some c => if i.op.isAsmEvent w.device f.dialect.arch then
        some (.event (deviceAsm c.toDevice f env i.ty source outputs inputs)) else none
    | none => none
  | _ => none

/-- The instruction `i` as a step on the program's device, or else `other`. -/
def onEnv [Monad M] [BodyMonad M Tgt] (w : ProgramEnv) (f : Func) (env : Env) (i : Inst)
    (other : StateT Frame M Value) : StateT Frame M Value :=
  match envStep? w f env i with
  | some s => s.run
  | none => other

theorem deviceStep?_some {w : ProgramEnv} {f : Func} {env : Env} {p : Val} {mk : MemM Value → EnvStep}
    {step : Zig.Device → Func → TyId → Zig.Ptr → Nat → MemM Value} {s : EnvStep} (h : deviceStep? w f env p mk step = some s) :
    ∃ c t, w.device = some c ∧ f.volatileTy t = true ∧
      s = mk (StateT.lift (volatileOperand f env t p) >>= fun q => step c.toDevice f.unvolatile t q.1 q.2) := by
  unfold deviceStep? at h
  split at h
  · split at h
    · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨c, _, hc, ‹_›, rfl⟩
    · cases h
  · cases h

theorem deviceStep?_closed {w : ProgramEnv} (h : w.device = none) (f : Func) (env : Env) (p : Val)
    (mk : MemM Value → EnvStep) (step : Zig.Device → Func → TyId → Zig.Ptr → Nat → MemM Value) :
    deviceStep? w f env p mk step = none := by
  unfold deviceStep?
  rw [h]
  split
  · exact ite_self _
  · rfl

theorem envStep?_closed {w : ProgramEnv} (h : w.device = none) (f : Func) (env : Env) (i : Inst) :
    envStep? w f env i = none := by
  obtain ⟨id, ty, op⟩ := i
  cases op <;> simp only [envStep?, deviceStep?_closed h, h, ite_self]

/-- An access through no `volatile` pointer is no step on a device. -/
theorem deviceStep?_plain {w : ProgramEnv} {f : Func} {env : Env} {p : Val} {mk : MemM Value → EnvStep}
    {step : Zig.Device → Func → TyId → Zig.Ptr → Nat → MemM Value}
    (h : ∀ t, operandTy env p = some t → f.volatileTy t = false) : deviceStep? w f env p mk step = none := by
  unfold deviceStep?
  split
  · rename_i ht
    rw [h _ ht]; rfl
  · rfl

/-- What `i` runs on the memory, if it is no access of the device: its step on the device, or `evalMem`'s. -/
def evalOn (w : ProgramEnv) (f : Func) (env : Env) (i : Inst) : MemM Value :=
  match envStep? w f env i with
  | some s => s.mem
  | none => evalMem f env i

/-- An operation that the device may have a step for (`envStep?`). -/
def deviceOp : Op → Bool
  | .load _ | .store .. | .ptrElemVal .. | .fieldPtr .. | .ptrAdd .. | .elemPtr .. | .asm .. => true
  | _ => false

theorem envStep?_none {op : Op} (h : deviceOp op = false) (w : ProgramEnv) (f : Func) (env : Env) (id : InstId)
    (ty : TyId) : envStep? w f env ⟨id, ty, op⟩ = none := by
  cases op <;> first | rfl | cases h

theorem evalOn_plain {op : Op} (h : deviceOp op = false) (w : ProgramEnv) (f : Func) (env : Env) (id : InstId)
    (ty : TyId) : evalOn w f env ⟨id, ty, op⟩ = evalMem f env ⟨id, ty, op⟩ := by
  rw [evalOn, envStep?_none h]

/-- A program without a device contract has no such step. -/
theorem onEnv_closed [Monad M] [BodyMonad M Tgt] {w : ProgramEnv} (h : w.device = none) (f : Func) (env : Env)
    (i : Inst) (other : StateT Frame M Value) : onEnv w f env i other = other := by
  rw [onEnv, envStep?_closed h]

/-- The value of an instruction without control flow or a call, in a body: an atomic op
(`evalAtomic`), a step on the program's device (`envStep?`), an assembly block (`asmStep`), or `evalMem`'s. -/
def evalStep [Monad M] [BodyMonad M Tgt] (w : ProgramEnv) (f : Func) (env : Env) (i : Inst) : StateT Frame M Value :=
  if atomicOp i.op then liftC (evalAtomic f env i)
  else onEnv w f env i (if asmOp i.op then asmStep w.asm f env i else liftMem (evalMem f env i))

/-- Over memory only there is no atomic op. -/
theorem evalStep_memM (w : ProgramEnv) (f : Func) (env : Env) (i : Inst) :
    (evalStep w f env i : SM Value) =
      onEnv w f env i (if asmOp i.op then asmStep w.asm f env i else liftMem (evalMem f env i)) := by
  obtain ⟨id, ty, op⟩ := i
  cases op <;> first | rfl | (funext fr m; rfl)

/-! ## Bound concurrent calls

A call of a `std` function that the translator replaces by an operation of the thread model
(`threadFn?`, the reviewed rows of `Air2Lean/StdModels.lean`) runs that operation, by the row: the
one that the emitted code runs (`FCtx.lowerThreadCall`), so its meaning is ZigLean's (premises THR,
SCH and the row's own). In a sequential body it is stuck, as an atomic op is.

* A spawn makes the target of the worker's name and the captured arguments (`SpawnTargets.target?`). The
  child is not run here: the scheduler runs it (`Sem.dispatch`).
* A task that `Io.Group.async` leaves to the caller is an ordinary call of `SpawnTargets.task` of the
  same target, so the task that the caller runs and the one that a thread would run cannot differ.
* `Io.async` makes the target of the worker's name, the captured arguments and a new runtime record
  (`SpawnTargets.future?`). The child writes its result there (`Sem.runTask`), through the dictionary of the
  worker's result type. A task that the caller runs is an ordinary call of the worker, whose value is the result.
* `Thread.spawn`'s configuration (stack size, allocator) is not read, as in the emitted code. -/

/-- The row of the thread model or of the OS model that the callee `name` is bound to. -/
def boundFn? (f : Func) (name : String) : Option BoundFn := boundStdFn? name f.ioModel

section Bound

variable {Tgt : Type}

def Value.asThread : Value → Result Zig.ThreadId
  | .handle (.thread tid) => pure tid
  | _ => stuck

def Value.asIo : Value → Result Zig.Io
  | .handle .io => pure ⟨⟩
  | _ => stuck

/-- The function `worker` and its arguments, the captured tuple `v`. -/
def captured (worker : Option String) (v : Value) : Result (String × List Value) :=
  match worker, v.items? with
  | some name, some vs => pure (name, vs)
  | _, _ => stuck

/-- The target of a spawn of `worker` on the captured tuple `v`, as a task of the group `g` or not. -/
def spawnTarget (T : SpawnTargets Tgt) (g : Option Zig.Ptr) (worker : Option String) (v : Value) : Result Tgt :=
  match worker, v.items? with
  | some name, some vs => match T.target? g name vs with
    | some t => pure t
    | none => stuck
  | _, _ => stuck

/-- The dictionary of a result of the type `r` (`SpawnTargets.worker`) in the runtime record of its task. -/
def resultEnc? (r : ResultTy) : Option (Zig.Enc Value) := itemEnc? r.func r.ret

/-- `Io.async` of the function `name` on `vs` up to the task that the caller runs itself: the pending future, or
`none` if the caller runs the task. It is `Zig.asyncWithPolicyC` up to there (`futureTask_via`). -/
def futureAsyncStep {σ : Type} (T : SpawnTargets Tgt) (name : String) (vs : List Value) :
    Zig.CM Tgt σ (Option Value) :=
  match (T.worker name).bind resultEnc? with
  | none => Zig.callRC stuck
  | some e => do
    let choice : Nat ← StateT.lift (ConcM.syncErrno (Tgt := Tgt) .asyncChoice)
    if choice = 1 then pure none
    else do
      let slot ← Zig.callMC (@Zig.Future.slotAlloc Value e)
      let t ← Zig.callRC (match T.future? slot name vs with | some t => pure t | none => stuck)
      match ← StateT.lift (ConcM.syncErrno (.spawn t)) with
      | .ok tid => do
        Zig.callMC (Zig.store 8 slot tid)
        pure (some (futureVal { task := some slot, result := none }))
      | .error _ => do
        Zig.callMC (Zig.free slot)
        pure none

/-- The dictionary of the result of the future that a pointer of the type `p` points to. -/
def futureResult? (f : Func) (p : Option TyId) : Option (Zig.Enc Value) :=
  match p.bind (f.types[·]?) with
  | some (.ptr "one" _ t) => match f.types[t]? with
    | some (.future c) => itemEnc? f c
    | _ => none
  | _ => none

/-- `Io.Group.async` up to the task that the caller runs itself: `some` of its target, or `none`
if the group has it (a thread, or deferred). -/
def groupAsyncStep {σ : Type} (g : Zig.Ptr) (io : Zig.Io) (t : Tgt) : Zig.CM Tgt σ (Option Tgt) := do
  let choice : Nat ← StateT.lift (ConcM.syncErrno (Tgt := Tgt) .asyncChoice)
  if choice = 0 then
    match ← StateT.lift (ConcM.syncErrno (.spawn t)) with
    | .ok tid => do
      Zig.callMC (Zig.Thread.groupAdd g tid)
      pure none
    | .error _ => pure (some t)
  else if choice = 1 then pure (some t)
  else do
    Zig.groupDeferC g io t
    pure none

/-- The two futex waits at the byte order of the target, on the value's dictionary. -/
def futexWait (o : Zig.ByteOrder) (cancelable : Bool) (io : Zig.Io) (p : Zig.Ptr) (d : PackedDict)
    (x : Value) : Zig.CM Tgt Frame Value :=
  have := d.inst
  match o, cancelable with
  | .little, true => .ofExcept (fun _ => .void) <$> Zig.futexWaitCancelableC (n := d.bits) io p x
  | .big, true => .ofExcept (fun _ => .void) <$> Zig.futexWaitCancelableCOf .big (n := d.bits) io p x
  | .little, false => (fun _ => .void) <$> Zig.futexWaitC (n := d.bits) io p x
  | .big, false => (fun _ => .void) <$> Zig.futexWaitCOf .big (n := d.bits) io p x

/-- The value of a call of the row `fn` on `args`; `worker` is a spawn's function. The rows that call
back into the program are `callValue`'s. -/
def evalBound (T : SpawnTargets Tgt) (f : Func) (env : Env) (fn : ThreadFn) (worker : Option String)
    (args : List Val) : Zig.CM Tgt Frame Value :=
  let val (v : Val) : Zig.CM Tgt Frame Value := Zig.callRC (operand f env v)
  let ptr (v : Val) : Zig.CM Tgt Frame Zig.Ptr := Zig.callRC (do (← operand f env v).asPtr)
  let io (v : Val) : Zig.CM Tgt Frame Zig.Io := Zig.callRC (do (← operand f env v).asIo)
  let thread (v : Val) : Zig.CM Tgt Frame Zig.ThreadId := Zig.callRC (do (← operand f env v).asThread)
  match fn, args with
  | .spawn, [_, capture] => do
    let t ← Zig.callRC (spawnTarget T none worker (← val capture))
    pure (.ofExcept (fun tid => .handle (.thread tid)) (← Zig.spawnWithPolicyC T.policy t))
  | .join, [h] => do Zig.joinC (← thread h); pure .void
  | .detach, [h] => do Zig.detachC (← thread h); pure .void
  | .futexWait, [i, p, v] | .futexWaitU, [i, p, v] =>
    match (operandTy env v).bind (packable? f) with
    | some d =>
      if d.bits != 32 || !d.det then Zig.callRC stuck else do
      futexWait (byteOrder f) (fn == .futexWait) (← io i) (← ptr p) d (← Zig.callRC (packedOperand f env d v))
    | none => Zig.callRC stuck
  | .futexWake, [i, p, n] => do
    Zig.futexWakeC (← io i) (← ptr p) (← Zig.callRC (do (← operand f env n).asInt 32))
    pure .void
  | .groupConcurrent, [g, i, capture] => do
    let p ← ptr g
    let t ← Zig.callRC (spawnTarget T (some p) worker (← val capture))
    pure (.ofExcept (fun _ => .void) (← Zig.groupConcurrentWithPolicyC T.policy p (← io i) t))
  | .groupAwait, [g, i] => do
    pure (.ofExcept (fun _ => .void) (← Zig.groupAwaitC (← ptr g) (← io i)))
  | .groupCancel, [g, i] => do Zig.groupCancelC (← ptr g) (← io i); pure .void
  | .checkCancel, [i] => do pure (.ofExcept (fun _ => .void) (← Zig.checkCancelC (← io i)))
  | .futureAwait, [p, i] => match futureResult? f (operandTy env p) with
    | some e => do @Zig.awaitC Tgt Frame Value e (← io i) (← ptr p)
    | none => Zig.callRC stuck
  | .futureCancel, [p, i] => match futureResult? f (operandTy env p) with
    | some e => do @Zig.cancelC Tgt Frame Value e (← io i) (← ptr p)
    | none => Zig.callRC stuck
  | _, _ => Zig.callRC stuck

end Bound

/-! ## Calls of the OS model

A call of an OS primitive (`OsFn`, the rows of `Air2Lean/StdModels.lean` with a premise OSM, OSY, OSK, OSF or
OSL) runs the ZigLean definition that the emitted code calls (`FCtx.osCall`), on the same operands. A row
of the scheduler (`OsFn.sync`) has no meaning in a sequential body; a page mapping stops first in a concurrent
one (`OsFn.shared`). The clocks and the CPU mask read what the program is given of the OS (`ProgramEnv.os`), or what its
concurrent run is (`SpawnTargets.osEnv`). -/

section Os

variable {M : Type → Type} {Tgt : Type}

/-- The OS of `f`'s target, among those with a model. -/
def osTarget? (f : Func) : Option Zig.Os.Target :=
  match f.targetOs with
  | "linux" => some .linux
  | "macos" => some .macos
  | _ => none

/-- The Linux ABI that the futex rows read (`Dialect.linuxAbiArg?`). -/
def linuxAbi (f : Func) : Zig.Os.Linux.Abi where
  order := byteOrder f
  errnos :=
    let errnos := (f.dialect.target?.map (·.linuxErrnos)).getD .generic
    match errnos with
    | .generic => .generic
    | .mips => .mips
  kernelHigh := (f.dialect.target?.map (·.linuxKernelHigh)).getD true

/-- The 32 bits of a flags operand: of a packed struct, an enum or an integer. -/
def bits32 (f : Func) (env : Env) (v : Val) : Result (BitVec 32) :=
  match (operandTy env v).bind (packable? f) with
  | some d =>
    if h : d.bits = 32 then do pure ((d.inst.toBits (← packedOperand f env d v)).cast h) else stuck
  | none => stuck

def Value.asSlice : Value → Result Zig.Slice
  | .slice s => pure s
  | _ => stuck

/-- A step `step` of the model on what `r` reads from the operands; `enc` is the `Value` of its result. -/
def osRun [Monad M] [BodyMonad M Tgt] {X α : Type} (enc : α → Value) (r : Result X) (step : X → M α) :
    StateT Frame M Value := do
  let x ← liftR r
  StateT.lift (enc <$> step x)

/-- Has the row a rule in a certificate? The CPU mask has none: a sequential function reads the OS environment of the
program (`ProgramEnv.os`), and a certificate's program has none. Reducible, as `callsBack` is. -/
@[reducible] def osRule : OsFn → Bool
  | .cGetaffinity => false
  | _ => true

/-- The value of a call of the row `fn` on `args`. -/
def evalOs [Monad M] [BodyMonad M Tgt] (w : ProgramEnv) (f : Func) (env : Env) (fn : OsFn) (args : List Val) :
    StateT Frame M Value :=
  let ptr (v : Val) : Result Zig.Ptr := do (← operand f env v).asPtr
  let optPtr (v : Val) : Result (Option Zig.Ptr) := do (← operand f env v).asOptPtr
  let int (w : Nat) (v : Val) : Result (BitVec w) := do (← operand f env v).asInt w
  let bits (v : Val) : Result (BitVec 32) := bits32 f env v
  let osEnv : Option Zig.Os.Env := w.os.or (BodyMonad.targets M : SpawnTargets Tgt).osEnv
  let usize : BitVec 64 → Value := .int false 64
  let cInt : BitVec 32 → Value := .int true 32
  match fn, args with
  -- The protection is a packed struct from Zig 0.16 on and a `u32` before.
  | .mmap, [hint, len, prot, flags, fd, offset] => match osTarget? f with
    | some os => osRun (.ofExcept .slice)
        (do pure (← optPtr hint, ← int 64 len, ← bits prot, ← bits flags, ← int 32 fd, ← int 64 offset))
        fun (hint, len, prot, flags, fd, offset) => BodyMonad.shared (Zig.Os.mmap os hint len prot flags fd offset)
    | none => liftR stuck
  | .munmap, [s] => match osTarget? f with
    | some os => osRun (fun _ => .void) (do (← operand f env s).asSlice) fun s => BodyMonad.shared (Zig.Os.munmap os s)
    | none => liftR stuck
  | .mremap, [old, oldLen, newLen, flags, new] => match osTarget? f with
    | some os => osRun (.ofExcept .slice)
        (do pure (← optPtr old, ← int 64 oldLen, ← int 64 newLen, ← bits flags, ← optPtr new))
        fun (old, oldLen, newLen, flags, new) => BodyMonad.shared (Zig.Os.mremap os old oldLen newLen flags new)
    | none => liftR stuck
  | .schedYield, [] => osRun usize (pure ()) fun _ => BodyMonad.conc Zig.Os.Linux.sched_yield
  | .cSchedYield, [] => osRun cInt (pure ()) fun _ => BodyMonad.conc Zig.Os.Darwin.sched_yield
  | .cErrno, [] => osRun .ptr (pure ()) fun _ => BodyMonad.mem Zig.Os.Darwin.__error
  | .cErrnoLinux, [] => osRun .ptr (pure ()) fun _ => BodyMonad.mem Zig.Os.Linux.__errno_location
  | .cGetaffinity, [pid, size, set] => match osEnv with
    | some os => osRun (fun r => cInt (r.setWidth 32)) (do pure (← int 32 pid, ← int 64 size, ← ptr set))
        fun (pid, size, set) => BodyMonad.mem (Zig.Os.Linux.sched_getaffinity os pid size set)
    | none => liftR stuck
  | .clockGettime, [clock, tp] => match osEnv with
    | some os => osRun usize (do pure (← bits clock, ← ptr tp))
        fun (clock, tp) => BodyMonad.conc (Zig.Os.Linux.clock_gettime os clock tp)
    | none => liftR stuck
  | .cClockGettime, [clock, tp] => match osEnv with
    | some os => osRun cInt (do pure (← bits clock, ← ptr tp))
        fun (clock, tp) => BodyMonad.conc (Zig.Os.Darwin.clock_gettime os clock tp)
    | none => liftR stuck
  | .futex4, [p, op, v, timeout] | .futexWaitRaw, [p, op, v, timeout] =>
    osRun usize (do pure (← ptr p, ← bits op, ← int 32 v, ← optPtr timeout))
      fun (p, op, v, timeout) => BodyMonad.conc (Zig.Os.Linux.futex_4arg p op v timeout (linuxAbi f))
  | .futex3, [p, op, v] | .futexWakeRaw, [p, op, v] =>
    osRun usize (do pure (← ptr p, ← bits op, ← int 32 v))
      fun (p, op, v) => BodyMonad.conc (Zig.Os.Linux.futex_3arg p op v (linuxAbi f))
  | .ulockWait2, [op, p, v, timeout, v2] =>
    osRun cInt (do pure (← bits op, ← optPtr p, ← int 64 v, ← int 64 timeout, ← int 64 v2))
      fun (op, p, v, timeout, v2) => BodyMonad.conc (Zig.Os.Darwin.__ulock_wait2 op p v timeout v2)
  | .ulockWait, [op, p, v, timeout] =>
    osRun cInt (do pure (← bits op, ← optPtr p, ← int 64 v, ← int 32 timeout))
      fun (op, p, v, timeout) => BodyMonad.conc (Zig.Os.Darwin.__ulock_wait op p v timeout)
  | .ulockWake, [op, p, v] =>
    osRun cInt (do pure (← bits op, ← optPtr p, ← int 64 v))
      fun (op, p, v) => BodyMonad.conc (Zig.Os.Darwin.__ulock_wake op p v)
  | .unfairLock, [p] => osRun (fun _ => .void) (ptr p) fun p => BodyMonad.conc (Zig.Os.Darwin.os_unfair_lock_lock p)
  | .unfairUnlock, [p] =>
    osRun (fun _ => .void) (ptr p) fun p => BodyMonad.conc (Zig.Os.Darwin.os_unfair_lock_unlock p)
  | .unfairTryLock, [p] => osRun .bool (ptr p) fun p => BodyMonad.conc (Zig.Os.Darwin.os_unfair_lock_trylock p)
  | _, _ => liftR stuck

end Os

/-! ### The C-ABI conversions of a call

A bound extern call, and a call through a function pointer that one converted, pass pointers between two
types that the C ABI agrees on (`Func.abiCalls`; `ZigLean/Mem/Abi.lean`): each differing argument is
converted once before the call, and the result after it, as `Emit.abiConvExpr` does. -/

/-- The conversion `c` of the pointer value `v`: illegal behaviour if the target type does not admit it. -/
def abiConv (c : AbiPtrConv) (v : Value) : MemM Value :=
  if c.src == c.dst && c.align == 1 && c.sentinel.isNone then pure v else do
    let p ← StateT.lift (if c.src == .optional then Zig.ptrOfOptional <$> v.asOptPtr else v.asPtr)
    let req : Zig.AbiPtrReq :=
      { nonNull := c.nonNull, align := c.align, sentinel := c.sentinel.map (BitVec.ofNat 8) }
    if c.dst == .optional then .ofOpt .ptr <$> Zig.abiPtrOpt req p else .ptr <$> Zig.abiPtr req p

/-- A conversion, if there is one. -/
def abiConv? (c : Option AbiPtrConv) (v : Value) : MemM Value :=
  match c with
  | some c => abiConv c v
  | none => pure v

/-- The conversions of the arguments from the `k`-th on, in their order. -/
def abiArgs (a : AbiCall) : Nat → List Value → MemM (List Value)
  | _, [] => pure []
  | k, v :: vs => do
    let v ← abiConv? (a.param? k) v
    let vs ← abiArgs a (k + 1) vs
    pure (v :: vs)

/-- The call of the program's function `name` in `c` on the argument values `vs`: by the oracle, with the
C-ABI conversions of the caller's calls of it, direct ones or (`via`) through a pointer of that function
type. -/
def callFn [Monad M] [BodyMonad M Tgt] (c : Ctx M) (via : Option String) (name : String)
    (vs : List Value) : StateT Frame M Value :=
  match c.func.abiCall? name via with
  | none => StateT.lift (c.call name vs)
  | some a => do
    let vs ← liftMem (abiArgs a 0 vs)
    let r ← StateT.lift (c.call name vs)
    liftMem (abiConv? a.ret r)

/-- A call without conversions is the callee's result. -/
theorem callFn_plain [Monad M] [BodyMonad M Tgt] {c : Ctx M} {via : Option String} {name : String}
    (h : c.func.abiCall? name via = none) (vs : List Value) :
    (callFn c via name vs : StateT Frame M Value) = StateT.lift (c.call name vs) := by
  unfold callFn; rw [h]

/-- No call of a function without `abiCalls` has conversions. -/
theorem abiCall_empty {f : Func} (h : f.abiCalls = #[]) (name : String) (via : Option String) :
    f.abiCall? name via = none := by unfold Func.abiCall?; rw [h]; rfl

/-- The value of a direct call that is no panic handler: a bound concurrent call by its row
(`evalBound`), an OS primitive by its (`evalOs`), or the callee's by the oracle
(`callFn`). -/
def callValue [Monad M] [BodyMonad M Tgt] (c : Ctx M) (env : Env) (name : String)
    (worker : Option String) (args : Array Val) : StateT Frame M Value :=
  let T : SpawnTargets Tgt := BodyMonad.targets M
  match boundFn? c.func name, args.toList with
  | none, vals => do
    let vs ← liftR (vals.mapM (operand c.func env))
    callFn c none name vs
  | some (.thread .groupAsync), [g, io, capture] => do
    let eager ← liftC (do
      let p ← Zig.callRC (do (← operand c.func env g).asPtr)
      let t ← Zig.callRC (do spawnTarget T (some p) worker (← operand c.func env capture))
      groupAsyncStep p (← Zig.callRC (do (← operand c.func env io).asIo)) t)
    match eager with
    | some t => match T.task t with
      | some (name, vs) => do
        let _ ← StateT.lift (c.call name vs)
        pure .void
      | none => liftR stuck
    | none => pure .void
  | some (.thread .futureAsync), [io, capture] => do
    let step ← liftC (do
      let _ ← Zig.callRC (do (← operand c.func env io).asIo)
      let task ← Zig.callRC (do captured worker (← operand c.func env capture))
      pure (task, ← futureAsyncStep T task.1 task.2))
    match step.2 with
    | some v => pure v
    | none => do
      let r ← StateT.lift (c.call step.1.1 step.1.2)
      pure (futureVal { task := none, result := some r })
  | some (.thread fn), vals => liftC (evalBound T c.func env fn worker vals)
  | some (.os fn), vals => evalOs c.prog.toProgramEnv c.func env fn vals

/-! The rewrites of a certificate, one per kind of callee: `callValue` has no equations of its own there. -/

theorem callValue_call [Monad M] [BodyMonad M Tgt] {c : Ctx M} {name : String} (h : boundFn? c.func name = none)
    (env : Env) (worker : Option String) (args : Array Val) :
    (callValue c env name worker args : StateT Frame M Value) =
      liftR (args.toList.mapM (operand c.func env)) >>= fun vs => callFn c none name vs := by
  unfold callValue; rw [h]

/-- Can a call of the row call back into the program? The caller can run the task of an `Io.Group.async` or an `Io.async`.
Reducible: `simp` compares the discharged side condition of `callValue_bound` with it at that transparency. -/
@[reducible] def callsBack : ThreadFn → Bool
  | .groupAsync | .futureAsync => true
  | _ => false

/-- The row of a call on the thread model. Any other call has the one that `callValue_bound` is not about. -/
def threadRow : Option BoundFn → ThreadFn
  | some (.thread fn) => fn
  | _ => .groupAsync

/-- Every other row: `callValue_groupAsync` (`Air2Lean/SemConc.lean`) and `callValue_futureTask`
(`Air2Lean/CertFuture.lean`) are about those two. `h` names the row for `simp`, which finds `fn` by it: it is one
side of `h`, since `simp` does not solve for it below a constructor. -/
theorem callValue_bound [Monad M] [BodyMonad M Tgt] {c : Ctx M} {name : String} {fn : ThreadFn}
    (h : threadRow (boundFn? c.func name) = fn) (hf : callsBack fn = false) (env : Env)
    (worker : Option String) (args : Array Val) : (callValue c env name worker args : StateT Frame M Value) =
      liftC (evalBound (BodyMonad.targets M) c.func env fn worker args.toList) := by
  unfold callValue
  cases h' : boundFn? c.func name with
  | none => rw [h'] at h; cases h; cases hf
  | some row =>
    rw [h'] at h
    cases row with
    | os _ => cases h; cases hf
    | thread fn' => cases h; cases fn' <;> first | rfl | cases hf

/-- A row that is no `Io.` row (`StdModel.ioRow`) binds the same operation under `--io-model translated`. -/
theorem boundStdFn?_translated {name : String} {r : Option BoundFn} (h : boundStdFn? name = r)
    (hio : (anyStdModel? name).any (·.ioRow) = false) : boundStdFn? name .translated = r := by
  have e : stdModel? name .translated = stdModel? name := by
    unfold stdModel?
    cases hm : anyStdModel? name with
    | none => rfl
    | some m =>
      rw [hm] at hio
      have hr : m.ioRow = false := hio
      simp [Option.filter, StdModel.activeIn, hr]
  rw [← h]
  exact congrArg (fun m : Option StdModel => match m.map (·.kind) with
    | some (.thread fn) => some (BoundFn.thread fn)
    | some (.os fn) => some (.os fn)
    | _ => none) e

/-- A row of the OS model is bound under every `--io-model`: none is an `Io.` row. -/
theorem boundStdFn?_osFn {name : String} {fn : OsFn} (h : osFn? name = some fn) (io : IoModel) :
    boundStdFn? name io = some (.os fn) := by
  have hrows : ∀ m ∈ stdModels, ∀ fn, m.kind = .os fn → m.ioRow = false := by
    have : stdModels.all (fun m => match m.kind with | .os _ => !m.ioRow | _ => true) = true := by decide +kernel
    intro m hm fn hk
    have := Array.all_eq_true_iff_forall_mem.mp this m hm
    simpa only [hk, Bool.not_eq_true'] using this
  have h' : (match (anyStdModel? name).filter (·.activeIn .std) |>.map (·.kind) with
    | some (.os fn) => some fn
    | _ => none) = some fn := h
  show (match (anyStdModel? name).filter (·.activeIn io) |>.map (·.kind) with
    | some (.thread fn) => some (BoundFn.thread fn)
    | some (.os fn) => some (.os fn)
    | _ => none) = _
  cases hm : anyStdModel? name with
  | none => rw [hm] at h'; cases h'
  | some m =>
    have hmem : m ∈ stdModels := by
      rw [anyStdModel?, Array.findRev?_eq_find?_reverse] at hm
      exact Array.mem_reverse.mp (Array.mem_of_find?_eq_some hm)
    rw [hm] at h'
    have hk : m.kind = .os fn := by
      cases hk : m.kind <;>
        simp [Option.filter, StdModel.activeIn, hk, show (IoModel.std == .std) = true from rfl] at h' ⊢ <;> exact h'
    simp [Option.filter, StdModel.activeIn, hrows m hmem fn hk, hk]

/-- Over memory only a bound concurrent call is stuck, before its operands. -/
theorem callValue_memM (c : Ctx) (env : Env) (name : String) (worker : Option String) (args : Array Val) :
    (callValue c env name worker args : SM Value) =
      match boundFn? c.func name with
      | none => liftR (args.toList.mapM (operand c.func env)) >>= fun vs => callFn c none name vs
      | some (.thread _) => liftR stuck
      | some (.os fn) => evalOs c.prog.toProgramEnv c.func env fn args.toList := by
  unfold callValue
  split <;> simp_all <;> rfl

/-- The value of a call through the function pointer `callee`: the function that its address is
(`Program.fnAt`, by the pointer's function type) on the values of the arguments, as a direct call of it
but for the conversions of a converted pointer (`callFn`). A function of the environment is asked for by its
open type, with its address before the arguments (`openCall`). -/
def callPtr [Monad M] [BodyMonad M Tgt] (c : Ctx M) (env : Env) (callee : Val) (args : Array Val) :
    StateT Frame M Value := do
  let q ← liftR (do (← operand c.func env callee).asPtr)
  let vs ← liftR (args.toList.mapM (operand c.func env))
  match ← liftR (c.prog.fnAt c.func (operandTy env callee) q) with
  | .fn name => callFn c (c.func.viaTy? (operandTy env callee)) name vs
  | .env tn => StateT.lift (c.call tn (.ptr q :: vs))

section Exec

variable [Monad M] [∀ α, Lean.Order.CCPO (M α)] [Lean.Order.MonoBind M] [BodyMonad M Tgt]

mutual

/-- Run an instruction sequence until it exits. Falling off the end is stuck (a well-formed
body ends in a terminator). -/
def execBody (c : Ctx M) : List Inst → Env → StateT Frame M Exit
  | [], _ => liftR stuck
  | i :: rest, env => execInst c i rest env
termination_by l => (sizeOf l, 0)

/-- Run `i`, then (unless it exits) `rest`. -/
def execInst (c : Ctx M) (i : Inst) (rest : List Inst) (env : Env) : StateT Frame M Exit :=
  match _h : i.op with
  | .arg index =>
    match c.args[index]? with
    | some v => execBody c rest (env.set i.id i.ty v)
    | none => liftR stuck
  | .block body => do
    let e ← execBody c body.toList env
    match e with
    | .br t v => if t = i.id then execBody c rest (env.set i.id i.ty v) else pure e
    | _ => pure e
  | .loop body => execLoop c i.id body env
  | .br t v => do pure (.br t (← liftR (operand c.func env v)))
  | .«repeat» t => pure (.rep t)
  | .ret v => do pure (.ret (← liftR (operand c.func env v)))
  -- After a panic call no `unreach` runs: one that runs is `unreachable` without a safety check.
  | .unreach => liftR (throw .illegal)
  | .trap => liftR (throw .panic)
  | .condBr cv th el => do
    if ← liftR ((← liftR (operand c.func env cv)).asBool) then execBody c th.toList env
    else execBody c el.toList env
  | .switchBr v cases el => do
    execSwitch c (← liftR (selectorOf c.func env v)) cases.toList el env
  | .alloc =>
    if regAlloc c.func i.id i.ty then do
      -- A register local starts undefined.
      modify (·.setCell i.id none)
      execBody c rest (env.set i.id i.ty (.cell i.id i.ty []))
    else match allocVal? c.func c.slots i with
      | some v => execBody c rest (env.set i.id i.ty v)
      | none => liftR stuck
  | .load p => do
    let v ← (do
      match ← liftR (operand c.func env p) with
      | .cell k _ path => liftR (cellRead c.func i.ty ((← get).cells k) path)
      | .ref t v => liftR (if t = i.ty then pure v else stuck)
      | _ => onEnv c.prog.toProgramEnv c.func env i (liftMem (evalMem c.func env i)))
    execBody c rest (env.set i.id i.ty v)
  | .store p v => do
    let held ← (do
      match ← liftR (operand c.func env p) with
      | .cell k pt path => do
        let x ← liftR (cellVal c.func env v)
        let w ← liftR (cellWrite c.func pt ((← get).cells k) x path)
        modify (·.setCell k w)
        pure none
      | .refNew => some <$> liftR (refStore c.func env p v)
      | _ => do let _ ← onEnv c.prog.toProgramEnv c.func env i (liftMem (evalMem c.func env i)); pure none)
    execBody c rest ((env.hold p held).set i.id i.ty .void)
  | .call (.func name _ worker) args => do
    match panicOf? name with
    | some e => liftR (throw e)
    | none => do
      let v ← callValue c env name worker args
      execBody c rest (env.set i.id i.ty v)
  | .line _ => execBody c rest env
  | .dbg _ _ => execBody c rest env
  -- `try`: the payload continues; an error runs the error body (it ends in an exit).
  | .«try» v errBody => do
    match ← liftR (errUnionOperand c.func env v) with
    | .errOk x => execBody c rest (env.set i.id i.ty x)
    | .errErr _ => execBody c errBody.toList env
    | _ => liftR stuck
  | .sliceElemVal (.inst k) idx =>
    match c.view k with
    | some items => do
      -- A viewed slice: the same operand checks as `evalMem`, then the item from the view.
      let (_, a) ← liftR (sliceOperand c.func env (.inst k))
      let j ← liftR (indexOperand c.func env idx)
      match itemLayout c.func i.ty a with
      | some _ => do
        let v ← liftR (Zig.index items j)
        execBody c rest (env.set i.id i.ty v)
      | none => liftR stuck
    | none => do
      let v ← liftMem (evalMem c.func env i)
      execBody c rest (env.set i.id i.ty v)
  -- `ret_load`: the result is the value at the return pointer (`retLoadVal`).
  | .retLoad p => do pure (.ret (← retLoadVal c.func env i.id p))
  -- `try_ptr`: the address of the payload continues; an error runs the error body.
  | .tryPtr _ errBody => do
    match ← liftMem (evalMem c.func env i) with
    | .errOk x => execBody c rest (env.set i.id i.ty x)
    | .errErr _ => execBody c errBody.toList env
    | _ => liftR stuck
  -- A labeled switch: a loop over its case chain. Its selector is in the frame, under the switch's own
  -- id, where a dispatch writes the next one before it exits to the loop.
  | .loopSwitchBr v cases el => do
    let x ← liftR (selectorOf c.func env v)
    modify (·.setCell i.id (some x))
    execDispatch c i.id cases el env
  | .switchDispatch t v => do
    let x ← liftR (selectorOf c.func env v)
    modify (·.setCell t (some x))
    pure (.rep t)
  | .call callee args => do
    let v ← callPtr c env callee args
    execBody c rest (env.set i.id i.ty v)
  | _ => do
    let v ← evalStep c.prog.toProgramEnv c.func env i
    execBody c rest (env.set i.id i.ty v)
termination_by (sizeOf i + sizeOf rest, 1)
decreasing_by
  all_goals
    obtain ⟨id, ty, op⟩ := i
    simp only at _h
    subst _h
    simp_wf
    try simp only [sizeOf_toList]
    omega

/-- `switch_br`'s case chain: the first case that `x` selects, else the `else` body. -/
def execSwitch (c : Ctx M) (x : Value) :
    List SwitchCase → Array Inst → Env → StateT Frame M Exit
  | [], el, env => execBody c el.toList env
  | sc :: more, el, env => do
    if ← liftMem (caseHit c.func env x sc) then execBody c sc.body.toList env
    else execSwitch c x more el env
termination_by l el => (sizeOf l + sizeOf el, 0)
decreasing_by
  all_goals simp_wf
  all_goals try simp only [sizeOf_toList]
  all_goals (try have := sizeOf_case_body sc); omega

/-- The loop `id`: its body until an exit other than its own `repeat`. A loop never falls
through. A separate definition, so that a certificate rewrites a whole loop by its own lemma
instead of unfolding the body. -/
def execLoop (c : Ctx M) (id : InstId) (body : Array Inst) (env : Env) : StateT Frame M Exit :=
  Zig.loop (iteration c (execBody c body.toList env)) (Exit.again id)
termination_by (sizeOf body, 1)
decreasing_by simp_wf; simp only [sizeOf_toList]; omega

/-- The labeled switch `id`: its case chain on the selector in the frame, until an exit other than a
dispatch to it. Each round pays the tick of a loop iteration, as the generated loop does. -/
def execDispatch (c : Ctx M) (id : InstId) (cases : Array SwitchCase) (el : Array Inst) (env : Env) :
    StateT Frame M Exit :=
  Zig.loop (iteration c do
    match (← get).cells id with
    | some x => execSwitch c x cases.toList el env
    | none => liftR stuck) (Exit.again id)
termination_by (sizeOf cases + sizeOf el, 1)
decreasing_by simp_wf; simp only [sizeOf_toList]; omega

end

end Exec

/-- Why the interpreter has no arm for `op`'s constructor (it is `stuck`), or `none` when
`evalPure`, `evalMem` or `execInst` has a top-level arm for it. The stages are those of
docs/research/V01-V02.md. No wildcard arm, so a new `Op` constructor is unhandled until it is
classified here. `air2lean --print-op-table` exports it (`sem_outside_reason`), and the
op-table test (tests/roadmap/op-effects) checks that the `none` constructors are exactly those
with an interpreter arm that is not only `stuck`. An arm interprets its constructor for the
fragment's value kinds only; other kinds are `stuck` too. -/
def outside? : Op → Option String
  | .arg .. | .arith .. | .div .. | .minMax .. | .bit .. | .not .. | .cmp .. | .boolAnd ..
  | .boolOr .. | .intCast .. | .trunc .. | .bitcast .. | .isNull .. | .isNonNull ..
  | .optPayload .. | .wrapOptional .. | .isErr .. | .isNonErr .. | .errPayload .. | .errCode ..
  | .wrapErrPayload .. | .wrapErr .. | .alloc | .fieldPtr .. | .load .. | .store ..
  | .sliceLen .. | .sliceElemVal .. | .ptrAdd .. | .elemPtr .. | .ptrElemVal .. | .slicePtr ..
  | .call .. | .block .. | .loop .. | .br .. | .«repeat» .. | .condBr .. | .switchBr ..
  | .«try» .. | .ret .. | .unreach | .trap | .line .. | .dbg ..
  | .structFieldVal .. | .aggregateInit .. | .arrayElemVal .. | .retLoad .. | .isNamedEnum .. => none
  | .isNullPtr .. | .optPayloadPtr .. => none
  -- Error unions in memory (stage 4, §Error unions in memory).
  | .isErrPtr .. | .errPayloadPtr .. | .errCodePtr .. | .tryPtr .. => none
  | .memset .. | .memcpy .. | .fieldParentPtr .. | .sliceFieldPtr .. | .slice .. | .arrayToSlice .. =>
    none
  -- Tagged unions (stage 4, §Tagged unions).
  | .unionTag .. | .unionInit .. | .setUnionTag .. => none
  -- Floats (stage 5, `Zig.Float`, the FLT premises; `ieee` semantics).
  | .divFloat .. | .sqrt .. | .mulAdd .. | .floatConv .. | .floatFromInt .. | .intFromFloat ..
  | .floatRound .. | .neg .. | .abs .. => none
  -- A transcendental function: an opaque function that the oracle picks (`Zig.Float.libmCall`, premise MTH-02).
  | .libm .. => none
  -- Flagged floats: the operations of the lowered program (`FastMath.lower`, premise MTH-09).
  | .fastBin .. | .fastUn .. => none
  -- Vectors (stage 5): the lane-wise operations are their scalar arms' (`evalLanes`).
  | .splat .. | .select .. | .shuffle .. | .reduce .. | .arrayToVector .. => none
  | .vectorStoreElem .. => none
  | .shift .. | .countBits .. | .permuteBits .. | .withOverflow .. | .shlWithOverflow .. => none
  -- Enums and unions (stage 4).
  | .tagName .. | .errorName .. | .errorsLenLe .. => none
  -- Labeled switches: a loop over the case chain (`execDispatch`).
  | .loopSwitchBr .. | .switchDispatch .. => none
  -- Atomic ops (stage 6, `evalAtomic`), in a concurrent body (`Zig.ConcM`).
  | .atomicLoad .. | .atomicStore .. | .atomicRmw .. | .cmpxchg .. => none
  | .runtimeNavPtr .. => none
  -- Assembly (`asmStep`), and `@returnAddress`: a word of the oracle `Zig.returnAddress`.
  | .asm .. | .retAddr => none

/-! ## Coverage: why an instruction is outside the fragment

An arm interprets its constructor for some value kinds only. `unsupported` gives, for one
instruction of a function, every reason for which its arm is stuck whatever the values are: the
constructor has no arm (`outside?`), a type or constant has no `Value` (`kindReason`,
`constReason`), a memory access is of a kind that `loadAs`/`storeAs` do not take (`memReason`), or
an arm takes only some operand kinds (`shapeReasons`). It is stated here, next to the arms and
over their own predicates (`plainOpt`, `intTy?`, `Func.plainPtr`, `Func.fieldOffset?`,
`regAlloc`, `panicOf?`), so an arm and its reasons change together; the conformance run
(tests/roadmap/air-semantics/Conformance.lean) reads it and reports a function that has no reason
and is stuck all the same. The stages in the reasons are those of docs/research/V01-V02.md. The
decision is by type, not by path. -/

/-- Why a value of the type `t` has no `Value`, or `none`. A pointer is a value whatever it
points to. The fuel bounds the nesting, as in `valOkIn`. -/
def kindReason (f : Func) : Nat → TyId → Option String
  | 0, _ => some "a type that holds a value of itself (no such Zig)"
  | n + 1, t =>
    match f.types[t]? with
    | none => match carriedTy? f t with
      -- A value of the type `u` carried as bytes.
      | some u => kindReason f n u
      | none => some "a type id outside the type table"
    | some (.int ..) | some .bool | some .void | some .noreturn | some (.errorSet _) => none
    | some (.ptr ..) =>
      if f.ptrTy t || f.sliceTy t || f.volatileTy t || (place? f t).isSome then none
      else if (f.layouts[t]?).any (·.isVolatile) then
        some "`volatile` slices, and `volatile` pointers that are nullable or name a place of bits (not staged)"
      else if f.laneTy t then some "pointers to a lane of a vector that the type does not place (no meaning)"
      else some "bit-pointers that the export does not tell from lane pointers, or whose bits end past the host (no meaning)"
    | some (.optional c) =>
      if ptrOpt f t || f.nullable c then none
      else if f.types[c]? matches some (.ptr ..) then
        some "optionals of volatile or bit-packed pointers (not staged)"
      else kindReason f n c
    | some (.errorUnion _ p) => kindReason f n p
    | some (.float n) =>
      if (floatFmt? n).isSome then none else some "a float of a width outside 16, 32, 64, 80, 128"
    -- A vector of the lanes `vecLane` lists, the lane kinds of `evalLanes` and `reduceStep`; the
    -- checker rejects every other lane kind too (a pointer's).
    | some (.vector _ c) =>
      -- (Of expressions: only the arms of flagged operations take them, `exprReasons`.)
      if vecLane f c || (exprTy? f c).isSome then none else some "vectors of lanes that are no integer, float or `bool` (not staged)"
    | some (.array _ c _) => kindReason f n c
    | some (.struct _ layout fields) =>
      if layout == "packed" then
        if (packedStruct? f t).isSome then none
        else some "packed struct values with a field that is not packable here: a pointer, or a packed union without a dictionary (stage 4)"
      else fields.toList.findSome? fun ft => kindReason f n ft.2
    | some (.tuple fields) => fields.toList.findSome? (kindReason f n)
    | some (.enum ..) =>
      if (enumTag? f t).isSome then none else some "enum values whose tag is no integer (not staged)"
    | some (.union _ layout tag fields) =>
      match tag with
      | some tg =>
        if unionTy f t then
          (kindReason f n tg).orElse fun _ => fields.toList.findSome? fun ft => kindReason f n ft.2
        else some "tagged unions whose tag enum is not exhaustive or has no integer tag (not staged)"
      | none =>
        if layout == "auto" then some "bare unions without a safety tag (not staged)"
        -- An `extern` or `packed` union is its bytes (`Value.bytes`); a packed one has a bit width.
        else if (layoutOf f t).isNone then some "`extern` and `packed` unions without a size in the export (not staged)"
        else if layout == "packed" && (packedUnion? f t).isNone then
          some "packed union values with a field that is not packable here: a pointer, or a packed union without a dictionary (stage 4)"
        else none
    -- A thread's handle, `std.Io` and `Io.Group` (`Value.handle`): the bound calls take and make the first two and
    -- take a pointer to the last.
    | some .thread | some .io | some .ioGroup => none
    -- An `Io.Future` (`futureVal`). Every one is in memory: its record is, and `await` and `cancel` take its address.
    | some (.future c) => (kindReason f n c).orElse fun _ =>
      if (itemEnc? f t).isSome then none
      else some "an `Io.Future` whose result has no memory encoding, or at a target without its encoding (not staged)"
    | some (.floatExpr n) => if (floatFmt? n).isSome then none
        else some "a float of a width outside 16, 32, 64, 80, 128"
    | some (.opaque ..) | some (.other _) => some "opaque and other types (not staged)"

/-- Why a pointer constant of a type outside `Func.ptrTy` has no value. -/
def pointerTypeReason : String := "pointer constants of a type that is no pointer of the interpreter (not staged)"

/-- Why the global `g` of `f` has no address: none was set (`Global.block`, `Global.tlsKey`), because its
initial value, or one that it points into, has no bytes here (`Air2Lean/SemGlobals.lean`). -/
def noBlockReason : String :=
  "pointers to a global without a block in the interpreter's initial memory: its initial value has a " ++
    "part, or points to a global with one, without a memory encoding (`withGlobals`, not staged)"

/-- Why the pointer constant `v` of `f` has no value (`ptrInit`), or `none`: it takes address
zero of a nullable pointer, a comptime address, and a pointer into a global that has a block (`Global.block`). -/
def globalReason (f : Func) : Val → Option String
  | .ptrConst t g _ =>
    if (f.globals[g]?).any (·.threadlocal) then
      some "pointer constants into a `threadlocal` global (not staged)"
    else if ((f.globals[g]?).bind Global.block).isNone then some noBlockReason
    else if !(f.ptrTy t || f.placeTy t) then some pointerTypeReason else none
  | .ptrNull t => if !f.nullPtr t then some pointerTypeReason else none
  | .ptrInt t _ => if !f.ptrTy t then some pointerTypeReason else none
  | _ => none

/-- Why a constant with an `undefined` part is no operand. `carryProgram` makes one that the translator carries as
bytes by instructions, unless its parts have no bytes of their own. -/
def undefReason : String :=
  "operands with an `undefined` part that no instruction carries as bytes: a constant of a `packed` struct, " ++
    "a vector or a slice with one, or a place that takes no bytes (not staged)"

/-- Why a constant with an `undefined` pointer is no operand. `undefPtrProgram` gives the pointer an instruction
(`undefCast`) where the generated code writes the operand once. -/
def undefPtrReason : String :=
  "`undefined` pointers in an operand that no instruction reads a word for: a callee, an argument of a thread or OS " ++
    "call, a vector, a pointer without an alignment in the export or one that can be null, or an operation other " ++
    "than a result, a call, an aggregate or an item of one (not staged)"

/-- Does the instruction `i` read a word for its operand, an `undefined` pointer (`castPtr`)? -/
def readsUndefPtr (f : Func) (i : Inst) : Bool :=
  match i.op with
  | .bitcast _ a@(.undef t) =>
    f.ptrTy i.ty && (nullCast? f t i.ty).isNone && (ptrAlignOf f i.ty).any (undefCast f a)
  | _ => false

mutual

/-- Why `operand` has no value for the constant `v`, or `none`. `storeOk`: `v` is the value of a `store`, which
may be or have an `undefined` part (`storeAs`). `inAgg`: `v` is a part of another constant. -/
def constReason (f : Func) (storeOk inAgg : Bool) : Val → Option String
  | .int .. | .enumTag .. | .float .. | .bool _ | .void | .optNull _ | .err .. | .errUnionErr .. => none
  | .inst _ => if inAgg then some "aggregate constants with an instruction part (not staged)" else none
  -- The type of an optional, an error union and a union is `kindReason`'s.
  | .optSome _ v | .errUnionOk _ v | .unionVal _ _ v => constReason f storeOk true v
  | .undef t =>
    if storeOk then none
    else if f.admitsUndefPtr t then some undefPtrReason
    else some undefReason
  -- A callee is no operand (`shapeReasons`); the address of a function is a pointer constant.
  | .func .. => some "a function itself as an operand (not staged)"
  | .agg _ ⟨elems⟩ => constReasons f storeOk elems
  | v@(.ptrConst ..) | v@(.ptrNull _) | v@(.ptrInt ..) => globalReason f v
  | .ptrOther .. => some "comptime pointers (not staged)"
  | .sliceConst t p n => ((constReason f storeOk true p).orElse fun _ => constReason f storeOk true n).orElse fun _ =>
      if f.sliceTy t then none else some pointerTypeReason

/-- The first reason among the parts of an aggregate constant. -/
def constReasons (f : Func) (storeOk : Bool) : List Val → Option String
  | [] => none
  | e :: es => (constReason f storeOk true e).orElse fun _ => constReasons f storeOk es

end

/-- Why the value `v` of a `store` (`storeAs`) or a `@memset` (`memsetOp`) has no bytes, or `none`. -/
def storedReason (f : Func) (memset : Bool) (v : Val) : Option String :=
  if memset then if v.isUndef then none else constReason f false false v
  else (constReason f true false v).orElse fun _ =>
    if !(partUndef v || nanIn f v) || ((v.constTy?.bind fun t => constBytes f.noBody (globalBlock f) true t v).isSome) then none
    else some "a store of a constant with an `undefined` part or a NaN whose type has no bytes here (stage 4)"

/-- The operands that an arm evaluates (debug instructions evaluate none; a constructor
without an arm has its `outside?` reason instead). -/
def opVals : Op → List Val
  | .arith _ _ a b | .div _ a b | .minMax _ a b | .bit _ a b | .cmp _ a b | .boolAnd a b
  | .boolOr a b | .sliceElemVal a b | .ptrAdd _ a b | .elemPtr a b | .ptrElemVal a b
  | .store a b | .arrayElemVal a b | .divFloat a b => [a, b]
  | .mulAdd a b c => [a, b, c]
  | .neg a | .abs a | .sqrt a | .floatRound _ a | .floatConv a | .floatFromInt a | .intFromFloat _ a
  | .not a | .intCast _ a | .trunc a | .bitcast _ a | .isNull a | .isNonNull a | .optPayload a
  | .wrapOptional a | .isErr a | .isNonErr a | .errPayload a | .errCode a | .wrapErrPayload a
  | .wrapErr a | .fieldPtr a _ | .load a | .sliceLen a | .slicePtr a | .br _ a | .condBr a ..
  | .«try» a _ | .ret a | .retLoad a | .structFieldVal a _ | .isNamedEnum a => [a]
  | .isNullPtr _ a | .optPayloadPtr _ a => [a]
  | .isErrPtr _ a | .errPayloadPtr _ a | .errCodePtr a | .tryPtr a _ => [a]
  | .unionTag a | .unionInit _ a => [a]
  | .tagName a | .errorName a | .errorsLenLe a => [a]
  | .setUnionTag p tag => [p, tag]
  | .countBits _ a | .permuteBits _ a => [a]
  | .shift _ a b | .withOverflow _ a b | .shlWithOverflow a b => [a, b]
  -- Vectors, and the transcendental functions.
  | .splat a | .reduce _ a | .arrayToVector a | .libm _ a => [a]
  | .fastBin _ a b => [a, b]
  | .fastUn _ a => [a]
  | .select a b c => [a, b, c]
  | .shuffle a b mask => a :: b.toList ++ mask.toList.flatMap laneVals
  | .switchBr v cases _ | .loopSwitchBr v cases _ =>
    v :: cases.toList.flatMap fun c => c.items.toList ++ c.ranges.toList.flatMap fun (l, h) => [l, h]
  | .switchDispatch _ v => [v]
  | .call callee args => callee :: args.toList
  | .aggregateInit elems => elems.toList
  | .memset a b | .memcpy _ a b | .slice a b => [a, b]
  | .fieldParentPtr a _ | .sliceFieldPtr _ a | .arrayToSlice a => [a]
  | .atomicLoad p _ => [p]
  | .atomicStore p v _ | .atomicRmw _ _ p v => [p, v]
  | .cmpxchg _ p x y _ _ | .vectorStoreElem p x y => [p, x, y]
  | .asm _ _ _ outs ins => (outs.toList ++ ins.toList).filterMap (·.ref)
  | _ => []

/-- An operand's AIR type by the type of each instruction (`operandTy` without an environment). -/
def valTy (tyOf : InstId → Option TyId) : Val → Option TyId
  | .inst x => tyOf x
  | v => v.constTy?

/-- Why a value of the type `t`, which has a `Value`, has no load or store: `loadAs` and
`storeAs` read and write integers (through `intEnc`), `bool` and plain pointers, and the types
with a memory dictionary (`encFor`: aggregates, optionals and slices of parts that have one). -/
def memReason (f : Func) (t : TyId) : Option String :=
  match f.types[t]? with
  | some (.int s w) =>
    if (intEnc f s w).isSome then none
    else some "an integer with padding bits in memory, at a backend whose rule is unknown (not staged)"
  | some .bool => none
  | some (.ptr ..) =>
    if ((f.plainPtr t || f.placeTy t) && (ptrWidth? f).isSome) || (encFor f t).isSome then none
    else some "pointers and slices in memory at a profile without memory encodings (`Sem.hasDicts`, not staged)"
  | some (.optional _) => if (encFor f t).isSome then none else some "optionals in memory (stage 4)"
  | some (.errorUnion ..) => if (encFor f t).isSome then none
    else some "an error union in memory whose payload has no memory encoding, or whose layout is not the error integer's rule (stage 4)"
  | some (.errorSet _) => if (encFor f t).isSome then none
    else some "`anyerror`, an inferred or an empty error set in memory on its own, or a set whose layout is not the error integer's (not staged)"
  | some (.struct ..) | some (.tuple _) | some (.array ..) =>
    if (encFor f t).isSome then none
    else some "aggregates in memory with a part that has no memory encoding (stage 4)"
  | some (.enum ..) => if (encFor f t).isSome then none
    else some "an enum in memory whose tag has no memory encoding at this target (not staged)"
  | some (.float _) => if (encFor f t).isSome then none
    else some "a float in memory under an alignment cap or at a target without its encoding (not staged)"
  | some (.union ..) => if (encFor f t).isSome then none
    else some "a tagged union in memory whose layout is not the compiler's rule, or with a part without a memory encoding (stage 4)"
  | some (.vector ..) => if (encFor f t).isSome then none
    else some "a vector in memory whose lanes or layout have no memory encoding here (stage 5)"
  | some .thread | some .io | some .ioGroup | some (.future _) => if (encFor f t).isSome then none
    else some "a thread's handle, `std.Io`, `Io.Group` or `Io.Future` in memory at a target without its encoding (not staged)"
  | some (.floatExpr _) => some "an expression of a flagged float region in memory: it has no bytes (not staged)"
  | _ => some "`void` in memory (not staged)"

/-- Why a field of an `extern` or `packed` union has no dictionary (`rawField?`): a field type without one,
or a profile without memory dictionaries (`hasDicts`). -/
def rawFieldReason : String :=
  "a field of an `extern` or `packed` union of a type without a memory encoding (not staged)"

/-- Why `@tagName` or `@errorName` has no name block (`Func.nameBlocks`). -/
def nameReason : String :=
  "a name without a block in the interpreter's initial memory: the program has none (constants on a " ++
    "cycle; `withGlobals`, not staged)"

/-- Has the step of `i` through a `volatile` pointer a meaning on a device for the types of its operands (`envStep?`)? -/
def deviceShape (f : Func) (ty : Val → Option TyId) (i : Inst) : Bool :=
  let g := f.unvolatile
  let through (p : Val) (ok : TyId → Bool) : Bool := (ty p).any fun t => f.volatileTy t && ok t
  let item (t : TyId) : Bool := byteLanes g t && (regTy? g i.ty).isSome && (layoutOf g i.ty).isSome
  let address : Bool := f.volatileTy i.ty && ((pointee? g i.ty).bind (layoutOf g)).isSome
  match i.op with
  | .load p => through p fun _ => (regTy? g i.ty).isSome
  | .store p v => through p fun t => match (pointee? g t).bind (regTy? g), (ty v).bind (intTy? g) with
    | some (_, b), some (_, b') => b == b'
    | _, _ => false
  | .ptrElemVal p _ => through p item
  | .fieldPtr base idx => through base fun t => f.volatileTy i.ty && (fieldPtrOffset? g t idx i.ty).isSome
  | .ptrAdd _ p _ => through p fun _ => address
  | .elemPtr p _ => through p fun t => address && byteLanes g t
  | _ => false

/-- Has the declared block `i` a meaning as one event for the types of its operands (`deviceAsm`)? -/
def asmEventShape (f : Func) (ty : Val → Option TyId) (i : Inst) : Bool :=
  match i.op with
  | .asm _ _ _ outputs inputs =>
    (outputs.isEmpty || (intTy? f i.ty).isSome) && inputs.all fun o => (o.ref.bind ty).any fun t => (intTy? f t).isSome
  | _ => false

/-- The reasons of an arm that takes only some of the value kinds: a memory access of a value
that is not an integer, `bool` or pointer (a register local holds any value), a comparison, a
switch selector, a cast, a field pointer. A type with a `kindReason` is reported by that.
`isCell`: the instruction of this id is an address outside the memory (`noMemPtr`);
`tyOf`: the type of each instruction. `w`: the environment of
the program. -/
def shapeReasons (f : Func) (isCell : InstId → Bool) (tyOf : InstId → Option TyId) (i : Inst)
    (w : ProgramEnv := {}) : List String :=
  let valued (t : TyId) : Bool := (kindReason f (f.types.size + 1) t).isNone
  let isInt (t : TyId) : Bool := (intTy? f t).isSome
  -- An integer or an enum (whose value is its tag).
  let isTag (t : TyId) : Bool := (cmpTy? f t).isSome
  let isFloat (t : TyId) : Bool := (floatTy? f t).isSome
  -- The lane type of a vector (`evalLanes`), the type itself otherwise.
  let lane (t : TyId) : TyId := ((vecTy? f t).map (·.2)).getD t
  -- `t` and the result are both vectors or both not.
  let sameShape (t : TyId) : Bool := (vecTy? f t).isSome == (vecTy? f i.ty).isSome
  let cell : Val → Bool
    | .inst a => isCell a
    | _ => false
  -- A pointer that names a place of bits, whose pointee `kindReason` decides; a cell is a value in memory.
  let bitsVal (v : Val) : Bool := (valTy tyOf v).any fun t => place? f t matches some (.bits ..)
  let mem (t : Option TyId) : List String :=
    (t.bind fun t => if valued t then memReason f t else none).toList
  -- `ok t` of the operand's type, when it has a value kind.
  let operand (v : Val) (ok : TyId → Bool) (reason : String) : List String :=
    match valTy tyOf v with
    | some t => if !valued t || ok t then [] else [reason]
    | none => []
  -- An operation on integers, or lane by lane on vectors of the result's length.
  let intLanes (v : Val) (reason : String) : List String :=
    if !valued i.ty then [] else
      operand v (fun t => (vecTy? f t).map (·.1) == (vecTy? f i.ty).map (·.1) &&
        isInt (lane t) && isInt (lane i.ty)) reason
  -- Optionals in memory: a flag byte after a payload with a dictionary, or an optional pointer.
  -- An optional error set has the error's code and no flag byte (`optErrIn?`).
  let flagged (o : TyId) : Bool := (plainOpt f o && ((payloadEnc? f o).isSome || optNever f o)) ||
    (optErrIn? f o).isSome
  let optInMem (p : Val) (ok : TyId → Bool) : List String :=
    operand p (fun t => f.ptrTy t && (pointee? f t).any ok)
      "optionals in memory of a payload without a memory encoding (stage 4)"
  -- Error unions in memory (`errUnionAt?`); `res`: the result is a pointer.
  let errInMem (p : Val) (res : Bool) : List String :=
    operand p (fun t => f.ptrTy t && (pointee? f t).any (fun u => (errUnionAt? f u).isSome) &&
        (!res || f.ptrTy i.ty))
      "error unions in memory of a payload without a memory encoding (stage 4)"
  -- An atomic op on the pointer `p` (`atomicAt?`), with an order that Sema gives it.
  let atomic (u : AtomicUse) (p : Val) (order : Bool) : List String :=
    operand p (fun t => ((pointee? f t).bind (atomicFor? f u)).isSome)
      ("atomic ops on a value that is no integer, `bool`, enum, packed struct or pointer, or whose native op " ++
        "the backend does not give the model's meaning (`Check.lean`'s atomic rules)") ++
    if order then [] else ["an atomic op with an order that Sema rejects"]
  let names (rs : List String) : List String :=
    if nameTy f i.ty then rs
    else ["names at a target whose pointer width has no model (not staged)"]
  let byteLane (p : Val) : List String :=
    operand p (byteLanes f) "an item, through its pointer, of a vector whose lanes have no byte of their own (stage 5)"
  -- Only a cast, `@intFromPtr` and a use as a value take a `volatile` pointer.
  let device (v : Val) : Bool := !(i.op matches .bitcast ..) && (valTy tyOf v).any f.volatileTy
  if i.op.effects.places.any device || i.op.effects.derives.any device || i.op.effects.access.any (device ·.1) then
    if w.device.isNone then
      ["`volatile` pointers: an access is a device's, and the program has no device contract (`ProgramEnv.device`)"]
    else if deviceShape f (valTy tyOf) i then []
    else ["`volatile` pointers: a device's step that is no load or store of an 8-, 16-, 32- or 64-bit integer, and no " ++
      "`volatile` pointer to a field or an item (not staged)"]
  else if i.op.isAsmEvent w.device f.dialect.arch then
    if asmEventShape f (valTy tyOf) i then []
    else ["a declared assembly block with an operand that is no integer (not staged)"]
  else match i.op with
  | .load p => if cell p || bitsVal p then [] else mem (some i.ty)
  -- The loaded type is `retLoadTy?` of the return pointer's type, as in `retLoadVal`.
  | .retLoad p =>
    match (valTy tyOf p).bind (retLoadTy? f) with
    | some t => (kindReason f (f.types.size + 1) t).toList ++ if cell p then [] else mem (some t)
    | none => if ((valTy tyOf p).bind (retUnit? f)).isSome then [] else
      ["a result through the return pointer that is a `packed` struct or union without bits or has no " ++
        "size in the export, or through an operand that is no pointer (not staged)"]
  | .store p v => if cell p || bitsVal p then [] else mem (valTy tyOf v)
  | .vectorStoreElem p _ v =>
    match (valTy tyOf p).bind (laneAt? f · 1 0) with
    | some (.cell .., _) => mem (valTy tyOf v)
    | some _ => []
    | none => operand p (fun _ => false)
        "a store of a lane at a runtime index into a vector that the export gives no lane layout (not staged)"
  | .ptrElemVal p _ => mem (some i.ty) ++ byteLane p
  -- A pointer whose type names its lane is `lanePtrAt`'s.
  | .elemPtr p _ => if f.laneTy i.ty then [] else byteLane p
  | .sliceElemVal .. => mem (some i.ty)
  -- A vector's comparison is its lanes' (`lane`, of a `vecLane` kind).
  | .cmp op a _ => operand a (fun t => sameShape t && (isTag (lane t) || isFloat (lane t) ||
      f.types[lane t]? matches some .bool || f.ptrTy (lane t) ||
      ((op == .eq || op == .ne) && ((packedVal? f (lane t)).isSome || optPtrTy f (lane t) ||
        plainEqTy f (f.types.size + 1) t))))
      "comparisons of slices, and of optionals with a payload that is a float, a packed value or a C pointer (stage 4)"
  | .div .divExactSafe _ _ => if isFloat (lane i.ty) then [] else
      ["the quotient of a float `@divExact` whose type is no float (no such translation)"]
  | .neg _ => if isFloat i.ty then [] else ["integer negation, which Sema writes as `0 - x` (no meaning)"]
  | .abs a => if isFloat i.ty then [] else intLanes a "`@abs` of a value that is no integer"
  | .shift _ a b => intLanes a "a shift of a value that is no integer" ++
      intLanes b "a shift by a count that is no integer, or no vector of the operand's length"
  | .countBits _ a | .permuteBits _ a => intLanes a "a bit count or permutation of a value that is no integer"
  | .withOverflow .. | .shlWithOverflow .. => if (overflowTy? f i.ty).isSome then [] else
      ["an overflow builtin whose result is no pair of an integer and a `u1`, or of vectors of them"]
  -- Every selector that Zig has (`caseHit`).
  | .switchBr v .. | .loopSwitchBr v .. | .switchDispatch _ v =>
    operand v (fun t => isTag t || isBool f t || f.types[t]? matches some (.errorSet _) ||
        (packedVal? f t).isSome || f.ptrTy t)
      "a switch on a value that is no integer, enum, `bool`, error, packed struct or union, or pointer (no such Zig)"
  | .bitcast _ a => if !valued i.ty then [] else
      let usize (t : TyId) : Bool := (usizeOf? f t).isSome
      -- A pointer (`castOperand`), and a type that a cast makes one of.
      let address (t : TyId) : Bool := f.ptrTy t || f.placeTy t
      let target : Bool := f.ptrTy i.ty || f.volatileTy i.ty
      -- `optCast` and `laneCast`: of an instruction (`evalPure`'s `bitcast` arm); `optCast` to an
      -- alignment that is no stricter, of the same kind.
      -- The order of `evalPure`'s arm: a representation cast is no other cast.
      operand a (fun t => coerces f t i.ty ||
        if reprApplies f t i.ty then (reprEnc? f t).isSome && (reprEnc? f i.ty).isSome else
          (isTag t && isTag i.ty) || (isFloat t && isInt i.ty) || (isInt t && isFloat i.ty) ||
          (packedCast? f t i.ty).isSome || (errCast? f t i.ty).isSome ||
          (nullCast? f t i.ty).isSome || (sliceCast? f t i.ty).isSome ||
          (isBool f t && isInt i.ty) || (isInt t && isBool f i.ty) ||
          ((address t || usize t) && target) || (address t && usize i.ty) ||
          (a matches .inst _ && usize t && plainOptPtr f i.ty && (optAlignOf f i.ty).isSome) ||
          (a matches .inst _ && optCastOk f i.ty t) ||
          (a matches .inst _ && laneCastTys f t i.ty))
        ("casts other than integer to integer, between an integer and a float, between pointers, " ++
          "between a pointer and its address, between slices, between error sets, in memory (`coerces`) and " ++
          "between the bytes of values (`reprCast`) (stage 4)") ++
      (if !target then []
        else if (castAlign? f (valTy tyOf a) i.ty).isNone then
          ["a cast to a pointer whose alignment is not known, or of a nullable pointer to a `volatile` one (not staged)"]
        else match a with
          | .inst _ => []
          | _ => if (valTy tyOf a).any usize
              then ["a `bitcast` of an integer constant to a pointer: Sema's placeholder of a comptime-known local (no meaning)"]
              else [])
  | .intCast _ a => if !valued i.ty then [] else
      operand a (fun t => sameShape t && isTag (lane t) && isTag (lane i.ty))
        "integer casts of values that are not integers (stage 4)"
  | .trunc a => if !valued i.ty then [] else
      operand a (fun t => sameShape t && isInt (lane t) && isInt (lane i.ty))
        "integer casts of values that are not integers (stage 4)"
  | .shuffle _ _ mask => if mask.any (· matches .undef)
      then ["an `undefined` lane of a `@shuffle` mask (not staged)"] else []
  | .splat _ => if f.types[i.ty]? matches some (.array _ _ true) &&
        !(arraySentinel? f.types f.layouts i.ty matches some (some _))
      then ["a `@splat` to an array whose sentinel the export does not give (not staged)"] else []
  | .arrayToVector a => operand a (laneCastTys f · i.ty)
      "an `array_to_vector` between types of different lengths or item types"
  | .isNamedEnum a => operand a (fun t => (enumTag? f t).isSome) "`is_named_enum_value` of a value that is no enum"
  -- Names: the program's name blocks (`withGlobals`) as a slice (`nameTy`).
  | .tagName a => names (operand a (fun t => (enumTag? f t).isSome && match Sem.tyOf f t with
      | .enum enum .. => f.nameBlocks.tags.any (·.1 == enum)
      | _ => false) nameReason)
  | .errorName _ => names (if f.nameBlocks.errors.isEmpty then [nameReason] else [])
  | .errorsLenLe a => operand a (fun t => (errInt? f t).isSome && f.errorTable.isSome)
      "an error code without the compilation's error numbering in the export (`Func.errorTable`)"
  -- Optionals in memory (`optInMem`).
  | .isNullPtr _ p => optInMem p fun o => flagged o || ptrOpt f o && (encFor f o).isSome
  | .optPayloadPtr set p =>
    optInMem p fun o => f.ptrTy i.ty && if set then flagged o || ptrOpt f o else optTy f o
  | .isErrPtr _ p | .errCodePtr p => errInMem p false
  | .errPayloadPtr _ p | .tryPtr p _ => errInMem p true
  | .fieldPtr base idx => operand base (fun t => cell base || (fieldPtrOffset? f t idx i.ty).isSome)
      "fields of packed structs and unions (stage 4)"
  -- A union and a `packed` struct without a dictionary have no value kind (`kindReason`); an
  -- error union's or a slice's field is no `struct_field_val`.
  | .structFieldVal a idx =>
    operand a (fun t => structTy f t || unionTy f t || untaggedUnion f t)
      "a field of a value that is no struct or union (stage 4)" ++
    operand a (fun t => !untaggedUnion f t || (rawField? f t idx).isSome) rawFieldReason
  -- Tagged unions: the types their arms take; an `extern` or `packed` union's field (`rawField?`).
  | .unionTag a => operand a (unionTy f) "`get_union_tag` of a value that is no tagged union"
  | .unionInit idx _ =>
    if !valued i.ty || (unionTagVal? f i.ty idx).isSome then []
    else if untaggedUnion f i.ty then if (rawField? f i.ty idx).isSome then [] else [rawFieldReason]
    else ["`union_init` of a field without a tag"]
  | .setUnionTag p tag => operand p (fun t => (pointee? f t).any fun u =>
        (unionTy f u && ((unionOffsets? f u).isSome || soleTag f u tag)) || untaggedUnion f u)
      "`set_union_tag` of a tagged union whose layout is not the compiler's rule (stage 4)" ++
    -- A tag in memory is stored through its type's encoding (`storeAs`).
    (match (valTy tyOf p).bind (pointee? f) with
      | some u => match Sem.tyOf f u, unionOffsets? f u with
        | .union _ _ (some tt) _, some _ => mem (some tt)
        | _, _ => []
      | none => [])
  | .runtimeNavPtr g => if (navKey? f g i.ty).isSome then [] else [noBlockReason]
  | .libm .. => if (libmImpl? f).isSome then [] else
      ["a transcendental function at a profile without a libm key (`BuildProfile.libmKey`; the translator rejects it)"]
  -- Atomic ops (stage 6).
  | .atomicLoad p ord => atomic .load p !writeOrder ord
  | .atomicStore p _ ord => atomic .store p !readOrder ord
  | .atomicRmw op ord p _ => atomic (.rmw op) p (orderOf? ord).isSome
  | .cmpxchg _ p _ _ succ fail => atomic .cmpxchg p ((orderOf? succ).isSome && (orderOf? fail).isSome && !writeOrder fail)
  | .arrayElemVal a _ => operand a (arrayTy f) "an item of a value that is no array (stage 4)"
  | .aggregateInit _ => if valued i.ty && (initCount? f i.ty).isNone
      then ["an aggregate of a type that is no struct, tuple or array, or of an array whose sentinel " ++
        "has no value here (stage 4)"]
      else []
  -- Bulk memory, slicing and parent pointers: the types their arms take.
  | .memset dst _ => operand dst (fun t => countedTy f t && ((itemsTy? f t).bind (itemEnc? f)).isSome)
      "`@memset` of items without a memory encoding (stage 4)"
  | .memcpy _ dst src =>
    let ok := match valTy tyOf dst, valTy tyOf src with
      | some d, some s => (countedTy f d || countedTy f s) && (itemsTy? f s).isSome &&
          ((itemsTy? f d).bind (layoutOf f)).isSome
      | _, _ => false
    if ok then [] else ["`@memcpy` or `@memmove` of operands that are no slices, array or many-item " ++
      "pointers, or of items without a size (not staged)"]
  | .fieldParentPtr p idx =>
    let ok := ((valTy tyOf p).bind (fieldPtrOffset? f i.ty idx)).isSome && f.ptrTy i.ty &&
      ((pointee? f i.ty).bind (parentCheck? f)).isSome
    if !valued i.ty || ok then [] else
      ["`@fieldParentPtr` to a packed struct or a type without a layout (stage 4)"]
  | .sliceFieldPtr _ p => operand p (fun t => (pointee? f t).any f.sliceTy && f.ptrTy i.ty)
      "pointers into the fields of a slice that is volatile or bit-packed (not staged)"
  | .slice p _ => operand p (fun t => f.ptrTy t || (plainOptPtr f t && (optPayloadTy? f i.ty).any f.plainSlice))
      "a slicing of a value that is no plain pointer, or of an optional one to a slice that is not optional (not staged)"
  | .slicePtr s => operand s (fun t => !f.nullable t || f.nullable i.ty)
      "the pointer of a nullable slice as a nonnullable one (no meaning)"
  | .arrayToSlice p => operand p (fun t => (countOf? f t).isSome)
      "`array_to_slice` of a pointer that is no array pointer (not staged)"
  | .asm _ _ _ outs ins => match i.op.asmAllowEntry? f.dialect.arch with
    | none => [deviceAsmReason]
    | some entry => match entry.semantics with
      | .spinHint => if spinHint f i then [] else ["a spin hint with operands or a value (no such Zig)"]
      | .opaque => ["an assembly block that the instruction model does not cover (premise ASM-01: any function)"]
      | .isa | .envRead =>
        -- A region's base is a plain pointer.
        let ok (t : TyId) : Bool := (asmDict? f t).isSome || (f.plainPtr t && !entry.regions.isEmpty)
        let reason := "an operand of an assembly block that is no integer or integer vector of a register's size, or " ++
          "an output without a layout (no such translation)"
        (outs.toList.flatMap fun o => match o.ref with
          | none => if ok i.ty then [] else [reason]
          | some r => operand r (fun t => f.ptrTy t && (pointee? f t).any fun t => ok t && (layoutOf f t).isSome) reason ++
              mem ((valTy tyOf r).bind (pointee? f))) ++
          ins.toList.flatMap fun o => (o.ref.toList).flatMap fun r => operand r ok reason
  | _ => []

/-- `shapeReasons` of an instruction that reads or makes a value carried as bytes (`carriedPart`, `carriedMade`,
`loadCarried`, `storeCarried`); `none` for one that does neither. Passing such a value on (`ret`, `br`, a call, a
block's result) takes every one. -/
def carriedReasons (f : Func) (tyOf : InstId → Option TyId) (i : Inst) : Option (List String) :=
  let base (v : Val) : Option TyId := (valTy tyOf v).bind (carriedTy? f)
  let need (ok : Bool) (reason : String) : List String := if ok then [] else [reason]
  let noParts := "a part of a value carried as bytes whose type has no place for it in memory (not staged)"
  let part (a : Val) (ok : TyId → Bool) : Option (List String) := (base a).map fun t => need (ok t) noParts
  let made (ok : TyId → Bool) : Option (List String) := (carriedTy? f i.ty).map fun t =>
    need (ok t) "a value carried as bytes that is made of parts without a place in memory (not staged)"
  let shelled (t : TyId) : Bool := (shell? f t).isSome
  -- `partOk` of the operand `a` of the type `c`.
  let held (a : Val) (c : TyId) : Bool := a.isUndef || (base a).isSome || sliceFree f.noBody (f.types.size + 1) c
  match i.op with
  | .load _ => (carriedTy? f i.ty).map fun t => need (carriable f t)
      "a load of a value carried as bytes whose type has no memory encoding, or a slice (not staged)"
  | .store _ v => (base v).map fun t => need ((itemEnc? f t).isSome && !f.nullPtr t)
      "a store of a value carried as bytes whose type has no memory encoding, or of a nullable pointer (not staged)"
  | .isNull a | .isNonNull a | .optPayload a => part a fun t => optTy f t && shelled t
  | .isErr a | .isNonErr a | .errPayload a | .errCode a => part a fun t => isErrorUnion f t && shelled t
  | .unionTag a => part a fun t => unionTy f t && shelled t
  | .structFieldVal a idx => part a fun t =>
      if untaggedUnion f t then match carriedTy? f i.ty with
        | some u => (itemEnc? f u).isSome
        | none => (rawField? f t idx).isSome
      else shelled t && (unionTy f t || structTy f t)
  | .arrayElemVal a _ => part a fun t => shelled t && arrayTy f t
  | .wrapOptional a => made fun t => optTy f t && (ptrOpt f t || shelled t) && (optPayloadTy? f t).any (held a)
  | .wrapErrPayload a => made fun t => match f.types[t]? with
      | some (.errorUnion _ c) => shelled t && held a c
      | _ => false
  | .unionInit idx a => made fun t =>
      if (unionTagVal? f t idx).isSome then unionTy f t && shelled t && match f.types[t]? with
        | some (.union _ _ _ fields) => (fields[idx]?).any fun ft => held a ft.2
        | _ => false
      else match f.types[t]? with
        | some (.union _ "extern" none fields) => (layoutOf f t).isSome && (fields[idx]?).any fun (_, ft) =>
            -- `carriedMade` takes no pointer's byte of a carried operand.
            (base a).isNone || !tyHoldsPtr f.types ft
        | _ => false
  | .aggregateInit elems => made fun t => shelled t && initCount? f t == some elems.size &&
      (aggTys? f t).any fun ts => (ts.zip elems.toList).all fun (c, a) => held a c
  | .arg _ | .ret _ | .br .. | .call .. | .block _ | .dbg .. => none
  | op => if (carriedTy? f i.ty).isSome || (opVals op).any fun v => (base v).isSome
      then some ["an operation on a value carried as bytes that reads no part of it (no such translation)"] else none

/-- Why an instruction on expressions of a flagged region (§Flagged floats) has no meaning here. The operations of
a region have the types of the lowering, and nothing else takes an expression but a block's result and a local
that is a register: an expression has no bytes, so a local that is a stack block cannot hold one.
`isCell`, `tyOf`: as in `shapeReasons`. -/
def exprReasons (f : Func) (isCell : InstId → Bool) (tyOf : InstId → Option TyId) (i : Inst) : List String :=
  let isExpr (t : TyId) : Bool := (exprTy? f (lanedTy? f t).2).isSome
  let need (ok : Bool) (reason : String) : List String := if ok then [] else [reason]
  let types := "a flagged float operation without the types that the lowering gives (`FastMath.lower`; no such translation)"
  let inBlock := "a local of a flagged float region that is no register: an expression has no bytes (not staged)"
  match i.op with
  | .fastBin op a b => need (((valTy tyOf a).bind fun ta => (valTy tyOf b).bind fun tb =>
      fastBinTys? f op ta tb i.ty).isSome) types
  | .fastUn op a => need (((valTy tyOf a).bind (fastUnTys? f op · i.ty)).isSome) types
  | .alloc => need (!(pointee? f i.ty).any isExpr || isCell i.id || copyAlloc f i.id i.ty) inBlock
  | .block _ | .br .. | .load _ | .store .. | .line _ | .dbg .. => []
  | op => need (!(isExpr i.ty || (opVals op).any fun v => (valTy tyOf v).any isExpr))
      "an operation outside a flagged float region on an expression (no such translation)"

/-- Why a call of the row `fn` with the spawned function `worker` has no meaning here (`evalBound`),
or `none`. `callOk`: as in `unsupported`. `first`: the type of the first operand. -/
def boundReason (f : Func) (callOk : String → Bool) (first : Option TyId) (fn : ThreadFn) (worker : Option String) :
    Option String :=
  match fn with
  | .futureAwait | .futureCancel => if (futureResult? f first).isSome then none
    else some "an `Io.Future` whose result has no memory encoding, or at a target without its encoding (not staged)"
  | .spawn | .groupAsync | .groupConcurrent | .futureAsync =>
    if worker.any callOk then none else some "a spawn of a function outside the program (stage 6)"
  | _ => none

/-- Why a call of the OS row `fn` has no meaning in a program with the environment `w` (`evalOs`), or `none`. -/
def osReason (w : ProgramEnv) (fn : OsFn) : Option String :=
  if fn.env && w.os.isNone then some "a clock or the CPU mask in a program that is given no OS environment (`ProgramEnv.os`)"
  else none

/-- The reasons that keep one instruction of `f` outside the fragment; none: the arm of `i` runs
for the kinds of its operands. `isCell`, `tyOf`: as in `shapeReasons`. `callOk`: a direct call
to this name has a meaning (a function of the program). `fnReason`: why a call through a pointer of this
type has none (`Program.fnTypeReason`). `w`: the environment of the program. -/
def unsupported (f : Func) (isCell : InstId → Bool) (tyOf : InstId → Option TyId)
    (callOk : String → Bool) (fnReason : TyId → Option String) (i : Inst) (w : ProgramEnv := {}) : List String :=
  match outside? i.op with
  | some reason => [reason]
  | none =>
    let panicCall := match i.op with
      | .call (.func callee ..) _ => (panicOf? callee).isSome
      | _ => false
    let callee : List String := match i.op with
      | .call (.func callee _ worker) args =>
        if panicCall then [] else
        match boundFn? f callee with
        | some (.thread fn) => (boundReason f callOk (args[0]?.bind (valTy tyOf)) fn worker).toList
        | some (.os fn) => (osReason w fn).toList
        | none =>
          if callOk callee then []
          else ["a function outside the program (an external model, stage 6)"]
      | .call callee _ => ((valTy tyOf callee).bind fnReason).toList
      | _ => []
    -- A call to a panic handler evaluates no argument, `Thread.spawn` not its configuration.
    let vals := match i.op with
      | .call (.func callee ..) args =>
        if panicCall then []
        else if boundFn? f callee == some (BoundFn.thread .spawn) then args.toList.drop 1 else args.toList
      | .call callee args => callee :: args.toList
      | op => opVals op
    -- `undefined` is the value of a `store` and of a `@memset` only (`storeAs`, `cellVal`).
    let stored := match i.op with | .store _ v => some (false, v) | .memset _ v => some (true, v) | _ => none
    -- A carried value is made of an `undefined` operand too (`carriedOperand`).
    let made := (carriedTy? f i.ty).isSome &&
      i.op matches .wrapOptional _ | .wrapErrPayload _ | .unionInit .. | .aggregateInit _
    let ofVal (v : Val) : List String :=
      if made && v.isUndef then [] else
      match (match stored with
        | some (memset, w) => if w == v then storedReason f memset v else constReason f false false v
        | none => if readsUndefPtr f i then none else constReason f false false v) with
      | some r => [r]
      | none => ((valTy tyOf v).bind (kindReason f (f.types.size + 1))).toList
    callee ++ ((kindReason f (f.types.size + 1) i.ty).toList ++ vals.flatMap ofVal
      ++ (carriedReasons f tyOf i).getD (shapeReasons f isCell tyOf i w) ++ exprReasons f isCell tyOf i).eraseDups

/-- The exact prefixed body that `execLoop` invokes, also used by a certificate proving a
single invocation. This does not add a function-entry tick to an extracted loop helper. -/
def execIteration [Monad M] [∀ α, Lean.Order.CCPO (M α)] [Lean.Order.MonoBind M] [BodyMonad M Tgt]
    (c : Ctx M) (body : List Inst) (env : Env) : StateT Frame M Exit :=
  iteration c (execBody c body env)

/-- Do the arguments match the parameter types, one for one (`valOkIn`)? The fuel bounds no type: a
type holds a value of itself only behind a pointer, so no nesting is deeper than the type table is long. -/
def argsOk (f : Func) : List TyId → List Value → Bool
  | [], [] => true
  | t :: ts, v :: vs => valOkIn f (f.types.size + 1) t v && argsOk f ts vs
  | _, _ => false

/-- Run a function on its argument values: an empty SSA environment (each `arg` instruction
binds its parameter) and no local cells. A call whose arguments do not match the parameter
types, and a function that ends other than by `ret`, are stuck. The stack blocks of its addressable
locals are allocated first (`allocSlots`). The original program fixes
instrumentation even when a generic preservation theorem changes debug IDs in `f`;
`run` and `runOn` bind `f` to that program's actual lookup. A recursive memory function
(`Program.framed`) charges its frame to the thread's stack budget after its entry tick
(`Zig.enterFrame`, a `.stackOverflow` past the budget) and releases it after its stack blocks
(`Zig.leaveFrame`), as the emitted definition does (MM-5, STK-01); a panic leaves it charged. -/
def execFunc [Monad M] [∀ α, Lean.Order.CCPO (M α)] [Lean.Order.MonoBind M] [BodyMonad M Tgt]
    (prog : Prog) (call : Oracle M) (f : Func) (args : List Value) : M Value :=
  if argsOk f f.params.toList args then do
    if prog.entryTicked f.name then BodyMonad.mem Zig.tick
    if prog.framed f.name then BodyMonad.mem Zig.enterFrame
    let slots ← allocSlots (slotsOf f)
    let (e, _) ← (execBody ⟨prog, f, args, call, fun _ => none, slots⟩ f.body.toList (fun _ => none)).run {}
    -- The stack frame ends at the return (a panic leaves the memory behind), its blocks in
    -- reverse order of their allocation, so each free is of
    -- the top entry of the thread's stack accounting, the shape the logic's free rule takes
    -- (MM-18). The order is a discipline, not a check: `Zig.free` accepts any live block, a
    -- stack entry pops lazily (`StackState.held`), and nothing runs between these frees, so the
    -- memory after the last one is the same for any order.
    slots.reverse.forM fun s => BodyMonad.mem (Zig.free s.2)
    if prog.framed f.name then BodyMonad.mem Zig.leaveFrame
    match e with
    | .ret v => pure v
    | _ => BodyMonad.mem (StateT.lift stuck)
  else BodyMonad.mem (StateT.lift stuck)

/-- The integer an `int` value holds, at width `w` (`0` for any other value). -/
def Value.toBV (w : Nat) : Value → BitVec w
  | .int _ w' v => if h : w' = w then v.cast h else 0
  | _ => 0

def Value.toBool : Value → Bool
  | .bool b => b
  | _ => false

/-- The slice a `slice` value holds (the empty slice at `Zig.Ptr.null` for any other value). -/
def Value.toSlice : Value → Zig.Slice
  | .slice s => s
  | _ => ⟨Zig.Ptr.null, 0⟩

/-- The pointer a `ptr` value holds (`Zig.Ptr.null` for any other value). -/
def Value.toPtr : Value → Zig.Ptr
  | .ptr p => p
  | _ => Zig.Ptr.null

/-- The thread id a thread's handle holds (`0` for any other value). -/
def Value.toThread : Value → Zig.ThreadId
  | .handle (.thread tid) => tid
  | _ => 0

/-- The error an `errName` value holds (`""` for any other value). -/
def Value.toErr : Value → Zig.ErrName
  | .errName n => n
  | _ => ""

theorem argsOk_nil {f : Func} {args : List Value} (h : argsOk f [] args = true) : args = [] := by
  cases args <;> simp_all [argsOk]

theorem argsOk_cons {f : Func} {t : TyId} {ts : List TyId} {args : List Value}
    (h : argsOk f (t :: ts) args = true) :
    ∃ v vs, args = v :: vs ∧ valOkIn f (f.types.size + 1) t v = true ∧ argsOk f ts vs = true := by
  cases args with
  | nil => simp [argsOk] at h
  | cons v vs => simp only [argsOk, Bool.and_eq_true] at h; exact ⟨v, vs, rfl, h⟩

/-- The alignment check of a pointer that is not null (`nullCast`). -/
theorem optForM_some {m : Type → Type} [Monad m] {α : Type} (g : α → m PUnit) (a : α) :
    (some a).forM g = g a := rfl

/-- The sign of a constant, for a signed shift count (`Value.withCount`). -/
theorem msb_ofNat (w n : Nat) : (BitVec.ofNat w n).msb = decide (2 ^ (w - 1) ≤ n % 2 ^ w) := by
  rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat]

theorem valOk_undef (t : Ty) : valOk t .undef = false := by
  cases t <;> first
    | rfl
    | (simp [valOk, Value.hasCount, Value.items?]; done)
    | (rename_i tag _; cases tag <;> simp [valOk, Value.hasCount, Value.items?])

theorem valOk_int {s : Bool} {w : Nat} {v : Value} (h : valOk (.int s w) v = true) :
    v = .int s w (v.toBV w) := by
  cases v <;> simp_all [valOk, Value.toBV]
  obtain ⟨rfl, rfl⟩ := h; simp

theorem valOk_bool {v : Value} (h : valOk .bool v = true) : v = .bool v.toBool := by
  cases v <;> simp_all [valOk, Value.toBool]

theorem valOk_void {v : Value} (h : valOk .void v = true) : v = .void := by
  cases v <;> simp_all [valOk]

theorem valOk_ptr {size : String} {c : Bool} {t : TyId} {v : Value}
    (h : valOk (.ptr size c t) v = true) (hs : size ≠ "slice") : v = .ptr v.toPtr := by
  cases v <;> simp_all [valOk, Value.toPtr]

theorem valOk_slice {c : Bool} {t : TyId} {v : Value}
    (h : valOk (.ptr "slice" c t) v = true) : v = .slice v.toSlice := by
  cases v <;> simp_all [valOk, Value.toSlice]

theorem valOk_thread {v : Value} (h : valOk .thread v = true) : v = .handle (.thread v.toThread) := by
  unfold valOk at h
  split at h <;> first | rfl | (simp_all; done)

theorem valOk_io {v : Value} (h : valOk .io v = true) : v = .handle .io := by
  unfold valOk at h
  split at h <;> first | rfl | (simp_all; done)

theorem valOk_err {f : Func} {n : Nat} {t : TyId} {names : Option (Array String)} {v : Value}
    (h : valOkIn f (n + 1) t v = true) (ht : f.types[t]? = some (.errorSet names)) : v = .errName v.toErr := by
  cases v <;> simp_all [valOkIn, valOk, Value.toErr]

/-- A value of a declared error set is one of the set's errors. -/
theorem valOk_err_contains {f : Func} {n : Nat} {t : TyId} {names : Array String} {v : Value}
    (h : valOkIn f (n + 1) t v = true) (ht : f.types[t]? = some (.errorSet (some names))) :
    names.toList.contains v.toErr = true := by
  cases v <;> simp_all [valOkIn, valOk, Value.toErr, errIn]

/-! ## Programs -/

section Monotone
open Lean.Order

variable [Monad M] [∀ α, CCPO (M α)] [MonoBind M]

/-- A call in a body is monotone in its callee. -/
theorem monotone_liftCall {γ α : Type} [PartialOrder γ] (g : γ → M α) (hg : monotone g) :
    monotone (fun x => (StateT.lift (g x) : StateT Frame M α)) := by
  apply monotone_of_monotone_apply; intro fr
  show monotone (fun x => (g x) >>= fun a => pure (a, fr))
  exact monotone_bind _ _ _ hg (monotone_const _)

/-- A call of a function is monotone in the call oracle, with its conversions. -/
theorem monotone_callFn [BodyMonad M Tgt] (prog : Prog) (f : Func) (args : List Value)
    (view : InstId → Option (Array Value)) (via : Option String) (name : String) (vs : List Value) :
    monotone (fun o : Oracle M => callFn ⟨prog, f, args, o, view, slots⟩ via name vs) := by
  have hcall (vs : List Value) : monotone (fun o : Oracle M => (StateT.lift (o name vs) : StateT Frame M Value)) :=
    monotone_liftCall _ (monotone_apply _ _ (monotone_apply _ _ monotone_id))
  unfold callFn
  dsimp only
  split
  · exact hcall _
  · exact monotone_bind _ _ _ (monotone_const _) (monotone_of_monotone_apply _ fun _ =>
      monotone_bind _ _ _ (hcall _) (monotone_const _))

/-- A direct call is monotone in the call oracle, with a bound one's calls back into the program. -/
theorem monotone_callValue [BodyMonad M Tgt] (prog : Prog) (f : Func) (args : List Value)
    (view : InstId → Option (Array Value)) (env : Env) (name : String) (worker : Option String)
    (vals : Array Val) :
    monotone (fun o : Oracle M => callValue ⟨prog, f, args, o, view, slots⟩ env name worker vals) := by
  have hcall (n : String) (vs : List Value) :
      monotone (fun o : Oracle M => (StateT.lift (o n vs) : StateT Frame M Value)) :=
    monotone_liftCall _ (monotone_apply _ _ (monotone_apply _ _ monotone_id))
  unfold callValue
  dsimp only
  split
  · exact monotone_bind _ _ _ (monotone_const _) (monotone_of_monotone_apply _ fun _ =>
      monotone_callFn _ _ _ _ _ _ _)
  · refine monotone_bind _ _ _ (monotone_const _) (monotone_of_monotone_apply _ fun eager => ?_)
    split
    · split
      · exact monotone_bind _ _ _ (hcall _ _) (monotone_const _)
      · exact monotone_const _
    · exact monotone_const _
  · refine monotone_bind _ _ _ (monotone_const _) (monotone_of_monotone_apply _ fun _ => ?_)
    split
    · exact monotone_const _
    · exact monotone_bind _ _ _ (hcall _ _) (monotone_const _)
  · exact monotone_const _
  · exact monotone_const _

/-- A call through a pointer is monotone in the call oracle. -/
theorem monotone_callPtr [BodyMonad M Tgt] (prog : Prog) (f : Func) (args : List Value)
    (view : InstId → Option (Array Value)) (env : Env) (callee : Val) (vals : Array Val) :
    monotone (fun o : Oracle M => callPtr ⟨prog, f, args, o, view, slots⟩ env callee vals) := by
  unfold callPtr
  dsimp only
  repeat refine monotone_bind _ _ _ (monotone_const _) (monotone_of_monotone_apply _ fun _ => ?_)
  split
  · exact monotone_callFn _ _ _ _ _ _ _
  · exact monotone_liftCall _ (monotone_apply _ _ (monotone_apply _ _ monotone_id))

/-- `Zig.monotone_loop` for a body over any monad. -/
theorem monotone_loopOf {ε γ : Type} [PartialOrder γ] (f : γ → M ε) (again : ε → Bool)
    (hmono : monotone f) : monotone (fun (x : γ) => Zig.loop (f x) again) := by
  intro x1 x2 hx
  have hle : f x1 ⊑ f x2 := hmono x1 x2 hx
  apply Zig.loop.fixpoint_induct (f x1) again (motive := fun v => v ⊑ Zig.loop (f x2) again)
  · exact fun _ hc h => csup_le hc h
  · intro l hl
    rw [Zig.loop.eq_1 (f x2) again]
    apply PartialOrder.rel_trans (MonoBind.bind_mono_left hle)
    apply MonoBind.bind_mono_right
    intro e
    split
    · exact hl
    · exact PartialOrder.rel_refl

variable [BodyMonad M Tgt]

/-- A round of a loop is monotone in its body: its tick does not read the oracle. -/
theorem monotone_iteration {γ α : Type} [PartialOrder γ] {c : γ → Ctx M} {g : γ → StateT Frame M α}
    (hc : ∀ x y, (c x).prog.ticked (c x).func.name = (c y).prog.ticked (c y).func.name)
    (hg : monotone g) : monotone fun x => iteration (c x) (g x) := by
  intro x y h
  simp only [iteration, hc x y]
  exact (monotone_ite _ _ _ (monotone_bind _ _ _ (monotone_const _)
    (monotone_of_monotone_apply _ fun _ => hg)) hg) x y h

/-- A body is monotone in its call oracle: a more defined callee gives a more defined
caller. -/
theorem execBody_mono (prog : Prog) (f : Func) (args : List Value)
    (view : InstId → Option (Array Value)) {slots : List (InstId × Zig.Ptr)} :
    ∀ l env, monotone (fun o : Oracle M => execBody ⟨prog, f, args, o, view, slots⟩ l env) := by
  apply execBody.induct ⟨prog, f, args, (fun _ _ => BodyMonad.mem (StateT.lift stuck) : Oracle M), view, slots⟩
    (motive2 := fun i rest env => monotone (fun o : Oracle M => execInst ⟨prog, f, args, o, view, slots⟩ i rest env))
    (motive4 := fun x cs el env => monotone (fun o : Oracle M => execSwitch ⟨prog, f, args, o, view, slots⟩ x cs el env))
    (motive5 := fun id body env => monotone (fun o : Oracle M => execLoop ⟨prog, f, args, o, view, slots⟩ id body env))
    (motive3 := fun id cs el env => monotone (fun o : Oracle M => execDispatch ⟨prog, f, args, o, view, slots⟩ id cs el env))
  case case1 =>
    intro env
    simp only [execBody]
    exact monotone_const _
  case case2 =>
    intro i rest env ih
    simpa only [execBody] using ih
  case case34 =>
    intro x sc more el env ihb ihm
    unfold execSwitch
    refine monotone_bind (m := StateT Frame M) (γ := Oracle M) (α := Bool) (β := Exit)
      (fun _ => liftMem (caseHit f env x sc)) _ (monotone_const _) ?_
    exact monotone_of_monotone_apply _ fun b =>
      monotone_ite (b = true) _ _ ihb ihm
  case case33 =>
    intros
    simp only [execSwitch]
    assumption
  case case35 =>
    intros
    simp only [execLoop]
    exact monotone_loopOf _ _ (monotone_iteration (fun _ _ => rfl) ‹_›)
  case case32 =>
    intro id cs el env ih
    simp only [execDispatch]
    refine monotone_loopOf _ _ (monotone_iteration (fun _ _ => rfl) ?_)
    refine monotone_bind _ _ _ (monotone_const _) (monotone_of_monotone_apply _ fun fr => ?_)
    split
    · exact ih _
    · exact monotone_const _
  all_goals first
    | (intro i; obtain ⟨id, ty, op⟩ := i; intro rest env; intros
       simp only at *
       subst_vars
       simp only [execInst]
       try simp only [*, ↓reduceIte, Bool.false_eq_true]
       repeat' (first
         | assumption
         | monotonicity
         | (apply_assumption <;> rfl))
       done)
    | (intro i; obtain ⟨id, ty, op⟩ := i; intro rest env; intros
       simp only at *
       subst_vars
       simp only [execInst]
       try simp only [*]
       first
         | refine monotone_bind _ _ _ (monotone_callValue prog f args view _ _ _ _) ?_
         | refine monotone_bind _ _ _ (monotone_callPtr prog f args view _ _ _) ?_
       apply monotone_of_monotone_apply; intro v; apply_assumption
       done)
    | (intros
       unfold execInst
       split <;> first
         | (exfalso; solve_by_elim)
         | (repeat' (first
             | assumption
             | monotonicity
             | (apply_assumption <;> rfl)); done))

@[partial_fixpoint_monotone]
theorem execFunc_mono {γ : Type} [PartialOrder γ] (prog : Prog) (g : γ → Oracle M) (hg : monotone g)
    (f : Func) (args : List Value) : monotone (fun x => execFunc prog (g x) f args) := by
  -- Only the body's run reads the oracle; the frame's end after it (the frees, the exit) is the
  -- same for every oracle, so it is not restated here.
  have hrun : ∀ slots, monotone (fun x =>
      (execBody ⟨prog, f, args, g x, fun _ => none, slots⟩ f.body.toList (fun _ => none)).run {}) :=
    fun slots => monotone_compose (g := fun o : Oracle M =>
      (execBody ⟨prog, f, args, o, fun _ => none, slots⟩ f.body.toList (fun _ => none)).run {}) hg
      (monotone_stateTRun _ (execBody_mono prog f args _ _ _) _)
  unfold execFunc
  apply monotone_ite _ _ _ _ (monotone_const _)
  -- The entry tick and the frame's charge are unit steps that do not read the oracle.
  repeat' (first
    | exact monotone_bind _ _ _ (hrun _) (monotone_const _)
    | apply monotone_ite
    | (apply monotone_bind
       exact monotone_const _
       apply monotone_of_monotone_apply; intro))

end Monotone


/-! ## Calls of registry models

A function outside the program has a meaning only if the model registry names it: then a call runs
the definition that the generated code calls (`air2lean_model_<i>`, `Emit.emitModel`), through the
oracle `Models.ext`. The interpreter has no model of its own. A certificate gives the oracle from the
generated definitions, so it adds no premise beyond those of the registry.

The oracle is in `Zig.MemM`, which is every model's type: a pure model, one that reads or writes memory, and
one that steps on state of the operating system. In a concurrent function the interpreter
stops before the model runs (`ConcM.shared`), as the generated call does (`Zig.callSharedC`). -/

/-- What the registry models of `p` do. The class has the program as its parameter, so the oracles of
two programs cannot be taken for each other. It has no default instance: a stuck run is below every other,
so an oracle that a certificate forgot would make its inequalities hold of nothing. -/
class Models (p : Prog) where
  ext : Oracle

/-- The oracle of a program without a registry. No program with a model has it. -/
@[instance_reducible] def Models.empty {p : Prog} (_ : p.models = #[]) : Models p :=
  ⟨fun _ _ => StateT.lift stuck⟩

/-- The value `v` if it is one of the type of the calls of `name`. -/
def modelValue (p : Prog) (name : String) (v : Value) : MemM Value :=
  match p.callRet? name with
  | some (f, t) => if valOkIn f (f.types.size + 1) t v then pure v else StateT.lift stuck
  | none => StateT.lift stuck

/-- A call of a function without a body: the oracle's answer for a registry model. Any other name and
a value that has not the type of the call are stuck. -/
def modelCall (p : Prog) [Models p] (name : String) (args : List Value) : MemM Value :=
  if p.isModel name then do modelValue p name (← Models.ext p name args) else StateT.lift stuck

theorem modelCall_stuck {p : Prog} [Models p] {name : String} (h : p.isModel name = false)
    (args : List Value) : modelCall p name args = StateT.lift stuck := by
  simp only [modelCall, h, Bool.false_eq_true, ite_false]

theorem isModel_of_lookup {p : Prog} {name : String} {f : Func} (h : p.lookup name = some f) :
    p.isModel name = false := by
  simp only [Program.isModel, h, Option.isNone_some, Bool.and_false]

theorem lookup_of_isModel {p : Prog} {name : String} (h : p.isModel name = true) : p.lookup name = none :=
  Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.1 h).2

open Lean.Order in
/-- What holds of a registry model's answer holds of `modelCall`: every other answer is no behaviour. -/
theorem modelCall_le {p : Prog} [Models p] {name : String} {args : List Value} {y : MemM Value}
    (h : p.isModel name = true → modelCall p name args ⊑ y) : modelCall p name args ⊑ y := by
  cases hm : p.isModel name with
  | true => exact h hm
  | false => rw [modelCall_stuck hm]; intro m; exact FlatOrder.rel.bot

/-- No name of `names` is a registry model's. A certificate decides it of the functions that it is about. -/
abbrev NoModel (p : Prog) (names : List String) : Prop := names.all (!p.isModel ·) = true

theorem modelCall_of_noModel {p : Prog} [Models p] {names : List String} (h : NoModel p names) {name : String}
    (hn : name ∈ names) (args : List Value) : modelCall p name args = StateT.lift stuck :=
  modelCall_stuck (by simpa using List.all_eq_true.1 h name hn) args

/-- A program without a registry has no model. -/
theorem isModel_of_empty {p : Prog} (h : p.models = #[]) (name : String) : p.isModel name = false := by
  simp [Program.isModel, Program.modelNames, h]

theorem NoModel.of_empty {p : Prog} {names : List String} (h : p.models = #[]) : NoModel p names :=
  List.all_eq_true.2 fun name _ => by rw [isModel_of_empty h name]; rfl

/-! ## Calls of the environment

A function type that the model registry opens (docs/interfaces.md) has implementations outside the program.
What such a function does is the parameter `Environment.ext`, as a registry model's answer is `Models.ext`: the
interpreter assumes nothing of it, and what a proof needs is the interface's contract (EXT-05). The oracle is
in `ConcM`, since the environment's function can stop, spawn and run other threads' steps between. -/

/-- What the environment's functions do in `p`: `ext tn (.ptr q :: args)` runs the one at `q`, of the open type
`tn`. No default instance, as `Models`. -/
class Environment (Tgt : Type) (p : Prog) where
  ext : Oracle (ConcM Tgt)

/-- The environment of a program without open types, which never asks it. -/
@[instance_reducible] def Environment.empty {Tgt : Type} {p : Prog} (_ : p.funcs.all (·.openFnTys.isEmpty) = true) :
    Environment Tgt p := ⟨fun _ _ => ConcM.liftMem (StateT.lift stuck)⟩

/-- The value `v` if it is one of the result type of the open type `tn`. -/
def openValue (p : Prog) (tn : String) (v : Value) : MemM Value :=
  match p.openRet? tn with
  | some (f, t) => if valOkIn f (f.types.size + 1) t v then pure v else StateT.lift stuck
  | none => StateT.lift stuck

/-- A call of the environment's function of the open type `tn`, by its address and arguments. Any other name
and a result that has not the type of the call are stuck. -/
def openCall (Tgt : Type) (p : Prog) [Environment Tgt p] (tn : String) (args : List Value) : ConcM Tgt Value :=
  if p.isOpen tn then Environment.ext p tn args >>= fun v => ConcM.liftMem (openValue p tn v)
  else ConcM.liftMem (StateT.lift stuck)

theorem isOpen_of_lookup {p : Prog} {name : String} {f : Func} (h : p.lookup name = some f) :
    p.isOpen name = false := by
  simp only [Program.isOpen, h, Option.isNone_some, Bool.and_false, Bool.false_and]

theorem isOpen_of_isModel {p : Prog} {name : String} (h : p.isModel name = true) : p.isOpen name = false := by
  simp only [Program.isOpen, h, Bool.not_true, Bool.and_false]

theorem isModel_of_isOpen {p : Prog} {name : String} (h : p.isOpen name = true) : p.isModel name = false :=
  Bool.eq_false_iff.mpr fun hm => by simp [isOpen_of_isModel hm] at h

/-- A program without open types asks the environment nothing. -/
theorem isOpen_of_empty {p : Prog} (h : p.funcs.all (·.openFnTys.isEmpty) = true) (tn : String) :
    p.isOpen tn = false := by
  have : p.funcs.any (·.openFnTys.contains tn) = false := by
    rw [Array.any_eq_false]
    intro i hi
    have := Array.all_eq_true.1 h i hi
    rw [Array.isEmpty_iff.1 this]; simp
  simp only [Program.isOpen, this, Bool.false_and]

/-- Does a direct call of `name` have a meaning in `p`? `name` has a body, or it is a registry model that
the program calls (`modelValue`). -/
def callOk (p : Prog) (name : String) : Bool :=
  (p.lookup name).isSome || p.isModel name && (p.callRet? name).isSome

/-- The semantics of a program: the least oracle that each function's body satisfies (the
least fixpoint of `execFunc`, in `Zig.MemM`'s order where non-termination and stuck states
are the bottom). A call to a name outside the program is `modelCall`'s: stuck, but for a registry model. -/
def run (p : Prog) [Models p] (name : String) (args : List Value) : MemM Value :=
  match p.lookup name with
  | some f => execFunc p (run p) f args
  | none => modelCall p name args
partial_fixpoint

open Lean.Order in
/-- Soundness of any fixpoint: if an oracle `G` satisfies every function's equation on
well-typed arguments (`execFunc p G f args = G name args`), the program semantics is below it.
So every terminating AIR behaviour (a value or a panic) is `G`'s behaviour too
(`Result.eq_of_le`). -/
theorem run_le_of_fixpoint (p : Prog) [Models p] (G : Oracle)
    (hG : ∀ name f args, p.lookup name = some f → argsOk f f.params.toList args = true →
      execFunc p G f args = G name args)
    (hM : ∀ name args, p.isModel name = true → modelCall p name args ⊑ G name args) :
    run p ⊑ G := by
  apply run.fixpoint_induct p (motive := fun r => r ⊑ G)
  · exact fun c hc h => csup_le hc h
  · intro r hr name args
    show (match p.lookup name with | some f => execFunc p r f args | none => modelCall p name args) ⊑ G name args
    split
    · rename_i f hf
      by_cases ht : argsOk f f.params.toList args = true
      · rw [← hG name f args hf ht]
        exact execFunc_mono p (fun o : Oracle => o) monotone_id f args _ _ hr
      · simp only [execFunc, ht]
        intro m; exact FlatOrder.rel.bot
    · exact modelCall_le (hM name args)

theorem run_of_lookup {p : Prog} [Models p] {name : String} {f : Func} (h : p.lookup name = some f)
    (args : List Value) : run p name args = execFunc p (run p) f args := by
  rw [run]; simp only [h]

/-- A registry model's call. -/
theorem run_of_model {p : Prog} [Models p] {name : String} (h : p.isModel name = true) (args : List Value) :
    run p name args = modelCall p name args := by
  rw [run]; simp only [lookup_of_isModel h]

/-- A call whose arguments do not match the parameters is stuck. -/
theorem run_illTyped {p : Prog} [Models p] {n : String} {f : Func} {args : List Value} (hf : p.lookup n = some f)
    (h : ¬argsOk f f.params.toList args = true) : run p n args = StateT.lift stuck := by
  rw [run_of_lookup hf, execFunc, ite_eq_right h, mem_memM]

/-- Execute a certified subprogram's names while retaining the complete original program
for every MM/CM and recursion decision. Restricting the lookup domain never rebuilds its
call graph or supplies replacement bodies for functions outside the fragment. A registry model has no
body, so its call has its meaning whatever the names are. -/
def runOn (p : Prog) [Models p] (names : List String) (name : String) (args : List Value) : MemM Value :=
  match p.lookup name with
  | some f => if names.contains name then execFunc p (runOn p names) f args else StateT.lift stuck
  | none => modelCall p name args
partial_fixpoint

open Lean.Order in
theorem runOn_le_of_fixpoint (p : Prog) [Models p] (names : List String) (G : Oracle)
    (hG : ∀ name f args, name ∈ names → p.lookup name = some f →
      argsOk f f.params.toList args = true → execFunc p G f args = G name args)
    (hM : ∀ name args, p.isModel name = true → modelCall p name args ⊑ G name args) :
    runOn p names ⊑ G := by
  apply runOn.fixpoint_induct p names (motive := fun r => r ⊑ G)
  · exact fun c hc h => csup_le hc h
  · intro r hr name args
    show (match p.lookup name with
      | some f => if names.contains name then execFunc p r f args else StateT.lift stuck
      | none => modelCall p name args) ⊑ G name args
    split
    · rename_i f hf
      split
      · rename_i hn
        by_cases ht : argsOk f f.params.toList args = true
        · rw [← hG name f args (List.contains_iff_mem.mp hn) hf ht]
          exact execFunc_mono p (fun o : Oracle => o) monotone_id f args _ _ hr
        · simp only [execFunc, ht]
          intro m; exact FlatOrder.rel.bot
      · intro m; exact FlatOrder.rel.bot
    · exact modelCall_le (hM name args)

theorem runOn_of_lookup {p : Prog} [Models p] {names : List String} {name : String} {f : Func}
    (hn : name ∈ names) (hf : p.lookup name = some f) (args : List Value) :
    runOn p names name args = execFunc p (runOn p names) f args := by
  rw [runOn]
  simp only [List.contains_iff_mem.mpr hn, ite_true, hf]

/-- A registry model's call in a certified subprogram. -/
theorem runOn_of_model {p : Prog} [Models p] {names : List String} {name : String} (h : p.isModel name = true)
    (args : List Value) : runOn p names name args = modelCall p name args := by
  rw [runOn]; simp only [lookup_of_isModel h]

open Lean.Order in
/-- In `Zig.Result`'s order a defined result is maximal: below means equal. -/
theorem Result.eq_of_le {α : Type} {x y : Result α} (h : x ⊑ y) (hx : x ≠ stuck) : x = y := by
  cases h with
  | bot => exact absurd rfl hx
  | refl => rfl

open Lean.Order in
theorem Result.stuck_or_eq {α : Type} {x y : Result α} (h : x ⊑ y) : x = stuck ∨ x = y :=
  (Classical.em (x = stuck)).imp_right (Result.eq_of_le h)

section Complete
open Lean.Order

/-! For the converse of `run_le_of_fixpoint` on a generated `partial_fixpoint` clique: its
`fixpoint_induct` needs these admissibility facts for a motive "the generated function, encoded,
is below `run`" at each arity. -/

theorem rel_of_eq {α : Type} [PartialOrder α] {x y : α} (h : x = y) : x ⊑ y := by
  subst h; exact PartialOrder.rel_refl

theorem adm_app0 {β γ : Type} (f : β → γ) (c : Result γ) :
    admissible (fun x : Result β => f <$> x ⊑ c) := by
  apply admissible_flatOrder (b := (none : Option (Except Zig.Error β)))
  exact FlatOrder.rel.bot

theorem adm_run {β γ : Type} (f : β × Zig.Mem → γ) (m : Zig.Mem) (c : Result γ) :
    admissible (fun x : MemM β => f <$> x.run m ⊑ c) :=
  admissible_apply (fun _ (r : Result (β × Zig.Mem)) => f <$> r ⊑ c) m (adm_app0 f c)

theorem adm_app1 {A β γ : Type} (f : β → γ) (a : A) (c : Result γ) :
    admissible (fun g : A → Result β => f <$> g a ⊑ c) :=
  admissible_apply (fun _ (r : Result β) => f <$> r ⊑ c) a (adm_app0 f c)

theorem adm_app2 {A B β γ : Type} (f : β → γ) (a : A) (b : B) (c : Result γ) :
    admissible (fun g : A → B → Result β => f <$> g a b ⊑ c) :=
  admissible_apply (fun _ (h : B → Result β) => f <$> h b ⊑ c) a (adm_app1 f b c)

theorem adm_app3 {A B C β γ : Type} (f : β → γ) (a : A) (b : B) (d : C) (c : Result γ) :
    admissible (fun g : A → B → C → Result β => f <$> g a b d ⊑ c) :=
  admissible_apply (fun _ (h : B → C → Result β) => f <$> h b d ⊑ c) a (adm_app2 f b d c)

theorem adm_app4 {A B C D β γ : Type} (f : β → γ) (a : A) (b : B) (d : C) (e : D) (c : Result γ) :
    admissible (fun g : A → B → C → D → Result β => f <$> g a b d e ⊑ c) :=
  admissible_apply (fun _ (h : B → C → D → Result β) => f <$> h b d e ⊑ c) a (adm_app3 f b d e c)

theorem execFunc_le {o₁ o₂ : Oracle} (h : o₁ ⊑ o₂) (prog : Prog) (f : Func) (args : List Value) :
    execFunc prog o₁ f args ⊑ execFunc prog o₂ f args :=
  execFunc_mono prog (fun o : Oracle => o) monotone_id f args _ _ h

end Complete

/-! ## Loops

A certificate relates the semantics' loop (`execLoop`, over `Frame` and `Exit`) to the generated
`f.loop<n>` (over the function's `Locals` and its own exit type) by an encoding of the exit
and a map of the state (`docs/air-semantics.md` §Loops). -/

/-- The value an instruction holds in `env` (`.void` if it has not run). -/
def Env.val (env : Env) (k : InstId) : Value :=
  match env k with
  | some (_, v) => v
  | none => .void

/-- The contents of a register local (`.void` if undefined). -/
def Frame.cell (fr : Frame) (k : InstId) : Value := (fr.cells k).getD .void

/-- A body's result, its exit encoded and its state mapped. -/
abbrev mapRes {σ₁ σ₂ ε₁ ε₂ : Type} (enc : ε₂ → ε₁) (F : σ₂ → σ₁) (r : ε₂ × σ₂) : ε₁ × σ₁ :=
  (enc r.1, F r.2)

theorem Result.bind_ok {α β : Type} {x : Result α} {f : α → Result β} {r : β}
    (h : (x >>= f).run = some (.ok r)) : ∃ a, x.run = some (.ok a) ∧ (f a).run = some (.ok r) := by
  revert h
  cases hx : x.run with
  | none =>
    intro h
    have : (x >>= f).run = none := by
      show (ExceptT.bind x f).run = none
      simp only [ExceptT.bind, ExceptT.run_mk] at *
      simp only [ExceptT.run] at hx
      simp [hx]
    rw [this] at h; cases h
  | some e =>
    cases e with
    | error err =>
      intro h
      have : (x >>= f).run = some (.error err) := by
        show (ExceptT.bind x f).run = _
        simp only [ExceptT.bind, ExceptT.run_mk] at *
        simp only [ExceptT.run] at hx
        simp [hx, ExceptT.bindCont]
      rw [this] at h; cases h
    | ok a =>
      intro h
      refine ⟨a, rfl, ?_⟩
      have : (x >>= f).run = (f a).run := by
        show (ExceptT.bind x f).run = _
        simp only [ExceptT.bind, ExceptT.run_mk] at *
        simp only [ExceptT.run] at hx
        simp [hx, ExceptT.bindCont]; rfl
      rwa [this] at h

section LoopMonad
open Lean.Order

theorem adm_le {α : Type} [CCPO α] (k : α) : admissible (fun x : α => x ⊑ k) :=
  fun _ hc h => csup_le hc h

/-- Every leaf of the tree with a result satisfies `P`. -/
def AllLeaves {Tgt α : Type} (P : α → Prop) : {n : Nat} → Zig.CoN Tgt α n → Prop
  | _, .leaf (some (.ok a)) => P a
  | _, .leaf _ => True
  | _, .sync _ _ k => ∀ r m, AllLeaves P (k r m)

/-- What the loop lemmas of the certificates need of a body monad: a mapped run is continuous, and a
run has *results* (`Returns P x`: each of them satisfies `P`). -/
class LoopMonad (M : Type → Type) {Tgt : outParam Type} [Monad M] [∀ α, CCPO (M α)] [MonoBind M]
    [BodyMonad M Tgt] where
  map_adm {α β : Type} (f : α → β) (k : M β) : admissible (fun x : M α => f <$> x ⊑ k)
  Returns {α : Type} (P : α → Prop) (x : M α) : Prop
  returns_true {α : Type} (x : M α) : Returns (fun _ => True) x
  returns_pure {α : Type} {P : α → Prop} {a : α} (h : P a) : Returns P (pure a)
  returns_bind {α β : Type} {P : β → Prop} {Q : α → Prop} {x : M α} {f : α → M β} (hx : Returns Q x)
    (h : ∀ a, Q a → Returns P (f a)) : Returns P (x >>= f)
  returns_mem {α : Type} {P : α → Prop} {x : MemM α} (h : ∀ m r, (x.run m).run = some (.ok r) → P r.1) :
    Returns P (BodyMonad.mem x)
  returns_shared {α : Type} {P : α → Prop} {x : MemM α} (h : ∀ m r, (x.run m).run = some (.ok r) → P r.1) :
    Returns P (BodyMonad.shared x)
  returns_conc {α : Type} {P : α → Prop} {x : ConcM Tgt α}
    (h : ∀ n m, AllLeaves (fun r : α × Zig.Mem => P r.1) (x n m)) : Returns P (BodyMonad.conc x)
  returns_adm {α : Type} (P : α → Prop) : admissible (fun x : M α => Returns P x)
  /-- Two continuations need to agree only on the results that the run has. -/
  returns_congr {α β : Type} {P : α → Prop} {x : M α} (hx : Returns P x) {k₁ k₂ : α → M β}
    (h : ∀ a, P a → k₁ a = k₂ a) : x >>= k₁ = x >>= k₂

export LoopMonad (Returns)

instance : LoopMonad MemM where
  map_adm {α β} f k := by
    have e : (fun v : MemM α => f <$> v ⊑ k) =
        (fun v => ∀ m, (fun p => (f p.1, p.2)) <$> v m ⊑ k m) := by
      funext v
      apply propext
      constructor
      · intro h m
        have := h m
        change StateT.run (f <$> v) m ⊑ _ at this
        rw [StateT.run_map] at this
        exact this
      · intro h m
        have := h m
        change StateT.run (f <$> v) m ⊑ _
        rw [StateT.run_map]
        exact this
    rw [e]
    exact admissible_pi_apply _ fun _ => adm_app0 _ _
  Returns P x := ∀ m r, (x.run m).run = some (.ok r) → P r.1
  returns_true _ _ _ _ := trivial
  returns_pure h m r hr := by
    simp only [StateT.run_pure] at hr
    cases hr
    exact h
  returns_bind hx h m r hr := by
    rw [StateT.run_bind] at hr
    obtain ⟨p, hp, hf⟩ := Result.bind_ok hr
    exact h _ (hx m p hp) _ _ hf
  returns_mem h := h
  returns_shared h := h
  returns_conc _ _ _ hr := by cases hr
  returns_adm {α} P := by
    apply admissible_pi; intro m
    apply admissible_apply (fun _ (v : Result (α × Zig.Mem)) => ∀ r, v.run = some (.ok r) → P r.1) m
    apply admissible_flatOrder
    intro r hr
    cases hr
  returns_congr {_ _ _ x} hx k₁ k₂ h := by
    apply StateT.ext; intro m; apply ExceptT.ext
    rw [StateT.run_bind, StateT.run_bind, ExceptT.run_bind, ExceptT.run_bind]
    cases hr : (x.run m).run with
    | none => rfl
    | some r =>
      cases r with
      | error e => rfl
      | ok a => exact congrArg (fun y : MemM _ => (y.run a.2).run) (h a.1 (hx m a hr))

theorem LoopMonad.returns_lift [Monad M] [∀ α, CCPO (M α)] [MonoBind M] [BodyMonad M Tgt] [LoopMonad M]
    {α : Type} {P : α → Prop} {x : Result α} (h : ∀ a, x.run = some (.ok a) → P a) :
    Returns P (BodyMonad.mem (StateT.lift x) : M α) :=
  LoopMonad.returns_mem fun m r hr => by
    rw [StateT.run_lift] at hr
    obtain ⟨a, hx, hp⟩ := Result.bind_ok hr
    cases hp
    exact h _ hx

end LoopMonad

section LoopComm
open Lean.Order

variable [Monad M] [LawfulMonad M] [∀ α, CCPO (M α)] [MonoBind M] [BodyMonad M Tgt] [LoopMonad M]

include Tgt in
/-- One-way loop commutation: a mapped body approximation gives the same approximation
of whole loops. This direction supports completeness of generated helper approximants;
it preserves the entire memory component rather than projecting away effects. -/
theorem loop_comm_le {σ₁ σ₂ ε₁ ε₂ : Type} (b₁ : StateT σ₁ M ε₁) (b₂ : StateT σ₂ M ε₂)
    (a₁ : ε₁ → Bool) (a₂ : ε₂ → Bool) (enc : ε₂ → ε₁) (F : σ₂ → σ₁)
    (hb : ∀ s, mapRes enc F <$> b₂.run s ⊑ b₁.run (F s))
    (ha : ∀ e, a₁ (enc e) = a₂ e) (s : σ₂) :
    mapRes enc F <$> (Zig.loop b₂ a₂).run s ⊑ (Zig.loop b₁ a₁).run (F s) := by
  revert s
  apply Zig.loop.fixpoint_induct b₂ a₂
    (motive := fun l => ∀ s, mapRes enc F <$> l.run s ⊑ (Zig.loop b₁ a₁).run (F s))
  · apply admissible_pi; intro s
    apply admissible_apply (fun x (v : M (ε₂ × σ₂)) =>
      mapRes enc F <$> v ⊑ (Zig.loop b₁ a₁).run (F x)) s
    exact LoopMonad.map_adm _ _
  · intro l hl s
    rw [Zig.loop.eq_1 b₁ a₁]
    show mapRes enc F <$> (b₂ >>= fun e => if a₂ e then l else pure e).run s ⊑
      (b₁ >>= fun e => if a₁ e then Zig.loop b₁ a₁ else pure e).run (F s)
    simp only [StateT.run_bind, map_bind]
    apply PartialOrder.rel_trans (y := (mapRes enc F <$> b₂.run s) >>= fun r =>
      if a₁ r.1 then (Zig.loop b₁ a₁).run r.2 else pure r)
    · simp only [bind_map_left, ha]
      apply MonoBind.bind_mono_right
      intro r
      split
      · exact hl _
      · simp only [StateT.run_pure, map_pure]; exact PartialOrder.rel_refl
    · apply PartialOrder.rel_trans (MonoBind.bind_mono_left (hb s))
      apply MonoBind.bind_mono_right
      intro r
      by_cases h : a₁ r.1 = true <;>
        simp only [h, ite_true, ite_false, StateT.run_pure] <;> exact PartialOrder.rel_refl

include Tgt in
/-- Loop commutation: if one run of body `b₁` from a mapped state is the mapped run of `b₂`,
and the exit encoding commutes with the repeat test, then the loops commute too. Proved by
fixpoint induction in both directions. -/
theorem loop_comm {σ₁ σ₂ ε₁ ε₂ : Type} (b₁ : StateT σ₁ M ε₁) (b₂ : StateT σ₂ M ε₂)
    (a₁ : ε₁ → Bool) (a₂ : ε₂ → Bool) (enc : ε₂ → ε₁) (F : σ₂ → σ₁)
    (hb : ∀ s, b₁.run (F s) = mapRes enc F <$> b₂.run s)
    (ha : ∀ e, a₁ (enc e) = a₂ e) (s : σ₂) :
    (Zig.loop b₁ a₁).run (F s) = mapRes enc F <$> (Zig.loop b₂ a₂).run s := by
  apply PartialOrder.rel_antisymm
  · revert s
    apply Zig.loop.fixpoint_induct b₁ a₁
      (motive := fun l => ∀ s, l.run (F s) ⊑ mapRes enc F <$> (Zig.loop b₂ a₂).run s)
    · apply admissible_pi; intro s
      exact admissible_apply (fun _ (v : M (ε₁ × σ₁)) => v ⊑ mapRes enc F <$> (Zig.loop b₂ a₂).run s)
        (F s) (adm_le _)
    · intro l hl s
      rw [Zig.loop.eq_1 b₂ a₂]
      show (b₁ >>= fun e => if a₁ e then l else pure e).run (F s) ⊑ _
      simp only [StateT.run_bind, hb, map_bind, bind_map_left, ha]
      apply MonoBind.bind_mono_right
      intro r
      split
      · exact hl _
      · simp only [StateT.run_pure, map_pure]; exact PartialOrder.rel_refl
  · exact loop_comm_le b₁ b₂ a₁ a₂ enc F (fun s => rel_of_eq (hb s).symm) ha s

/-- `loop_comm_le` for the runs from a memory. -/
theorem loop_comm_run_le {σ₁ σ₂ ε₁ ε₂ : Type} (b₁ : Zig.MM σ₁ ε₁) (b₂ : Zig.MM σ₂ ε₂)
    (a₁ : ε₁ → Bool) (a₂ : ε₂ → Bool) (enc : ε₂ → ε₁) (F : σ₂ → σ₁)
    (hb : ∀ s m, (fun r => (mapRes enc F r.1, r.2)) <$> (b₂.run s).run m ⊑ (b₁.run (F s)).run m)
    (ha : ∀ e, a₁ (enc e) = a₂ e) (s : σ₂) (m : Zig.Mem) :
    (fun r => (mapRes enc F r.1, r.2)) <$> ((Zig.loop b₂ a₂).run s).run m ⊑
      ((Zig.loop b₁ a₁).run (F s)).run m := by
  have h := loop_comm_le b₁ b₂ a₁ a₂ enc F (fun s m => by
    show (mapRes enc F <$> b₂.run s).run m ⊑ _
    rw [StateT.run_map]; exact hb s m) ha s m
  change (mapRes enc F <$> (Zig.loop b₂ a₂).run s).run m ⊑ _ at h
  rwa [StateT.run_map] at h

/-- One-way loop commutation for a pure generated body, from one memory `m`: no iteration of it
leaves `m`. The reference run keeps the full memory in the relation, so this cannot discharge a
memory-changing iteration by erasure. -/
theorem loop_comm_pure_le {σ₁ σ₂ ε₁ ε₂ : Type} (b₁ : Zig.MM σ₁ ε₁) (b₂ : Zig.M σ₂ ε₂)
    (a₁ : ε₁ → Bool) (a₂ : ε₂ → Bool) (enc : ε₂ → ε₁) (F : σ₂ → σ₁) (m : Zig.Mem)
    (hb : ∀ s, (fun r => (mapRes enc F r, m)) <$> b₂.run s ⊑ (b₁.run (F s)).run m)
    (ha : ∀ e, a₁ (enc e) = a₂ e) (s : σ₂) :
    (fun r => (mapRes enc F r, m)) <$> (Zig.loop b₂ a₂).run s ⊑
      ((Zig.loop b₁ a₁).run (F s)).run m := by
  revert s
  apply Zig.loop.fixpoint_induct b₂ a₂
    (motive := fun l => ∀ s, (fun r => (mapRes enc F r, m)) <$> l.run s ⊑
      ((Zig.loop b₁ a₁).run (F s)).run m)
  · apply admissible_pi; intro s
    exact admissible_apply (fun _ (r : Result (ε₂ × σ₂)) =>
      (fun r => (mapRes enc F r, m)) <$> r ⊑ ((Zig.loop b₁ a₁).run (F s)).run m) s (adm_app0 _ _)
  · intro l hl s
    rw [Zig.loop.eq_1 b₁ a₁]
    show (fun r => (mapRes enc F r, m)) <$> (b₂ >>= fun e => if a₂ e then l else pure e).run s ⊑
      ((b₁ >>= fun e => if a₁ e then Zig.loop b₁ a₁ else pure e).run (F s)).run m
    simp only [StateT.run_bind, map_bind]
    apply PartialOrder.rel_trans (y := ((fun r => (mapRes enc F r, m)) <$> b₂.run s) >>= fun r =>
      if a₁ r.1.1 then ((Zig.loop b₁ a₁).run r.1.2).run r.2 else pure r)
    · simp only [bind_map_left, ha]
      apply MonoBind.bind_mono_right
      intro r
      split
      · exact hl _
      · exact PartialOrder.rel_refl
    · apply PartialOrder.rel_trans (MonoBind.bind_mono_left (hb s))
      apply MonoBind.bind_mono_right
      intro r
      cases a₁ r.1.1 <;> exact PartialOrder.rel_refl

/-- `loop_comm` for a generated loop of a function without memory (`Zig.M`): the semantics' loop
runs over memory, which no iteration changes. -/
theorem loop_comm_pure {σ₁ σ₂ ε₁ ε₂ : Type} (b₁ : Zig.MM σ₁ ε₁) (b₂ : Zig.M σ₂ ε₂)
    (a₁ : ε₁ → Bool) (a₂ : ε₂ → Bool) (enc : ε₂ → ε₁) (F : σ₂ → σ₁)
    (hb : ∀ s m, (b₁.run (F s)).run m = (fun r => (mapRes enc F r, m)) <$> b₂.run s)
    (ha : ∀ e, a₁ (enc e) = a₂ e) (s : σ₂) (m : Zig.Mem) :
    ((Zig.loop b₁ a₁).run (F s)).run m = (fun r => (mapRes enc F r, m)) <$> (Zig.loop b₂ a₂).run s := by
  apply PartialOrder.rel_antisymm
  · revert s m
    apply Zig.loop.fixpoint_induct b₁ a₁
      (motive := fun l => ∀ s m, (l.run (F s)).run m ⊑ (fun r => (mapRes enc F r, m)) <$> (Zig.loop b₂ a₂).run s)
    · apply admissible_pi; intro s; apply admissible_pi; intro m
      exact admissible_apply (fun _ (v : MemM (ε₁ × σ₁)) => v m ⊑ _) (F s)
        (admissible_apply (fun _ (r : Result ((ε₁ × σ₁) × Zig.Mem)) => r ⊑ _) m (adm_le _))
    · intro l hl s m
      rw [Zig.loop.eq_1 b₂ a₂]
      show ((b₁ >>= fun e => if a₁ e then l else pure e).run (F s)).run m ⊑ _
      simp only [StateT.run_bind, hb, map_bind, bind_map_left, ha]
      apply MonoBind.bind_mono_right
      intro r
      split
      · exact hl _ _
      · exact PartialOrder.rel_refl
  · exact loop_comm_pure_le b₁ b₂ a₁ a₂ enc F m (fun s => rel_of_eq (hb s m).symm) ha s

end LoopComm

/-! ### Exits

In well-formed AIR every `br` targets an enclosing block and every `repeat` an enclosing loop
(`wfBody`, decided on the decoded function). Then a body exits only to those (`execBody_ok`):
a loop's result never names one of its own inner blocks. A certificate needs this after a loop,
where the generated exit type also has the inner blocks' constructors. -/

mutual
/-- Every `br`/`repeat`/`switch_dispatch` of the body targets a block of `bs` or a loop (or labeled
switch) of `ls`, or one that encloses it inside the body. -/
def wfBody (bs ls : List InstId) : List Inst → Bool
  | [] => true
  | i :: rest => wfInst bs ls i && wfBody bs ls rest
termination_by l => (sizeOf l, 0)

def wfInst (bs ls : List InstId) (i : Inst) : Bool :=
  match _h : i.op with
  | .block b => wfBody (i.id :: bs) ls b.toList
  | .loop b => wfBody bs (i.id :: ls) b.toList
  | .br t _ => bs.contains t
  | .«repeat» t | .switchDispatch t _ => ls.contains t
  | .condBr _ t e => wfBody bs ls t.toList && wfBody bs ls e.toList
  | .«try» _ b | .tryPtr _ b => wfBody bs ls b.toList
  | .switchBr _ cs e => wfCases bs ls cs.toList && wfBody bs ls e.toList
  | .loopSwitchBr _ cs e => wfCases bs (i.id :: ls) cs.toList && wfBody bs (i.id :: ls) e.toList
  | _ => true
termination_by (sizeOf i, 1)
decreasing_by
  all_goals
    obtain ⟨id, ty, op⟩ := i
    simp only at _h
    subst _h
    simp_wf
    try simp only [sizeOf_toList]
    omega

def wfCases (bs ls : List InstId) : List SwitchCase → Bool
  | [] => true
  | sc :: more => wfBody bs ls sc.body.toList && wfCases bs ls more
termination_by l => (sizeOf l, 0)
decreasing_by
  all_goals simp_wf
  all_goals try simp only [sizeOf_toList]
  all_goals (try have := sizeOf_case_body sc); omega
end

/-- An exit to a block of `bs`, a repeat of a loop of `ls`, or a return. -/
def exitOk (bs ls : List InstId) : Exit → Bool
  | .br t _ => bs.contains t
  | .rep t => ls.contains t
  | .ret _ => true

section Ok
open Lean.Order

variable [Monad M] [∀ α, CCPO (M α)] [MonoBind M] [BodyMonad M Tgt] [LoopMonad M]

/-- Every result of `x`, from any state and memory, satisfies `P`. -/
def Ok {σ α : Type} (P : α → Prop) (x : StateT σ M α) : Prop :=
  ∀ s, Returns (fun r => P r.1) (x.run s)

theorem ok_pure {σ α : Type} {P : α → Prop} {a : α} (h : P a) : Ok (M := M) (σ := σ) P (pure a) :=
  fun _ => LoopMonad.returns_pure h

theorem ok_bind' {σ α β : Type} {P : β → Prop} {Q : α → Prop} {x : StateT σ M α} {f : α → StateT σ M β}
    (hx : Ok Q x) (h : ∀ a, Q a → Ok P (f a)) : Ok P (x >>= f) :=
  fun s => LoopMonad.returns_bind (hx s) fun r hr => h r.1 hr r.2

theorem ok_bind {σ α β : Type} {P : β → Prop} {x : StateT σ M α} {f : α → StateT σ M β}
    (h : ∀ a, Ok P (f a)) : Ok P (x >>= f) :=
  ok_bind' (Q := fun _ => True) (fun _ => LoopMonad.returns_true _) fun a _ => h a

theorem ok_lift {α : Type} {P : α → Prop} {x : Zig.Result α} (h : ∀ a, x.run = some (.ok a) → P a) :
    Ok (M := M) P (liftR x) :=
  fun _ => LoopMonad.returns_bind (LoopMonad.returns_lift h) fun _ ha => LoopMonad.returns_pure ha

theorem ok_stuck {α : Type} {P : α → Prop} : Ok (M := M) P (liftR (stuck : Result α)) :=
  ok_lift fun _ h => by cases h

theorem ok_throw {α : Type} {P : α → Prop} {e : Zig.Error} : Ok (M := M) P (liftR (throw e : Result α)) :=
  ok_lift fun _ h => by cases h

theorem ok_loop {σ ε : Type} {P : ε → Prop} {b : StateT σ M ε} {a : ε → Bool}
    (h : Ok (fun e => a e = true ∨ P e) b) : Ok (fun e => a e = false ∧ P e) (Zig.loop b a) := by
  apply Zig.loop.fixpoint_induct b a (motive := fun l => Ok (fun e => a e = false ∧ P e) l)
  · apply admissible_pi; intro s
    exact admissible_apply (fun _ (v : M (ε × σ)) => Returns (fun r => a r.1 = false ∧ P r.1) v) s
      (LoopMonad.returns_adm _)
  · intro l hl
    refine ok_bind' h fun e he => ?_
    cases ha : a e
    · simp only [ha, Bool.false_eq_true, false_or] at he
      simpa only [Bool.false_eq_true, ↓reduceIte] using ok_pure ⟨ha, he⟩
    · simpa only [↓reduceIte] using hl

theorem ok_iteration {α : Type} {P : α → Prop} (c : Ctx M) {body : StateT Frame M α}
    (h : Ok P body) : Ok P (iteration c body) := by
  unfold iteration
  split
  · exact ok_bind fun _ => h
  · exact h

theorem ok_ite {σ α : Type} {P : α → Prop} {c : Prop} [Decidable c] {x y : StateT σ M α}
    (hx : Ok P x) (hy : Ok P y) : Ok P (if c then x else y) := by
  split <;> assumption

theorem ok_mono [LawfulMonad M] {σ α : Type} {P Q : α → Prop} {x : StateT σ M α} (h : Ok P x)
    (hpq : ∀ a, P a → Q a) : Ok Q x := by
  have := ok_bind' h fun a ha => ok_pure (hpq a ha)
  rwa [bind_pure] at this

variable [LawfulMonad M]

/-- What an exit to a loop of `id :: ls` means for the loop `id` itself: another round, or an exit out
of it. -/
theorem ok_again {σ : Type} {id : InstId} {bs ls : List InstId} {x : StateT σ M Exit}
    (h : Ok (fun e => exitOk bs (id :: ls) e = true) x) :
    Ok (fun e => Exit.again id e = true ∨ exitOk bs ls e = true) x :=
  ok_mono h fun e he => by cases e <;> simp_all [exitOk, Exit.again]

/-- A well-formed body exits only to the blocks and loops it names (`wfBody`). -/
theorem execBody_ok (c : Ctx M) : ∀ l env (bs ls : List InstId), wfBody bs ls l = true →
    Ok (fun e => exitOk bs ls e = true) (execBody c l env) := by
  apply execBody.induct c
    (motive2 := fun i rest env => ∀ bs ls, wfInst bs ls i = true → wfBody bs ls rest = true →
      Ok (fun e => exitOk bs ls e = true) (execInst c i rest env))
    (motive4 := fun x cs el env => ∀ bs ls, wfCases bs ls cs = true → wfBody bs ls el.toList = true →
      Ok (fun e => exitOk bs ls e = true) (execSwitch c x cs el env))
    (motive5 := fun id body env => ∀ bs ls, wfBody bs (id :: ls) body.toList = true →
      Ok (fun e => exitOk bs ls e = true) (execLoop c id body env))
    (motive3 := fun id cs el env => ∀ bs ls, wfCases bs (id :: ls) cs.toList = true →
      wfBody bs (id :: ls) el.toList = true → Ok (fun e => exitOk bs ls e = true) (execDispatch c id cs el env))
  case case1 => intros; simp only [execBody]; exact ok_stuck
  case case2 =>
    intro i rest env ih bs ls h
    simp only [wfBody, Bool.and_eq_true] at h
    simp only [execBody]
    exact ih bs ls h.1 h.2
  case case5 =>
    intro i; obtain ⟨id, ty, op⟩ := i; intro rest env body hop ihb ihr bs ls hi hr
    simp only at hop; subst hop
    simp only [execInst]
    simp only [wfInst] at hi
    refine ok_bind' (ihb _ _ hi) ?_
    intro e he
    split
    · rename_i t v
      split
      · subst_vars; exact ihr _ _ rfl bs ls hr
      · apply ok_pure; simp_all [exitOk]
    · apply ok_pure
      rename_i hne
      cases e with
      | br t v => exact absurd rfl (hne t v)
      | rep t => simpa [exitOk] using he
      | ret v => simp [exitOk]
  case case33 =>
    intro x el env ih bs ls _ hel
    simp only [execSwitch]
    exact ih bs ls hel
  case case34 =>
    intro x sc more el env ihb ihm bs ls hc hel
    simp only [wfCases, Bool.and_eq_true] at hc
    unfold execSwitch
    apply ok_bind; intro b
    apply ok_ite
    · exact ihb bs ls hc.1
    · exact ihm bs ls hc.2 hel
  case case35 =>
    intro id body env ih bs ls h
    simp only [execLoop]
    exact ok_mono (ok_loop (ok_iteration c (ok_again (ih bs (id :: ls) h)))) fun e he => he.2
  case case32 =>
    intro id cs el env ih bs ls hc hel
    simp only [execDispatch]
    refine ok_mono (ok_loop (ok_iteration c (ok_again (ok_bind fun fr => ?_)))) fun e he => he.2
    split
    · exact ih _ bs (id :: ls) hc hel
    · exact ok_stuck
  all_goals first
    | (intro i; obtain ⟨id, ty, op⟩ := i; intro rest env; intros
       simp only at *
       subst_vars
       simp only [execInst, wfInst] at *
       try simp only [*, ↓reduceIte, Bool.false_eq_true]
       repeat' (first
         | exact ok_stuck
         | exact ok_throw
         | (apply ok_pure; simp_all [exitOk]; done)
         | (apply_assumption <;> simp_all; done)
         | (apply ok_bind; intro)
         | apply ok_ite
         | split)
       done)
    | fail "remaining"

/-- A loop of a well-formed body leaves only to an enclosing block or loop, never by its own
`repeat`. -/
theorem execLoop_ok (c : Ctx M) (id : InstId) (body : Array Inst) (env : Env) (bs ls : List InstId)
    (h : wfBody bs (id :: ls) body.toList = true) :
    Ok (fun e => Exit.again id e = false ∧ exitOk bs ls e = true) (execLoop c id body env) := by
  simp only [execLoop]
  exact ok_loop (ok_iteration c (ok_again (execBody_ok c _ env bs (id :: ls) h)))

end Ok

theorem Result.map_ok {α β : Type} {f : α → β} {x : Result α} {r : α} (h : x.run = some (.ok r)) :
    (f <$> x).run = some (.ok (f r)) := by
  show (ExceptT.map f x).run = _
  simp only [ExceptT.map, ExceptT.run_mk] at *
  simp only [ExceptT.run] at h
  simp [h]

/-- What every result of a loop of the semantics satisfies, the generated loop it commutes with
satisfies for its encoded results. -/
theorem ok_transfer {σ₁ σ₂ ε₁ ε₂ : Type} {P : ε₁ → Prop} {x₁ : Zig.MM σ₁ ε₁} {x₂ : Zig.MM σ₂ ε₂}
    {enc : ε₂ → ε₁} {F : σ₂ → σ₁} {s : σ₂} (heq : x₁.run (F s) = mapRes enc F <$> x₂.run s)
    (hok : Ok P x₁) (m : Zig.Mem) (r : (ε₂ × σ₂) × Zig.Mem) (hr : ((x₂.run s).run m).run = some (.ok r)) :
    P (enc r.1.1) := by
  have := hok (F s) m ((mapRes enc F r.1, r.2))
  apply this
  rw [heq, StateT.run_map]
  exact Result.map_ok hr

/-- `ok_transfer` for a generated loop of a function without memory (`loop_comm_pure`). -/
theorem ok_transfer_pure {σ₁ σ₂ ε₁ ε₂ : Type} {P : ε₁ → Prop} {x₁ : Zig.MM σ₁ ε₁} {x₂ : Zig.M σ₂ ε₂}
    {enc : ε₂ → ε₁} {F : σ₂ → σ₁} {s : σ₂}
    (heq : ∀ m, (x₁.run (F s)).run m = (fun r => (mapRes enc F r, m)) <$> x₂.run s)
    (hok : Ok P x₁) (r : ε₂ × σ₂) (hr : (x₂.run s).run = some (.ok r)) : P (enc r.1) := by
  have := hok (F s) default ((mapRes enc F r), default)
  apply this
  rw [heq]
  exact Result.map_ok hr

open Lean.Order in
/-- Exit safety transfers from a reference computation to a generated approximation. A
successful generated result is maximal in the flat order, with its complete memory retained. -/
theorem ok_transfer_le {σ₁ σ₂ ε₁ ε₂ : Type} {P : ε₁ → Prop} {x₁ : Zig.MM σ₁ ε₁} {x₂ : Zig.MM σ₂ ε₂}
    {enc : ε₂ → ε₁} {F : σ₂ → σ₁} {s : σ₂} {m : Zig.Mem}
    (hle : (fun r => (mapRes enc F r.1, r.2)) <$> (x₂.run s).run m ⊑ (x₁.run (F s)).run m)
    (hok : Ok P x₁) (r : (ε₂ × σ₂) × Zig.Mem) (hr : ((x₂.run s).run m).run = some (.ok r)) :
    P (enc r.1.1) := by
  have hmapped := Result.map_ok (f := fun r : (ε₂ × σ₂) × Zig.Mem => (mapRes enc F r.1, r.2)) hr
  have heq := Result.eq_of_le hle fun hbot => by rw [hbot] at hmapped; cases hmapped
  exact hok (F s) m _ (heq ▸ hmapped)

open Lean.Order in
/-- `ok_transfer_le` for a generated loop of a function without memory, from any memory. -/
theorem ok_transfer_pure_le {σ₁ σ₂ ε₁ ε₂ : Type} {P : ε₁ → Prop}
    {x₁ : Zig.MM σ₁ ε₁} {x₂ : Zig.M σ₂ ε₂}
    {enc : ε₂ → ε₁} {F : σ₂ → σ₁} {s : σ₂} {m : Zig.Mem}
    (hle : (fun r => (mapRes enc F r, m)) <$> x₂.run s ⊑ (x₁.run (F s)).run m)
    (hok : Ok P x₁) (r : ε₂ × σ₂) (hr : (x₂.run s).run = some (.ok r)) : P (enc r.1) := by
  have hmapped := Result.map_ok (f := fun r : ε₂ × σ₂ => (mapRes enc F r, m)) hr
  have heq := Result.eq_of_le hle fun hbot => by rw [hbot] at hmapped; cases hmapped
  exact hok (F s) m _ (heq ▸ hmapped)

/-- After a generated loop, two continuations need to agree only on the results the loop has. -/
theorem bind_congr_ok {α β : Type} (x : Result α) (Q : α → Prop) (hx : ∀ r, x.run = some (.ok r) → Q r)
    {k₁ k₂ : α → Result β} (h : ∀ r, Q r → k₁ r = k₂ r) : x >>= k₁ = x >>= k₂ := by
  show ExceptT.bind x k₁ = ExceptT.bind x k₂
  simp only [ExceptT.bind]
  congr 1
  cases hxr : x.run with
  | none => simp only [ExceptT.run] at hxr; simp [hxr]
  | some e =>
    cases e with
    | error err => simp only [ExceptT.run] at hxr; simp [hxr]; rfl
    | ok a =>
      simp only [ExceptT.run] at hxr
      simp only [hxr, Option.bind_eq_bind, Option.bind_some, ExceptT.bindCont]
      exact congrArg ExceptT.run (h a (hx a (by simp [ExceptT.run, hxr])))

open Lean.Order in
/-- Order between continuations needs to hold only on successful results of the shared
computation. Nontermination and errors retain their original `Result` behavior. -/
theorem bind_le_ok {α β : Type} (x : Result α) (Q : α → Prop)
    (hx : ∀ a, x.run = some (.ok a) → Q a) {k₁ k₂ : α → Result β}
    (hk : ∀ a, Q a → k₁ a ⊑ k₂ a) : x >>= k₁ ⊑ x >>= k₂ := by
  change (x.run >>= ExceptT.bindCont k₁) ⊑ (x.run >>= ExceptT.bindCont k₂)
  cases hxr : x.run with
  | none => exact PartialOrder.rel_refl
  | some e =>
    cases e with
    | error err => exact PartialOrder.rel_refl
    | ok a => exact hk a (hx a hxr)

open Lean.Order in
/-- Lift an encoded computation approximation through encoded continuations. Their order is
required only for successful input values, including any frame and complete memory encoded
there. Taking `Q := fun _ => True` gives the unrestricted form. -/
theorem map_bind_le_ok {α β γ δ : Type} {x : Result α} {y : Result β}
    (f : α → β) (g : γ → δ) {k₁ : α → Result γ} {k₂ : β → Result δ}
    (hxy : f <$> x ⊑ y) (Q : α → Prop) (hx : ∀ a, x.run = some (.ok a) → Q a)
    (hk : ∀ a, Q a → g <$> k₁ a ⊑ k₂ (f a)) :
    (x >>= fun a => g <$> k₁ a) ⊑ y >>= k₂ := by
  apply PartialOrder.rel_trans (y := (f <$> x) >>= k₂)
  · simpa only [bind_map_left] using bind_le_ok x Q hx hk
  · exact MonoBind.bind_mono_left hxy

/-- The selected names of a certified fragment. Bodies and execution classification remain
in the one complete original program. -/
abbrev Table := List String

/-- Every selected function satisfies its equation under `G` on well-typed arguments,
using the actual lookup in the complete original program. -/
def Fixpoint (p : Prog) (G : Oracle) : Table → Prop
  | [] => True
  | n :: t =>
    (∀ f args, p.lookup n = some f → argsOk f f.params.toList args = true →
      execFunc p G f args = G n args) ∧ Fixpoint p G t

/-- `G` answers the calls of the registry models of `p`: where a model has a behaviour, it is `G`'s. -/
def ModelsBelow (p : Prog) [Models p] (G : Oracle) : Prop :=
  ∀ name args, p.isModel name = true → Lean.Order.PartialOrder.rel (modelCall p name args) (G name args)

/-- A program without a registry asks nothing of `G`. -/
theorem ModelsBelow.of_empty {p : Prog} [Models p] {G : Oracle} (h : p.models = #[]) : ModelsBelow p G :=
  fun name _ hm => by rw [isModel_of_empty h name] at hm; cases hm

theorem run_le_of_table {p : Prog} [Models p] {t : Table} {G : Oracle} (h : Fixpoint p G t)
    (hM : ModelsBelow p G := by exact ModelsBelow.of_empty rfl) :
    Lean.Order.PartialOrder.rel (runOn p t) G := by
  refine runOn_le_of_fixpoint p t G ?_ hM
  intro name f args hmem hp
  induction t with
  | nil => cases hmem
  | cons n t ih =>
    obtain ⟨hn, ht⟩ := h
    rcases List.mem_cons.mp hmem with he | he
    · subst name; exact hn f args hp
    · exact ih ht he

/-- An item of the encoded items of an array (a view, `Ctx.view`) is the encoded item. -/
theorem index_map {α β : Type} (f : α → β) (a : Array α) (j : BitVec 64) :
    Zig.index (a.map f) j = f <$> Zig.index a j := by
  unfold Zig.index
  by_cases h : j.toNat < a.size
  · rw [dif_pos (by simpa using h), dif_pos h]; simp
  · rw [dif_neg (by simpa using h), dif_neg h]; rfl

/-- The length of a pure function's array argument, as the slice's length it was read from. -/
theorem len_of_size {α : Type} {a : Array α} {s : Zig.Slice} (h : a.size = s.len.toNat) :
    Zig.len a = s.len := by
  unfold Zig.len; rw [h]; simp

/-- A lifted pure result in memory, run. -/
theorem lift_map_run {α β : Type} (X : Result α) (g : α → β) (m : Zig.Mem) :
    (StateT.lift (g <$> X) : MemM β).run m = (fun r => (g r, m)) <$> X := by
  simp only [StateT.run_lift, bind_pure_comp, Functor.map_map, Function.comp_def]

/-! Optionals and error unions, by constructor (a symbolic encoded value is rewritten by the
`_ofOpt`/`_ofExcept` lemmas instead). -/
theorem Value.optIsSome_some (v : Value) : (Value.optSome v).optIsSome false = pure true := rfl
theorem Value.optIsSome_ptr (p : Zig.Ptr) :
    (Value.optSome (.ptr p)).optIsSome true = Zig.optPtrIsSome (some p) := rfl
theorem Value.optIsSome_slice (s : Zig.Slice) :
    (Value.optSome (.slice s)).optIsSome true = Zig.optPtrIsSome (some s.ptr) := rfl
theorem Value.optIsSome_none (addr : Bool) : Value.optNone.optIsSome addr = pure false := rfl
theorem Value.optGet_some (v : Value) : (Value.optSome v).optGet = pure v := rfl
theorem Value.optGet_none : Value.optNone.optGet = throw .illegal := rfl
theorem Value.errIsErr_ok (v : Value) : (Value.errOk v).errIsErr = pure false := rfl
theorem Value.errIsErr_err (n : String) : (Value.errErr n).errIsErr = pure true := rfl
theorem Value.errGet_ok (v : Value) : (Value.errOk v).errGet = pure v := rfl
theorem Value.errGet_err (n : String) : (Value.errErr n).errGet = throw .illegal := rfl
theorem Value.errGetErr_ok (v : Value) : (Value.errOk v).errGetErr = throw .illegal := rfl
theorem Value.errGetErr_err (n : String) : (Value.errErr n).errGetErr = pure (.errName n) := rfl
theorem Value.errWrap_name (n : String) : (Value.errName n).errWrap = pure (.errErr n) := rfl

theorem ofOpt_some {α : Type} (g : α → Value) (a : α) : Value.ofOpt g (some a) = .optSome (g a) := rfl
theorem ofOpt_none {α : Type} (g : α → Value) : Value.ofOpt g none = .optNone := rfl
theorem ofExcept_ok {α : Type} (g : α → Value) (a : α) : Value.ofExcept g (.ok a) = .errOk (g a) := rfl
theorem ofExcept_error {α : Type} (g : α → Value) (n : Zig.ErrName) :
    Value.ofExcept g (.error n) = .errErr n := rfl

theorem optIsSome_ofOpt {α : Type} (g : α → Value) (o : Option α) :
    (Value.ofOpt g o).optIsSome false = pure o.isSome := by cases o <;> rfl

theorem optIsSome_ofOptPtr (o : Option Zig.Ptr) :
    (Value.ofOpt .ptr o).optIsSome true = Zig.optPtrIsSome o := by cases o <;> rfl

theorem optIsSome_ofOptSlice (o : Option Zig.Slice) :
    (Value.ofOpt .slice o).optIsSome true = Zig.optPtrIsSome (o.map (·.ptr)) := by cases o <;> rfl

/-- The generated code tests a constant `null`, as the value of a `catch null`. -/
theorem optPtrIsSome_none : Zig.optPtrIsSome none = pure false := rfl

theorem optGet_ofOpt {α : Type} (g : α → Value) (o : Option α) :
    (Value.ofOpt g o).optGet = g <$> Zig.optPayload o := by cases o <;> rfl

theorem errIsErr_ofExcept {α : Type} (g : α → Value) (e : Except Zig.ErrName α) :
    (Value.ofExcept g e).errIsErr = pure (Zig.isErr e) := by cases e <;> rfl

theorem errGet_ofExcept {α : Type} (g : α → Value) (e : Except Zig.ErrName α) :
    (Value.ofExcept g e).errGet = g <$> Zig.unwrapPayload e := by cases e <;> rfl

theorem errGetErr_ofExcept {α : Type} (g : α → Value) (e : Except Zig.ErrName α) :
    (Value.ofExcept g e).errGetErr = Value.errName <$> Zig.unwrapErr e := by cases e <;> rfl

/-! The generated code's operations on a value whose case is known (a callee's answer after `cases`). -/

theorem isErr_ok {α : Type} (a : α) : Zig.isErr (.ok a) = false := rfl
theorem isErr_error {α : Type} (n : Zig.ErrName) : Zig.isErr (.error n : Except _ α) = true := rfl
theorem unwrapPayload_ok {α : Type} (a : α) : Zig.unwrapPayload (.ok a) = pure a := rfl
theorem unwrapPayload_error {α : Type} (n : Zig.ErrName) :
    Zig.unwrapPayload (.error n : Except _ α) = throw .illegal := rfl
theorem unwrapErr_ok {α : Type} (a : α) : Zig.unwrapErr (.ok a) = throw .illegal := rfl
theorem unwrapErr_error {α : Type} (n : Zig.ErrName) :
    Zig.unwrapErr (.error n : Except _ α) = pure n := rfl
theorem optPayload_some {α : Type} (a : α) : Zig.optPayload (some a) = pure a := rfl
theorem optPayload_none {α : Type} : Zig.optPayload (none : Option α) = throw .illegal := rfl

/-- The `try` of `execInst` on a symbolic error union (a called function's answer): the generated
code's two cases. Rewritten before the arms are visited (`↓`), so that each arm runs with its own
payload rather than an unknown value. -/
theorem try_ofExcept {α β : Type} (g : α → Value) (e : Except Zig.ErrName α) (ok : Value → β)
    (err : String → β) (other : β) :
    (match Value.ofExcept g e with | .errOk x => ok x | .errErr n => err n | _ => other) =
      match e with | .error n => err n | .ok x => ok (g x) := by cases e <;> rfl

attribute [air_sem ↓] try_ofExcept

/-- A bounds check of an index known in range (a constant index of an array pointer, which the
translator does not check again). -/
theorem checkIndex_lt {n : Nat} {len i : BitVec n} (h : i.toNat < len.toNat) :
    Zig.checkIndex len i = pure () := by simp [Zig.checkIndex, h]

theorem checkSentinelIndex_le {n : Nat} {len i : BitVec n} (h : i.toNat ≤ len.toNat) :
    Zig.checkSentinelIndex len i = pure () := by simp [Zig.checkSentinelIndex, h]

/-! ## Normalization lemmas for certificates -/

/-- A result is stuck, an error or a value. -/
theorem result_split {α : Type} (x : Result α) : x = stuck ∨ (∃ e, x = throw e) ∨ ∃ a, x = pure a := by
  rcases hx : x.run with _ | (e | a)
  · exact .inl (ExceptT.ext hx)
  · exact .inr (.inl ⟨e, ExceptT.ext hx⟩)
  · exact .inr (.inr ⟨a, ExceptT.ext hx⟩)

namespace Cert

theorem throw_bind {α β : Type} (e : Zig.Error) (f : α → Result β) :
    (throw e : Result α) >>= f = throw e := rfl

theorem run_throw {σ α : Type} (e : Zig.Error) (s : σ) :
    (throw e : Zig.M σ α).run s = throw e := rfl

theorem run_throwMM {σ α : Type} (e : Zig.Error) (s : σ) :
    (throw e : Zig.MM σ α).run s = throw e := rfl

theorem run_throwMem {α : Type} (e : Zig.Error) (s : Zig.Mem) :
    (throw e : Zig.MemM α).run s = throw e := rfl

theorem map_throw {α β : Type} (e : Zig.Error) (f : α → β) :
    f <$> (throw e : Result α) = throw e := rfl

/-- The frees of a function's stack blocks at its return, in `MemM` or `ConcM`. -/
theorem free_nil {m : Type → Type} [Monad m] {α : Type} (f : α → m PUnit) : List.forM [] f = pure () := rfl

theorem free_cons {m : Type → Type} [Monad m] {α : Type} (f : α → m PUnit) (p : α) (ps : List α) :
    List.forM (p :: ps) f = f p >>= fun _ => List.forM ps f := rfl

theorem bind_ite {m : Type → Type} [Monad m] {α β : Type} (c : Prop) [Decidable c]
    (a b : m α) (f : α → m β) : (if c then a else b) >>= f = if c then a >>= f else b >>= f := by
  split <;> rfl

theorem map_ite {m : Type → Type} [Functor m] {α β : Type} (c : Prop) [Decidable c]
    (a b : m α) (f : α → β) : f <$> (if c then a else b) = if c then f <$> a else f <$> b := by
  split <;> rfl

theorem run_ite' {m : Type → Type} {σ α : Type} (c : Prop) [Decidable c] (a b : StateT σ m α) (s : σ) :
    (if c then a else b).run s = if c then a.run s else b.run s := by
  split <;> rfl

/-- A zero-offset projection is the pointer itself (no instruction natively). -/
theorem ptrProject_add_zero (p : Zig.Ptr) : Zig.ptrProject p (·.add 0) = pure p := by
  have h : p.add 0 = p := by cases p; simp [Zig.Ptr.add]
  funext m
  simp only [Zig.ptrProject, h, true_or, ite_true]
  rfl

/-- An item projection by no bytes is the pointer itself (no instruction natively). -/
theorem ptrProject_elem_zero (p : Zig.Ptr) (size : Nat) : Zig.ptrProject p (·.elem size 0#64) = pure p := by
  have : (fun q : Zig.Ptr => q.elem size 0#64) = (·.add 0) := by
    funext q; simp [Zig.Ptr.elem]
  rw [this, ptrProject_add_zero]

theorem ptrProject_elem_size_zero (p : Zig.Ptr) (k : BitVec 64) :
    Zig.ptrProject p (·.elem 0 k) = pure p := by
  have : (fun q : Zig.Ptr => q.elem 0 k) = (·.add 0) := by
    funext q; simp [Zig.Ptr.elem]
  rw [this, ptrProject_add_zero]

/-- A field offset, a natural-number literal, as the integer literal the generated code writes. -/
theorem natCast_ofNat (n : Nat) : ((no_index (OfNat.ofNat n : Nat)) : Int) = (OfNat.ofNat n : Int) := rfl

/-- The bound that `cmp_lt(e)_errors_len` tests, without the `Decidable` instance: the generated code
names the error table in it (`errorTable`), and simp does not rewrite an instance. -/
theorem decide_le_table (n : Nat) (table : Array String) {d : Decidable (n ≤ table.size)} :
    @decide _ d = Nat.ble n table.size := by
  rw [Bool.eq_iff_iff]; simp

attribute [air_sem ↓] decide_le_table

theorem toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 63) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)

theorem toInt_ofNat_lt {n : Nat} (h : n < 2 ^ 63) : (BitVec.ofNat 64 n).toInt = n := by
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [toNat_ofNat_lt h]; omega), toNat_ofNat_lt h]

/-- A constant index of a C pointer below half the address space, which the generated code writes
unsigned. -/
theorem elemSigned_const (p : Zig.Ptr) (size n : Nat) (h : n < 2 ^ 63) :
    p.elemSigned size (BitVec.ofNat 64 n) = p.elem size (BitVec.ofNat 64 n) := by
  simp only [Zig.Ptr.elemSigned, Zig.Ptr.elem, toInt_ofNat_lt h, toNat_ofNat_lt h]

theorem elemSubSigned_const (p : Zig.Ptr) (size n : Nat) (h : n < 2 ^ 63) :
    p.elemSubSigned size (BitVec.ofNat 64 n) = p.elemSub size (BitVec.ofNat 64 n) := by
  simp only [Zig.Ptr.elemSubSigned, Zig.Ptr.elemSub, toInt_ofNat_lt h, toNat_ofNat_lt h]

/-- `@ptrFromInt` to a nullable pointer to bytes checks nothing: the generated code has no check. -/
theorem checkAddr_one (n : Nat) : Zig.checkAddr 1 false n = pure () := by
  simp [Zig.checkAddr, Nat.mod_one]

theorem ptrOfOptional_some (p : Zig.Ptr) : Zig.ptrOfOptional (some p) = p := rfl

/-! A shift whose count cannot reach the width checks nothing, as the generated `Zig.shl` and
`Zig.shr`: every `Log2Int` count of a width that is a power of two, and a constant below the width. -/

theorem shiftCountOk_log2 {n m : Nat} (b : BitVec m) (h : 2 ^ m ≤ n) : Zig.shiftCountOk n b = true := by
  simp [Zig.shiftCountOk, Nat.lt_of_lt_of_le b.isLt h]

theorem shlChk_log2 {n m : Nat} (a : BitVec n) (b : BitVec m) (h : 2 ^ m ≤ n) :
    Zig.shlChk a b = pure (Zig.shl a b) := by
  simp [Zig.shlChk, shiftCountOk_log2 b h]

theorem shrChk_log2 {n m : Nat} (s : Bool) (a : BitVec n) (b : BitVec m) (h : 2 ^ m ≤ n) :
    Zig.shrChk s a b = pure (Zig.shr s a b) := by
  simp [Zig.shrChk, shiftCountOk_log2 b h]

theorem shlChk_const {n m : Nat} (a : BitVec n) (k : Nat) (h : k % 2 ^ m < n) :
    Zig.shlChk a (BitVec.ofNat m k) = pure (Zig.shl a (BitVec.ofNat m k)) := by
  simp [Zig.shlChk, Zig.shiftCountOk, h]

theorem shrChk_const {n m : Nat} (s : Bool) (a : BitVec n) (k : Nat) (h : k % 2 ^ m < n) :
    Zig.shrChk s a (BitVec.ofNat m k) = pure (Zig.shr s a (BitVec.ofNat m k)) := by
  simp [Zig.shrChk, Zig.shiftCountOk, h]

/-! The kernel evaluates `x * c` with a literal `c` by a recursion of `c` steps as soon as it unfolds a
multiplication, and a comparison of two terms that hold one unfolds it when the terms are not the same at once. So
no step of `simp` may leave such a comparison to the kernel. A step of a state monad gives the next state itself:
by `StateT.run_bind` the state would be the second component of a pair, whose projections `simp` reduces without a
proof. `cast_self` is `BitVec.cast_eq` with a proof that is no `rfl`, for the same reason. -/

section
variable {σ α β : Type} {m : Type → Type} [Monad m] [LawfulMonad m]

theorem run_modify_bind (f : σ → σ) (k : PUnit → StateT σ m β) (s : σ) :
    (modify f >>= k).run s = (k ⟨⟩).run (f s) := by simp

theorem run_get_bind (k : σ → StateT σ m β) (s : σ) : (get >>= k).run s = (k s).run s := by simp

theorem run_set_bind (t : σ) (k : PUnit → StateT σ m β) (s : σ) : (set t >>= k).run s = (k ⟨⟩).run t := by simp

theorem run_lift_bind (x : m α) (k : α → StateT σ m β) (s : σ) :
    (StateT.lift x >>= k).run s = x >>= fun a => (k a).run s := by simp

end

theorem cast_self {w : Nat} (h : w = w) (x : BitVec w) : BitVec.cast h x = x := BitVec.eq_of_toNat_eq (by simp)

/-- `Zig.isNonErr` unfolded, with a proof that is no `rfl`: a step without a proof in the condition of an `if` keeps
the instance `Decidable` of the old condition, and `bind_ite` no longer applies. -/
theorem isNonErr_eq {α : Type} (e : Except Zig.ErrName α) : Zig.isNonErr e = !Zig.isErr e := by cases e <;> rfl

attribute [air_sem high] run_modify_bind run_get_bind run_set_bind run_lift_bind

/-- The size of an integer under the target's alignment cap is evaluated down to literals (`wide_align` on s390x). -/
theorem capAlign_some (c a : Nat) : Zig.capAlign (some c) a = if a ≤ c then a else c := by
  simp only [Zig.capAlign, Nat.min_def]

/-! An `if` before the rest of a body (`alloc`: `regAlloc`, `copyAlloc`) has both branches normalized before the
condition is decided, so `reduceIte` runs first (`↓`). A pointer's value selects the arm of a `load`, a `store` and a
field pointer in the same way: `Air2Lean/SemLocals.lean`, §Steps through a pointer. -/
attribute [air_sem ↓] reduceIte
-- By its cases, not by unfolding: `simp` goes under the binder of a loaded value before it knows that the value
-- is an optional or error union (`valOk_ofOpt`), and an unfolded `match` on it would stay stuck.
-- Not by its last case, whose side conditions `simp` would try at every value: only an undefined
-- value needs it.
-- The names are asked for: in a list of numbers, a new case moves the later ones out.
open Lean Elab Command in
run_cmd
  let some eqns ← liftTermElabM (Meta.getEqnsFor? ``valOk) | throwError "valOk has no equations"
  for eqn in eqns.pop do
    elabCommand (← `(attribute [air_sem] $(mkIdent eqn)))
attribute [air_sem] valOk_undef

attribute [air_sem] execFunc execIteration iteration argsOk valOkIn errIn errUnionIn List.contains_toArray List.contains_cons List.contains_nil execBody execInst execSwitch caseHit selectorOf Value.selector evalPure intBin intTy? cmpTy? tyOf
  evalMem ptrOperand ptrVal operandTy Func.plainPtr plainPtrOf Func.laneTy Layout.isLanePtr placeholder loadAs storeAs loadInt storeInt storeUndefInt intEnc intEncAt byteOrder Zig.Error.site
  sliceFits ptrWidth? withPtrEnc withIntCap intCap intAlignCap_none Zig.intSizeAt_none Zig.intSizeAt Zig.intAlignAt Zig.capAlign_none capAlign_some signedIndex
  withBoolEnc Dialect.intPadding Dialect.backendKind ZigVersion.intPaddingExtended
  Zig.intSize Zig.intAlign Zig.alignUp Nat.reduceAdd Nat.reduceSub Nat.reduceMul Nat.reduceDiv
  Nat.reduceLeDiff Nat.reduceEqDiff reduceIte Func.fieldOffset? pointee? ptrAlignOf layoutOf
  Val.constTy? Value.toPtr Value.toThread optForM_some msb_ofNat ptrProject_add_zero Zig.callM Zig.callR Zig.tick
  Bool.true_or Bool.or_true Bool.not_false Bool.not_true Bool.false_and Bool.and_false
  Option.map_some Option.map_none Option.bind_some Option.bind_none Option.pure_def
  Option.bind_eq_bind String.reduceBEq String.reduceBNe Nat.reduceBEq Nat.reduceBNe Option.getD_none
  Bool.false_eq_true Bool.true_eq_false natCast_ofNat Int.natCast_zero
  operand constVal plainOpt optTy ptrOpt isErrorUnion errUnionOperand Value.optIsSome_some Value.optIsSome_ptr Value.optIsSome_slice Value.optIsSome_none Value.optGet_some
  Value.optGet_none Value.errIsErr_ok Value.errIsErr_err Value.errGet_ok Value.errGet_err
  Value.errGetErr_ok Value.errGetErr_err Value.errWrap_name Env.set Value.asInt Value.asBool ofOpt_some ofOpt_none ofExcept_ok
  ofExcept_error Option.not_isSome optIsSome_ofOpt optIsSome_ofOptPtr optIsSome_ofOptSlice optPtrIsSome_none optGet_ofOpt errIsErr_ofExcept errGet_ofExcept errGetErr_ofExcept isNonErr_eq
  isErr_ok isErr_error unwrapPayload_ok unwrapPayload_error unwrapErr_ok unwrapErr_error optPayload_some
  optPayload_none arithFn divFn cmpFn bitFn countFn permuteFn shiftFn Value.withCount
  overflowFn overflowBits overflowVal overflowOf overflowTy? shlChk_log2 shrChk_log2 shlChk_const shrChk_const
  liftR litBV Exit.again
  bind_ite map_ite run_ite' throw_bind map_throw run_throw run_throwMM run_throwMem Zig.call liftMem free_nil
  Array.toList List.mapM_cons List.mapM_nil List.getElem?_toArray Option.getD_some
  List.getElem_cons_zero StateT.run'_eq StateT.run_bind StateT.run_pure StateT.run_map
  StateT.run_lift StateT.run_monadLift StateT.run_get StateT.run_modify liftM monadLift
  MonadLift.monadLift bind_assoc pure_bind map_pure map_bind bind_map_left Functor.map_map
  cast_self dite_true ite_true ite_false decide_eq_true_eq List.getElem?_cons_zero
  List.getElem?_cons_succ Nat.reduceEqDiff reduceIte reduceDIte Bool.or_false Bool.false_or
  Int.reduceLT Int.reduceNeg Int.reduceToNat BitVec.ofNat_eq_ofNat List.cons_append
  List.nil_append List.foldr_cons List.foldr_nil true_and and_true Bool.and_true
  Bool.true_and beq_self_eq_true List.toList_toArray
  Value.toBV Value.toBool Value.toErr List.getD_cons_zero List.getD_cons_succ bind_pure_comp
  allocSlots slotsOf slotOf allocsBody allocsInst allocsCases allocVal? List.lookup_nil List.lookup_cons
  List.filterMap_nil List.filterMap_cons List.reverse_cons List.reverse_nil
  givesCopy notCopy cntBody cntInst cntCases readUse copyStore copyCast copyPtr otherUse copyUse refStore castPtr castOperand castAlign? castAlignOf ptrAlign? fnAlign? undefCast Env.hold_none
  onlyUses regUses valueUse valueUses Uses.reads readUses partStep readStep cellStep fieldOf cellField? toPacked lenVal List.isEmpty_nil copyStep copyField? partTy? fieldVal copyPart sliceStep slicePartOf slicePart? lenPart? itemsPart? Value.slicePart Value.lenAs alignedAt cellFields? regUse placeUse clearOf clearOfs partUndef undefIn undefInAny Val.isUndef
  nanIn nanInAny floatBitsNaN_f16 floatBitsNaN_f32 floatBitsNaN_f64 floatBitsNaN_f80 floatBitsNaN_f128 memsetOp nanItem?
  cellVal Frame.setCell_cells retLoadVal retLoadTy?
  Func.plainSlice sliceOperand itemBase checkCount countOf? checkIndex_lt usizeOf? alignTo
  checkSentinelIndex_le BitVec.toNat_ofNat Nat.reducePow Nat.reduceMod Nat.reduceLT Nat.reduceLeDiff itemLayout indexOperand Value.toSlice ptrProject_elem_zero
  ptrProject_elem_size_zero Nat.min_def ite_self Nat.reduceLeDiff
  Frame.setCell_setCell Frame.setCell_comm id_eq Nat.reduceLT
  free_cons bind_pure_unit List.contains_cons List.contains_nil List.all_cons List.all_nil Bool.and_self
  index_map
  mem_memM mem_concM conc_concM targets_concM run_liftC evalStep atomicOp asmOp
  callValue_call callFn_plain abiCall_empty callValue_bound threadRow callsBack boundFn? evalBound spawnTarget Value.asThread Value.asIo
  place? laneAt? bitRule Func.placeTy Func.volatileTy Layout.laneBitPtr Layout.laneStridePtr bitPtr? fieldBaseOperand fieldPtrOffset? undefField packedStruct? Option.isSome_none
  packedVal? packedUnion? Option.orElse
  Option.isSome_some
  evalVec laneOf? vecTy? vecLane byteLanes checkBound
  Func.nullable Func.nullPtr Func.nullSlice Func.ptrTy Func.sliceTy projectTo itemPtr cPtrTy sameAddr Zig.optPtrIsNull
  optPtrTy isBool plainOptPtr optAlignOf sliceCast? sliceCast lanedTy nullCast? nullCast nullConv ptrOfAddr nullPtrOfAddr addrOf Value.bitsOf checkAddr_one ptrOfOptional_some optPtrOperand optPayloadTy? elemSigned_const elemSubSigned_const
  checkSliceIndex Func.sentinelTy Option.any_some Option.any_none
  errCast? errCast errSubset errInt? Zig.errorIn List.all_toArray'
  coerces reprApplies reprSide Bool.false_and
  tagNameOf errorNameOf nameTy enumTag? optCast optCastOk castOf? List.find?_toArray List.find?_cons List.isEmpty_toArray List.isEmpty_cons Option.isNone_none Option.isNone_some

-- A step through a `volatile` pointer: the type of the pointer decides, in every program. From the outside in, so
-- that `simp` never visits the step on a device where there is none. A lemma with a hypothesis would never apply:
-- `simp` proves it by unfolding definitions that are not reducible.
attribute [air_sem ↓] onEnv envStep? deviceStep?

/-- Does `v` hold a pointer? -/
def _root_.Air2Lean.Sem.Value.isPtr : Value → Bool
  | .ptr _ => true
  | _ => false

/-- The arm of a comparison (`evalMem`) for a value that is no pointer, where the value is not a constructor. -/
theorem match_isPtr {β : Type} (p : Zig.Ptr → β) (o : Value → β) :
    ∀ {v : Value}, v.isPtr = false → (match v with | .ptr q => p q | w => o w) = o v := by
  intro v h
  cases v <;> first | rfl | cases h
attribute [air_sem] match_isPtr

/-! The program of a certificate is a constant whose fields name what it is given (`ProgramEnv`). These read that it has
no device (`envStep?` of an assembly block) or no OS environment (`evalOs`), without unfolding the program elsewhere. -/

/-- `none`, if `e` is it by unfolding. -/
private def reduceNone (e : Lean.Expr) : Lean.Meta.SimpM Lean.TransformStep := do
  let v ← Lean.Meta.whnfD e
  if v.isAppOfArity ``Option.none 1 then return .done v else return .continue

dsimproc [air_sem] reduceNoDevice (ProgramEnv.device _) := reduceNone
dsimproc [air_sem] reduceNoOs (ProgramEnv.os _) := reduceNone

/-! The value of a `?*T` need not be a constructor: `Value.asOptPtr` stays folded until it is one, or the encoding of
an `Option Zig.Ptr`, and the operand of a cast or a comparison (`optPtrOperand`) is read by it. -/

@[air_sem] theorem asOptPtr_ofOpt (x : Option Zig.Ptr) : (Value.ofOpt Value.ptr x).asOptPtr = pure x := by
  cases x <;> rfl
@[air_sem] theorem asOptPtr_none : Value.optNone.asOptPtr = pure none := rfl
@[air_sem] theorem asOptPtr_some (p : Zig.Ptr) : (Value.optSome (.ptr p)).asOptPtr = pure (some p) := rfl

-- `usizeOf?` at a 32-bit target: its test for the 64-bit width is false in both parts.
attribute [air_sem] false_and

/-- `@ptrFromInt` to a `?*T` gives the encoding of the generated `Option Zig.Ptr`. -/
@[air_sem] theorem optPtrOfAddr_eq (al n : Nat) :
    optPtrOfAddr al n = (do Zig.checkAddr al false n; Value.ofOpt Value.ptr <$> Zig.optPtrFromAddr n) := by
  simp only [optPtrOfAddr, map_eq_pure_bind]
  exact bind_congr fun _ => bind_congr fun x => by cases x <;> rfl

/-- The operand of a comparison of two `?*T`. -/
@[air_sem] theorem optPtrVal_eq (f : Func) (env : Env) (v : Val) : optPtrVal f env v =
    match (operandTy env v).bind (f.types[·]?) with
    | some (.optional c) => (do let w ← operand f env v; if f.ptrTy c then w.asOptPtr else stuck)
    | _ => stuck := by
  unfold optPtrVal
  cases h : (operandTy env v).bind (f.types[·]?) with
  | none => rfl
  | some t =>
    cases t with
    | optional c =>
      refine bind_congr fun w => ?_
      cases f.ptrTy c with
      | false => rfl
      | true => cases w with
        | optSome y => cases y <;> rfl
        | _ => rfl
    | _ => rfl

@[air_sem] theorem match_asOptPtr (v : Value) (a : Nat) :
    (match true, some a, v with
      | true, some a, .optSome (.ptr p) => (pure (some p, a) : Result (Option Zig.Ptr × Nat))
      | true, some a, .optNone => pure (none, a)
      | _, _, _ => stuck) = (do let o ← v.asOptPtr; pure (o, a)) := by
  cases v with
  | optSome y => cases y <;> rfl
  | _ => rfl

/-- `packedCast?`, once the type of the operand is known: before that the match on the dictionaries is stuck, and the
fact of a certificate no longer applies. -/
theorem packedCast?_known {f : Func} {src dst : TyId} (_ : f.types[src]?.isSome = true) :
    type_of% (packedCast?.eq_def f src dst) := packedCast?.eq_def f src dst

/-! A certificate has its own law for each lane-wise operation on vectors (`Certificate.vecFacts`) and for the
dictionaries of each cast of a packed struct (`Certificate.packedCastFacts`), which goes first: an equation at a low
priority, where the name of the definition would unfold it before its arguments are simplified. -/
attribute [air_sem low] evalLanes.eq_def regAlloc.eq_def copyAlloc.eq_def packedCast?_known

/-! `onlyUses` walks the body once for each pointer into the local. `simp` normalizes both sides of an `&&`, so by
the definitions it would walk the body once for each instruction, at every depth. These laws have an `if` there,
which `simp` decides first (`reduceIte`). -/

theorem notUse_inst (u : Uses) (f : Func) (n : Nat) (a id : InstId) (t ty : TyId) (op : Op) :
    notUse u f n a t ⟨id, ty, op⟩ =
      if u.use a op = true then false
      else if (if partStep u f a t ⟨id, ty, op⟩ = true then onlyUses u f n id ty else false) = true then false
      else if (if u.read = true then readStep f a t ⟨id, ty, op⟩ else false) = true then !onlyUses u.reads f n id ty
      else true := by
  simp only [notUse]
  cases u.use a op <;> cases partStep u f a t ⟨id, ty, op⟩ <;> cases u.read <;> cases readStep f a t ⟨id, ty, op⟩ <;>
    cases onlyUses u f n id ty <;> cases onlyUses u.reads f n id ty <;> rfl

theorem castUsed_inst (f : Func) (a id : InstId) (ty : TyId) (op : Op) :
    castUsed f a ⟨id, ty, op⟩ =
      if copyCast a op = true then !onlyUses readUses f (f.types.size + 1) id ty else false := by
  simp only [castUsed]
  cases copyCast a op <;> rfl

attribute [air_sem] notUse_inst castUsed_inst

end Cert

end Air2Lean.Sem
