/-!
# Zig runtime semantics

Generated code imports this file. It defines the effect monad and one Lean function per
AIR operation in the air2lean subset.

* Integers are `BitVec n`. Signedness is not in the type: each operation takes `s : Bool`
  (`true` = signed), which the translator reads from the AIR type.
* Every check that Zig does in `Debug` / `ReleaseSafe` becomes `throw`. Each op also checks its
  own illegal-behaviour precondition (`.illegal`), so illegal behaviour that no safety check
  catches throws too (`docs/illegal-behavior.md`). A proof of "never throws" says nothing about a
  `ReleaseFast` or `ReleaseSmall` build: type layouts and comptime branches differ there on legal
  executions (`docs/build-modes.md`).
-/

namespace Zig

inductive Error where
  | overflow
  | outOfBounds
  | divByZero
  | unreachable
  | panic
  /-- Zig leaves the result open, and the model does not choose one: the bits of a NaN
  (`@bitCast`), an undefined byte in a loaded value. A proof of "never throws" shows that the
  code never reaches such a case. -/
  | unspecified
  /-- Illegal behaviour that no safety check before the op catches: each op's model checks its
  own precondition (`docs/illegal-behavior.md`). For example an access to a freed block, out of
  bounds, or misaligned (`ZigLean/Mem/Basic.lean`); a double free; an inexact float
  `@divExact`; `@intFromFloat` of a NaN. A proof of "never throws" shows that the code never
  reaches such a case. -/
  | illegal
  /-- Every thread that has not ended waits (a futex wait that no thread wakes, a `join` of such
  a thread): the program hangs (`ZigLean/Conc/Sched.lean`). -/
  | deadlock
  /-- A clock or timed-wait operation the model has no semantics for (TMR-02): the timed
  scheduler's no-clock environment, wrong clock or unselected timeout
  (`ZigLean/Conc/Timed*.lean`) throw it. (Translated std code reads the OS clock, OSK-01.) It
  is not a Zig-unspecified result: it marks semantics
  the model does not supply, so reports keep it apart from `.unspecified`. A proof of "never
  throws" shows that the code never reaches such a call. -/
  | unsupportedTimer
  /-- A CPU fault of an allowlisted inline-asm instruction (`Air2Lean/AsmAllowlist.lean`'s
  `AsmFault`), e.g. `divl` with a zero divisor (#DE): the process is killed by a signal
  (`SIGFPE`), it is not a Zig panic. A proof of "never throws" shows that the code never runs
  the instruction on such an input (`Zig.asmTrap`). Also the end of a wasm activation by its host:
  a host import that throws (`ZigLean/Env/Import.lean`), after which the program takes no step. -/
  | trap
  /-- The call stack is exhausted: a frame or a stack block does not fit in the thread's stack
  budget that the environment selected (`Mem.withStack`, `Zig.enterFrame`, `Zig.alloc .stack`,
  MM-5, MM-18), or a block without an allocator finds no room in the address space (`Zig.alloc`,
  O-H). Native code overflows its stack (a signal, not a
  panic); the model makes it an outcome of its own. A partial-correctness statement treats it as
  it treats a run that does not terminate (premise STK-01); a total one excludes it. -/
  | stackOverflow
  deriving Repr, DecidableEq, Inhabited

/-- The error `e` of the generated instruction `inst`, in the function with the locals structure
`locals`: a panic call, `unreach` or `trap` ends its branch, so no binder names it. The value is
`e` (reducible: every rule about `throw e` applies, the marker passing through as part of the
error); the report of a residual goal reads the instruction from it (`AirSite`,
`ZigLean/Sep/Fsym/AutoReport.lean`). -/
@[reducible] def Error.site (_locals : Type) (_inst : Nat) (e : Error) : Error := e

/-- The argument of a call for which the program passes `undefined`, to a parameter that no
function the call can reach reads (`Air2Lean.readParams`; the translator rejects every other
`undefined` argument). The value stands for nothing: it is irreducible, so no proof step computes
with it. An `undefined` pointer that a program copies or stores is `Zig.undefPtr`. -/
@[irreducible] def undefArg {α : Type} [Inhabited α] : α := default

/-- Whether the native program stops at this model error: a safety panic, illegal behaviour (no
promise about the native run), a CPU trap, a hang, or a stack overflow (a signal; premise
STK-01). A partial-correctness statement may drop a run that ends in one of them, as it drops a
run that does not terminate. Not `.unspecified` or `.unsupportedTimer`: there the native program
goes on with some value, so even a partial statement must show they do not occur (audit
soundness-2026-10-14 S4). -/
def Error.nativeStops : Error → Bool
  | .overflow | .outOfBounds | .divByZero | .unreachable | .panic | .illegal | .deadlock
  | .trap | .stackOverflow => true
  | .unspecified | .unsupportedTimer => false

/-- The outcome of an op whose illegal-behaviour precondition fails. `safe` (the `_safe` AIR form,
`add_safe`, `intcast_safe`, 0.17.1's `bit_cast_safe`) carries Sema's check in the op, which fires
with the handler's panic `e`. The plain form has no check in it, and none before it (runtime
safety off, or a Sema-internal op that cannot fail), so the failure is unchecked illegal
behaviour: `.illegal` (`docs/illegal-behavior.md` rows 6, 7, 18). -/
@[inline] def Error.ifSafe (safe : Bool) (e : Error) : Error := if safe then e else .illegal

/-- `none` = the computation does not terminate. `some (.error e)` = safety panic. -/
abbrev Result (α : Type) := ExceptT Error Option α

/-- Function body monad. `σ` holds the function's stack locals (`var`). -/
abbrev M (σ α : Type) := StateT σ Result α

/-! Semantic facts about computations that return either a value or an error. These do not
assert success and require no program judgment or memory precondition. -/

theorem Result.pure_run_ne_none {α : Type} (a : α) : (pure a : Result α).run ≠ none := by
  simp [pure, ExceptT.pure, ExceptT.mk, ExceptT.run]

theorem Result.throw_run_ne_none {α : Type} (e : Error) :
    (throw e : Result α).run ≠ none := by
  simp [throw, throwThe, MonadExceptOf.throw, ExceptT.mk, ExceptT.run]

theorem Result.bind_run_ne_none {α β : Type} {r : Result α} {f : α → Result β}
    (hr : r.run ≠ none) (hf : ∀ a, (f a).run ≠ none) : (r >>= f).run ≠ none := by
  rw [ExceptT.run_bind]
  match h : r.run with
  | none => exact absurd h hr
  | some (.error _) => simp [pure]
  | some (.ok a) => simpa using hf a

/-- The error of a bind is the first result's, or the second one's after a success. -/
theorem Result.bind_run_error {α β : Type} {r : Result α} {g : α → Result β} {e : Error}
    (h : (r >>= g).run = some (.error e)) :
    r.run = some (.error e) ∨ ∃ x, r.run = some (.ok x) ∧ (g x).run = some (.error e) := by
  revert h
  simp only [bind, ExceptT.bind, ExceptT.run, ExceptT.mk]
  cases (r : Option (Except Error α)) with
  | none => intro h; cases h
  | some x =>
    cases x with
    | error e' => intro h; cases h; exact .inl rfl
    | ok x => intro h; exact .inr ⟨x, rfl, h⟩

theorem Result.exists_ok_of_run_ne_none {α : Type} {r : Result α} (hr : r.run ≠ none)
    (he : ∀ e, r.run ≠ some (.error e)) : ∃ a, r.run = some (.ok a) := by
  match h : r.run with
  | none => exact absurd h hr
  | some (.error e) => exact absurd h (he e)
  | some (.ok a) => exact ⟨a, rfl⟩

theorem M.pure_run_ne_none {σ α : Type} (a : α) (s : σ) :
    ((pure a : M σ α).run s).run ≠ none :=
  Result.pure_run_ne_none (a, s)

theorem M.bind_run_ne_none {σ α β : Type} {x : M σ α} {f : α → M σ β}
    (hx : ∀ s, (x.run s).run ≠ none) (hf : ∀ a s, ((f a).run s).run ≠ none) :
    ∀ s, ((x >>= f).run s).run ≠ none := by
  intro s
  rw [StateT.run_bind]
  exact Result.bind_run_ne_none (hx s) fun ⟨a, s'⟩ => hf a s'

theorem M.get_run_ne_none {σ : Type} (s : σ) :
    ((get : M σ σ).run s).run ≠ none :=
  Result.pure_run_ne_none (s, s)

theorem M.set_run_ne_none {σ : Type} (s' s : σ) :
    ((set s' : M σ PUnit).run s).run ≠ none :=
  Result.pure_run_ne_none (PUnit.unit, s')

theorem M.modify_run_ne_none {σ : Type} (f : σ → σ) (s : σ) :
    ((modify f : M σ PUnit).run s).run ≠ none :=
  Result.pure_run_ne_none (PUnit.unit, f s)

theorem M.throw_run_ne_none {σ α : Type} (e : Error) (s : σ) :
    ((throw e : M σ α).run s).run ≠ none := by
  simp [throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.run, ExceptT.run,
    ExceptT.mk, bind, ExceptT.bind, ExceptT.bindCont]

theorem M.lift_run_ne_none {σ α : Type} {r : Result α} (hr : r.run ≠ none) (s : σ) :
    ((StateT.lift r : M σ α).run s).run ≠ none := by
  change (r >>= fun a => pure (a, s)).run ≠ none
  exact Result.bind_run_ne_none hr fun a => Result.pure_run_ne_none (a, s)

abbrev usize := BitVec 64
abbrev isize := BitVec 64

/-- An allowlisted inline-asm instruction (an `opaque` `airAsm_<hash>` value `v`) that faults
when `faults` holds: the entry's `AsmFault` condition, rendered by the translator over the
instruction's inputs (`Air2Lean/AsmAllowlist.lean`). An instruction whose entry is `never` is
emitted without this guard. -/
@[inline] def asmTrap {α : Type} (faults : Prop) [Decidable faults] (v : α) : Result α :=
  if faults then throw .trap else pure v

/-- A Zig error's identity is its name, from one global namespace: `E!T` becomes
`Except ErrName T'`. Distinct from `Zig.Error` (panics): a Zig error is a return value, not a
panic. -/
abbrev ErrName := String

/-- Computable equality for generated error-union fields and aggregates.
Both constructor tags and their payloads participate in equality. -/
instance {ε : Type u} {α : Type v} [DecidableEq ε] [DecidableEq α] :
    DecidableEq (Except ε α) := fun left right =>
  match left, right with
  | .error a, .error b =>
    if h : a = b then isTrue (by cases h; rfl)
    else isFalse (by intro equal; cases equal; exact h rfl)
  | .ok a, .ok b =>
    if h : a = b then isTrue (by cases h; rfl)
    else isFalse (by intro equal; cases equal; exact h rfl)
  | .error _, .ok _ => isFalse (by intro equal; cases equal)
  | .ok _, .error _ => isFalse (by intro equal; cases equal)

/-! ## Arithmetic -/

section Arith
variable {n : Nat}

/-- `+` (`safe`: `add_safe`, overflow is the `integerOverflow` panic; plain `add`: `.illegal`,
`Error.ifSafe`). The plain form is what Sema emits with runtime safety off, and for its own
arithmetic that cannot overflow (a loop counter below a length). -/
@[inline] def add (s : Bool) (a b : BitVec n) (safe : Bool := true) : Result (BitVec n) :=
  if (if s then a.saddOverflow b else a.uaddOverflow b) then throw (.ifSafe safe .overflow)
  else pure (a + b)

/-- `-`, as `add`. -/
@[inline] def sub (s : Bool) (a b : BitVec n) (safe : Bool := true) : Result (BitVec n) :=
  if (if s then a.ssubOverflow b else a.usubOverflow b) then throw (.ifSafe safe .overflow)
  else pure (a - b)

/-- `*`, as `add`. -/
@[inline] def mul (s : Bool) (a b : BitVec n) (safe : Bool := true) : Result (BitVec n) :=
  if (if s then a.smulOverflow b else a.umulOverflow b) then throw (.ifSafe safe .overflow)
  else pure (a * b)

@[inline] def neg (s : Bool) (a : BitVec n) (safe : Bool := true) : Result (BitVec n) :=
  sub s 0 a safe

/-- `@divTrunc`, and `/` on unsigned integers. No AIR form carries a check: with safety Sema
checks the divisor and `minInt / -1` in ordinary AIR before the op (`divideByZero`,
`integerOverflow`), so a zero divisor or the overflow reaching the op is unchecked illegal
behaviour, `.illegal` (`docs/illegal-behavior.md` rows 7, 8). -/
@[inline] def divTrunc (s : Bool) (a b : BitVec n) : Result (BitVec n) :=
  if b = 0 then throw .illegal
  else if s then (if a.sdivOverflow b then throw .illegal else pure (a.sdiv b))
  else pure (a.udiv b)

/-- `@divFloor`, as `divTrunc`. -/
@[inline] def divFloor (s : Bool) (a b : BitVec n) : Result (BitVec n) :=
  if b = 0 then throw .illegal
  else if s then (if a.sdivOverflow b then throw .illegal
                  else pure (.ofInt n (Int.fdiv a.toInt b.toInt)))
  else pure (a.udiv b)

/-- `@divCeil` (Zig 0.17.1): the quotient rounded toward positive infinity. Division by zero
and `minInt / -1` are illegal, as for `@divFloor`. -/
@[inline] def divCeil (s : Bool) (a b : BitVec n) : Result (BitVec n) :=
  if b = 0 then throw .illegal
  else if s then (if a.sdivOverflow b then throw .illegal
                  else pure (.ofInt n (-Int.fdiv (-a.toInt) b.toInt)))
  else pure (.ofNat n ((a.toNat + b.toNat - 1) / b.toNat))

/-- `@divExact` as the AIR `div_exact`, which Sema emits only without safety (with safety it
emits `div_trunc` and checks the remainder, `exactDivisionRemainder`). A zero divisor,
`minInt / -1` and a nonzero remainder are therefore unchecked illegal behaviour. -/
@[inline] def divExact (s : Bool) (a b : BitVec n) : Result (BitVec n) :=
  if b = 0 || (s && a.sdivOverflow b) then throw .illegal
  else
    let q := if s then a.sdiv b else a.udiv b
    if q * b = a then pure q else throw .illegal

/-- `minInt % -1`: LLVM's `srem` has no result (x86_64 `idiv` traps), and Sema does not check
it, so `@rem`/`@mod` of these is illegal behaviour. -/
@[inline] def remOverflows (a b : BitVec n) : Bool := a == BitVec.intMin n && b == -1

/-- `@rem`, and `%` on unsigned integers. The result has the sign of `a`. A negative `b` is
allowed (Sema checks only `b ≠ 0`, before the op, as for `divTrunc`: a zero divisor here is
`.illegal`); `minInt % -1` throws `.illegal` (`remOverflows`). -/
@[inline] def rem (s : Bool) (a b : BitVec n) : Result (BitVec n) :=
  if b = 0 then throw .illegal
  else if s then (if remOverflows a b then throw .illegal else pure (a.srem b))
  else pure (a.umod b)

/-- `@mod`. The result has the sign of `b` (floored). A negative `b` is allowed (Sema checks only
`b ≠ 0`, before the op); a zero divisor and `minInt % -1` throw `.illegal` (`remOverflows`). -/
@[inline] def mod (s : Bool) (a b : BitVec n) : Result (BitVec n) :=
  if b = 0 then throw .illegal
  else if s then (if remOverflows a b then throw .illegal else pure (a.smod b))
  else pure (a.umod b)

@[inline] def addWrap (a b : BitVec n) : BitVec n := a + b
@[inline] def subWrap (a b : BitVec n) : BitVec n := a - b
@[inline] def mulWrap (a b : BitVec n) : BitVec n := a * b

/-- Smallest value of the `n`-bit integer type (signed if `s`). The `0 < n` guard matters: `i0` has
the single value 0, and Nat subtraction would make `n - 1 = 0` give `-1` (`docs/architecture-audit/zero-width-ints.md`). -/
def intLo (s : Bool) (n : Nat) : Int := if s ∧ 0 < n then -(2 ^ (n - 1)) else 0

/-- Largest value of the `n`-bit integer type (signed if `s`); `0` for `i0` and `u0`. -/
def intHi (s : Bool) (n : Nat) : Int := if s then 2 ^ (n - 1) - 1 else 2 ^ n - 1

@[simp] theorem intLo_unsigned (n : Nat) : intLo false n = 0 := by simp [intLo]
@[simp] theorem intHi_unsigned (n : Nat) : intHi false n = 2 ^ n - 1 := rfl
@[simp] theorem intLo_signed_succ (k : Nat) : intLo true (k + 1) = -(2 ^ k) := by simp [intLo]
@[simp] theorem intHi_signed_succ (k : Nat) : intHi true (k + 1) = 2 ^ k - 1 := by simp [intHi]
@[simp] theorem intLo_zero (s : Bool) : intLo s 0 = 0 := by simp [intLo]
@[simp] theorem intHi_zero (s : Bool) : intHi s 0 = 0 := by cases s <;> simp [intHi]

/-- Clamp a mathematical integer into the range of an `n`-bit type. -/
def clamp (s : Bool) (n : Nat) (v : Int) : BitVec n :=
  .ofInt n (max (intLo s n) (min (intHi s n) v))

@[inline] def val (s : Bool) (a : BitVec n) : Int := if s then a.toInt else a.toNat

@[inline] def addSat (s : Bool) (a b : BitVec n) : BitVec n := clamp s n (val s a + val s b)
@[inline] def subSat (s : Bool) (a b : BitVec n) : BitVec n := clamp s n (val s a - val s b)
@[inline] def mulSat (s : Bool) (a b : BitVec n) : BitVec n := clamp s n (val s a * val s b)

/-- `@addWithOverflow` and friends: `(wrapped result, overflow bit)`. -/
@[inline] def addWithOverflow (s : Bool) (a b : BitVec n) : BitVec n × BitVec 1 :=
  (a + b, if (if s then a.saddOverflow b else a.uaddOverflow b) then 1 else 0)
@[inline] def subWithOverflow (s : Bool) (a b : BitVec n) : BitVec n × BitVec 1 :=
  (a - b, if (if s then a.ssubOverflow b else a.usubOverflow b) then 1 else 0)
@[inline] def mulWithOverflow (s : Bool) (a b : BitVec n) : BitVec n × BitVec 1 :=
  (a * b, if (if s then a.smulOverflow b else a.umulOverflow b) then 1 else 0)

@[inline] def min (s : Bool) (a b : BitVec n) : BitVec n :=
  if (if s then a.sle b else a.ule b) then a else b
@[inline] def max (s : Bool) (a b : BitVec n) : BitVec n :=
  if (if s then a.sle b else a.ule b) then b else a

/-- Integer `@abs`: the result is unsigned of the same width, so it never overflows (`-minInt`
is `2^(n-1)`, the same bits). -/
@[inline] def absInt (s : Bool) (a : BitVec n) : BitVec n :=
  if s && a.msb then -a else a

/-! ## Bits -/

@[inline] def shl {m : Nat} (a : BitVec n) (b : BitVec m) : BitVec n := a <<< b.toNat

/-- A shift count below the operand width (only a zero count for `u0`). A larger count is
illegal behaviour. Sema checks it only with safety on and only for a width that is not a power
of two (`shiftRhsTooBig`, which the translator rejects); the `Log2Int` count of a power-of-two
width is always in range. -/
@[inline] def shiftCountOk {m : Nat} (n : Nat) (b : BitVec m) : Bool := b.toNat < n || b.toNat == 0

/-- `<<|` saturates when set bits would be shifted out: the clamp of `a * 2 ^ b`
(`Zig.shlSat_eq_clamp`). A count past the width saturates like the width itself, so the exponent is
capped at `n`: a count such as `2 ^ 96` would otherwise make the evaluator compute `2 ^ (2 ^ 96)`
(`Nat.pow exponent is too big`; Q01, `<<|` with a `u97` count). -/
@[inline] def shlSat {m : Nat} (s : Bool) (a : BitVec n) (b : BitVec m) : BitVec n :=
  clamp s n (val s a * 2 ^ Min.min b.toNat n)

@[inline] def shr {m : Nat} (s : Bool) (a : BitVec n) (b : BitVec m) : BitVec n :=
  if s then a.sshiftRight b.toNat else a >>> b.toNat

/-- `<<` (`shl`) of a width that is not a power of two, whose count can reach the width: an
out-of-range count is `.illegal` (`shiftCountOk`). -/
@[inline] def shlChk {m : Nat} (a : BitVec n) (b : BitVec m) : Result (BitVec n) :=
  if shiftCountOk n b then pure (shl a b) else throw .illegal

/-- `>>` (`shr`) of a width that is not a power of two: as `shlChk`. -/
@[inline] def shrChk {m : Nat} (s : Bool) (a : BitVec n) (b : BitVec m) : Result (BitVec n) :=
  if shiftCountOk n b then pure (shr s a b) else throw .illegal

/-- `@shlExact` as the AIR `shl_exact`, which Sema emits only without safety (with safety it
emits `shl_with_overflow` and checks the flag, `shlOverflow`): a shifted-out bit and an
out-of-range count are unchecked illegal behaviour. -/
@[inline] def shlExact {m : Nat} (s : Bool) (a : BitVec n) (b : BitVec m) : Result (BitVec n) :=
  let r := a <<< b.toNat
  if shiftCountOk n b && shr s r b = a then pure r else throw .illegal

/-- `@shrExact` (AIR `shr_exact`, with and without safety): a shifted-out set bit and an
out-of-range count are `.illegal`. Sema's `shrOverflow` check after the op reads a poison result
(LLVM `lshr exact`), and optimized builds delete it; where a build keeps it (Debug), `.illegal`
over-approximates its panic (`docs/illegal-behavior.md` row 13). -/
@[inline] def shrExact {m : Nat} (s : Bool) (a : BitVec n) (b : BitVec m) : Result (BitVec n) :=
  let r := shr s a b
  if shiftCountOk n b && shl r b = a then pure r else throw .illegal

/-! ## Comparisons -/

@[inline] def lt (s : Bool) (a b : BitVec n) : Bool := if s then a.slt b else a.ult b
@[inline] def le (s : Bool) (a b : BitVec n) : Bool := if s then a.sle b else a.ule b
@[inline] def gt (s : Bool) (a b : BitVec n) : Bool := lt s b a
@[inline] def ge (s : Bool) (a b : BitVec n) : Bool := le s b a

/-! ## Casts -/

/-- `@intCast`: the value must fit in the target type (`safe`: `intcast_safe`, the
`integerOutOfBounds` panic; plain `intcast`: `.illegal`, `Error.ifSafe`). -/
@[inline] def intCast (s₁ s₂ : Bool) (m : Nat) (a : BitVec n) (safe : Bool := true) :
    Result (BitVec m) :=
  let v := val s₁ a
  if intLo s₂ m ≤ v ∧ v ≤ intHi s₂ m then pure (.ofInt m v) else throw (.ifSafe safe .overflow)

/-- `@truncate`: keep the low `m` bits. -/
@[inline] def trunc (m : Nat) (a : BitVec n) : BitVec m := a.setWidth m

end Arith

/-! ## Slices -/

/-- Read-only slice element (`slice_elem_val` of a pure function's `[]const T`). An index at or
past the length is illegal behaviour that only Sema's bounds check (`outOfBounds`) catches, so
the model checks it itself: `.illegal`, as `Zig.checkIndex` in memory (`docs/illegal-behavior.md`
row 2). -/
@[inline] def index {α : Type} (a : Array α) (i : usize) : Result α :=
  if h : i.toNat < a.size then pure a[i.toNat] else throw .illegal

@[inline] def len {α : Type} (a : Array α) : usize := BitVec.ofNat 64 a.size

/-- Array element (`array_elem_val`). Out of range: illegal behaviour, `.illegal` (as `index`). -/
@[inline] def vindex {α : Type} {n : Nat} (a : Vector α n) (i : usize) : Result α :=
  if h : i.toNat < n then pure a[i.toNat] else throw .illegal

/-! ## Optionals -/

/-- Unwrap an optional's payload (`optional_payload`). Unwrapping null is illegal behaviour
(docs/illegal-behavior.md row 15): Sema's `is_non_null` check before it is ordinary AIR that
panics first; without it (`@setRuntimeSafety(false)`) the op's own check gives `.illegal`. -/
@[inline] def optPayload {α : Type} (a : Option α) : Result α :=
  match a with
  | some v => pure v
  | none => throw .illegal

/-! ## Error unions -/

/-- `is_err`. -/
@[inline] def isErr {α : Type} : Except ErrName α → Bool
  | .error _ => true
  | .ok _ => false

/-- `is_non_err`. -/
@[inline] def isNonErr {α : Type} (e : Except ErrName α) : Bool := !isErr e

/-- `unwrap_errunion_payload`. Unwrapping an error is illegal behaviour (row 16): Sema's check
(`is_err`/`is_non_err` or a `try`) is ordinary AIR before it; the op's own check gives
`.illegal`. -/
@[inline] def unwrapPayload {α : Type} (e : Except ErrName α) : Result α :=
  match e with
  | .ok v => pure v
  | .error _ => throw .illegal

/-- `@errorCast` to the error set `names` (a `bitcast` between error sets): an error outside it
is illegal behaviour that only Sema's check (`error_set_has_value`, which the exporter does not
support) catches, so the model checks it itself: `.illegal`. -/
@[inline] def errorIn (names : List ErrName) (e : ErrName) : Result ErrName :=
  if names.contains e then pure e else throw .illegal

/-- `unwrap_errunion_err`: the error of a union that holds one; of a payload, illegal behaviour
that the op checks itself (`.illegal`), as `unwrapPayload`. -/
@[inline] def unwrapErr {α : Type} (e : Except ErrName α) : Result ErrName :=
  match e with
  | .error name => pure name
  | .ok _ => throw .illegal

/-! ## Enums -/

/-- `@enumFromInt`, `@bitCast` to an enum: `o` is the enum's `ofInt?` of the value (generated per
enum). An unnamed value of an exhaustive enum is the safety panic `invalidEnumValue` when the op
checks it (`safe`: `intcast_safe`, 0.17.1's `bit_cast_safe`), else unchecked illegal behaviour,
`.illegal` (`Error.ifSafe`, `docs/illegal-behavior.md` row 18). -/
@[inline] def enumOf {α : Type} (o : Option α) (safe : Bool := true) : Result α :=
  match o with
  | some v => pure v
  | none => throw (.ifSafe safe .panic)

/-! ## Control flow -/

/-- An AIR `loop`: run `body` until it returns an exit that is not `repeat` for this loop. `m` is
`Zig.M σ` (a pure function) or `Zig.MM σ` (a function that uses memory, `ZigLean/Mem/Basic.lean`). -/
def loop {m : Type → Type} [Monad m] [∀ α, Lean.Order.CCPO (m α)] [Lean.Order.MonoBind m]
    {ε : Type} (body : m ε) (again : ε → Bool) : m ε := do
  let e ← body
  if again e then loop body again else pure e
partial_fixpoint

/-- Lift a call to another translated function into the caller's monad. -/
@[inline] def call {σ α : Type} (r : Result α) : M σ α := StateT.lift r

section Monotone
open Lean.Order

/-- A recursive call goes through `Zig.call` (a translated function always returns `Result`,
never `M`). `@[inline]` does not make `partial_fixpoint`'s monotonicity search see through it,
so a self- or mutually-recursive function needs this lemma to accept the call. -/
@[partial_fixpoint_monotone]
theorem monotone_call {σ α γ : Type} [PartialOrder γ]
    (f : γ → Result α) (hmono : monotone f) :
    monotone (fun (x : γ) => (call (f x) : M σ α)) := by
  apply monotone_of_monotone_apply
  intro s
  show monotone (fun x => (f x) >>= fun a => pure (a, s))
  exact monotone_bind _ _ _ hmono (monotone_const _)

/-- A self- or mutually-recursive generated function's outer wrapper runs its `M`-typed body
with `.run'` (`Emit.lean`'s `emitFunctionDef`). Core registers a `partial_fixpoint_monotone`
lemma for `StateT.run` but not `StateT.run'`, so `partial_fixpoint` cannot see through the
wrapper without this one. -/
@[partial_fixpoint_monotone]
theorem monotone_run' {σ α γ : Type} [PartialOrder γ]
    (f : γ → M σ α) (hmono : monotone f) (s : σ) :
    monotone (fun (x : γ) => (f x).run' s) := by
  have h := Functor.monotone_map (fun x => StateT.run (f x) s) (·.1) (monotone_stateTRun f hmono s)
  simpa [StateT.run', StateT.run] using h

/-- A generated `while`-loop body that calls into its own `mutual`/`partial_fixpoint` clique
(`Emit.lean`'s call-graph analysis puts such a loop def in the clique) is itself called through
`Zig.loop`. Core has no `partial_fixpoint_monotone` lemma for `loop`, so the recursive call
needs this one: `loop` is monotone in `body`, proved by fixpoint induction on `loop` itself. -/
@[partial_fixpoint_monotone]
theorem monotone_loop {σ ε γ : Type} [PartialOrder γ] (f : γ → M σ ε) (again : ε → Bool)
    (hmono : monotone f) : monotone (fun (x : γ) => loop (f x) again) := by
  intro x1 x2 hx
  have hle : f x1 ⊑ f x2 := hmono x1 x2 hx
  apply loop.fixpoint_induct (f x1) again (motive := fun v => v ⊑ loop (f x2) again)
  · exact fun _ hc h => csup_le hc h
  · intro l hl
    rw [loop.eq_1 (f x2) again]
    apply PartialOrder.rel_trans (MonoBind.bind_mono_left hle)
    apply MonoBind.bind_mono_right
    intro e
    split
    · exact hl
    · exact PartialOrder.rel_refl

end Monotone

end Zig
