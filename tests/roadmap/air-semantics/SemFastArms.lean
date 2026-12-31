import Air2Lean.Census

/-!
The interpreter's arms for flagged float operations (`Air2Lean/Sem.lean` §Flagged floats, `Air2Lean/SemFast.lean`) on
concrete inputs, as SemArms.lean has them for the other arms (V01).

Each check runs `Sem.execFunc` on a hand-built function of a lowered program (the types that `FastMath.lower` gives)
from given words of the oracle, and compares the outcome with a literal, written out as the bits of a float. A
function with a meaning must be inside the interpreter's coverage (`Census.semReasons` gives no reason), and one that
is stuck must be outside. tests/roadmap/fast-math/interp/ compares the same arms with the generated code on
exports of the compiler.

`lean --run` prints one line per check and fails when any check failed. `fast_mutations.py` requires each designated
mutant to fail the checks that it names.
-/

namespace SemFastArms

open Air2Lean Air2Lean.Sem

inductive Outcome where
  | val (v : Value)
  | err (e : Zig.Error)
  | stuck
  deriving DecidableEq

structure Check where
  name : String
  f : Func
  words : Array (BitVec 64) := #[]
  args : List Value
  want : Outcome

def outcome (words : Array (BitVec 64)) (x : Zig.MemM Value) : Outcome :=
  match (x.run { arbitrary := words }).run with
  | some (.ok (v, _)) => .val v
  | some (.error e) => .err e
  | none => .stuck

/-! ## Types: floats `0..4` with their expressions `5..9`, vectors, and what the operations give -/

def tF16 : TyId := 0
def tF32 : TyId := 1
def tF64 : TyId := 2
def tF80 : TyId := 3
def tF128 : TyId := 4
/-- The expressions of the float type `t`. -/
def ex (t : TyId) : TyId := t + 5
def tBool : TyId := 10
def tNoret : TyId := 11
def tVoid : TyId := 12
def tI32 : TyId := 13
def tV2 : TyId := 14
def tV2E : TyId := 15
def tV2B : TyId := 16
def tV2I : TyId := 17
def tPE : TyId := 18
def tPV : TyId := 19
def tV3E : TyId := 20
def tI8 : TyId := 21
def tV0E : TyId := 22
def tPPE : TyId := 23

def types : Array Ty := #[
  .float 16, .float 32, .float 64, .float 80, .float 128,
  .floatExpr 16, .floatExpr 32, .floatExpr 64, .floatExpr 80, .floatExpr 128,
  .bool, .noreturn, .void, .int true 32, .vector 2 tF64, .vector 2 (ex tF64), .vector 2 tBool, .vector 2 tI32,
  .ptr "one" false (ex tF64), .ptr "one" false tV2E, .vector 3 (ex tF64), .int true 8, .vector 0 (ex tF64),
  .ptr "one" false tPE]

/-- Only the pointers have a layout, as in a lowered program. -/
def layouts : Array Layout := Array.replicate types.size { ptrBytes := 8 }

def fn (params : Array TyId) (ret : TyId) (body : Array Inst) : Func :=
  { dialect := .ofVersion .v0_17_1, name := "fast.f", params, ret, types, layouts, globals := #[]
    body := (params.mapIdx fun k t => (⟨k, t, .arg k⟩ : Inst)) ++ body }

def ret (id v : InstId) : Inst := ⟨id, tNoret, .ret (.inst v)⟩
def leaf (id : InstId) (e : TyId) (v : InstId) : Inst := ⟨id, e, .fastUn .leaf (.inst v)⟩
def observe (id : InstId) (t : TyId) (v : InstId) : Inst := ⟨id, t, .fastUn .observe (.inst v)⟩
def op₂ (id : InstId) (t : TyId) (op : FastBin) (a b : InstId) : Inst := ⟨id, t, .fastBin op (.inst a) (.inst b)⟩
def op₁ (id : InstId) (t : TyId) (op : FastUn) (a : InstId) : Inst := ⟨id, t, .fastUn op (.inst a)⟩

/-- `f(a, b) = a op b`, one use of the region. `t`: the operands, `e`: their expressions. -/
def bin (op : FastBin) (t : TyId := tF64) (e : TyId := ex t) : Func :=
  fn #[t, t] t #[leaf 2 e 0, leaf 3 e 1, op₂ 4 e op 2 3, observe 5 t 4, ret 6 5]

/-- `f(a, b) = a op b` with an answer of the type `r`. -/
def cmp (op : CmpOp) (t : TyId := tF64) (e : TyId := ex t) (r : TyId := tBool) : Func :=
  fn #[t, t] r #[leaf 2 e 0, leaf 3 e 1, op₂ 4 r (.cmp op) 2 3, ret 5 4]

/-- `f(a) = op a`, one use of the region. -/
def un (op : FastUn) (t : TyId := tF64) (e : TyId := ex t) : Func :=
  fn #[t] t #[leaf 1 e 0, op₁ 2 e op 1, observe 3 t 2, ret 4 3]

def toInt (safe : Bool) (t : TyId := tF64) (r : TyId := tI32) (e : TyId := ex t) : Func :=
  fn #[t] r #[leaf 1 e 0, op₁ 2 r (.toInt safe) 1, ret 3 2]

def reduce (op : ReduceOp) : Func :=
  fn #[tV2] tF64 #[leaf 1 tV2E 0, op₁ 2 (ex tF64) (.reduce op) 1, observe 3 tF64 2, ret 4 3]

/-! ## Values -/

def fv (fmt : Zig.FloatFmt) (bits : Nat) : Value := .float fmt ⟨BitVec.ofNat _ bits⟩
def d (bits : Nat) : Value := fv .f64 bits
def i32 (n : Int) : Value := .int true 32 (BitVec.ofInt 32 n)
def v₂ (a b : Value) : Value := .ofList [a, b]

def d0 := d 0
def dm0 := d 0x8000000000000000
def d1 := d 0x3FF0000000000000
def d2 := d 0x4000000000000000
def d3 := d 0x4008000000000000
def d6 := d 0x4018000000000000
def d7 := d 0x401C000000000000
def dm1 := d 0xBFF0000000000000
def dm2 := d 0xC000000000000000
def dm7 := d 0xC01C000000000000
def dMax := d 0x7FEFFFFFFFFFFFFF
def dInf := d 0x7FF0000000000000
def dNaN := d 0x7FF8000000000000
/-- `2^53`: `2^53 + 1` is no `f64`. -/
def dBig := d 0x4340000000000000

def good (name : String) (f : Func) (args : List Value) (v : Value) (words : Array (BitVec 64) := #[]) : Check :=
  { name, f, words, args, want := .val v }
def bad (name : String) (f : Func) (args : List Value) (e : Zig.Error := .illegal) : Check :=
  { name, f, args, want := .err e }
def stuckOn (name : String) (f : Func) (args : List Value) : Check := { name, f, args, want := .stuck }

/-! ## Checks -/

/-- Without words each pick is the strict result. -/
def strictChecks : List Check := [
  good "add" (bin (.arith .add)) [d1, d2] d3, good "sub" (bin (.arith .sub)) [d3, d1] d2,
  good "mul" (bin (.arith .mul)) [d3, d2] d6, good "quot" (bin .quot) [d6, d3] d2,
  good "neg" (un .neg) [d1] dm1,
  -- Every format of the interpreter.
  good "add.f16" (bin (.arith .add) tF16) [fv .f16 0x3C00, fv .f16 0x4000] (fv .f16 0x4200),
  good "add.f32" (bin (.arith .add) tF32) [fv .f32 0x3F800000, fv .f32 0x40000000] (fv .f32 0x40400000),
  good "add.f80" (bin (.arith .add) tF80) [fv .f80 0x3FFF8000000000000000, fv .f80 0x40008000000000000000]
    (fv .f80 0x4000C000000000000000),
  good "add.f128" (bin (.arith .add) tF128)
    [fv .f128 0x3FFF0000000000000000000000000000, fv .f128 0x40000000000000000000000000000000]
    (fv .f128 0x40008000000000000000000000000000),
  -- The division family.
  good "div.trunc" (bin (.div .divTrunc)) [dm7, d2] (d 0xC008000000000000),
  good "div.floor" (bin (.div .divFloor)) [dm7, d2] (d 0xC010000000000000),
  good "div.ceil" (bin (.div .divCeil)) [d7, d2] (d 0x4010000000000000),
  good "div.exact" (bin (.div .divExact)) [d6, d3] d2, bad "div.exact.inexact" (bin (.div .divExact)) [d7, d2],
  good "rem" (bin (.div .rem)) [dm7, d3] dm1, good "mod" (bin (.div .mod)) [dm7, d3] d2,
  bad "rem.by.zero" (bin (.div .rem)) [d1, d0], bad "quot.by.zero" (bin .quot) [d1, d0],
  -- A NaN or an infinity is poison: an operand, a result.
  bad "add.nan" (bin (.arith .add)) [dNaN, d1], bad "add.inf" (bin (.arith .add)) [d1, dInf],
  bad "add.overflow" (bin (.arith .add)) [dMax, dMax], bad "neg.nan" (un .neg) [dNaN]]

def cmpChecks : List Check :=
  let row (n : String) (op : CmpOp) (lt eq gt : Bool) : List Check :=
    [good s!"cmp.{n}.lt" (cmp op) [d1, d2] (.bool lt), good s!"cmp.{n}.eq" (cmp op) [d2, d2] (.bool eq),
     good s!"cmp.{n}.gt" (cmp op) [d2, d1] (.bool gt)]
  row "lt" .lt true false false ++ row "le" .le true true false ++ row "gt" .gt false false true ++
  row "ge" .ge false true true ++ row "eq" .eq false true false ++ row "ne" .ne true false true ++ [
  -- Two values that can be a zero: a select on the answer may take the other one.
  bad "cmp.zeros" (cmp .eq) [d0, dm0], good "cmp.zero" (cmp .lt) [d0, d1] (.bool true),
  bad "cmp.nan" (cmp .lt) [dNaN, d1]]

def toIntChecks : List Check := [
  good "to.int" (toInt false) [d 0xC00D99999999999A] (i32 (-3)),
  bad "to.int.range" (toInt false) [d 0x41E0000000000000],
  good "to.int.safe" (toInt true) [d 0x400D99999999999A] (i32 3),
  bad "to.int.safe.range" (toInt true) [d 0x41E0000000000000] .overflow,
  bad "to.int.nan" (toInt true) [dNaN],
  -- `2^31` is no `f16`.
  bad "to.int.safe.f16" (toInt true tF16) [fv .f16 0x3C00],
  good "to.int.f16" (toInt false tF16) [fv .f16 0x3C00] (i32 1),
  good "to.int.i8" (toInt true tF64 tI8) [dm7] (.int true 8 (-7))]

/-- Two uses of `a + b`, each a pick of its own, compared by a strict operation. -/
def twoUses : Func :=
  fn #[tF64, tF64] tBool #[leaf 2 (ex tF64) 0, leaf 3 (ex tF64) 1, op₂ 4 (ex tF64) (.arith .add) 2 3,
    observe 5 tF64 4, observe 6 tF64 4, ⟨7, tBool, .cmp .eq (.inst 5) (.inst 6)⟩, ret 8 7]

/-- `(a + b) - a` as one region; `split`: a use between, whose float enters the second operation. -/
def cancel (split : Bool) : Func :=
  let e := ex tF64
  fn #[tF64, tF64] tF64 (#[leaf 2 e 0, leaf 3 e 1, op₂ 4 e (.arith .add) 2 3] ++
    (if split then #[observe 5 tF64 4, leaf 6 e 5] else #[]) ++
    #[op₂ 7 e (.arith .sub) (if split then 6 else 4) 2, observe 8 tF64 7, ret 9 8])

/-- The words of the oracle: a use flips the bits of its word where the float stays permitted. The envelope of
`a + b` is `2^-53 (|a| + |b|)`: a whole last place for `3 + -1 = 2`, three quarters of one for `1 + 2 = 3`. -/
def wordChecks : List Check := [
  good "pick" (bin (.arith .add)) [d3, dm1] (d 0x4000000000000001) #[1],
  good "pick.not.permitted" (bin (.arith .add)) [d1, d2] d3 #[1],
  good "pick.two.uses" twoUses [d3, dm1] (.bool false) #[1, 0, 0, 0],
  good "pick.two.uses.strict" twoUses [d3, dm1] (.bool true),
  -- `(2^53 + 1) - 2^53`: the strict value is 0, the exact one 1. The region permits up to 4 more, also 3.
  good "region.exact" (cancel false) [dBig, d1] d1 #[0x3FF0000000000000],
  good "region.wide" (cancel false) [dBig, d1] d3 #[0x4008000000000000],
  good "region.strict" (cancel false) [dBig, d1] d0,
  -- With a float between the operations the last one is `2^53 - 2^53` alone, whose envelope is 2.
  good "region.split" (cancel true) [dBig, d1] d0 #[0, 0, 0x4008000000000000],
  -- The high word is read too: `f80` and `f128` have it.
  good "pick.f128" (bin (.arith .add) tF128)
    [fv .f128 0x40008000000000000000000000000000, fv .f128 0xBFFF0000000000000000000000000000]
    (fv .f128 0x40000000000000000000000000000001) #[1, 0],
  good "pick.f128.high" (bin (.arith .add) tF128)
    [fv .f128 0x40008000000000000000000000000000, fv .f128 0xBFFF0000000000000000000000000000]
    (fv .f128 0x40000000000000000000000000000000) #[1, 1],
  -- A rounded quotient uses its operand once: 6 / 3 may be just below 2.
  good "pick.trunc" (bin (.div .divTrunc)) [d6, d3] d1 #[0x7FFFFFFFFFFFFFFF]]

/-- Lane by lane, lane 0 first, each lane with its own words. -/
def laneChecks : List Check := [
  good "lanes.add" (bin (.arith .add) tV2 tV2E) [v₂ d1 d3, v₂ d2 dm1] (v₂ d3 d2),
  good "lanes.neg" (un .neg tV2 tV2E) [v₂ d1 d2] (v₂ dm1 dm2),
  good "lanes.rem" (bin (.div .rem) tV2 tV2E) [v₂ d7 dm7, v₂ d3 d3] (v₂ d1 dm1),
  good "lanes.cmp" (cmp .lt tV2 tV2E tV2B) [v₂ d1 d3, v₂ d2 d2] (.ofList [.bool true, .bool false]),
  good "lanes.to.int" (toInt true tV2 tV2I tV2E) [v₂ d3 dm7] (v₂ (i32 3) (i32 (-7))),
  good "lanes.words" (bin (.arith .add) tV2 tV2E) [v₂ d3 d3, v₂ dm1 dm1] (v₂ (d 0x4000000000000001) d2) #[1],
  good "lanes.words.second" (bin (.arith .add) tV2 tV2E) [v₂ d3 d3, v₂ dm1 dm1] (v₂ d2 (d 0x4000000000000001))
    #[0, 0, 1],
  bad "lanes.nan" (bin (.arith .add) tV2 tV2E) [v₂ d1 dNaN, v₂ d2 d2],
  good "reduce.add" (reduce .add) [v₂ d1 d2] d3, good "reduce.mul" (reduce .mul) [v₂ d3 d2] d6,
  good "reduce.min" (reduce .min) [v₂ d3 dm1] dm1, good "reduce.max" (reduce .max) [v₂ dm1 d3] d3,
  bad "reduce.nan" (reduce .min) [v₂ d1 dNaN]]

/-- A local of the region: `var s = a; if (set) ..; s += b; return s`. -/
def carried (t e p : TyId) (set : Bool) : Func :=
  fn #[t, t] t (#[⟨2, p, .alloc⟩, leaf 3 e 0, ⟨4, tVoid, .store (.inst 2) (if set then .inst 3 else .undef e)⟩,
    ⟨5, e, .load (.inst 2)⟩, leaf 6 e 1, op₂ 7 e (.arith .add) 5 6, ⟨8, tVoid, .store (.inst 2) (.inst 7)⟩,
    ⟨9, e, .load (.inst 2)⟩, observe 10 t 9, ret 11 10])

/-- The value of a block goes on as an expression. -/
def throughBlock : Func :=
  let e := ex tF64
  fn #[tF64, tF64] tF64 #[⟨2, e, .block #[leaf 3 e 0, leaf 4 e 1, op₂ 5 e (.arith .add) 3 4,
    ⟨6, tNoret, .br 2 (.inst 5)⟩]⟩, op₁ 7 e .neg 2, observe 8 tF64 7, ret 9 8]

def flowChecks : List Check := [
  good "local" (carried tF64 (ex tF64) tPE true) [d1, d2] d3,
  good "local.lanes" (carried tV2 tV2E tPV true) [v₂ d1 d1, v₂ d2 dm2] (v₂ d3 dm1),
  bad "local.undefined" (carried tF64 (ex tF64) tPE false) [d1, d2] .unspecified,
  bad "local.lanes.undefined" (carried tV2 tV2E tPV false) [v₂ d1 d1, v₂ d2 d2] .unspecified,
  good "block" throughBlock [d1, d2] (d 0xC008000000000000)]

/-- No meaning: a type that the lowering does not give, or an expression where no region is. -/
def stuckChecks : List Check :=
  let e := ex tF64
  let e₃₂ := ex tF32
  [-- A flagged operation of a program that was not lowered.
  stuckOn "stuck.floats" (fn #[tF64, tF64] tF64 #[op₂ 2 tF64 (.arith .add) 0 1, ret 3 2]) [d1, d2],
  stuckOn "stuck.floats.neg" (fn #[tF64] tF64 #[op₁ 1 tF64 .neg 0, ret 2 1]) [d1],
  stuckOn "stuck.floats.cmp" (fn #[tF64, tF64] tBool #[op₂ 2 tBool (.cmp .lt) 0 1, ret 3 2]) [d1, d2],
  -- A result of another format, shape or kind.
  stuckOn "stuck.result.float" (fn #[tF64] tF64 #[leaf 1 e 0, op₂ 2 tF64 (.arith .add) 1 1, ret 3 2]) [d1],
  stuckOn "stuck.result.format" (fn #[tF64] tF32 #[leaf 1 e 0, op₂ 2 e₃₂ (.arith .add) 1 1, observe 3 tF32 2, ret 4 3])
    [d1],
  stuckOn "stuck.result.cmp" (fn #[tF64] tI32 #[leaf 1 e 0, op₂ 2 tI32 (.cmp .lt) 1 1, ret 3 2]) [d1],
  stuckOn "stuck.result.lanes" (fn #[tV2] tF64 #[leaf 1 tV2E 0, op₂ 2 tV3E (.arith .add) 1 1,
    op₁ 3 e (.reduce .add) 2, observe 4 tF64 3, ret 5 4]) [v₂ d1 d2],
  stuckOn "stuck.neg.format" (fn #[tF64] tF32 #[leaf 1 e 0, op₁ 2 e₃₂ .neg 1, observe 3 tF32 2, ret 4 3]) [d1],
  stuckOn "stuck.leaf.format" (fn #[tF64] tF32 #[leaf 1 e₃₂ 0, observe 2 tF32 1, ret 3 2]) [d1],
  stuckOn "stuck.leaf.twice" (fn #[tF64] tF64 #[leaf 1 e 0, leaf 2 e 1, observe 3 tF64 2, ret 4 3]) [d1],
  stuckOn "stuck.observe.format" (fn #[tF64] tF32 #[leaf 1 e 0, observe 2 tF32 1, ret 3 2]) [d1],
  stuckOn "stuck.observe.float" (fn #[tF64] tF64 #[observe 1 tF64 0, ret 2 1]) [d1],
  stuckOn "stuck.to.int.bool" (fn #[tF64] tBool #[leaf 1 e 0, op₁ 2 tBool (.toInt false) 1, ret 3 2]) [d1],
  -- Operands of two formats or shapes.
  stuckOn "stuck.operands.format" (fn #[tF64, tF32] tF64 #[leaf 2 e 0, leaf 3 e₃₂ 1, op₂ 4 e (.arith .add) 2 3,
    observe 5 tF64 4, ret 6 5]) [d1, fv .f32 0x3F800000],
  stuckOn "stuck.operands.lanes" (fn #[tV2, tF64] tV2 #[leaf 2 tV2E 0, leaf 3 e 1, op₂ 4 tV2E (.arith .add) 2 3,
    observe 5 tV2 4, ret 6 5]) [v₂ d1 d2, d1],
  -- Reductions that no float has, and of no vector.
  stuckOn "stuck.reduce.and" (reduce .and) [v₂ d1 d2],
  stuckOn "stuck.reduce.scalar" (fn #[tF64] tF64 #[leaf 1 e 0, op₁ 2 e (.reduce .add) 1, observe 3 tF64 2, ret 4 3]) [d1],
  -- An expression outside its region.
  stuckOn "stuck.strict.neg" (fn #[tF64] tF64 #[leaf 1 e 0, ⟨2, e, .neg (.inst 1)⟩, observe 3 tF64 2, ret 4 3]) [d1],
  stuckOn "stuck.strict.add" (fn #[tF64] tF64 #[leaf 1 e 0, ⟨2, e, .arith .add .wrap (.inst 1) (.inst 1)⟩,
    observe 3 tF64 2, ret 4 3]) [d1],
  stuckOn "stuck.strict.reduce" (fn #[tV2] tF64 #[leaf 1 tV2E 0, ⟨2, e, .reduce .add (.inst 1)⟩, observe 3 tF64 2,
    ret 4 3]) [v₂ d1 d2],
  stuckOn "stuck.strict.cmp" (fn #[tF64] tBool #[leaf 1 e 0, ⟨2, tBool, .cmp .lt (.inst 1) (.inst 1)⟩, ret 3 2]) [d1],
  -- An expression has no bytes: a local whose address is a value (here stored) is a stack block.
  stuckOn "stuck.local.block" (fn #[tF64] tF64 #[⟨1, tPE, .alloc⟩, ⟨2, tPPE, .alloc⟩, ⟨3, tVoid, .store (.inst 2) (.inst 1)⟩,
    leaf 4 e 0, ⟨5, tVoid, .store (.inst 1) (.inst 4)⟩, ⟨6, e, .load (.inst 1)⟩, observe 7 tF64 6, ret 8 7]) [d1],
  stuckOn "stuck.local.address" (fn #[tF64] tF64 #[⟨1, tPE, .alloc⟩, ⟨2, tPPE, .alloc⟩,
    ⟨3, tVoid, .store (.inst 2) (.inst 1)⟩, ret 4 0]) [d1]]

def checks : List Check :=
  strictChecks ++ cmpChecks ++ toIntChecks ++ wordChecks ++ laneChecks ++ flowChecks ++ stuckChecks

/-- The outcome is the wanted one, and the coverage says "outside" of exactly the stuck functions. -/
def Check.run (c : Check) : Bool × Bool :=
  let got := outcome c.words (execFunc { funcs := #[c.f] } (fun _ _ => StateT.lift Sem.stuck) c.f c.args)
  let outside := !(Census.semReasons { funcs := #[c.f] } none c.f).isEmpty
  (decide (got = c.want), outside == decide (c.want = .stuck))

end SemFastArms

def main : IO Unit := do
  let mut failed := 0
  let results := SemFastArms.checks.flatMap fun c =>
    let (value, coverage) := c.run
    [(s!"fast.{c.name}", value), (s!"fast.{c.name}.coverage", coverage)]
  for (name, passed) in results do
    if passed then IO.println s!"check ok {name}"
    else
      failed := failed + 1
      IO.println s!"check FAILED {name}"
  IO.println s!"checks: {results.length}, failed: {failed}"
  if failed != 0 then throw (IO.userError s!"{failed} interpreter-arm checks failed")
