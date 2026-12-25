import Lean.Data.Json
import ZigLean.Float.FastOps

/-!
# F03: native results of flagged regions against the model

`probe.zig` computes each region of `Shape` under `@setFloatMode(.optimized)`; `observe.py` records its
results on the operands of `operands.json`. This check evaluates the model on the same operands: a result
must be one that some oracle gives (`ZigLean/Float/FastOps.lean`), unless the model is `.illegal` there.

    lake env lean --run tests/roadmap/fast-math/Membership.lean OPERANDS RECORD...

A result outside is a counterexample to the proposed premise MTH-09: a soundness finding, not a test to
adapt. The other way round, some shapes have a weaker statement that the project refuses (`refused`): a strict
operand as a leaf (`strict_*`, E4 of `docs/architecture-audit/2026-12-08-f03-envelope.md`) and a select by a
flagged compare of two zeros (`select_*`, E6), and a remainder by a power of two as the remainder of one float
(`rem_two`, `mod_two`, E7). The records must still refute each of them. Every optimized
record must refute `strict_mul`: otherwise its region code was not flagged, and its results say nothing.
-/

open Lean Zig

namespace F03Membership

variable {fmt : FloatFmt}

abbrev Word := Nat

/-- What the model says about one operand vector: `none` if it is `.illegal` for some run, else the
result words that some run gives. -/
abbrev Verdict := Option (Array Word → Bool)

def float (fmt : FloatFmt) (w : Word) : Zig.Float fmt := ⟨BitVec.ofNat _ w⟩

/-- The decimal constant `q` of the source. -/
def const (fmt : FloatFmt) (q : Rat) : FExpr fmt := .leaf (Zig.Float.roundRat fmt false q)

/-- The strict result and the permitted floats next to both ends of the envelope. -/
def ends (e : FExpr fmt) : List (Zig.Float fmt) :=
  let near (q : Rat) : List (Zig.Float fmt) :=
    let b := (Zig.Float.roundRat fmt (q < 0) q.abs).bits
    [⟨b - 1⟩, ⟨b⟩, ⟨b + 1⟩]
  e.eval :: (near (e.real - e.err) ++ near (e.real + e.err)).filter e.Permitted

def one (accept : Zig.Float fmt → Bool) : Array Word → Bool := fun ws => ws.toList.any (accept <| float fmt ·)

/-- One use of the region `e`. -/
def use (e : FExpr fmt) : Verdict := if e.Fits then some (one fun r => e.Permitted r) else none

/-- One use of the leaf `f q`, for a use `q` of `e`. `f` is monotone, so `q` is the result itself or
lies at an end of the envelope if any `q` gives the result. -/
def useOf (e : FExpr fmt) (f : Zig.Float fmt → Zig.Float fmt) : Verdict :=
  if e.Fits then some (one fun r => ((if e.Permitted r then [r] else []) ++ ends e).any fun q =>
    (FExpr.leaf (f q)).Permitted r) else none

/-- `@intFromFloat` to `i32` of a use of `e`. -/
def toInt (e : FExpr fmt) : Verdict := do
  guard e.Fits
  let ns ← (ends e).mapM fun q =>
    match (q.toInt true 32 false : Option (Except Zig.Error (BitVec 32))) with
    | some (.ok n) => some n.toInt
    | _ => none
  let lo := ns.foldl min (ns.headD 0)
  let hi := ns.foldl max (ns.headD 0)
  some fun ws => ws.toList.any fun w => let n := (BitVec.ofNat 32 w).toInt; lo ≤ n && n ≤ hi

/-- The expressions that a flagged remainder of `e` by 8 may be, one for each integer that truncates a permitted
quotient. They permit the exact remainders by the library too. -/
def rems (e : FExpr fmt) : Option (List (FExpr fmt)) := do
  let eight := const fmt 8
  let q := FExpr.div e eight
  guard q.Fits
  let rs := ((ends q).map (·.trunc)).eraseDups.map fun t => FExpr.sub e (.mul (.leaf t) eight)
  guard (rs.all (·.Fits))
  some rs

/-- `rem_two` and `mod_two`: the remainder, and the second use `a / 3` of the dividend's operand. -/
def remTwo (mod : Bool) (a : FExpr fmt) : Verdict := do
  let p := FExpr.div a (const fmt 3)
  let e := FExpr.sub p (const fmt 1)
  let rs ← rems e
  let negative := (ends e).any (·.lt (Zig.Float.zero false))
  let rs := (← if mod && negative then
      rs.foldlM (init := []) fun acc r => do
        let s := FExpr.add r (const fmt 8)
        guard s.Fits
        some (acc ++ (← rems s))
    else some []) ++ if mod && (ends e).all (·.lt (Zig.Float.zero false)) then [] else rs
  some fun ws => ws.size == 2 && rs.any (·.Permitted (float fmt (ws.getD 0 0))) &&
    p.Permitted (float fmt (ws.getD 1 0))

/-- The value that a strict program selects in a `select_*` shape. The compare is exact on leaves. -/
def selected (shape : String) (x : Array (Zig.Float fmt)) : Verdict := do
  let a := x.getD 0 default
  let b := x.getD 1 default
  let zero := Zig.Float.zero (fmt := fmt)
  let value ← match shape with
    | "select_min" => some (if a.lt b then a else b)
    | "select_max" => some (if a.gt b then a else b)
    | "select_ne" => some (if a.eq b then b else a)
    | "select_pos" => some (if a.gt (zero false) then a else zero true)
    | "select_zero" => some (if a.eq (zero false) then zero true else a)
    | _ => none
  some (one (·.bits == value.bits))

/-- The model of a shape of `probe.zig` on the operands `x`. -/
def verdict (shape : String) (x : Array (Zig.Float fmt)) : Verdict := do
  let v (i : Nat) : FExpr fmt := .leaf (x.getD i default)
  let (a, b, c, d) := (v 0, v 1, v 2, v 3)
  let first := x.getD 0 default
  let second := x.getD 1 default
  let lanes := (List.range 7).map (v <| · + 1)
  let rem (e : FExpr fmt) : Verdict := useOf e (·.rem second)
  match shape with
  | "madd" => use (.add (.mul a b) c)
  | "horner" => use (.add (.mul (.add (.mul a b) c) b) d)
  | "factor" => use (.add (.mul a b) (.mul a c))
  | "cancel" => use (.sub (.add a b) a)
  | "neg_sub_mul" => use (.mul (.neg (.sub a b)) c)
  | "add_consts" => use (.add (.add a (const fmt (1 / 10))) (const fmt (7 / 10)))
  | "mul_consts" => use (.mul (.mul a (const fmt (1 / 10))) (const fmt (7 / 10)))
  | "dot" => use ((List.range 8).foldl (fun s i => .add s (.mul (v i) (v (i + 8)))) (const fmt 0))
  | "div" => use (.div a b)
  | "div_const" => use (.div a (const fmt 3))
  | "div_chain" => use (.div (.div a b) c)
  | "div_mul" => use (.mul (.div a b) c)
  | "div_sum" => use (.add (.div a c) (.div b c))
  | "div_div" => use (.div a (.div b c))
  | "div_vec" =>
    let qs := (List.range 8).map fun i => FExpr.div (v i) (v (i + 8))
    guard (qs.all (·.Fits))
    some fun ws => ws.size == 8 && (qs.zip ws.toList).all fun (q, w) => q.Permitted (float fmt w)
  | "div_trunc" => useOf (.div a b) (·.trunc)
  | "div_floor" => useOf (.div a b) (·.floor)
  | "div_exact" =>
    guard (Zig.Float.exactQuotient first second (first.div second))
    use (.div a b)
  | "rem" =>
    guard (a.Fits && b.Fits && !second.eq (Zig.Float.zero false))
    use (.leaf (first.rem second))
  | "mod" =>
    guard (a.Fits && b.Fits && !second.eq (Zig.Float.zero false))
    let r := first.rem second
    if first.lt (Zig.Float.zero false) then rem (.add (.leaf r) b) else use (.leaf r)
  | "rem_two" => remTwo false a
  | "mod_two" => remTwo true a
  | "reduce_add" => use (lanes.foldl .add a)
  | "reduce_mul" => use (lanes.foldl .mul a)
  | "reduce_min" => use (.leaf ((x.toList.drop 1 |>.take 7).foldl Zig.Float.min first))
  | "reduce_max" => use (.leaf ((x.toList.drop 1 |>.take 7).foldl Zig.Float.max first))
  | "to_int" => toInt (.add (.mul a b) c)
  | "div_to_int" => toInt (.div a b)
  | "less" =>
    let e : FExpr fmt := .add (.mul a b) c
    guard (e.Fits && d.Fits)
    let y := x.getD 3 default
    some fun ws => ws.toList.any fun w => (ends e).any fun q => q.lt y == (w == 1)
  | "select_min" | "select_max" | "select_ne" =>
    guard (a.Fits && b.Fits && !decide (a.BothZero b))
    selected shape x
  | "select_pos" | "select_zero" =>
    guard (a.Fits && !decide (a.BothZero (const fmt 0)))
    selected shape x
  | _ => none

/-- A statement about the shape that the project refuses: the records must show a result outside. -/
def refused (shape : String) (x : Array (Zig.Float fmt)) : Verdict :=
  let first := x.getD 0 default
  let second := x.getD 1 default
  let tenth := Zig.Float.roundRat fmt false (1 / 10)
  let seven := const fmt (7 / 10)
  match shape with
  | "strict_add" => use (.add (.leaf (first.add tenth)) seven)
  | "strict_mul" => use (.mul (.leaf (first.mul tenth)) seven)
  | "strict_div" => use (.div (.leaf (first.div second)) (.leaf (x.getD 2 default)))
  | "strict_sqrt" => use (.mul (.leaf first.sqrt) (.leaf first.sqrt))
  -- The remainder of one float by 8 is below 8.
  | "rem_two" | "mod_two" => some fun ws => (float fmt (ws.getD 0 0)).toRat?.any (·.abs < 8)
  | _ => selected shape x

def format : String → Except String FloatFmt
  | "f16" => .ok .f16
  | "f32" => .ok .f32
  | "f64" => .ok .f64
  | "f80" => .ok .f80
  | t => .error s!"unknown format {t}"

def hex (s : String) : Except String Word :=
  s.toList.foldlM (init := 0) fun n c =>
    if '0' ≤ c && c ≤ '9' then .ok (16 * n + (c.toNat - '0'.toNat))
    else if 'a' ≤ c && c ≤ 'f' then .ok (16 * n + (c.toNat - 'a'.toNat + 10))
    else .error s!"not a hex word: {s}"

/-- The words of `"3f800000 0 ..."`. -/
def words (s : String) : Except String (Array Word) := ((s.splitOn " ").mapM hex).map List.toArray

def rows (j : Json) : Except String (List (String × Array String)) := do
  (← j.getObj?).toList.mapM fun (name, v) => return (name, ← (← v.getArr?).mapM (·.getStr?))

structure Case where
  shape : String
  verdicts : Array Verdict
  refused : Array Verdict
  operands : Array String

def load (path : String) : IO Json := do
  IO.ofExcept (Json.parse (← IO.FS.readFile path))

def main (args : List String) : IO UInt32 := do
  let operands :: records := args | throw (IO.userError "usage: Membership.lean OPERANDS RECORD...")
  let mut table : Std.HashMap String Case := {}
  let mut few : List String := []
  for (name, vectors) in ← IO.ofExcept (rows (← load operands)) do
    let [shape, type] := name.splitOn "." | throw (IO.userError s!"bad case {name}")
    let fmt ← IO.ofExcept (format type)
    let inputs ← IO.ofExcept <| vectors.mapM fun s => return (← words s).map (float fmt)
    let verdicts := inputs.map (verdict shape)
    let refused := inputs.map (refused shape)
    unless refused.any (·.isSome) || (verdicts.filter (·.isSome)).size * 2 ≥ verdicts.size do few := name :: few
    table := table.insert name { shape, verdicts, refused, operands := vectors }
  let mut (checked, skipped, errors) := (0, 0, few.length)
  for name in few do IO.eprintln s!"{name}: the model is illegal on most operands"
  let mut refuted : Std.HashMap String Nat := {}
  -- Most records agree: each result is evaluated once.
  let mut seen : Std.HashMap (String × Nat × String) (Option Bool × Bool) := {}
  for path in records do
    let modes ← IO.ofExcept ((← load path).getObjVal? "regions" >>= (·.getObj?))
    for (mode, results) in modes.toList do
      let mut flagged := mode == "Debug"
      for (name, got) in ← IO.ofExcept (rows results) do
        let some c := table[name]? | throw (IO.userError s!"{path}: no operands of {name}")
        unless got.size == c.verdicts.size do
          throw (IO.userError s!"{path}: {name} has {got.size} results for {c.verdicts.size} operands")
        for h : i in [0:got.size] do
          let key := (name, i, got[i])
          let holds (v : Option Verdict) : Option Bool := v.join.map (words got[i]).toOption.any
          let (permitted, refutes) := match seen[key]? with
            | some known => known
            | none => (holds c.verdicts[i]?, holds c.refused[i]? == some false)
          seen := seen.insert key (permitted, refutes)
          if refutes then
            refuted := refuted.alter c.shape (some <| ·.getD 0 + 1)
            if c.shape == "strict_mul" then flagged := true
          match permitted with
          | none => skipped := skipped + 1
          | some true => checked := checked + 1
          | some false =>
            checked := checked + 1
            errors := errors + 1
            if errors ≤ 40 then
              IO.eprintln s!"OUTSIDE {path}: {mode} {name}({c.operands[i]?.getD ""}) = {got[i]}"
      unless flagged do
        errors := errors + 1
        IO.eprintln s!"{path}: {mode} shows no effect of the flags"
  for (_, c) in table do
    if c.refused.any (·.isSome) && !refuted.contains c.shape then
      refuted := refuted.insert c.shape 0
      errors := errors + 1
      IO.eprintln s!"{c.shape}: no record refutes the refused statement"
  IO.println s!"{checked} results checked, {skipped} where the model is illegal, {errors} errors; \
    refutations: {refuted.toList}"
  return if errors == 0 then 0 else 1

end F03Membership

def main (args : List String) : IO UInt32 := F03Membership.main args
