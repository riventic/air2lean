import Air2Lean.Emit
import Air2Lean.Sem

/-!
# The bounds of slicings, copies and shifts in certificates

The generated code checks the bounds of a slicing (`Zig.checkSliceEnd`) and the counts of a copy whose source
is the item pointer of a slice (`Zig.checkCopyLen`, `Zig.memcpy`) itself. The AIR semantics has only the
instructions that Sema puts before them: a comparison with a branch to a panic. For the count of a shift it is
the other way round: the AIR semantics checks it at the shift (`Zig.shlChk`), and the generated code leaves it to
Sema's check (`FCtx.shiftGuard?`). The two agree where that check comes first and decides the other one.
`boundsReason` finds out whether it does, for every slicing, copy and shift of a function:
from the conditions of the branches on the way to it, and from the unsigned sums and differences that did not
wrap. The certificate's proof (`Certificate.boundsStep`) then does the same with `omega`, so a wrong answer here
is a proof that fails, never a wrong certificate. -/

namespace Air2Lean

/-- The width and the check of a shift that the generated code runs without one of its own
(`FCtx.shiftCountGuarded`), where the AIR semantics still checks the count (`Zig.shlChk`, `Zig.shrChk`). -/
def FCtx.guardedShift? (fc : FCtx) (shift : InstId) (op : ShiftOp) (x count : Val) : Option (Nat × ShiftGuard) :=
  match op, fc.valTy x with
  | .shl, .int _ w | .shr, .int _ w =>
    if shiftCountBelow w count then none else (fc.shiftGuard? shift count w).map (w, ·)
  | _, _ => none

namespace Certificate

/-- What a bound is about: the number of an operand, or the length of a slice. -/
inductive BoundAtom where
  | num (v : Val)
  | len (slice : Val)
  deriving BEq

/-- A linear sum: a constant and the coefficients of its atoms. A bound says that one is not negative. -/
structure LinSum where
  const : Int := 0
  terms : List (BoundAtom × Int) := []
  deriving Inhabited

/-- `a + k * b`. -/
def LinSum.addMul (a : LinSum) (k : Int) (b : LinSum) : LinSum where
  const := a.const + k * b.const
  terms := (b.terms.foldl (init := a.terms) fun ts (x, c) =>
    if ts.any (·.1 == x) then ts.map fun (y, d) => (y, if y == x then d + k * c else d) else (x, k * c) :: ts)
      |>.filter (·.2 != 0)

def LinSum.sub (a b : LinSum) : LinSum := a.addMul (-1) b

/-- The same bound, up to the order of the atoms. -/
def LinSum.same (a b : LinSum) : Bool := let d := a.sub b; d.const == 0 && d.terms.isEmpty

/-- Is `goal` not negative when no sum of `facts` and no atom is? A search for facts that `goal` is the sum of,
with a rest that is not negative: each step takes away one that has the first negative part of `goal`. -/
def provable (facts : Array LinSum) : Nat → LinSum → Bool
  | 0, _ => false
  | fuel + 1, goal => match goal.terms.find? (·.2 < 0) with
    | some (x, _) => facts.any fun h => h.terms.any (fun (y, c) => y == x && c < 0) && provable facts fuel (goal.sub h)
    | none => goal.const ≥ 0 || facts.any fun h => h.const < 0 && provable facts fuel (goal.sub h)

/-- A point of a function: for the innermost loop around it first, and for the function last, the blocks around
the point in there and the facts at its entry. -/
structure Bounds where
  fc : FCtx
  loops : List (List InstId × Array LinSum) := [([], #[])]

namespace Bounds

/-- What holds at the exit from here, where `facts` hold, to the block `target`: a loop's facts end with it. -/
def atExit (target : InstId) (facts : Array LinSum) : List (List InstId × Array LinSum) → Array LinSum
  | (blocks, entry) :: outer => if blocks.contains target then facts else atExit target entry outer
  | [] => #[]

/-- Is `v` an unsigned integer? The proof reads the number of no other operand. -/
def unsigned (b : Bounds) (v : Val) : Bool := b.fc.valTy v matches .int false _

mutual

/-- The number of the operand `v`: of a constant, of a sum, a difference or a multiple that did not wrap, and of a
quotient by 1 (the number of items of one byte, `std.mem.bytesAsSlice`). -/
partial def num (b : Bounds) (v : Val) : LinSum :=
  match v with
  | .int _ n => { const := n }
  | _ => match b.fc.opOf? v with
    | some (.arith .add mode x y) => if noWrap mode x then (b.num x).addMul 1 (b.num y) else atom
    | some (.arith .sub mode x y) => if noWrap mode x then (b.num x).sub (b.num y) else atom
    | some (.arith .mul mode x y) =>
      if !noWrap mode x then atom else match b.num x, b.num y with
        | x, { const := k, terms := [] } | { const := k, terms := [] }, x => ({} : LinSum).addMul k x
        | _, _ => atom
    | some (.div .divTrunc x (.int _ 1)) => if b.unsigned x then b.num x else atom
    | some (.sliceLen s) => b.len s
    | _ => atom
where
  atom : LinSum := { terms := [(.num v, 1)] }
  noWrap (mode : Mode) (x : Val) : Bool := b.unsigned x && (mode matches .checked | .unchecked)

/-- The length of the slice `s`. -/
partial def len (b : Bounds) (s : Val) : LinSum :=
  match s, b.fc.opOf? s with
  | .sliceConst _ _ n, _ | _, some (.slice _ n) => b.num n
  | _, some (.arrayToSlice p) => match b.fc.count? p with
    | some (.lit n, _) => { const := n }
    | _ => { terms := [(.len s, 1)] }
  | _, _ => { terms := [(.len s, 1)] }

end

def count (b : Bounds) : ItemCount → LinSum
  | .len s => b.len s
  | .lit n => { const := n }

/-- What the branch on `c` says where it is `value`: a comparison of unsigned integers. -/
def branch (b : Bounds) (c : Val) (value : Bool) : Array LinSum :=
  match b.fc.opOf? c with
  | some (.cmp op x y) =>
    if !b.unsigned x then #[] else
    let (x, y) := (b.num x, b.num y)
    let le (x y : LinSum) : LinSum := y.sub x
    let lt (x y : LinSum) : LinSum := (y.sub x).addMul (-1) { const := 1 }
    match op, value with
    | .le, true | .gt, false => #[le x y]
    | .lt, true | .ge, false => #[lt x y]
    | .ge, true | .lt, false => #[le y x]
    | .gt, true | .le, false => #[lt y x]
    | .eq, true | .ne, false => #[le x y, le y x]
    | .eq, false | .ne, true => #[]
  | _ => #[]

/-- The number of facts that a bound may be the sum of. -/
def fuel : Nat := 8

/-- The check of the body `insts` where `facts` hold. The state: per block the facts that hold at all its exits
so far. -/
partial def check (b : Bounds) (facts : Array LinSum) :
    List Inst → StateT (Std.HashMap InstId (Array LinSum)) (Except String) Unit
  | [] => pure ()
  | i :: rest => do
    let holds (goal : LinSum) := provable facts fuel goal
    match i.op with
    | .arith .sub mode x y =>
      let known := b.unsigned x && (mode matches .checked | .unchecked)
      b.check (if known then facts.push ((b.num x).sub (b.num y)) else facts) rest
    -- A quotient `q` by the constant `k`: `k * q ≤ x`.
    | .div .divTrunc x (.int _ k) =>
      b.check (if b.unsigned x && k > 1 then facts.push ((b.num x).addMul (-k) (b.num (.inst i.id))) else facts) rest
    | .slice p n => do
      let (start, source) := b.fc.sliceSource p
      if (b.fc.sentinelCheck? i.id i.ty).isSome then
        throw s!"inst {i.id}: a slicing whose sentinel the code does not check"
      if let some (total, sentinel) := source then
        let used := ((start.map b.num).getD {}).addMul 1 (b.num n) |>.addMul 1 { const := b.fc.sliceExtra i.ty sentinel }
        unless holds ((b.count total).sub used) do
          throw s!"inst {i.id}: a slicing whose bounds the code does not check"
      b.check facts rest
    | .shift op x n => do
      if let some (w, guard) := b.fc.guardedShift? i.id op x n then
        if guard == .after then throw s!"inst {i.id}: a shift before the check of its count"
        unless holds (({ const := w - 1 } : LinSum).sub (b.num n)) do
          throw s!"inst {i.id}: a shift whose count the code does not check on the way to it"
      b.check facts rest
    | .memcpy _ dst src => do
      if let some m := b.fc.copyCount? src then
        let n := match b.fc.count? dst with
          | some (n, _) => b.count n
          | none => b.count m
        unless holds (n.sub (b.count m)) && holds ((b.count m).sub n) do
          throw s!"inst {i.id}: a copy whose counts the code does not compare"
      b.check facts rest
    | .block body => do
      let loops := match b.loops with
        | (blocks, entry) :: outer => (i.id :: blocks, entry) :: outer
        | [] => []
      check { b with loops } facts body.toList
      b.check (((← get)[i.id]?).getD #[]) rest
    | .loop body => do
      check { b with loops := ([], facts) :: b.loops } #[] body.toList
      b.check #[] rest
    | .br target _ => do
      let here := atExit target facts b.loops
      modify fun exits => exits.insert target <| match exits[target]? with
        | some known => known.filter fun h => here.any h.same
        | none => here
      b.check facts rest
    | .condBr c t e => do
      b.check (facts ++ b.branch c true) t.toList
      b.check (facts ++ b.branch c false) e.toList
      b.check #[] rest
    | .switchBr _ cases e => do
      for c in cases do b.check facts c.body.toList
      b.check facts e.toList
      b.check #[] rest
    | .«try» _ e | .tryPtr _ e => do
      b.check facts e.toList
      b.check facts rest
    | _ => b.check facts rest

end Bounds

/-- The emitter's context of `f`, whose bounds it reads. A type that is carried as bytes (`Sem.carriedId`) has no
entry in the type table: here it is one that is no slice, array or pointer. -/
def boundsCtx (f : Func) : FCtx :=
  let f := if (f.params ++ #[f.ret] ++ f.allInsts.map (·.ty)).all (· < f.types.size) then f
    else { f with types := f.types ++ Array.replicate (f.types.size + 2) .void }
  mkFCtx f #[] #[] #[f.name] #[]

/-- Is a shift of `f` one of `FCtx.guardedShift?`? -/
def guardsShift (f : Func) : Bool :=
  let fc := boundsCtx f
  fc.allInsts.any fun i => match i.op with
    | .shift op x n => (fc.guardedShift? i.id op x n).isSome
    | _ => false

/-- Does a check of `f` decide one that only the other side has: of a slicing or a copy in the generated code,
of the count of a shift in the AIR semantics? -/
def checksBounds (f : Func) : Bool :=
  let fc := boundsCtx f
  guardsShift f || fc.allInsts.any fun i => match i.op with
    | .slice p _ => (fc.sliceSource p).2.isSome
    | .memcpy _ _ src => (fc.copyCount? src).isSome
    | _ => false

/-- The laws of the arithmetic of `f` whose results are numbers in its bounds (`Bounds.num`). -/
def numLaws (f : Func) : List String :=
  let ops := (boundsCtx f).allInsts.map (·.op)
  ["add_ok", "sub_ok"] ++ (if ops.any (· matches .arith .mul ..) then ["mul_ok"] else []) ++
    (if ops.any (· matches .div .divTrunc ..) then ["div_ok"] else [])

/-- Why the checks of a slicing, copy or shift of `f` do not follow from the code before it. -/
def boundsReason (f : Func) : Except String Unit := do
  if checksBounds f then
    let _ ← ({ fc := boundsCtx f : Bounds }.check #[] f.body.toList).run {}

end Certificate

end Air2Lean
