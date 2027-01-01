import Lean
import Air2Lean.Names
import Air2Lean.Revision

/-!
# `air2lean-invgen`: generated loop invariants and measures (P09)

The offline, untrusted invariant generator of `docs/invariant-synthesis.md`. It reads the loops
of a translated module (the `Zig.loop` bodies `F.loopN` with their `F.againN`), as the elaborated
terms that `fsym` walks, and writes their invariants `F.loopN.inv`, measures `F.loopN.meas` and
exit posts `F.loopN.post` as `def`s into a Lean file (`Inv.lean`), registered with `@[fsym_inv]`:
at the loop, `fsym` applies its loop rule with them (P09-E4), so a proof of the function that runs
the loop names no loop lemma. It adds no tactic, judgment or command: the proofs that use the
definitions are `fsym` walks that the kernel checks, so a wrong or too weak invariant makes a
proof fail, never a wrong proof. A loop outside the families below gets no definition: the generator records why in
the file's header and on stderr, and a proof that needs it does not build (fail closed).

Families (layer 2 of the design: numeric facts and measures over the variables of the shape):

* **Counted loop.** One iteration either exits, when an unsigned test `x R b` fails, and writes
  no memory, runs no add or subtraction and changes no local; or it moves the counter `x` (a
  local) by 1 towards `b`, adds a constant `cₖ` to each cell `*pₖ` it writes (`pₖ` a loop
  parameter, the cell an unsigned word), leaves every other local unchanged, runs no other add or
  subtraction, and repeats. `R` is `<` or `<=` when `x` goes up, `>` or `>=` when it goes down,
  or `!=` (either way), with the counter on either side and either branch of `<`/`<=` repeating
  (`¬ x < b` is `x >= b`; a `==` test is outside the family). The bound `b` is a local
  the loop does not write, a loop parameter, a literal, the length of a slice parameter
  (`p.len`) or a cell the loop only reads (`*p`). The invariant pins the other locals and the
  read-only cells to their entry values, bounds the counter between its entry value `x₀` and the
  value it exits at (`b`, or one past `b` for `<=`/`>=`, with the fact that the step there does
  not wrap), states each written cell as `vₖ + cₖ * d` from its entry value `vₖ` (`d` the
  iterations so far), and carries the no-overflow fact `vₖ + cₖ * n < 2 ^ w` (`n` all
  iterations) that the checked adds need. The measure is the iterations left. The exit post is the
  exit's label, the other locals at their entry values, the counter at its exit value and each
  written cell at `vₖ + cₖ * n` (the invariant with no iteration left). A body that takes
  a step (`Zig.tick`) runs in the plain mode, so the invariant carries `plain`. The invariant
  holds at entry only for a counter that starts on the repeating side of its exit value (or at
  it): a client proves that, and a loop entered past it is not an instance.

  Widened (S2c′): a cell may be **an item of an array parameter** (`p` itself and
  `Zig.ptrProject p (·.elem size k)` with a literal `k`): the invariant owns the array as
  `up (arr p (x₀ :: … :: xₘ :: tₚ))`, its items up to the last one the body reaches (each a
  written item's value `wₖ` with its facts, or an item it only reads at its entry value `vₖ`) and
  the rest `tₚ` of any length. In a loop that counts up, a cell may go up by **a value `g u` of
  the counter's value `u`** at the iteration's start (and of the parameters, the locals the body
  does not write and the cells it only reads), not only a constant: with the library sum `tsum`,
  the cell plus the increments still to come stays at its entry value plus all of them,
  `v + (tsum e g - tsum x g) = vₖ + (tsum e g - tsum x₀ g)` (`e` the counter's exit value), with
  the no-overflow fact `vₖ + (tsum e g - tsum x₀ g) < 2 ^ w`. And the body may run **an inner
  counted loop** (`execInner`): it is read as its exit post (the inner counter at its exit value,
  each cell it writes up by its constant increment times the inner iterations), so a cell that
  the inner loop moves by a distance that depends on the outer counter is such a sum; the inner
  loop's counter is a **scratch local** (the body sets it before it reads it), which the
  invariant does not state. The walks of the outer step apply the inner loop's generated
  definitions, so the inner loop is generated first.

* **List walk** (`listWalk`, `listCand`; ledger #list-walk-step). One iteration tests an
  optional node pointer, the cursor (`cur.isSome`, a `while (cur) |n|` over `?*Node`): at `null`
  it exits and changes nothing; at a node it reads the node's `next` into the cursor and repeats.
  On the way it may read one item field of the node, add the item or a constant to word locals
  (accumulators), and point the node back to a local that it then sets to the node (a
  reversal). The invariant is stated over the library list family `listSeg`
  (`ZigLean/Sep/Inv/ListSeg.lean`) at the node layout the body accesses (`F.loopN.node`: `next`,
  the item field if read, and the rest of each node as a parameter), with the nodes left as a
  ghost measure (`B.inv … s n`, `loop_ghost_ex`): the ghost lists `ys` (visited) and `zs` (left)
  with `xs = ys ++ zs` (a visit; `ys` the segment from the cursor's entry value) or
  `xs = ys.reverse ++ zs` (a reversal; `ys` the list at the reversal's local), each accumulator
  its entry value plus the items visited (with the no-overflow fact over `xs`, an entry
  obligation) and the other locals at their entry values. The exit post holds the whole list
  (reversed for a reversal) and the accumulators over `xs`.

  A walk that hands each node to a call is the consuming walk's (`Air2Lean/InvGenConsume.lean`).

* **Pure functions' loops** (ledger #pure-loop-invgen). A counted loop may have, besides its
  counter, accumulators (`a := a + t`) and locals stepped by a pure function (`a := f a`), each a
  function of the counter's distance `D` from its entry value (`counted`'s `accs` and `steps`): an
  enum stepped by a rotation of its tags (`rotation`: `a`'s tag is `k * D` more modulo `m`); a
  fold over the items of an array parameter at the counter, each item's value the item (a word) or
  a pure callee's value at it (`summarize`: the callee at each constructor of its parameter type,
  as a `match`), with the accumulator plus the items not yet read at its entry value plus those
  from the counter's entry value on, the no-overflow fact over them and the items where the callee
  fails excluded (entry obligations); or a value of the counter or a term over the items at it, by
  `tsum` as a cell's. In a loop that counts up, a local may also be **folded** by any other pure term
  over itself, the counter, the items at it and values that the body does not write
  (`Counted.folds`, `foldStep`): the library relation `Folded` (`ZigLean/Sep/Inv/Fold.lean`).

* **Prefix loops** (`scanCand`, `cmpCand`): an index `x` goes up by 1 while the item at it passes a
  test `P`. The content fact is `x ≤ prefixLen P a` (`ZigLean/Sep/Inv/Prefix.lean`: the items
  below `x` pass). A sentinel search has only that test; a comparison (`memcmp`, the loop of
  `std.mem.eql`) or a bounded search also has a bound `b`, `x < b`, and leaves by a side exit
  where the items' test fails. `P` is about the item and a value that the loop does not write, or
  about the items of two regions at `x`, compared directly or by their wrapping difference. The
  exit post says which exit was taken, the index there and the exit's payload.

* **Stride loops** (`strideCand`): the counter moves by a literal other than 1, by a value that the
  loop does not write, or by a chunk (`@min` of what is left and a cap). The facts are the
  counter's distance from its entry value (a multiple of a literal stride) and that it passes the
  bound by less than one stride; the measure is the rounded-up number of iterations left.

A loop body is a program of `MM σ ε` (its step is checked as an `FTotalTriple`), of `CM Tgt σ ε`
(a `CTriple`) or of a pure function's `M σ ε` (an `FTotalTriple` of its run lifted into memory,
`StateT.lift`, as `fsym`'s lifted loop rules step it: `Cand.lift`); its instance parameters are
explicit parameters of the definitions (`inst0`).

**The credit mode** (`Cand.creditOutput`, `creditOf`). A loop body registers a second invariant for a
walk that pays its steps with credits (`@[fsym_inv]`'s `B.credits.inv … s n` and
`B.credits.post`; `fsym` takes them when the state at the loop holds credits and no plain mode,
with the counted loop rule `loop_exact`). It is derived from the plain-mode one, for every family:
the same facts and resources without the plain mode, at the exact count `n` of the body runs left
before the last one, which is the family's measure (a list walk's nodes left; a counted loop's
iterations left, as the fact `n = meas`). The rule adds the credits and the receipts
(`credits (n + 1)`, `spent (n + 1)`). The generator walks the rule's step with them (one credit
in, one receipt out, the count lowered by exactly one or zero at the exit); if that walk leaves
anything, the loop gets no credit-mode definitions, and the record says why.

Outside the families (each one recorded with its reason): a cell at an offset of a parameter
that is not an array item at a literal index, an increment that is not a constant in a loop that
counts down, an increment that depends on something the body writes, a bound of another width
(`@intCast`), a `>= 0` or `<= maxInt` test (it holds until the step wraps), an inner loop that is
not counted, whose increments are not constants or that runs a loop itself, a call without a
contract, a local whose new value reads another local that the body changes, a term that the reading
does not know anywhere but in a local's new value.

The body is read by a symbolic run over its monadic term (`bind`, `pure`, `get`, `modify`, `ite`,
the lifted `Zig.load`/`Zig.store`/`Zig.add`/`Zig.sub`/`Zig.intCast`, the unsigned comparisons
`Zig.lt`/`gt`/`le`/`ge`, `!=` (`bne`), a slice's `len`, `Zig.tick`, a `match` on a known exit,
an optional pointer's `Zig.optPtrIsSome`, `some` and `Zig.optPayload`, and the loads and stores of a node's
fields through the payload, at offsets by `Zig.ptrProject`):
this is a reading of the generated term, not a second semantics. Nothing it concludes is trusted.

The reading proposes candidate facts, and `fsym` decides which of them stay (Houdini pruning,
`houdini`): each candidate is true at loop entry (the counter on either side of its entry value,
a written cell counted up or down from it) or an entry obligation of the family (the counter on
the repeating side of its exit value, the no-wrap and no-overflow facts), the generator walks the step triple of one iteration
over them with `fsym` in its own environment, drops the candidates that the walk's report names
as residuals, and repeats until a walk proves the step. The file's record lists each dropped
candidate with the walk that dropped it.
-/

open Lean Meta

namespace Air2Lean.InvGen

/-- A cell that a loop body reads or writes through a loop parameter: the word `*p` at parameter
`param`, or item `k` of the array at it (`item := some k`: `p` itself for `k = 0`, else
`Zig.ptrProject p (·.elem size k)`). -/
structure Loc where
  param : Nat
  item : Option Nat := none
  deriving Inhabited, BEq

/-- A symbolic value of one iteration, over the values at its start. -/
inductive Sym where
  /-- The local `f` at the start of the iteration. -/
  | local (f : Name)
  /-- The cell `l` at the start of the iteration. -/
  | cell (l : Loc)
  /-- The pointer to item `k` of the array at loop parameter `i`. -/
  | item (i k : Nat)
  /-- `k * a`: a cell's change over a whole inner loop (its summary), not a step of the body. -/
  | scale (k : Nat) (a : Sym)
  /-- Loop parameter `i`. -/
  | param (i : Nat)
  /-- A literal. -/
  | lit (n : Nat)
  /-- The length of the slice that is loop parameter `i`. -/
  | slen (i : Nat)
  /-- A sum that does not wrap (`Zig.add`: an overflow fails). -/
  | add (a b : Sym)
  /-- A difference that does not wrap (`Zig.sub`: an underflow fails). -/
  | sub (a b : Sym)
  /-- An unsigned widening (`Zig.intCast`). -/
  | widen (a : Sym)
  /-- An unsigned `<` (`a > b` is `b < a`). -/
  | lt (a b : Sym)
  /-- An unsigned `≤` (`a ≥ b` is `b ≤ a`). -/
  | le (a b : Sym)
  /-- `≠` of two words. -/
  | ne (a b : Sym)
  /-- A closed value: an exit constructor, `()`. -/
  | val (e : Expr)
  /-- Snapshot `k` of the locals (a `get`). -/
  | snap (k : Nat)
  /-- `a.isSome` of an optional pointer. -/
  | isSome (a : Sym)
  /-- `some a`. -/
  | some (a : Sym)
  /-- The payload of the optional pointer `a` (`Zig.optPayload`). -/
  | payload (a : Sym)
  /-- The pointer `a` moved by `k` bytes (`Zig.ptrProject a (·.add k)`). -/
  | addr (a : Sym) (k : Nat)
  /-- The value at offset `k` of the node that the optional pointer `c` points to, as the
  iteration read it (`Zig.load` through `c`'s payload). -/
  | nload (c : Sym) (k : Nat)
  /-- The field at offset `k` of the header struct that loop parameter `i` points to (`Ctx.headers`;
  the loop only reads it, so its value at the iteration's start is its entry value). -/
  | hfield (i k : Nat)
  /-- The length and the item pointer of the slice that is the header field `hfield i k`. -/
  | hlen (i k : Nat)
  | hptr (i k : Nat)
  /-- The pointer to item `idx` of the slice `hfield i k` (`ptr.elem size idx`). -/
  | sitem (i k : Nat) (idx : Sym)
  /-- Item `idx` of the slice `hfield i k` as the iteration read it, before any store to it. -/
  | sval (i k : Nat) (idx : Sym)
  /-- The pointer to item `idx` (of `sz` bytes) of the region at loop parameter `i`
  (`p.elem sz idx`: a many-item pointer that the body indexes by a value; the prefix family). -/
  | pitem (i sz : Nat) (idx : Sym)
  /-- Item `idx` of the region at loop parameter `i`, as the iteration read it. -/
  | pval (i : Nat) (idx : Sym)
  /-- Item `idx` of the array (a pure function's slice, `Array α`) that is loop parameter `i`, as
  `Zig.index` read it, and the array's size (`Zig.len`). -/
  | aval (i : Nat) (idx : Sym)
  | asize (i : Nat)
  /-- The value of the pure function `f` (a translated function of one parameter) at `a`
  (`Zig.call (f a)`), as a value of the iteration; a callee summary reads its body (`summarize`). -/
  | pcall (f : Name) (a : Sym)
  /-- A product that does not wrap (`Zig.mul`: an overflow fails). -/
  | mul (a b : Sym)
  /-- A value over the fields of a known constructor (in a callee summary, `Ctx.summary`): a term
  that is not a word operation, as `whnf` leaves it (a field `v`, a projection `v.w`). -/
  | ex (e : Expr)
  /-- `=` of two words. -/
  | eq (a b : Sym)
  /-- The wrapping difference `a -% b` (it never fails). -/
  | subWrap (a b : Sym)
  /-- An unsigned value cast to a signed word of `m` bits, wider than it (its value is kept). -/
  | toSigned (m : Nat) (a : Sym)
  /-- The smaller of two unsigned words (`@min`). -/
  | min (a b : Sym)
  /-- The item pointer of the slice that is loop parameter `i`. -/
  | sptr (i : Nat)
  /-- An exit with its payload. -/
  | ctor (c : Name) (a : Sym)
  /-- **Any other pure term** (`Ctx.terms`), over the values it names: the closed function `e` of
  these values, applied to each by `app` (`Zig.Float.mul i₁ i₂` is `app (app (fn (fun x y =>
  Zig.Float.mul x y)) v₁) v₂`). The reading knows nothing of it; the fold of a local states it as it
  is (`foldStep`). -/
  | fn (e : Expr)
  | app (f a : Sym)
  deriving Inhabited, BEq

/-- `s` as a base and a constant summand. -/
partial def Sym.split : Sym → Sym × Int
  | .add a (.lit n) | .add (.lit n) a => let (b, k) := a.split; (b, k + n)
  | .sub a (.lit n) => let (b, k) := a.split; (b, k - n)
  | s => (s, 0)

/-- The summands of `s` (the operands of its sums). -/
partial def Sym.summands : Sym → Array Sym
  | .add a b => a.summands ++ b.summands
  | s => #[s]

/-- The sums in `s` that contain the summand `leaf`: the partial sums of a value that adds terms to
`leaf`. -/
partial def Sym.partialSums (s leaf : Sym) : Array Sym :=
  match s with
  | .add a b =>
    (if s.summands.contains leaf then #[s] else #[]) ++ a.partialSums leaf ++ b.partialSums leaf
  | _ => #[]

/-- Whether `s` reads the start value of the local `f`. -/
partial def Sym.mentions (f : Name) : Sym → Bool
  | .local g => g == f
  | .add a b | .sub a b | .mul a b | .lt a b | .le a b | .ne a b | .eq a b | .subWrap a b
  | .min a b | .app a b => a.mentions f || b.mentions f
  | .toSigned _ a | .widen a | .isSome a | .some a | .payload a | .addr a _ | .nload a _ | .scale _ a
  | .sitem _ _ a | .sval _ _ a | .pitem _ _ a | .pval _ a | .aval _ a | .pcall _ a | .ctor _ a =>
    a.mentions f
  | _ => false

/-- The first term in `s` that the reading does not know (`Sym.fn`). -/
partial def Sym.unread? : Sym → Option Expr
  | .fn e => Option.some e
  | .add a b | .sub a b | .mul a b | .lt a b | .le a b | .ne a b | .eq a b | .subWrap a b
  | .min a b | .app a b => a.unread? <|> b.unread?
  | .toSigned _ a | .widen a | .isSome a | .some a | .payload a | .addr a _ | .nload a _ | .scale _ a
  | .sitem _ _ a | .sval _ _ a | .pitem _ _ a | .pval _ a | .aval _ a | .pcall _ a | .ctor _ a =>
    a.unread?
  | _ => none

/-- An access to an item of a header's slice (the item-move family): the slice `(i, k)`
(`Sym.hfield i k`), the item's index, its value type and alignment, and the value stored (none: a
load). -/
structure ItemOp where
  slice : Nat × Nat
  idx : Sym
  ty : Expr
  align : Nat
  store? : Option Sym := none
  deriving Inhabited

/-- A load of an item of a region that a loop parameter points to (the prefix family): the
parameter, the item size, the index, the item's value type and the alignment. -/
structure ScanOp where
  param : Nat
  size : Nat
  idx : Sym
  ty : Expr
  align : Nat
  deriving Inhabited

/-- One cell the body accesses: where it is, its value type, width and alignment, its current
value, and whether the path stored to it. -/
structure Cell where
  loc : Loc
  ty : Expr
  width : Nat
  align : Nat
  val : Sym
  stored : Bool := false
  deriving Inhabited

/-- A memory access through a node pointer: the field at offset `off` of the node that the
optional pointer `node` points to, with its value type and alignment, and the value stored to it
(none: a load). -/
structure NodeOp where
  node : Sym
  off : Nat
  ty : Expr
  align : Nat
  store? : Option Sym := none
  deriving Inhabited

/-- The node field that the pointer `p` addresses: the optional pointer whose payload it is
offset, and the offset. -/
def Sym.nodeLoc? : Sym → Option (Sym × Nat)
  | .payload c => Option.some (c, 0)
  | .addr (.payload c) k => Option.some (c, k)
  | _ => none

/-- `()`, the result of a step that returns nothing. -/
def unitV : Sym := .val (.const ``Unit.unit [])

/-- The state of one path through the body. -/
structure St where
  /-- The current value of each local, in field order. -/
  locals : Array Sym
  /-- The accessed cells, in order of first access. -/
  cells : Array Cell := #[]
  /-- The value of every `Zig.add` and `Zig.sub` the path ran: each one fails when it wraps, so
  the invariant must bound it, also when its result is not used. -/
  checked : Array Sym := #[]
  snaps : Array (Array Sym) := #[]
  /-- Whether the path took a step (`Zig.tick`). -/
  tick : Bool := false
  /-- The test the path passed, with its outcome. -/
  cond : Option (Sym × Bool) := none
  /-- The second test it passed: only a comparison has one (`cmpCand`, the side exit); every other
  family tests once per iteration. -/
  cond2 : Option (Sym × Bool) := none
  /-- The accesses through node pointers, in order (the list-walk family). -/
  nodeOps : Array NodeOp := #[]
  /-- Whether the path ran an inner loop that takes steps (`execInner`). -/
  innerSteps : Bool := false
  /-- The accesses to items of a header's slice, in order (the item-move family). -/
  itemOps : Array ItemOp := #[]
  /-- The loop parameters whose headers the path read (`Ctx.headers`). -/
  hdrs : Array Nat := #[]
  /-- The loads of items of regions at loop parameters, by a value index, in order (the prefix
  family). -/
  scans : Array ScanOp := #[]
  /-- The conditions the path asserted, with their outcomes: a test whose other branch fails
  (`throw`, an index check), and a `Zig.checkIndex` (the index below the length). The reading
  takes the path on which they hold; the walks of the step prove them from the invariant's facts
  (a failing branch is no path of the step, so the walk must refute it). -/
  guards : Array (Sym × Bool) := #[]
  /-- The path fails (a `throw`; in a callee summary, `Ctx.summary`). -/
  fails : Bool := false

/-- A path through the body and its result. -/
structure Path where
  st : St
  res : Sym

/-- What a field of a header struct points to, a slice's or an optional pointer's (`scripts/invgen.py`
`item_type`): the item's type in its function's table, its name, size and alignment, the alignment of the
pointer, and the offsets of the item's own fields that are an optional pointer to such an item. -/
structure Item where
  id : Nat
  name : String
  size : Nat
  align : Nat
  ptrAlign : Nat
  slice : Bool
  links : Array Nat
  deriving FromJson, Inhabited

/-- A header struct that a loop parameter points to (the first struct atom, S3): the translated
structure, the pointer's alignment, and each field at its offset of the compiler's layout, with
the field's name and value type in the translated structure (`headersOf`). The invariant owns it
as one cell `up (pts p align h)` at its entry value `h`. -/
structure Header where
  struct : Name
  /-- The struct's name in the source (`wrappers.Quota`). -/
  source : String
  align : Nat
  fields : Array (Nat × Name × Expr)
  /-- By offset, the item of each field that is a slice or an optional pointer. -/
  items : Array (Nat × Item) := #[]
  deriving Inhabited

/-- The loop under analysis. -/
structure Ctx where
  structName : Name
  fields : Array Name
  params : Array FVarId
  env : Std.HashMap FVarId Sym := {}
  /-- The loop parameters that the body indexes as arrays (`Zig.ptrProject p (·.elem size k)`),
  with their item size: every access through one is an item (`p` itself is item `0`). -/
  arrays : Array (Nat × Nat) := #[]
  /-- The loop parameters that point to a header struct (`headersOf`): every access through one
  is a field of it, read only. -/
  headers : Array (Nat × Header) := #[]
  /-- A callee summary (`summarize`): the run of a pure function at a known constructor, whose
  pure terms are reduced (`whnf`), whose calls are evaluated and whose `throw` fails the path. -/
  summary : Bool := false
  /-- Read a pure term that the reading does not know as it is (`Sym.fn`); else it is an error. -/
  terms : Bool := false

/-- `e` on one line. -/
def ppLine (e : Expr) : MetaM String :=
  return (← withOptions (pp.structureInstanceTypes.set · true) (ppExpr e)).pretty (width := 1000000)

/-- The precondition, the command and the postcondition of a triple of the full-state logic, `L.T P c Q` of a
logic `L : FLogic` (a variable of the statement) too. -/
def tripleParts? (concl : Expr) : Option (Expr × Expr × Expr) :=
  if concl.isAppOfArity `Zig.CTriple 5 || concl.isAppOfArity `Zig.FLogic.T 5 then
    some (concl.getArg! 2, concl.getArg! 3, concl.getArg! 4)
  else [`Zig.FTotalTriple, `Zig.FTriple, `Zig.FTTotalTriple, `Zig.FTTriple].findSome?
    fun k => if concl.isAppOfArity k 4 then some (concl.getArg! 1, concl.getArg! 2, concl.getArg! 3)
      else none

/-- The triple `concl` without its precondition, command and postcondition, as text. -/
def tripleHead (text : Expr → MetaM String) (concl : Expr) : MetaM String := do
  if concl.isAppOf `Zig.FLogic.T then return s!"({← text (concl.getArg! 0)}).T"
  return concl.getAppFn.constName!.toString

/-- The function call under the lifts between the monads. -/
partial def unlift (e : Expr) : Expr :=
  let e := e.consumeMData
  if [``liftM, ``MonadLiftT.monadLift, ``StateT.lift, `Zig.callM, `Zig.callMC, `Zig.callC, `Zig.callR, `Zig.callRC,
      `Zig.ConcM.liftMem].any e.isAppOf then unlift e.appArg! else e

/-- The values of an enumeration, a type with constant constructors only (a Zig enum), or `none`. -/
def enumeration? (ty : Expr) : MetaM (Option (Array Expr)) := do
  let .const n [] ← whnfR ty | return none
  let some (.inductInfo info) := (← getEnv).find? n | return none
  let ctors ← info.ctors.toArray.mapM fun c => getConstInfoCtor c
  return if ctors.isEmpty || ctors.any (·.numFields != 0) then none else some (ctors.map (mkConst ·.name))

/-- The function that the rule `rule` is about: the head of its triple's command, or the body of the loop
that the command runs (`(Zig.loop (B …) again).run s`). A definition of a
proposition, an assertion, a number or an item's specification (a node, a condition on a loop's parameters, a
list's sum `params → List V → Nat`, what is left to compute from a `switch`'s state `state → … → V` or from a structure's contents `… → List T → V`), or an
equation, an update of the ghost state or a load's rule, is about no function: it stands for itself, for the families that take it. A number of no list and of no state is refused:
no family takes it. -/
def contractOf (rule : Name) : MetaM Name := do
  let some info := (← getEnv).find? rule | throwError "no contract `{rule}`"
  unless info.levelParams.isEmpty do throwError "a contract `{rule}` with universe parameters"
  forallTelescope info.type fun xs concl => do
    if info.isDefinition then
      if let some k := xs[0]? then
        let ty ← inferType k
        if (← whnfR ty).isAppOfArity ``BitVec 1 || (← enumeration? ty).isSome then return rule
    if info.isDefinition && concl.isConstOf ``Nat then
      let sums ← xs.back?.mapM fun x => return (← inferType x).isAppOf ``List
      unless sums == some true do throwError "a contract `{rule}`: a number that is no sum of a list (`params → List V → Nat`)"
      return rule
    if info.isDefinition then
      if let some x := xs.back? then if (← inferType x).isAppOf ``List then return rule
    if info.isDefinition && (concl.isProp || concl.isConstOf `Zig.FAssn || concl.isAppOf `Zig.ItemSpec) then return rule
    if info.isTheorem && (concl.isAppOf ``Eq || concl.isAppOf `Zig.EUpd) then return rule
    -- (a step of a protocol: `Air2Lean/InvGenProtocol.lean` finds the calls that make it)
    -- (and the start of one: `Air2Lean/InvGenCountProtocol.lean`)
    if info.isTheorem && [`Zig.Conc.Proto.WP, `Zig.Conc.Proto.inv].any concl.isAppOf then return rule
    let some (_, cmd, _) := tripleParts? concl | throwError "a contract `{rule}` that is not a triple"
    -- (a pure function's call is lifted into the triple's monad)
    let cmd := unlift cmd
    if cmd.isAppOf ``StateT.run then
      if let some l := cmd.getAppArgs.find? (·.isAppOfArity `Zig.loop 7) then
        if let some body := (l.getArg! 5).getAppFn.constName? then return body
    let some f := cmd.getAppFn.constName? | throwError "a contract `{rule}` whose command is not a call"
    -- (a rule of a load is no call's contract: it says how the arrays that a loop reads are owned)
    return if f == `Zig.load then rule else f

/-- `rule` read as a **statement**, a definition `params → Prop` that says a triple (or what else `says` holds of):
`k params vars triple`, or `none` if it is none. It is no proof of the triple, so the families that call by a contract do
not use it (`Air2Lean/InvGenRetry.lean` does). -/
def withStatement {α : Type} (rule : Name) (k : Array Expr → Array Expr → Expr → MetaM α)
    (says : Expr → Bool := fun e => (tripleParts? e).isSome) : MetaM (Option α) := do
  let some (.defnInfo d) := (← getEnv).find? rule | return none
  lambdaTelescope d.value fun ps v => do
    unless (← inferType v).isProp do return none
    let mode ← getTransparency
    withReducible <| forallTelescopeReducing v fun qs concl => withTransparency mode do
      if says concl then some <$> k ps qs concl else return none

/-- `rule` is a statement (`withStatement`). -/
def isStatement (rule : Name) : MetaM Bool := return (← withStatement rule fun _ _ _ => pure ()).isSome

/-- The atoms of the assertion `e`: the operands of its separating conjunctions, with the
reducible definitions on the way unfolded (a node written as its layout's name). -/
partial def sepAtoms (e : Expr) : MetaM (Array Expr) := do
  let w ← whnfR e
  if w.isAppOfArity `Zig.FAssn.sep 2 then
    return (← sepAtoms (w.getArg! 0)) ++ (← sepAtoms (w.getArg! 1))
  -- An atom keeps the form the contract states it in (`I.fee φ`, not the projection it reduces
  -- to), unless it reduces to a cell.
  return #[if w.isAppOfArity `Zig.FAssn.up 1 then w else e]

/-- A natural-number literal (raw or `OfNat.ofNat`). -/
def natLit? (e : Expr) : Option Nat :=
  match e.consumeMData with
  | .lit (.natVal n) => some n
  | e => if e.isAppOfArity ``OfNat.ofNat 3 then
      match (e.getArg! 1).consumeMData with
      | .lit (.natVal n) => some n
      | _ => none
    else none

/-- The width `n` of `BitVec n`. -/
def bitVecWidth? (ty : Expr) : Option Nat :=
  if ty.isAppOfArity ``BitVec 1 then natLit? ty.appArg! else none

def paramIdx? (ctx : Ctx) (e : Expr) : Option Nat :=
  match e.consumeMData with
  | .fvar id => match ctx.env[id]? with
    | some (.param i) => some i
    | some _ => none
    | none => ctx.params.idxOf? id
  | _ => none

/-- `e` in a callee summary (`Ctx.summary`), with each of its variables that holds a term
(`Sym.ex`, `Sym.val`) replaced by that term. -/
def summaryExpr (ctx : Ctx) (e : Expr) : MetaM Expr := do
  let mut xs := #[]
  let mut vs := #[]
  for f in (collectFVars {} e).fvarIds do
    match ctx.env[f]? with
    | some (.ex t) | some (.val t) => xs := xs.push (Expr.fvar f); vs := vs.push t
    | some _ => throwError "a term of a callee summary over a value that is not a term: {e}"
    | none => pure ()
  return e.replaceFVars xs vs

/-- The outcome of the pure computation `r : Zig.Result α`, evaluated (`whnf`): `some (some v)`
for its value `v`, `some none` for a failure, none if it does not reduce to either. -/
def resultOf? (r : Expr) : MetaM (Option (Option Expr)) := do
  let w ← whnf r
  unless w.isAppOfArity ``Option.some 2 do return none
  let o ← whnf w.appArg!
  if o.isAppOfArity ``Except.ok 3 then return some (some o.appArg!)
  if o.isAppOfArity ``Except.error 3 then return some none
  return none

/-- The value of a pure term. -/
partial def evalPure (ctx : Ctx) (st : St) (e : Expr) : MetaM Sym := do
  let e := e.headBeta.consumeMData
  if let .fvar id := e then
    if let some v := ctx.env[id]? then return v
    if let some i := ctx.params.idxOf? id then return .param i
    throwError "a free variable outside the body: {e}"
  if let some n := natLit? e then
    -- A word literal is read as its value: one that wraps is outside the families.
    if e.isAppOfArity ``OfNat.ofNat 3 then
      if let some w := bitVecWidth? (e.getArg! 0) then
        unless n < 2 ^ w do throwError "a literal {n} that wraps in {w} bits"
    return .lit n
  -- An unsigned comparison, as `<` or `≤` (`>` and `≥` with the operands swapped).
  for (op, swap, mk) in [(`Zig.lt, false, Sym.lt), (`Zig.gt, true, Sym.lt),
      (`Zig.le, false, Sym.le), (`Zig.ge, true, Sym.le)] do
    if e.isAppOfArity op 4 then
      unless (e.getArg! 1).isConstOf ``Bool.false do throwError "a signed comparison: {e}"
      let a ← evalPure ctx st (e.getArg! 2)
      let b ← evalPure ctx st (e.getArg! 3)
      return if swap then mk b a else mk a b
  if e.isAppOfArity ``bne 4 then
    unless (bitVecWidth? (e.getArg! 0)).isSome do throwError "a `!=` of values that are not words: {e}"
    return .ne (← evalPure ctx st (e.getArg! 2)) (← evalPure ctx st (e.getArg! 3))
  if e.isAppOfArity ``BEq.beq 4 && (bitVecWidth? (e.getArg! 0)).isSome then
    return .eq (← evalPure ctx st (e.getArg! 2)) (← evalPure ctx st (e.getArg! 3))
  if e.isAppOfArity `Zig.subWrap 3 then
    return .subWrap (← evalPure ctx st (e.getArg! 1)) (← evalPure ctx st (e.getArg! 2))
  if e.isAppOfArity `Zig.min 4 && (e.getArg! 1).isConstOf ``Bool.false then
    return .min (← evalPure ctx st (e.getArg! 2)) (← evalPure ctx st (e.getArg! 3))
  -- a pointer as an optional one (its test, `Zig.optPtrIsSome`, is a command: `exec`)
  if e.isAppOfArity ``Option.some 2 && (e.getArg! 0).isConstOf `Zig.Ptr then
    return .some (← evalPure ctx st e.appArg!)
  -- The length of a slice, as a projection function or a primitive projection.
  let len? : Option Expr := match e with
    | .proj `Zig.Slice 1 x => some x
    | _ => if e.isAppOfArity `Zig.Slice.len 1 then some e.appArg! else none
  if let some x := len? then
    if let some i := paramIdx? ctx x then return .slen i
    let .hfield i k ← evalPure ctx st x
      | throwError "the length of a slice that is not a loop parameter or a header's field"
    return .hlen i k
  -- The item pointer of a header's slice, and the pointer to one of its items.
  let ptr? : Option Expr := match e with
    | .proj `Zig.Slice 0 x => some x
    | _ => if e.isAppOfArity `Zig.Slice.ptr 1 then some e.appArg! else none
  if let some x := ptr? then
    if let some i := paramIdx? ctx x then return .sptr i
    let .hfield i k ← evalPure ctx st x | throwError "the item pointer of a slice that is not a header's field"
    return .hptr i k
  if e.isAppOfArity `Zig.Ptr.elem 3 then
    match ← evalPure ctx st (e.getArg! 0) with
    | .hptr i k => return .sitem i k (← evalPure ctx st (e.getArg! 2))
    -- an item of a region at a loop parameter that is not a header (a many-item pointer), or of
    -- a slice that is a loop parameter
    | .param i | .sptr i =>
      if ctx.headers.any (·.1 == i) then throwError "an item pointer into a header"
      let some sz := natLit? (e.getArg! 1) | throwError "an item pointer with an unknown item size"
      return .pitem i sz (← evalPure ctx st (e.getArg! 2))
    | _ => throwError "an item pointer into a value that is not a header's slice or a parameter"
  -- A field of the locals, as a projection function or a primitive projection.
  let field? : Option (Nat × Expr) := match e with
    | .proj s i x => if s == ctx.structName then some (i, x) else none
    | _ => match e.getAppFn.constName? with
      | some (.str pre f) =>
        if pre == ctx.structName && e.getAppNumArgs == 1 then
          (ctx.fields.idxOf? (Name.mkSimple f)).map (·, e.appArg!)
        else none
      | _ => none
  if let some (i, x) := field? then
    match ← evalPure ctx st x with
    | .snap k => return st.snaps[k]![i]!
    | _ => throwError "a projection of a value that is not the locals: {e}"
  -- the size of an array parameter (a pure function's slice)
  if e.isAppOfArity `Zig.len 2 then
    if let some i := paramIdx? ctx e.appArg! then return .asize i
  if !e.hasFVar && !e.hasLooseBVars then return .val e
  -- an exit with its payload, or a value `some v`
  if let some c := e.getAppFn.constName? then
    if let some (.ctorInfo ci) := (← getEnv).find? c then
      if ci.numFields == 1 && e.getAppNumArgs == ci.numParams + 1 then
        return .ctor c (← evalPure ctx st e.appArg!)
  if ctx.summary then
    -- a term over the known constructor's fields: reduced, closed (a tag) or not (a field)
    let e' ← summaryExpr ctx e
    let w ← whnf e'
    return if w.hasFVar then .ex e'.headBeta else .val w
  if ctx.terms && !e.hasLooseBVars then
    -- a term over the values of its variables
    let ids := (collectFVars {} e).fvarIds
    let vs? := ids.mapM fun id => ctx.env[id]? <|> (ctx.params.idxOf? id).map .param
    if let some vs := vs? then
      unless vs.any (· matches .snap _) do
        return vs.foldl .app (.fn (← mkLambdaFVars (ids.map .fvar) e))
  throwError "an unsupported term: {e}"

/-- Access the cell `l` with value type `ty` and alignment `align` (the same at every access; a new
cell holds its entry value): its index in `st.cells`. -/
def St.access (st : St) (l : Loc) (ty : Expr) (align : Nat) : MetaM (St × Nat) := do
  match st.cells.findIdx? (·.loc == l) with
  | some k =>
    let c := st.cells[k]!
    unless c.ty == ty && c.align == align do throwError "a cell accessed at two types or alignments"
    return (st, k)
  | none =>
    let some width := bitVecWidth? ty | throwError "a cell that is not an unsigned word: {ty}"
    return ({ st with cells := st.cells.push { loc := l, ty, width, align, val := .cell l } },
      st.cells.size)

/-- The item size and the index of a projection `(·.elem size k)` with literal `size` and `k`. -/
def elemProj? (f : Expr) : Option (Nat × Nat) :=
  match f.consumeMData with
  | .lam _ _ b _ =>
    if b.isAppOfArity `Zig.Ptr.elem 3 && (b.getArg! 0).consumeMData == .bvar 0 then
      match natLit? (b.getArg! 1), natLit? (b.getArg! 2) with
      | some sz, some k => some (sz, k)
      | _, _ => none
    else none
  | _ => none

/-- The cell that the pointer `p` addresses: a loop parameter (item `0` of an array parameter) or
an item of an array parameter (`Sym.item`). -/
def locOf? (ctx : Ctx) (st : St) (p : Expr) : MetaM (Option Loc) := do
  if let some i := paramIdx? ctx p then
    return some { param := i, item := if ctx.arrays.any (·.1 == i) then some 0 else none }
  match ← (try some <$> evalPure ctx st p catch _ => pure none) with
  | some (.item i k) => return some { param := i, item := some k }
  | _ => return none

/-- The relation `x R b` under which a counted loop repeats, `x` the counter. -/
inductive Rel where
  | lt | le | gt | ge | ne
  deriving BEq

/-- `R` as Zig writes it. -/
def Rel.text : Rel → String
  | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">=" | .ne => "!="

/-- `¬ x R b` as `x R' b`; none for `!=` (its negation is a `==`). -/
def Rel.neg? : Rel → Option Rel
  | .lt => some .ge | .le => some .gt | .gt => some .le | .ge => some .lt | .ne => none

/-- The test `c` with the outcome `o` as `x R b`, for the counter `x`: `none` if `c` is not a
comparison of `x` with something else, or the outcome is a `==`. -/
def relOf (x : Name) (c : Sym) (o : Bool) : Option (Rel × Sym) := do
  -- `a R b` with the counter on either side (`R'` the relation with the sides swapped).
  let side (r r' : Rel) (a b : Sym) : Option (Rel × Sym) :=
    if a == .local x then some (r, b) else if b == .local x then some (r', a) else none
  let (r, b) ← match c with
    | .lt a b => side .lt .gt a b
    | .le a b => side .le .ge a b
    | .ne a b => side .ne .ne a b
    | _ => none
  if o then pure (r, b) else return (← r.neg?, b)

/-- The exits' labels: the constructors that the exiting paths return (`none`: an exit with a
payload). -/
def exitLabels (exits : Array Path) : Option (Array Name) :=
  exits.foldl (init := some #[]) fun ls? p => do
    let l ← match p.res with | .val e => e.constName? | _ => none
    let ls ← ls?
    return if ls.contains l then ls else ls.push l

/-- What an iteration of a counted loop adds to a cell it writes: the constant `k` and the values
`terms`, each over the counter's value at the iteration's start, the loop's parameters, the locals
the body does not write and the cells it only reads. -/
structure Inc where
  k : Nat := 0
  terms : Array Sym := #[]
  deriving Inhabited

/-- `s` is built by sums, differences, widenings and summaries from the leaves that `ok` accepts. -/
partial def Sym.over (ok : Sym → Bool) : Sym → Bool
  | .add a b | .sub a b => a.over ok && b.over ok
  | .widen a | .scale _ a => a.over ok
  | s => ok s

/-- An item move (the item-move family, S2e): each iteration copies item `x` of a header's slice
to item `x - d` (`x` the counter, going up), so the items `x₀ … x - 1` move down by `d`. -/
structure Move where
  /-- The slice: the header field `hfield i k`. -/
  slice : Nat × Nat
  d : Nat
  /-- The items' value type and alignment. -/
  ty : Expr
  align : Nat
  deriving Inhabited

/-- A recognized counted loop. -/
structure Counted where
  /-- The counter, a local. -/
  counter : Name
  /-- The test under which the loop repeats: `counter R bound`. -/
  rel : Rel
  /-- The bound: another local, a loop parameter, a literal, the length of a slice parameter or a
  cell the body only reads. -/
  bound : Sym
  /-- The counter goes down by 1 (else up by 1). -/
  down : Bool
  /-- The cells the body accesses, in order, with their increments (none for a cell it only
  reads). -/
  cells : Array (Cell × Inc)
  /-- The locals that the body writes but whose values at an iteration's start no path reads (an
  inner loop's counter, set before the inner loop runs): the invariant says nothing about them. -/
  scratch : Array Name
  /-- The exits' labels: the constructors of the exit type that an exiting iteration returns
  (`none`: an exit that returns a constructor with a payload). -/
  exits : Option (Array Name)
  plain : Bool
  /-- A path runs an inner loop that takes steps: a body run takes more than one step. -/
  innerSteps : Bool := false
  /-- The item move of the repeating path, if it moves items (the item-move family). -/
  move? : Option Move := none
  /-- The accumulators: each a local that an iteration adds its increment to (`a + t`, `t` over
  the counter, the parameters and an item at the counter), and the locals that an iteration
  steps by a pure function of one parameter (`a := f a`). -/
  accs : Array (Name × Sym) := #[]
  steps : Array (Name × Name) := #[]
  /-- The folded locals: each with its new value, a term of the local itself, the counter and values
  the body does not write (`foldStep`). -/
  folds : Array (Name × Sym) := #[]

/-- What an iteration does to a local besides the counter. -/
inductive Change where
  /-- It goes up by a value: `a + t`. -/
  | sum (t : Sym)
  /-- It is stepped by a pure function: `f a`. -/
  | step (f : Name)
  /-- It takes the value of a term over itself: `a * k`, `add a (mul x y)`. -/
  | fold

/-- How the iteration changes the local `f` to `v` (`Change`), if in one of these ways. -/
def changeOf (v : Sym) (f : Name) : Option Change := match v with
  | .add (.local g) t | .add t (.local g) => if g == f && !t.mentions f then some (.sum t) else none
  | .pcall h (.local g) => if g == f then some (.step h) else none
  | .app .. | .subWrap .. | .min .. => if v.mentions f then some .fold else none
  | _ => none

/-- `R` includes the bound: the counter passes it by one before the loop exits. -/
def Counted.incl (c : Counted) : Bool := c.rel == .le || c.rel == .ge

/-- The one repeating path of an iteration and its exiting paths (each family's first test). -/
def splitPaths (again : Expr → MetaM Bool) (paths : Array Path) : MetaM (Path × Array Path) := do
  let mut cont := #[]
  let mut exits := #[]
  for p in paths do
    match p.res with
    | .val e => if ← again e then cont := cont.push p else exits := exits.push p
    -- (an exit with a payload does not repeat: the `again` test names one constructor without one)
    | .ctor .. => exits := exits.push p
    | _ => throwError "an iteration whose exit is not a constructor"
  let #[c] := cont | throwError "{cont.size} repeating paths, not one"
  if exits.isEmpty then throwError "no exit"
  return (c, exits)

/-- Classify the paths of one iteration as a counted loop, or say why not. -/
def counted (ctx : Ctx) (again : Expr → MetaM Bool) (paths : Array Path) : MetaM Counted := do
  let (c, exits) ← splitPaths again paths
  -- A local that a path reads: its start value occurs in a value of the path (not counting the
  -- local itself left unchanged).
  let reads (f : Name) : Bool := paths.any fun p =>
    (p.st.locals.zip ctx.fields).any (fun (v, g) => v.mentions f && !(g == f && v == .local f)) ||
      p.st.cells.any (·.val.mentions f) || p.st.checked.any (·.mentions f) ||
      p.st.cond.any (·.1.mentions f) || p.res.mentions f ||
      p.st.itemOps.any (fun o => o.idx.mentions f || o.store?.any (·.mentions f)) ||
      p.st.guards.any (·.1.mentions f)
  let changed := (c.st.locals.zip ctx.fields).filter fun (v, f) => v != .local f
  let scratch := (changed.filter fun (_, f) => !reads f).map (·.2)
  -- The counter: the one local the iteration changes and reads, by 1 up or down. Besides it, a
  -- local may be an accumulator (it goes up by a value, `a + t`) or stepped by a pure function
  -- (`f a`), which the counter's distance determines (`Counted.accs`, `Counted.steps`), or folded
  -- (`Counted.folds`).
  let read := changed.filter fun (_, f) => !scratch.contains f
  let tested (v : Sym) (f : Name) : Bool :=
    let (b, k) := v.split
    b == .local f && k.natAbs == 1 && c.st.cond.any (·.1.mentions f)
  let counters := match read.filter (fun (v, f) => tested v f) with
    | #[cx] => if read.size > 1 && read.all (fun (v, f) => f == cx.2 || (changeOf v f).isSome) then #[cx] else read
    | _ => read
  let #[(v, x)] := counters | throwError "the body writes {counters.size} locals that it reads, not one counter"
  let others := read.filter (·.2 != x)
  let accs := others.filterMap fun (v, f) => match changeOf v f with | some (.sum t) => some (f, t) | _ => none
  let steps := others.filterMap fun (v, f) => match changeOf v f with | some (.step g) => some (f, g) | _ => none
  let folds := others.filterMap fun (v, f) => match changeOf v f with | some .fold => some (f, v) | _ => none
  let (base, step) := v.split
  unless base == .local x && step.natAbs == 1 do throwError "the counter `{x}` does not step by 1"
  let down := step == -1
  let some (cnd, o) := c.st.cond | throwError "the repeating path is not guarded by a test"
  let some (rel, b) := relOf x cnd o | throwError "the repeating path is not guarded by a test of `{x}`"
  unless (if down then rel != .lt && rel != .le else rel != .gt && rel != .ge) do
    throwError "the counter `{x}` steps away from its bound (`{x} {rel.text} …`)"
  let unchanged (f : Name) : Bool :=
    (c.st.locals.zip ctx.fields).any fun (v, g) => g == f && v == .local f
  let readOnly (l : Loc) : Bool := c.st.cells.any fun cell => cell.loc == l && !cell.stored
  -- what a cell may go up by besides a constant: values over the counter, the parameters, the
  -- locals the body does not write and the cells it only reads
  let leafOk (s : Sym) : Bool := match s with
    | .local f => f == x || unchanged f
    | .param _ | .slen _ | .lit _ => true
    | .cell l => readOnly l
    | _ => false
  let mut cells := #[]
  for cell in c.st.cells do
    if !cell.stored then cells := cells.push (cell, {}); continue
    let leaves := cell.val.summands
    unless (leaves.filter (· == .cell cell.loc)).size == 1 do
      throwError "a cell that does not go up from its value (the body overwrites it)"
    let mut inc : Inc := {}
    for t in leaves do
      if t == .cell cell.loc then continue
      if let .lit n := t then inc := { inc with k := inc.k + n }; continue
      unless t.over leafOk do throwError "a cell that goes up by a value of something the body writes"
      inc := { inc with terms := inc.terms.push t }
    if down && !inc.terms.isEmpty then
      throwError "a cell that goes up by a value that is not a constant, in a loop that counts down"
    cells := cells.push (cell, inc)
  match b with
  | .local y =>
    if y == x then throwError "a bound that is the counter"
    unless unchanged y do throwError "a bound in a local the body writes"
  -- (a header's field: the families only read headers)
  | .param _ | .lit _ | .slen _ | .asize _ | .hfield .. => pure ()
  | .cell l => unless readOnly l do throwError "a bound in a cell the body writes"
  | _ => throwError "a bound that is not a local, a parameter, a literal, a slice length, a cell or a header's field"
  -- The item move (S2e): the repeating path loads item `x` of a header's slice and stores it to
  -- item `x - d`, `d ≥ 1`, in a loop that counts up, and accesses no other item.
  let move? ← match c.st.itemOps.toList with
    | [] => pure none
    | [ld, sto] =>
      let (b, k) := sto.idx.split
      unless ld.store?.isNone && ld.slice == sto.slice && ld.idx == .local x &&
          sto.store? == some (.sval ld.slice.1 ld.slice.2 (.local x)) && ld.ty == sto.ty &&
          ld.align == sto.align && b == .local x && k < 0 do
        throwError "item accesses outside the item-move family (item `{x}` stored to item `{x} - d`)"
      if down then throwError "an item move in a loop that counts down"
      pure (some { slice := ld.slice, d := k.natAbs, ty := ld.ty, align := ld.align : Move })
    | _ => throwError "item accesses outside the item-move family (one load and one store)"
  for p in exits do
    unless p.st.cond == some (cnd, !o) do throwError "an exit guarded by another test"
    unless p.st.checked.isEmpty && p.st.itemOps.isEmpty &&
        (p.st.locals.zip ctx.fields).all (fun (v, f) => v == .local f) do
      throwError "an exit that adds, subtracts, accesses an item or changes a local"
    for cell in p.st.cells do
      unless !cell.stored && cells.any (fun (k, _) => k.loc == cell.loc && k.ty == cell.ty && k.align == cell.align) do
        throwError "an exit that writes memory or reads a cell the repeating path does not"
  -- Every add and subtraction of the repeating path is a step of the counter, the index `x - d`
  -- of an item move (above `d ≤ x₀ ≤ x`) or a partial sum of a cell's new value, so the counter's
  -- bounds and the no-overflow facts cover it.
  for a in c.st.checked do
    let (base, k) := a.split
    unless (base == .local x && (k == 0 || k == step || move?.any (fun m : Move => k == -(m.d : Int)))) ||
        cells.any (fun (cell, _) => cell.stored && (cell.val.partialSums (.cell cell.loc)).contains a) ||
        accs.any (fun (f, t) => a == .add (.local f) t || a == .add t (.local f)) do
      throwError "an add or subtraction that the counter's and the cells' bounds do not cover"
  -- (an exit with a payload has no label: the post then states only that it exits)
  return { counter := x, rel, bound := b, down, cells, scratch, exits := exitLabels exits,
           plain := paths.any (·.st.tick), innerSteps := paths.any (·.st.innerSteps), move?, accs, steps,
           folds }

/-- A definition's value with its leading instance binders named (`inst0`, by position): the
generated definitions take them as explicit parameters. -/
partial def nameInsts (i : Nat) : Expr → Expr
  | .lam n ty b bi =>
    .lam (if bi.isInstImplicit then Name.mkSimple s!"inst{i}" else n) ty (nameInsts (i + 1) b) bi
  | e => e

/-- The loop parameters (`params`) that the body `code` indexes as arrays, with their item size
(`Zig.ptrProject p (·.elem size k)`). -/
def arraysOf (params : Array Expr) (code : Expr) : MetaM (Array (Nat × Nat)) := do
  let out ← IO.mkRef (#[] : Array (Nat × Nat))
  code.forEachWhere (·.isAppOfArity `Zig.ptrProject 2) fun e => do
    let some i := params.idxOf? (e.getArg! 0).consumeMData | return
    let some (sz, _) := elemProj? (e.getArg! 1) | return
    let arrs ← out.get
    if arrs.any (fun (j, s) => j == i && s != sz) then throwError "an array indexed at two item sizes"
    unless arrs.contains (i, sz) do out.set (arrs.push (i, sz))
  out.get

/-- `s` with each leaf (a value that is not a sum, difference, widening or summary) replaced by
`leaf`. -/
partial def Sym.substM (leaf : Sym → MetaM Sym) : Sym → MetaM Sym
  | .add a b => return .add (← a.substM leaf) (← b.substM leaf)
  | .sub a b => return .sub (← a.substM leaf) (← b.substM leaf)
  | .widen a => return .widen (← a.substM leaf)
  | .scale k a => return .scale k (← a.substM leaf)
  | s => leaf s

/-- `d` times `k`. -/
def scaleBy (k : Nat) (d : Sym) : Sym := if k == 1 then d else .scale k d

/-- `a - b`, `a` itself for `b = 0`. -/
def subSym (a b : Sym) : Sym := if b == .lit 0 then a else .sub a b

mutual

/-- The paths of the monadic term `e` from `st`. -/
partial def exec (ctx : Ctx) (st : St) (e : Expr) : MetaM (Array Path) := do
  let e := e.headBeta.consumeMData
  let args := e.getAppArgs
  match e.getAppFn.constName? with
  | some ``Bind.bind =>
    if args.size != 6 then throwError "a partial bind: {e}"
    let mut out := #[]
    for p in ← exec ctx st args[4]! do
      -- (a failed path does not go on)
      out := out ++ (← if p.st.fails then pure #[p] else apply ctx p.st args[5]! p.res)
    return out
  | some ``Pure.pure =>
    if args.size != 4 then throwError "a partial pure: {e}"
    return #[{ st, res := ← evalPure ctx st args[3]! }]
  | some ``MonadState.get =>
    unless args.size == 3 && args[0]!.isConstOf ctx.structName do throwError "a get of another state: {e}"
    return #[{ st := { st with snaps := st.snaps.push st.locals }, res := .snap st.snaps.size }]
  | some ``modify =>
    unless args.size == 4 && args[0]!.isConstOf ctx.structName do throwError "a modify of another state: {e}"
    let st' := { st with snaps := st.snaps.push st.locals }
    let k := st.snaps.size
    let new ← withLocalDeclD `s (.const ctx.structName []) fun x => do
      let body := (mkApp args[3]! x).headBeta.consumeMData
      let ctx' := { ctx with env := ctx.env.insert x.fvarId! (.snap k) }
      unless body.isAppOfArity (ctx.structName ++ `mk) ctx.fields.size do
        throwError "a modify that does not rebuild the locals: {body}"
      body.getAppArgs.mapM (evalPure ctx' st')
    return #[{ st := { st' with locals := new }, res := unitV }]
  | some n@`Zig.callR | some n@`Zig.callRC =>
    -- the null test of an optional pointer: its answer is `isSome`, or the step fails (an `undefined`
    -- pointer), which the walk refutes
    let r := (args.back?.getD default).consumeMData
    unless r.isAppOfArity `Zig.optPtrIsSome 1 do throwError "an unsupported command {n}"
    return #[{ st, res := .isSome (← evalPure ctx st r.appArg!) }]
  | some n@`Zig.callM | some n@`Zig.callMC | some n@`Zig.callSharedC | some n@`Zig.callC =>
    -- (`callM r : MM σ α`, `callMC r` and `callSharedC r : CM Tgt σ α` lift the memory command `r`,
    -- `callC r` the concurrent function `r`)
    let callee := (args.back?.getD default).consumeMData
    unless args.size == (if n == `Zig.callM then 3 else 4) do throwError "a partial lift: {e}"
    -- the guard of an index check `Zig.checkIndex len i`: the index below the length
    let idxGuard (chk : Expr) : MetaM Sym := do
      return Sym.lt (← evalPure ctx st (chk.getArg! 2)) (← evalPure ctx st (chk.getArg! 1))
    -- an index check before an access (`Zig.checkIndex len i >>= fun _ => c`): the index below
    -- the length is a guard, and the lifted access `c` follows
    if callee.isAppOfArity ``Bind.bind 6 && (callee.getArg! 4).isAppOfArity `Zig.checkIndex 3 then
      let chk := callee.getArg! 4
      let g ← idxGuard chk
      let .lam _ _ c _ := (callee.getArg! 5).consumeMData
        | throwError "an index check whose access is not a function: {callee}"
      if c.hasLooseBVars then throwError "an access that reads the result of its index check"
      return ← exec ctx { st with guards := st.guards.push (g, true) } (mkAppN e.getAppFn (args.pop.push c))
    -- an index check lifted on its own (`Zig.callM (Zig.checkIndex len i) >>= fun _ => c`, the
    -- access the next command): the same guard, and the check's unit
    if callee.isAppOfArity `Zig.checkIndex 3 then
      let g ← idxGuard callee
      return #[{ st := { st with guards := st.guards.push (g, true) }, res := unitV }]
    -- a load of a header's field or of an item of its slice, as a memory command
    if n == `Zig.callM && callee.isAppOfArity `Zig.load 4 then
      return #[← execLift ctx st callee]
    if callee.isAppOfArity `Zig.ptrProject 2 then
      let base ← evalPure ctx st (callee.getArg! 0)
      -- a field of a header (`(·.add k)`), an item of a header's slice (`(·.elem size i)`)
      let lamBody? : Option Expr := match (callee.getArg! 1).consumeMData with
        | .lam _ _ b _ => some b
        | _ => none
      if let .param i := base then
        if ctx.headers.any (·.1 == i) then
          let some k := lamBody?.bind fun b =>
              if b.isAppOfArity `Zig.Ptr.add 2 && (b.getArg! 0).consumeMData == .bvar 0 then natLit? (b.getArg! 1)
              else none
            | throwError "a pointer projection of a header that is not by a constant offset: {callee}"
          return #[{ st, res := .addr base k }]
      if let .hptr i k := base then
        let some b := lamBody? | throwError "an item projection that is not a function: {callee}"
        unless b.isAppOfArity `Zig.Ptr.elem 3 && (b.getArg! 0).consumeMData == .bvar 0 &&
            (natLit? (b.getArg! 1)).isSome && !(b.getArg! 2).hasLooseBVars do
          throwError "an item projection of a header's slice that is not `(·.elem size i)`: {callee}"
        return #[{ st, res := .sitem i k (← evalPure ctx st (b.getArg! 2)) }]
      -- an item of an array parameter (`(·.elem size k)`, `k` a literal)
      if let .param i := base then
        let some (sz, k) := elemProj? (callee.getArg! 1)
          | throwError "a pointer projection of a parameter that is not an item at a literal index"
        unless ctx.arrays.contains (i, sz) do
          throwError "an item of a parameter that the body does not index directly (`arraysOf`)"
        return #[{ st, res := .item i k }]
      -- else a field of a node (`(·.add k)` of an optional pointer's payload)
      let .payload _ := base | throwError "a pointer projection of a value that is not a parameter or a node"
      let k? : Option Nat := match (callee.getArg! 1).consumeMData with
        | .lam _ _ b _ =>
          if b.isAppOfArity `Zig.Ptr.add 2 && (b.getArg! 0).consumeMData == .bvar 0 then
            natLit? (b.getArg! 1) else none
        | _ => none
      let some k := k? | throwError "a pointer projection that is not by a constant: {callee}"
      return #[{ st, res := .addr base k }]
    unless callee.isConstOf `Zig.tick do throwError "a call: {e}"
    return #[{ st := { st with tick := true }, res := unitV }]
  | some ``ite =>
    unless args.size == 5 && args[1]!.isAppOfArity ``Eq 3 && args[1]!.appArg!.isConstOf ``Bool.true do
      throwError "a condition that is not a Bool test: {e}"
    -- A test with a failing branch (`throw`: a bounds check) is a guard, not the iteration's
    -- test: the path goes on in the other branch.
    let fails (b : Expr) : Bool := match b.consumeMData.getAppFn.constName? with
      | some n => n == ``MonadExcept.throw || n == ``MonadExceptOf.throw || n == ``throwThe
      | none => false
    if fails args[3]! != fails args[4]! then
      let c ← evalPure ctx st (args[1]!.getArg! 1)
      let ok : Bool := fails args[4]!
      return ← exec ctx { st with guards := st.guards.push (c, ok) } (cond ok args[3]! args[4]!)
    -- A family tests once per iteration, or twice (a comparison: the bound and the items). A third
    -- test on a path is outside them (and stopping here keeps the paths from doubling at every
    -- test).
    if st.cond2.isSome then throwError "a third test in one iteration"
    let c ← evalPure ctx st (args[1]!.getArg! 1)
    let test (o : Bool) : St :=
      if st.cond.isSome then { st with cond2 := some (c, o) } else { st with cond := some (c, o) }
    return (← exec ctx (test true) args[3]!) ++ (← exec ctx (test false) args[4]!)
  | some `Zig.call =>
    -- (`call r : M σ α` lifts the pure computation `r` into a pure function's body)
    unless args.size == 3 do throwError "a partial call: {e}"
    let r := args[2]!.headBeta.consumeMData
    -- an item of an array parameter: the index below its size is a guard (`Zig.index` fails past it)
    if r.isAppOfArity `Zig.index 3 then
      let some i := paramIdx? ctx (r.getArg! 1) | throwError "an item of an array that is not a loop parameter"
      let idx ← evalPure ctx st (r.getArg! 2)
      return #[{ st := { st with guards := st.guards.push (.lt idx (.asize i), true) }, res := .aval i idx }]
    -- in a callee summary, a call at known values is reduced to its value or its failure
    if ctx.summary then
      match ← resultOf? (← summaryExpr ctx r) with
      | some (some v) => return #[{ st, res := if v.hasFVar then .ex v else .val v }]
      | some none => return #[{ st := { st with fails := true }, res := unitV }]
      | none => throwError "a call of a callee summary whose result is not known: {r}"
    -- a translated pure function of one parameter (its value is the family's to read)
    let some f := r.getAppFn.constName? | throwError "a call of a value that is not a function: {r}"
    unless r.getAppNumArgs == 1 do throwError "a call of `{f}` with {r.getAppNumArgs} arguments, not one"
    return #[{ st, res := .pcall f (← evalPure ctx st r.appArg!) }]
  | some n =>
    if (n == ``liftM || n == ``MonadLiftT.monadLift) && args.size == 5 then
      return #[← execLift ctx st args[4]!]
    if n == `Zig.loop then
      unless args.size == 7 do throwError "a partial nested loop: {e}"
      return #[← execInner ctx st args[5]! args[6]!]
    if ctx.summary then
      -- a `throw`: the path fails
      if n == ``MonadExcept.throw || n == ``MonadExceptOf.throw || n == ``throwThe then
        return #[{ st := { st with fails := true }, res := unitV }]
      -- a pure function's body run from its default locals (`(B : M σ ε).run' default`): its paths,
      -- each with its exit
      if n == ``StateT.run' && args.size == 6 then
        let some σ := args[0]!.constName? | throwError "a body whose locals are not a structure"
        unless isStructure (← getEnv) σ do throwError "a body whose locals are not a structure"
        let fields := getStructureFields (← getEnv) σ
        let locals := fields.map fun f => Sym.val (mkApp (mkConst (σ ++ f)) args[5]!)
        let paths ← exec { ctx with structName := σ, fields } { locals } args[4]!
        return paths.map fun p => { st := { st with fails := p.st.fails }, res := p.res }
    -- a `match` on an exit with a payload: the exit's constructor, its payload a new local
    if let some x := e.getAppArgs.findSome? fun a => match a.consumeMData with
        | .fvar id => if ctx.env[id]? matches some (.ctor ..) then some id else none
        | _ => none then
      let some (Sym.ctor c v) := ctx.env[x]? | throwError "an exit"
      let xty ← whnf (← x.getType)
      let some (.ctorInfo ci) := (← getEnv).find? c | throwError "an exit constructor {c}"
      let C := mkAppN (mkConst c xty.getAppFn.constLevels!) xty.getAppArgs
      let vty := (← whnf (← inferType C)).bindingDomain!
      unless ci.numFields == 1 do throwError "an exit constructor {c} with {ci.numFields} fields"
      return ← withLocalDeclD `v vty fun y =>
        exec { ctx with env := ctx.env.insert y.fvarId! v } st (e.replaceFVar (.fvar x) (mkApp C y))
    match ← reduceMatcher? e with
    | .reduced e' => exec ctx st e'
    | .stuck e' => throwError "a match on an unknown value: {e'}"
    | .partialApp => throwError "a partial match: {n}"
    | .notMatcher => throwError "an unsupported command {n}"
  | none => throwError "an unsupported command: {e}"

/-- One lifted memory or arithmetic step. -/
partial def execLift (ctx : Ctx) (st : St) (x : Expr) : MetaM Path := do
  let x := x.headBeta.consumeMData
  let args := x.getAppArgs
  -- (a field of a node: through an optional pointer's payload, `Sym.nodeLoc?`)
  let nodeLoc? (p : Expr) : MetaM (Option (Sym × Nat)) := do
    if (paramIdx? ctx p).isSome then return none
    try return (← evalPure ctx st p).nodeLoc? catch _ => return none
  -- (a header's field `(i, k)` or an item of a header's slice: what the pointer `p` addresses)
  let headerLoc? (p : Expr) : MetaM (Option (Sym)) := do
    let s ← try evalPure ctx st p catch _ => return none
    match s with
    | .param i => return if ctx.headers.any (·.1 == i) then some (.hfield i 0) else none
    | .addr (.param i) k => return if ctx.headers.any (·.1 == i) then some (.hfield i k) else none
    | .sitem .. => return some s
    | _ => return none
  if x.isAppOfArity `Zig.load 4 then
    let some al := natLit? args[2]! | throwError "a load with an unknown alignment"
    match ← headerLoc? args[3]! with
    | some (.hfield i k) =>
      -- a field of the header's layout, at its value type
      let some (_, h) := ctx.headers.find? (·.1 == i) | throwError "a header"
      let some (_, f, ty) := h.fields.find? (·.1 == k)
        | throwError "a load at offset {k} of a header `{h.struct}`, which has no field there"
      unless ← isDefEq ty args[0]! do
        throwError "a load of the field `{f}` of a header `{h.struct}` at another type: {args[0]!}"
      return { st := { st with hdrs := if st.hdrs.contains i then st.hdrs else st.hdrs.push i },
               res := .hfield i k }
    | some (.sitem i k idx) =>
      -- the value the path stored there last, else the item at the iteration's start
      let last := st.itemOps.findSomeRev? fun o =>
        if o.slice == (i, k) && o.idx == idx then o.store? else none
      let op := { slice := (i, k), idx, ty := args[0]!, align := al }
      return { st := { st with itemOps := st.itemOps.push op }, res := last.getD (.sval i k idx) }
    | _ => pure ()
    -- an item of a region at a loop parameter, by a value index (the prefix family; the family
    -- only reads them)
    if let some (.pitem i sz idx) ← (try some <$> evalPure ctx st args[3]! catch _ => pure none) then
      let op := { param := i, size := sz, idx, ty := args[0]!, align := al }
      return { st := { st with scans := st.scans.push op }, res := .pval i idx }
    if let some (c, off) ← nodeLoc? args[3]! then
      -- the value the path stored there last, else the field's value at the iteration's start
      let last := st.nodeOps.findSomeRev? fun o =>
        if o.node == c && o.off == off then o.store? else none
      let op := { node := c, off, ty := args[0]!, align := al }
      return { st := { st with nodeOps := st.nodeOps.push op }, res := last.getD (.nload c off) }
    let some l ← locOf? ctx st args[3]! | throwError "a load through a pointer that is not a loop parameter"
    let (st, k) ← st.access l args[0]! al
    return { st, res := st.cells[k]!.val }
  if x.isAppOfArity `Zig.store 5 then
    let some al := natLit? args[2]! | throwError "a store with an unknown alignment"
    let v ← evalPure ctx st args[4]!
    match ← headerLoc? args[3]! with
    | some (.sitem i k idx) =>
      let op := { slice := (i, k), idx, ty := args[0]!, align := al, store? := some v }
      return { st := { st with itemOps := st.itemOps.push op }, res := unitV }
    | some _ => throwError "a store to a header, which the families only read"
    | none => pure ()
    if let some (.pitem ..) ← (try some <$> evalPure ctx st args[3]! catch _ => pure none) then
      throwError "a store to an item of a region by a value index (the prefix family only reads them)"
    if let some (c, off) ← nodeLoc? args[3]! then
      let op := { node := c, off, ty := args[0]!, align := al, store? := some v }
      return { st := { st with nodeOps := st.nodeOps.push op }, res := unitV }
    let some l ← locOf? ctx st args[3]! | throwError "a store through a pointer that is not a loop parameter"
    let (st, k) ← st.access l args[0]! al
    return { st := { st with cells := st.cells.modify k ({ · with val := v, stored := true }) },
             res := unitV }
  if x.isAppOfArity `Zig.optPayload 2 then
    return { st, res := .payload (← evalPure ctx st args[1]!) }
  -- (a product only in a callee summary: its value is a fact's term, not a step a family bounds)
  for (op, mk) in [(`Zig.add, Sym.add), (`Zig.sub, Sym.sub)] ++
      (if ctx.summary then [(`Zig.mul, Sym.mul)] else []) do
    if x.isAppOfArity op 5 then
      unless args[1]!.isConstOf ``Bool.false do throwError "a signed {op}"
      let v := mk (← evalPure ctx st args[2]!) (← evalPure ctx st args[3]!)
      return { st := { st with checked := st.checked.push v }, res := v }
  if x.isAppOfArity `Zig.intCast 6 then
    let some n := natLit? args[0]! | throwError "a cast from an unknown width"
    let some m := natLit? args[3]! | throwError "a cast to an unknown width"
    unless args[1]!.isConstOf ``Bool.false do throwError "a cast that is not of an unsigned value"
    let v ← evalPure ctx st args[4]!
    if args[2]!.isConstOf ``Bool.true then
      unless n < m do throwError "a cast to a signed word that is not wider"
      return { st, res := .toSigned m v }
    unless args[2]!.isConstOf ``Bool.false do throwError "a cast of unknown signedness"
    -- (a narrowing keeps the value too, or fails: the walks of the step prove that it fits; only
    -- a `@min` is read, whose literal side bounds it)
    unless n ≤ m || v matches .min .. do throwError "a cast that is not an unsigned widening"
    return { st, res := .widen v }
  throwError "an unsupported lifted step: {x.getAppFn}"

/-- Continue with `f` applied to the result `v`. -/
partial def apply (ctx : Ctx) (st : St) (f : Expr) (v : Sym) : MetaM (Array Path) := do
  if let .val e := v then return ← exec ctx st (mkApp f e)
  match f.consumeMData with
  | .lam n ty body _ =>
    withLocalDeclD n ty fun x =>
      exec { ctx with env := ctx.env.insert x.fvarId! v } st (body.instantiate1 x)
  | _ => throwError "a continuation that is not a function: {f}"

/-- An inner loop `Zig.loop body again` that the body runs, read as its summary: the inner body is
read as a counted loop (over the same locals), and the path continues after its exit. The inner
counter is at its exit value (the bound, or one past it for `<=`/`>=`), each cell it writes has
gone up by its constant increment times the iterations (the distance from the counter's value at
the inner loop's entry to its exit value), and the result is the inner loop's one exit. This is
the inner loop's generated exit post (`B.post`, which `fsym` applies at the inner loop) read as
values: the outer loop's candidates come from it, and the walks of the outer step, which run the
inner loop by its registered invariant, decide. An inner loop with no counted reading, with an
increment that is not a constant, with another loop inside or with several exits is outside. -/
partial def execInner (ctx : Ctx) (st : St) (body again : Expr) : MetaM Path := do
  let some bodyName := body.getAppFn.constName? | throwError "a nested loop whose body is not a definition"
  let some againName := again.consumeMData.constName? | throwError "a nested loop whose test is not a definition"
  let some (.defnInfo d) := (← getEnv).find? bodyName | throwError "a nested loop whose body is not a definition"
  let bargs := body.getAppArgs
  lambdaTelescope (nameInsts 0 d.value) fun ys code => do
    unless ys.size == bargs.size do throwError "a nested loop whose body is applied in part"
    let ty ← inferType code
    unless ty.isAppOfArity `Zig.MM 2 && (ty.getArg! 0).isConstOf ctx.structName do
      throwError "a nested loop that is not a body of `Zig.MM` over the same locals"
    let ictx : Ctx := { structName := ctx.structName, fields := ctx.fields,
                        params := ys.map (·.fvarId!), arrays := ← arraysOf ys code }
    let paths ← exec ictx { locals := ctx.fields.map .local } code
    unless paths.all (·.st.scans.isEmpty) do
      throwError "a nested loop that loads items of a region by a value index (a search)"
    unless paths.all (·.st.cond2.isNone) do throwError "a nested loop with a second test in one iteration"
    let isAgain (e : Expr) : MetaM Bool := do
      return (← whnf (mkApp (.const againName []) e)).isConstOf ``Bool.true
    let c ← try counted ictx isAgain paths
      catch ex => throwError "a nested loop outside the counted family: {ex.toMessageData}"
    unless c.scratch.isEmpty do throwError "a nested loop that runs a nested loop"
    unless c.move?.isNone do throwError "a nested loop that moves items"
    let some #[label] := c.exits | throwError "a nested loop without exactly one exit label"
    -- the inner loop's parameters, at the outer loop's values
    let argSyms ← bargs.mapM (evalPure ctx st)
    let idx (f : Name) : Nat := (ctx.fields.idxOf? f).getD 0
    -- the cell `l` of the inner loop, as the outer loop reaches it
    let outerLoc (l : Loc) : MetaM Loc := do
      let some (.param j) := argSyms[l.param]? | throwError "a nested loop that accesses a cell through a value that is not a parameter"
      unless (ctx.arrays.any (·.1 == j)) == l.item.isSome do
        throwError "a nested loop that indexes a parameter as an array differently"
      return { param := j, item := l.item }
    -- (the cells that the substitution reads are accessed first, so `subst` is pure)
    let mut st := st
    for (cell, _) in c.cells do
      st := (← st.access (← outerLoc cell.loc) cell.ty cell.align).1
    let st0 := st
    let cellVal (l : Loc) : MetaM Sym := do
      let l' ← outerLoc l
      let some cell := st0.cells.find? (·.loc == l') | throwError "a nested loop's cell"
      return cell.val
    -- an inner value at the inner loop's entry, over the outer iteration's start
    let subst := Sym.substM fun s => match s with
      | .local f => return st0.locals[idx f]!
      | .param i => return argSyms[i]!
      | .slen i => match argSyms[i]! with
        | .param j => return .slen j
        | _ => throwError "a nested loop's bound of a slice that is not a parameter"
      | .cell l => cellVal l
      | .lit n => return .lit n
      | _ => throwError "a nested loop's value that the summary does not read"
    let b ← subst c.bound
    let x0 := st0.locals[idx c.counter]!
    let exitV := if c.down then (if c.incl then .sub b (.lit 1) else b)
      else if c.incl then .add b (.lit 1) else b
    let dist := if c.down then subSym x0 exitV else subSym exitV x0
    for (cell, inc) in c.cells do
      if !cell.stored then continue
      unless inc.terms.isEmpty do throwError "a nested loop whose cell goes up by a value that is not a constant"
      let (st', k) ← st.access (← outerLoc cell.loc) cell.ty cell.align
      let v := Sym.add st'.cells[k]!.val (scaleBy inc.k dist)
      st := { st' with cells := st'.cells.modify k ({ · with val := v, stored := true }),
                       checked := st'.checked.push v }
    st := { st with locals := st.locals.set! (idx c.counter) exitV, tick := st.tick || c.plain,
                    innerSteps := st.innerSteps || c.plain }
    return { st, res := .val (.const label []) }

end

/-- What an accumulator of a list walk adds per node: the item, or a constant. -/
inductive Acc where
  | item
  | count (k : Nat)
  deriving BEq, Inhabited

/-- What the accumulator goes up by over the items `l`. -/
def Acc.over (a : Acc) (l : String) : String :=
  match a with
  | .item => s!"({l}.map BitVec.toNat).sum"
  | .count 1 => s!"{l}.length"
  | .count k => s!"{k} * {l}.length"

/-- A recognized list walk (the list-walk family over the library list family `listSeg`). -/
structure Walk where
  /-- The cursor, an optional node pointer (a local). -/
  cursor : Name
  /-- The offset and alignment of the node's `next` field. -/
  next : Nat × Nat
  /-- The node's item field the body reads: its offset, value type and alignment. -/
  item? : Option (Nat × Expr × Nat)
  /-- The reversal: the local that holds the reversed prefix (the body points each node it passes
  back to it); none: a visit, which leaves the nodes unchanged. -/
  rev? : Option Name
  /-- The accumulators: each a word local that the body adds the item or a constant to. -/
  accs : Array (Name × Nat × Acc)
  /-- The locals that the body leaves unchanged. -/
  pinned : Array Name
  exits : Option (Array Name)
  plain : Bool

/-- An optional pointer (`?*T`). -/
def isOptPtr (ty : Expr) : Bool :=
  ty.isAppOfArity ``Option 1 && ty.appArg!.isConstOf `Zig.Ptr

/-- Classify the paths of one iteration as a list walk, or say why not: the iteration tests the
cursor `c` (`c.isSome`); at `null` it exits and changes nothing; at a node it reads the node's
`next` into the cursor and repeats. On the way it may add the node's item or a constant to word
locals (accumulators), and it may point the node back to the reversed prefix, a local that it then
sets to the node (a reversal). It accesses no other node, field or memory. `fieldTy f` is the type
of the local `f`. -/
def listWalk (ctx : Ctx) (again : Expr → MetaM Bool) (fieldTy : Name → MetaM Expr)
    (paths : Array Path) : MetaM Walk := do
  let (c, exits) ← splitPaths again paths
  let some (.isSome (.local cur), true) := c.st.cond
    | throwError "the repeating path is not guarded by a test of an optional pointer local"
  unless isOptPtr (← fieldTy cur) do throwError "a cursor `{cur}` that is not an optional pointer"
  for p in exits do
    unless p.st.cond == some (.isSome (.local cur), false) do throwError "an exit guarded by another test"
    unless p.st.checked.isEmpty && p.st.cells.isEmpty && p.st.nodeOps.isEmpty &&
        p.st.scans.isEmpty && (p.st.locals.zip ctx.fields).all (fun (v, f) => v == .local f) do
      throwError "an exit that adds, accesses memory or changes a local"
  unless c.st.cells.isEmpty && c.st.itemOps.isEmpty && c.st.scans.isEmpty do
    throwError "a list walk that accesses a cell or an item of a parameter"
  let ops := c.st.nodeOps
  unless ops.all (·.node == .local cur) do throwError "an access to a node other than the cursor's"
  -- the cursor moves to the node's `next`
  let some cv := (c.st.locals.zip ctx.fields).findSome? fun (v, f) => if f == cur then some v else none
    | throwError "no cursor"
  let .nload (.local c0) nextOff := cv | throwError "the cursor `{cur}` does not move to a field of its node"
  unless c0 == cur do throwError "the cursor `{cur}` moves to a field of another node"
  let some nextOp := ops.find? fun o => o.off == nextOff && o.store?.isNone
    | throwError "no load of the node's next pointer"
  unless ops.all (fun o => o.off != nextOff || (isOptPtr o.ty && o.align == nextOp.align)) do
    throwError "a next field that is not an optional pointer at one alignment"
  -- the item: the one other field it reads
  let reads := ops.filter fun o => o.off != nextOff && o.store?.isNone
  let item? ← match reads[0]? with
    | none => pure none
    | some o =>
      unless reads.all (fun o' => o'.off == o.off && o'.ty == o.ty && o'.align == o.align) do
        throwError "a list walk that reads two fields of a node"
      pure (some (o.off, o.ty, o.align))
  -- a reversal points the node back to the prefix, which then starts at the node
  let stores := ops.filter (·.store?.isSome)
  let changed := (c.st.locals.zip ctx.fields).filter fun (v, f) => v != .local f && f != cur
  let rev? ← match stores.toList with
    | [] => pure none
    | [o] =>
      let some (.local r) := o.store? | throwError "a node store outside the reversal"
      unless o.off == nextOff && r != cur do throwError "a node store outside the reversal"
      unless changed.any (fun (v, f) => f == r && v == .some (.payload (.local cur))) do
        throwError "a node store whose local does not move to the node"
      pure (some r)
    | _ => throwError "a node store outside the reversal"
  -- every other change: an accumulator `a := a + item` (widened) or `a := a + k`
  let mut accs := #[]
  for (v, f) in changed do
    if rev? == some f then continue
    let some w := bitVecWidth? (← fieldTy f) | throwError "a local `{f}` that is not a word changes"
    let .add (.local f') t := v | throwError "a local `{f}` that does not go up by the item or a constant"
    unless f' == f do throwError "a local `{f}` that does not go up by the item or a constant"
    let itemV : Bool := match item? with
      | some (k, _, _) => t == .nload (.local cur) k || t == .widen (.nload (.local cur) k)
      | none => false
    let acc ← if itemV then
        unless (item?.bind fun (_, ty, _) => bitVecWidth? ty).isSome do throwError "an item that is not a word"
        pure Acc.item
      else match t with
        | .lit k => if k == 0 then throwError "a local `{f}` that goes up by 0" else pure (Acc.count k)
        | _ => throwError "a local `{f}` that does not go up by the item or a constant"
    accs := accs.push (f, w, acc)
  -- every add the path ran is an accumulator's
  for a in c.st.checked do
    unless changed.any (fun (v, f) => v == a && accs.any (·.1 == f)) do
      throwError "an add or subtraction outside the accumulators"
  let pinned := ctx.fields.filter fun f => f != cur && rev? != some f && !accs.any (·.1 == f)
  return { cursor := cur, next := (nextOff, nextOp.align), item?, rev?, accs, pinned,
           exits := exitLabels exits, plain := paths.any (·.st.tick) }

/-- `n` without the namespace `ns`. -/
def relName (ns n : Name) : String :=
  (n.replacePrefix ns .anonymous).toString

/-- The name of the loop's parameter `i` (`xs`: the body's parameters, as local variables). -/
def paramName (xs : Array Expr) (i : Nat) : MetaM String :=
  return (← xs[i]!.fvarId!.getDecl).userName.toString

/-- The exit post's label fact: the result is one of the exits' labels (`exitLabels`), or, for an
exit with a payload, any result that the test `again` does not repeat. -/
def exitLabelFact (ns : Name) (again : String) : Option (Array Name) → String
  | some #[l] => s!"r.1 = {relName ns l}"
  | some ls => s!"({" ∨ ".intercalate (ls.map (s!"r.1 = {relName ns ·}")).toList})"
  | none => s!"{again} r.1 = false"

/-- Names the generated text binds next to the loop's parameters (`r`: the step's result in the
check of `walk`). -/
def reserved (n : Name) : Bool :=
  match n with
  | .str .anonymous s => ["s", "s0", "v", "r", "n", "u", "x", "y", "xs", "ys", "zs", "X", "D", "V", "up", "pts",
      "arr", "tsum", "plain", "listSeg", "FAssn", "Zig", "BitVec", "List"].contains s ||
      -- (the cells' entry values `vₖ`, an array's items `wₖ` and its rest `tᵢ`)
      -- (and a header's entry value `hᵢ` and the moved items `aᵢ`)
      (["v", "w", "t", "h", "a"].any (fun c : String => s.startsWith c) && s.length > 1 &&
        (s.toList.drop 1).all Char.isDigit)
  | _ => false

/-- `s` in parentheses if it has a space. -/
def paren (s : String) : String := if s.contains ' ' then s!"({s})" else s

/-- The cell `l` as Zig writes it, `p` its parameter's name: `*p` or `p[k]`. -/
def cellName (p : String) (l : Loc) : String :=
  match l.item with
  | some k => s!"{p}[{k}]"
  | none => s!"*{p}"

/-- The value `s` as `Nat` source text, with its leaves written by `leaf` (a difference does not
wrap: each one in a body is checked, and a summary's is the distance its counter goes). -/
partial def Sym.natText (leaf : Sym → MetaM String) : Sym → MetaM String
  | .add a b => return s!"({← a.natText leaf} + {← b.natText leaf})"
  | .sub a b => return s!"({← a.natText leaf} - {← b.natText leaf})"
  | .mul a b => return s!"({← a.natText leaf} * {← b.natText leaf})"
  | .widen a => a.natText leaf
  | .scale k a => return s!"{k} * {← a.natText leaf}"
  | .lit n => return toString n
  | s => leaf s

/-- The value `s` as a term of the type `ty`, its leaves by `leaf` (at the type they need). A term that
the reading knows nothing of is itself at the values it is over; a value that a checked operation
computes, which may fail, is none. -/
partial def Sym.term (leaf : Sym → MetaM Expr) (ty : Expr) : Sym → MetaM Expr
  | .val e => return e
  | .lit n => mkNumeral ty n
  | .widen a => do
    -- (the value's own width is its leaf's, or that of the unknown term, which does not need `ty`)
    let e ← if a matches .app .. then a.term leaf ty else leaf a
    let Option.some m := bitVecWidth? ty | throwError "a widening to a type that is not a word"
    return mkApp3 (mkConst ``BitVec.setWidth) (← inferType e).appArg! (mkNatLit m) e
  | .subWrap a b => do
    let Option.some m := bitVecWidth? ty | throwError "a difference that is not a word"
    return mkApp3 (mkConst `Zig.subWrap) (mkNatLit m) (← a.term leaf ty) (← b.term leaf ty)
  | .min a b => do
    let Option.some m := bitVecWidth? ty | throwError "a minimum that is not a word"
    return mkApp4 (mkConst `Zig.min) (mkNatLit m) (mkConst ``Bool.false) (← a.term leaf ty) (← b.term leaf ty)
  | s@(.app ..) => do
    let rec go : Sym → MetaM Expr
      | .fn e => return e
      | .app f a => do
        let .lam _ dom b _ ← go f | throwError "a term applied to too many values"
        return b.instantiate1 (← a.term leaf dom)
      | _ => throwError "a term that is not a function"
    return (← go s).headBeta
  | .add .. | .sub .. | .mul .. | .pcall .. =>
    throwError "a term of a value that a checked operation or a call computes"
  | s => leaf s

/-- **The step of a folded local** `a` of type `T` (`Counted.folds`), in one iteration of a loop that
counts up by `x`: the text `k term` of its new value over the counter's value `u` and the local's
value `y`, where `term v T` is the value `v` of type `T` as text. Besides these a value may read the
loop's parameters `xs`, the locals that the body does not write (at their entry values: the locals `s0`
of the structure `σ`), and items at the counter of array parameters (`p[u]!`), whose indices are
returned. `written`: the locals that the body writes. -/
def foldStep (σ : Name) (xs : Array Expr) (written : Array Name) (x a : Name) (T : Expr)
    (k : (Sym → Expr → MetaM String) → MetaM String) : MetaM (String × Array Nat) := do
  let arrs ← IO.mkRef (#[] : Array Nat)
  let text ← withLocalDeclD `s0 (.const σ []) fun s0 => withLocalDeclD `u (.const ``Nat []) fun u =>
    withLocalDeclD `y T fun y => do
      let field (f : Name) : Expr := mkApp (.const (σ ++ f) []) s0
      let leaf : Sym → MetaM Expr
        | .local f => do
          if f == a then return y
          if f == x then
            let some w := bitVecWidth? (← inferType (field x)) | throwError "a counter that is not a word"
            return mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit w) u
          if written.contains f then
            throwError "a local `{a}` whose new value reads the local `{f}`, which the body changes too"
          return field f
        | .param i => return xs[i]!
        | .aval j (.local f) => do
          unless f == x do throwError "a local `{a}` whose new value reads an item at another index than `{x}`"
          arrs.modify fun js => if js.contains j then js else js.push j
          try mkAppM ``getElem! #[xs[j]!, u]
          catch _ => throwError "a local `{a}` whose new value reads items of a type without a default value"
        | _ => throwError "a local `{a}` whose new value reads something else than the counter, an item \
            at it, a parameter or an unchanged local"
      k fun v ty => do withOptions (pp.numericTypes.set · true) (ppLine (← v.term leaf ty))
  return (text, ← arrs.get)

/-- An arm of a callee summary: a constructor of the callee's parameter type, and the callee's value
there as `Nat` text over the constructor's fields, which the text binds by `match` (none: every
path of the callee fails there). -/
structure Arm where
  ctor : Name
  fields : Array String
  val? : Option String

/-- **A callee summary**: the translated pure function `f` of one parameter of an inductive type
(not recursive, no indices), returning a word, at each constructor of that type: the symbolic run
of its body with the parameter that constructor at fields as variables (`Ctx.summary`: pure terms
reduced, calls at known values evaluated, a `throw` fails the path). Its value there is one path's,
as `Nat` text (sums and products that do not wrap: a family that states it bounds it), or none if
every path fails. Untrusted like every reading: a fact that states it is checked by the walks. -/
def summarize (f : Name) : MetaM (Name × Array Arm) := do
  let env ← getEnv
  let some (.defnInfo d) := env.find? f | throwError "a callee `{f}` that is not a definition"
  forallTelescope d.type fun ps rty => do
    let #[p] := ps | throwError "a callee `{f}` with {ps.size} parameters, not one"
    unless rty.isAppOfArity `Zig.Result 1 && (bitVecWidth? rty.appArg!).isSome do
      throwError "a callee `{f}` that does not return a word"
    let T ← whnf (← inferType p)
    let some tn := T.getAppFn.constName? | throwError "a callee `{f}` whose parameter is not of an inductive type"
    let some (.inductInfo ii) := env.find? tn | throwError "a callee `{f}` whose parameter is not of an inductive type"
    unless ii.numIndices == 0 && !ii.isRec do
      throwError "a callee `{f}` whose parameter's type is recursive or indexed"
    let arms ← ii.ctors.toArray.mapM fun c => do
      let C := mkAppN (mkConst c T.getAppFn.constLevels!) T.getAppArgs
      forallTelescope (← inferType C) fun ys _ => do
        let fields ← ys.mapM fun y => return (← y.fvarId!.getDecl).userName.toString
        let ctx : Ctx := { structName := .anonymous, fields := #[], params := #[], summary := true }
        let paths ← exec ctx {locals := #[]} (d.value.beta #[mkAppN C ys])
        if paths.all (·.st.fails) then return { ctor := c, fields, val? := none }
        let #[path] := paths | throwError "a callee `{f}` with {paths.size} paths at `{c}`, not one"
        let leaf (s : Sym) : MetaM String := do
          let .ex e := s | throwError "a callee `{f}` whose value at `{c}` is not a word of its fields"
          unless (bitVecWidth? (← whnf (← inferType e))).isSome do
            throwError "a callee `{f}` whose value at `{c}` reads a field that is not a word"
          return s!"{paren (← ppLine e)}.toNat"
        return { ctor := c, fields, val? := some (← path.res.natText leaf) }
    return (tn, arms)

/-- **A rotation of an enum's tags**: the pure function `g` of one parameter of the enum `E` (an
inductive type with constant constructors only, whose tags `E.toBits` are `0 … m - 1`) maps each
value to the one whose tag is `k` more modulo `m`, read by evaluating `g` at each value. Returns
`(m, k)`; a step that `D` iterations of it make is `k * D` modulo `m`. -/
def rotation (g : Name) (E : Expr) : MetaM (Nat × Nat) := do
  let env ← getEnv
  let some en := E.constName? | throwError "a local stepped by `{g}` that is not an enum"
  let some (.inductInfo ii) := env.find? en | throwError "a local stepped by `{g}` that is not an enum"
  let tag (c : Name) : MetaM Nat := do
    let some n := natLit? (← reduce (← mkAppM ``BitVec.toNat #[← mkAppM (en ++ `toBits) #[mkConst c]]))
      | throwError "an enum `{en}` whose tag of `{c}` is not a literal"
    return n
  unless env.contains (en ++ `toBits) &&
      (← ii.ctors.allM fun c => return (← inferType (mkConst c)).isConstOf en) do
    throwError "a local stepped by `{g}` of a type `{en}` that is not an enum with tags `toBits`"
  let m := ii.ctors.length
  let tags ← ii.ctors.toArray.mapM tag
  unless (List.range m).all tags.contains do throwError "an enum `{en}` whose tags are not 0 … {m - 1}"
  let ks ← ii.ctors.toArray.mapM fun c => do
    let v ← match ← resultOf? (mkApp (mkConst g) (mkConst c)) with
      | some (some v) => pure v
      | some none => throwError "a step `{g}` that fails at `{c}`"
      | none => throwError "a step `{g}` whose value at `{c}` is not known"
    let some c' := (← whnf v).constName? | throwError "a step `{g}` whose value at `{c}` is not a value of `{en}`"
    return ((← tag c') + m - (← tag c)) % m
  let some k := ks[0]? | throwError "an enum `{en}` without values"
  unless ks.all (· == k) do throwError "a step `{g}` that is not a rotation of the tags of `{en}`"
  return (m, k)

/-- A candidate fact of a loop invariant, as source text over the loop's parameters, the entry
locals `s0`, the cells' entry values `vₖ` and the locals `s`. -/
structure Fact where
  text : String
  /-- The written cell `k` (with its value type) whose current value the fact states: the fact
  stands inside that cell's existential, whose variable is `var`. -/
  cell? : Option (Nat × String) := none
  var : String := "v"
  /-- What the fact says at the exit, over the exit `r`: a fact of the exit post while it is kept. -/
  post? : Option String := none
  /-- The text of the fact that this one is only good for (a sum's bound for the sum): it is dropped with it. -/
  for? : Option String := none
  deriving Inhabited

/-- The fact is over the current locals `s`. One that is not is stated without them in the pruning
check (`Cand.check`): the kernel compares a definition's arguments before it unfolds it, so an
ignored `s` would be compared with the locals after the iteration, whose new values it evaluates
(`h * 16777619` against `h`: a unary multiplication by the literal). -/
def Fact.onLocals (f : Fact) : Bool :=
  (f.text.splitToList fun ch => !(ch.isAlphanum || ch == '_')).contains "s"

/-- A resource of the invariant, in order. -/
inductive Owned where
  /-- A cell the loop only reads, owned at its entry value. -/
  | read (atom : String)
  /-- The written cell `k`, owned at a value `v : ty` that its facts state. -/
  | written (k : Nat) (ty atom : String)
  /-- Another atom (a list walk's lists). -/
  | atom (text : String)
  /-- The array at `p`: its items `0, 1, …` as the cells `k` (a written one at a value `wₖ : ty`
  that its facts state, one the loop only reads at its entry value `vₖ`), then the rest `tail`. -/
  | arr (p : String) (items : Array (Nat × Option String)) (tail : String)
  | plain

/-- The candidate invariant `name.inv` of a loop, its measure `name.meas` and its exit post
`name.post`, as source text: the invariant's facts are candidates, which `houdini` prunes. -/
structure Cand where
  /-- The loop body's name and its exit test's, without the namespace. -/
  name : String
  again : String
  /-- The invariant's doc comment, with its line break. -/
  doc : String
  /-- The loop's parameters as binders and as arguments, the locals' structure, the cells' entry
  values `vₖ` as binders and as arguments, and those of the measure. -/
  binders : String
  args : String
  loc : String
  entry : String
  vargs : String
  measEntry : String
  measArgs : String
  facts : Array Fact
  owned : Array Owned
  meas : String
  /-- The exit type, and the exit post's facts over the exit `r` (besides those of the kept facts,
  `Fact.post?`) and its value fact of each written cell `k` (not candidates: the output's walk with the
  post checks them, `genLoop`). -/
  exit : String
  postFacts : Array String
  postCells : Array (Nat × String)
  /-- A list walk's: the invariant's last parameter is a ghost measure `n` (no `name.meas`), and
  its facts and resources stand under the existentials `exs` (name, type) of the ghost lists. -/
  ghost : Bool := false
  exs : Array (String × String) := #[]
  /-- The exit post's resources, if not `owned`. -/
  postOwned? : Option (Array Owned) := none
  /-- Definitions the others use (a list walk's node layout), as text. -/
  pre : String := ""
  /-- The arguments of the check's `fsym` (` [update]`). -/
  fsymArgs : String := ""
  /-- The heartbeat budget of one check, if not Lean's default: of a family whose iteration has many paths. -/
  heartbeats? : Option Nat := none
  /-- The body at the loop's parameters (`@B xs`), as the check runs it. -/
  run : String
  /-- The binders of the check's theorem: `binders` with the instance parameters as instances,
  and the variables of a contract that the definitions do not take (its hypotheses). -/
  tbinders : String
  /-- The judgment of the step's check: `FTotalTriple` (a body of `MM`), `CTriple` (of `CM`). -/
  triple : String := "FTotalTriple"
  /-- The generated definitions of the inner loops that the body runs, which the walks of its step
  apply (not part of the output: they are the inner loops' own). -/
  deps : String := ""
  /-- The library modules that the definitions name besides the ones every generated file
  imports (the array assertion `arr`, the sum `tsum`). -/
  imports : Array Name := #[]
  /-- The body runs an inner loop that takes steps (no credit mode: a run takes several steps). -/
  innerSteps : Bool := false
  /-- The family's name in the record, if not the counted loop's or the list walk's. -/
  fam? : Option String := none
  /-- A pure function's loop (a body of `Zig.M`): the check runs the body lifted into memory
  (`StateT.lift`), as `fsym`'s lifted loop rules step it. -/
  lift : Bool := false

/-- The step's command at the locals `s`: one run of the body, lifted into memory for a pure
function's loop (`Cand.lift`). -/
def Cand.cmd (c : Cand) (s : String) : String :=
  if c.lift then s!"(StateT.lift (({c.run}).run {s}) : MemM ({c.exit} × {c.loc}))" else s!"(({c.run}).run {s})"

/-- An assertion over the resources `owned`: the facts `top`, and each written cell `k` at a
value `v` with the facts `cell k`. -/
def Cand.assn (c : Cand) (top : List String) (cell : Nat → List String) (owned := c.owned) :
    String := Id.run do
  let mut atoms := #[]
  if !top.isEmpty then atoms := atoms.push s!"⟪{" ∧\n      ".intercalate top}⟫"
  for o in owned do
    match o with
    | .read atom | .atom atom => atoms := atoms.push atom
    | .plain => atoms := atoms.push "plain"
    | .written k ty atom =>
      let fs := cell k
      atoms := atoms.push <| if fs.isEmpty then s!"(FAssn.ex fun v : {ty} => {atom})"
        else s!"(FAssn.ex fun v : {ty} => ⟪{" ∧ ".intercalate fs}⟫ ⋆ {atom})"
    | .arr p items tail =>
      let fs := items.toList.flatMap fun (k, ty?) => if ty?.isSome then cell k else []
      let list := String.join (items.toList.map fun (k, ty?) => if ty?.isSome then s!"w{k} :: " else s!"v{k} :: ")
      let atom := s!"up (arr {p} ({list}{tail}))"
      let exs := String.join (items.toList.filterMap fun (k, ty?) => ty?.map (s!"FAssn.ex fun w{k} : {·} => "))
      atoms := atoms.push <| if fs.isEmpty then s!"({exs}{atom})"
        else s!"({exs}⟪{" ∧ ".intercalate fs}⟫ ⋆ {atom})"
  return if atoms.isEmpty then "⟪True⟫" else " ⋆\n    ".intercalate atoms.toList

/-- The invariant's body with the kept facts (`keep`), each written by `fact`. -/
def Cand.body (c : Cand) (keep : Array Bool) (fact : Nat → String) : String :=
  let kept := (List.range c.facts.size).filter (keep[·]!)
  (if c.exs.isEmpty then "" else
    " ".intercalate (c.exs.toList.map fun (y, ty) => s!"FAssn.ex fun {y} : {ty} =>") ++ "\n    ") ++
  c.assn ((kept.filter (c.facts[·]!.cell?.isNone)).map fact)
    fun k => (kept.filter fun i => (c.facts[i]!.cell?.map (·.1)) == some k).map fact

/-- The exit post's body with the kept facts. -/
def Cand.post (c : Cand) (keep : Array Bool) : String :=
  let kept := (c.facts.zip keep).filterMap fun (f, k) => if k then f.post? else none
  c.assn (c.postFacts ++ kept).toList (owned := c.postOwned?.getD c.owned)
    fun k => (c.postCells.filter (·.1 == k)).toList.map (·.2)

/-- The family, as the file's record names it (a ghost measure is a list walk's). -/
def Cand.family (c : Cand) : String :=
  c.fam?.getD (if c.ghost then "list-walk" else "counted")

/-- The ghost measure's binder of the invariant, if it has one. -/
def Cand.nBinder (c : Cand) : String := if c.ghost then "(n : Nat) " else ""

/-- The definitions `name.inv` and `name.meas` (none with a ghost measure) with the kept facts,
each written by `fact`, each prefixed with `attr` (`Cand.output`: `@[fsym_inv]`). -/
def Cand.defs (c : Cand) (keep : Array Bool) (fact : Nat → String) (attr := "") : String :=
  s!"{c.doc}{attr}def {c.name}.inv {c.binders}(s0 : {c.loc}) {c.entry}(s : {c.loc}) {c.nBinder}: \
    FAssn :=\n  {c.body keep fact}\n" ++
  if c.ghost then "" else s!"\n/-- The measure of `{c.name}`: the iterations left. -/\n\
    {attr}def {c.name}.meas {c.binders}{c.measEntry}(s : {c.loc}) : Nat :=\n  {c.meas}\n"

/-- The exit post `name.post`, prefixed with `attr`. -/
def Cand.postDef (c : Cand) (keep : Array Bool) (attr := "") : String :=
  s!"/-- The exit post of `{c.name}`: the loop exits with `r`, after all iterations. -/\n\
    {attr}def {c.name}.post {c.binders}(s0 : {c.loc}) {c.entry}(r : {c.exit} × {c.loc}) : \
    FAssn :=\n  {c.post keep}\n"

/-- The generated definitions with the kept facts and the exit post `name.post`, registered for
`fsym`'s loop rule (`@[fsym_inv]`). -/
def Cand.output (c : Cand) (keep : Array Bool) : String :=
  s!"{c.pre}{c.defs keep (c.facts[·]!.text) "@[fsym_inv] "}\n{c.postDef keep "@[fsym_inv] "}"

/-- The body takes a step (`Zig.tick`) in every run: its invariant holds the plain mode, and a
walk that counts its steps pays each run with a credit. -/
def Cand.ticks (c : Cand) : Bool := c.owned.any (· matches .plain)

/-- **The credit-mode candidate** of `c` (`@[fsym_inv]`'s second invariant of a loop body, for a
walk that pays its steps with credits; `name.credits.inv`, `name.credits.post`): derived from the
plain-mode one, for every family alike. The resources are `c`'s without the plain mode; the last
parameter `n` is the **exact count**, the body runs left before the last one, as a function of
the family's measure: a list walk's ghost measure is that count already (`zs.length = n`, the
nodes left), and a counted loop's measure `name.meas` (the iterations left) becomes the fact
`n = meas`. Neither credits nor receipts are named: the counted loop rule (`loop_exact`) adds
`credits (n + 1)` and returns `spent (n + 1)`, one per body run, the last being the exit's.
Its definitions as source text, given `c`'s kept facts `keep` (with the count's fact of a counted
loop, kept). -/
def Cand.creditOutput (c : Cand) (keep : Array Bool) : String :=
  let metered (owned : Array Owned) := owned.filter fun o => !(o matches .plain)
  let cc := { c with
    name := s!"{c.name}.credits"
    owned := metered c.owned
    postOwned? := c.postOwned?.map metered
    facts := if c.ghost then c.facts else c.facts.push { text := s!"n = {c.meas}" }
    ghost := true
    pre := ""
    doc := s!"/-- The credit-mode invariant of `{c.name}` (a walk that counts its steps, \
      `loop_exact`): `{c.name}.inv` without the plain mode, at the exact count `n` of the body \
      runs left before the last one.\n`s0` holds the locals at loop entry. -/\n" }
  cc.output (if c.ghost then keep else keep.push true)

/-- The check of the credit-mode definitions `out` (`Cand.creditOutput`, as they are written out):
the step of the counted loop rule (`FTotalTriple.loop_exact`, `CTriple.loop_exact`), walked by
`fsym` with its report on. From the invariant at the count `n` and one credit, a body run returns
the receipt and either repeats with the invariant at exactly `n - 1` or exits at `n = 0` with the
exit post (`floopExact`). -/
def Cand.creditCheck (ns : Name) (c : Cand) (out : String) : String :=
  let cn := s!"{c.name}.credits"
  let q (n : String) := s!"_root_.{ns}.{n}"
  let inv (s : String) := s!"{q cn}.inv {c.args}s0 {c.vargs}{s}"
  s!"{c.pre}{out}\n\
    set_option fsym.report true in\n\
    theorem {cn}.houdini {c.tbinders}(s0 : {c.loc}) {c.entry}(s : {c.loc}) (n : Nat) :\n    \
      {c.triple} ({inv "s n"} ⋆ credits 1) {c.cmd "s"}\n      \
      (fun r => floopExact {q c.again} ({inv ""}) ({q cn}.post {c.args}s0 {c.vargs}) n r ⋆ \
      spent 1) := by\n  \
      unfold {q c.name} {q cn}.inv {q cn}.post\n  fsym{c.fsymArgs}\n"

/-- The check of the kept facts: each one a definition `name.candᵢ` (so that a residual goal
names it), the invariant over them, the measure, and the step triple of one iteration, walked by
`fsym` with its report on: from the invariant, a repeating iteration ends in it with a smaller
measure, an exiting one in it (in the counted family an exit changes no local and no memory).
`final`: the check of the output instead (`Cand.output`, the kept facts written out), where an
exiting iteration ends in the exit post `name.post`, as the loop rule's step requires. -/
def Cand.check (ns : Name) (c : Cand) (keep : Array Bool) (final := false) : String := Id.run do
  let mut defs := ""
  -- (a list walk's facts are over its ghost lists and measure too)
  let exB := String.join (c.exs.toList.map fun (y, ty) => s!"({y} : {ty}) ") ++ c.nBinder
  let exA := String.join (c.exs.toList.map (s!" {·.1}")) ++ if c.ghost then " n" else ""
  for h : i in [0:c.facts.size] do
    if !keep[i]! then continue
    let v := match c.facts[i].cell? with | some (_, ty) => s!"({c.facts[i].var} : {ty}) " | none => ""
    let sB := if c.facts[i].onLocals then s!"(s : {c.loc}) " else ""
    defs := defs ++ s!"def {c.name}.cand{i} {c.binders}(s0 : {c.loc}) {c.entry}{sB}{exB}{v}: Prop :=\n  \
      {c.facts[i].text}\n\n"
  -- The uses are qualified from the root: under the parameters' binders, a parameter named like
  -- the body's first component (`p0.loop5 (p0 : …)`) would capture a relative name.
  let q (n : String) := s!"_root_.{ns}.{n}"
  let use (i : Nat) :=
    let f := c.facts[i]!
    s!"{q c.name}.cand{i} {c.args}s0 {(c.vargs ++ if f.onLocals then "s" else "").trimAsciiEnd}{exA}" ++
      if f.cell?.isSome then s!" {f.var}" else ""
  let inv (s : String) := s!"{q c.name}.inv {c.args}s0 {c.vargs}{s}"
  let meas (s : String) := s!"{q c.name}.meas {c.args}{c.measArgs}{s}"
  let options := match c.heartbeats? with
    | some n => s!"set_option maxHeartbeats {n} in\nset_option fsym.report true in\n"
    | none => "set_option fsym.report true in\n"
  -- A list walk (ghost measure): the step of `loop_ghost_ex`, which ends in the exit post at an
  -- exit, also while pruning (its exit moves to the post's lists).
  if c.ghost then
    let text := if final then c.output keep else c.pre ++ defs ++ c.defs keep use ++ "\n" ++ c.postDef keep
    return s!"{text}\n{options}\
      theorem {c.name}.houdini {c.tbinders}(s0 : {c.loc}) {c.entry}(s : {c.loc}) (n : Nat) :\n    \
        {c.triple} ({inv "s n"}) {c.cmd "s"}\n      \
        (floopNext {q c.again} ({inv ""}) ({q c.name}.post {c.args}s0 {c.vargs}) n) := by\n  \
        unfold {q c.name} {q c.name}.inv {q c.name}.post\n  fsym{c.fsymArgs}\n"
  -- the definitions, the assertion at the exit and the extra definition to unfold
  let (text, atExit, unfoldPost) := if final then
      (c.output keep, s!"{q c.name}.post {c.args}s0 {c.vargs}r", s!" {q c.name}.post")
    else (defs ++ c.defs keep use, inv "r.2", "")
  return s!"{text}\n{options}\
    theorem {c.name}.houdini {c.tbinders}(s0 : {c.loc}) {c.entry}(s : {c.loc}) :\n    \
      {c.triple} ({inv "s"}) {c.cmd "s"}\n      \
      (fun r => if {q c.again} r.1 then ⟪{meas "r.2"} < {meas "s"}⟫ ⋆ {inv "r.2"}\n        \
        else {atExit}) := by\n  \
      unfold {q c.name} {q c.name}.inv {q c.name}.meas{unfoldPost}\n  fsym{c.fsymArgs}\n"

/-- The opens of the generated file, which the pruning walks elaborate under too. -/
def opens : String := "open Zig Zig Zig.FAssn"

/-- The prefix of `fsym`'s report message (`Zig.Auto.Report.line`). -/
def reportPrefix : String := "fsym-report "

/-- How a loop's reason starts when a walk ended at a limit of the generator's run (heartbeats, recursion depth): it
says nothing about the loop's shape, and a cheaper walk may give the invariant (`scripts/invgen.py` looks for it). -/
def limitPrefix : String := "a limit of the walk, no reason against the loop: "

/-- The reason `why` is a limit. -/
def isLimit (why : String) : Bool := (why.splitOn limitPrefix).length > 1

/-- The error `e` of a walk as such a reason, if it is one: Lean's own limit, or `fsym`'s report of the rule at which
it was reached. -/
def limitOf? (e : String) : Option String :=
  if ["maximum number of heartbeats", "maximum recursion depth", "fsym: heartbeat limit in", "fsym: recursion depth limit in"].any
      fun s => (e.splitOn s).length > 1 then
    some (limitPrefix ++ (e.splitOn "\n").headD "") else none

#guard (limitOf? "(deterministic) timeout at `whnf`, maximum number of heartbeats (200000) has been reached\nNote").any isLimit
#guard (limitOf? "fsym: heartbeat limit in the rule r on the command\n  c").any isLimit
#guard (limitOf? "unsolved goals\n⊢ P").isNone

/-- The reason that the exception `ex` gives. -/
def reasonOf (ex : Exception) : MetaM String := do
  let e ← ex.toMessageData.toString
  return if isLimit e then e else (limitOf? e).getD e

/-- Elaborate the step check `check` (one theorem that `fsym` walks with its report on) in the
current environment, which imports the library, with the opens of the generated file: the residuals
of its report. It throws an error other than the unsolved goals of those residuals (a check that
does not elaborate), or not exactly one report. -/
def stepResiduals (ns : Name) (check : String) : MetaM (Array Json) := do
  let text := s!"namespace {ns}\n{opens}\n\
    set_option linter.unusedVariables false\n\n{check}\nend {ns}\n"
  let opts := ({} : Options).setBool `Elab.async false
  let (_, msgs) ← Lean.Elab.process text (← getEnv) opts (some "<air2lean-invgen check>")
  let mut reports := #[]
  let mut errors := #[]
  for m in msgs.toList do
    let s ← m.data.toString
    if s.startsWith reportPrefix then reports := reports.push (toString (s.drop reportPrefix.length))
    else if m.severity == .error then errors := errors.push s
  if let some why := errors.findSome? limitOf? then throwError why
  let #[report] := reports
    | throwError "the step check gave {reports.size} `fsym` reports, not one: {errors.getD 0 ""}"
  let .ok residuals := (Json.parse report).bind (·.getObjValAs? (Array Json) "residuals")
    | throwError "an `fsym` report without residuals: {report}"
  -- Each residual leaves the step theorem with unsolved goals; any other error is fatal.
  if let some e := errors.find? fun e => residuals.isEmpty || !e.startsWith "unsolved goals" then
    throwError "the step check failed: {e}"
  return residuals

/-- One `fsym` walk of the step with the kept facts (`Cand.check`, elaborated in the current
environment, which imports the library, with the opens of the generated file): each kept fact
that it does not re-establish, with its residual goal, read off its report (P09-E1: a residual of
the postcondition whose goal is a candidate's definition). It throws why the walk is no proof of
the step: a residual that no candidate explains (the measure, an overflow), an error other than
the unsolved goals of those residuals (a check that does not elaborate: a candidate whose text is
ill-typed is an error here, never a pruned fact), or not exactly one report. The walk is not
trusted: the generated definitions are checked by the proofs that use them. `final`
(`Cand.check`'s): any residual is an error. `credits?`: the credit-mode definitions, whose step
is walked instead (`Cand.creditCheck`), where any residual is an error too. -/
def walk (ns : Name) (c : Cand) (keep : Array Bool) (final := false)
    (credits? : Option String := none) : MetaM (Array (Nat × String)) := do
  let check := match credits? with
    | some out => c.creditCheck ns out
    | none => c.check ns keep final
  let residuals ← stepResiduals ns (c.deps ++ check)
  let field (j : Json) (k : String) := (j.getObjValAs? String k).toOption.getD ""
  -- (the output has no candidates: a residual there is fatal, and this says why)
  if credits?.isSome then
    if let some res := residuals[0]? then
      throwError "the step does not keep the count (each body run one step, the measure lowered \
        by exactly one, zero at the exit): `{field (res.getObjValD "goal") "text"}` \
        ({field (res.getObjValD "origin") "reason"})"
    return #[]
  if final then
    if let some res := residuals[0]? then
      throwError "the kept facts do not establish the exit post `{c.name}.post`: \
        `{field (res.getObjValD "goal") "text"}`"
  let pre := s!"{ns}.{c.name}.cand"
  let mut drop := #[]
  for res in residuals do
    let goal := res.getObjValD "goal"
    let origin := res.getObjValD "origin"
    let goalText := field goal "text"
    let head := field goal "head"
    let i? := if head.startsWith pre then (toString (head.drop pre.length)).toNat? else none
    if let some i := i? then
      if field origin "reason" == "postcondition_not_proved" && field origin "condition" == "postcondition" &&
          keep[i]?.getD false then
        unless drop.any (·.1 == i) do drop := drop.push (i, goalText)
        continue
    throwError "a residual of the step that no candidate explains: `{goalText}` \
      ({field origin "reason"}, {field origin "condition"})"
  return drop

/-- Houdini pruning (Flanagan and Leino, `docs/invariant-synthesis.md`): walk the step with the
kept facts and drop those that the walk does not re-establish, until a walk drops none; its last
walk is a proof of the step. Returns the kept facts and each pruning decision (the fact, the walk
that dropped it, and its residual goal there or the dropped fact that it was for). Each walk drops at least one fact, so there are at
most `facts + 1`. -/
def houdini (ns : Name) (c : Cand) : MetaM (Array Bool × Array Json) := do
  let mut keep := Array.replicate c.facts.size true
  let mut pruned := #[]
  for n in [1:c.facts.size + 2] do
    let drop ← walk ns c keep
    if drop.isEmpty then return (keep, pruned)
    for (i, goal) in drop do
      keep := keep.set! i false
      pruned := pruned.push (Json.mkObj [("fact", c.facts[i]!.text), ("walk", n), ("residual", goal)])
    for i in [0:c.facts.size] do
      let some t := c.facts[i]!.for? | continue
      if keep[i]! && drop.any (c.facts[·.1]!.text == t) then
        keep := keep.set! i false
        pruned := pruned.push (Json.mkObj [("fact", c.facts[i]!.text), ("walk", n), ("for", t)])
  throwError "Houdini pruning reached no fixpoint"

/-- The candidate invariant and exit post of the list walk `w`, the loop `name` (exit test
`again`, the body's parameters `binders`/`args`, its locals `loc`, its exit type `exit`), over the
library list family `listSeg` (`ZigLean/Sep/Inv/ListSeg.lean`) with a ghost measure `n`, the
nodes left (`loop_ghost_ex`). The node layout `name.node` is read off the body: `next` at its
offset, the item's field if the body reads one (the item then is that field's value and the rest
of a node `X p`), else an abstract rest `D p v` of an item type `V` (the walk holds for every
node that has the `next` field); a layout with no field at offset 0 also states `0 ≤ p.off`,
which a field at 0 would give. The lists are `xs = ys ++ zs` for a visit (the visited segment
`ys` from the cursor's entry value, the nodes left `zs` at the cursor) or `xs = ys.reverse ++ zs`
for a reversal (the prefix `ys` reversed at the prefix's local); each accumulator is its entry
value plus the sum of the visited items (or `k` per node), with the no-overflow fact over all of
`xs` (an entry obligation, as in the counted family); the other locals keep their entry values.
These facts are Houdini's candidates; the walk of the step with the exit post decides. -/
def listCand (ns : Name) (name again binders tbinders args run triple loc exit : String)
    (w : Walk) : MetaM Cand := do
  let ptr (k : Nat) := if k == 0 then "p" else s!"(p.add {k})"
  let (nextOff, nextAl) := w.next
  let cur := w.cursor
  -- The node layout and the item type, read off the body's accesses.
  let (T, layout, layoutArgs, rest) ← match w.item? with
    | some (k, ty, al) => do
      let t := toString (← ppExpr ty)
      pure (t, "(X : Zig.Ptr → FAssn) ", "X", s!"up (pts {ptr k} {al} v) ⋆ X p")
    | none => pure ("V", "(V : Type) (D : Zig.Ptr → V → FAssn) ", "V D", "D p v")
  -- (qualified: a parameter named like the body's first component would capture it)
  let N := s!"({ns}.{name}.node {layoutArgs})"
  -- A field at offset 0 says that the node's pointer is at or after its block's start. A
  -- layout that owns no such field (`next` further on and no item there: an `extern struct`,
  -- permuted fields) states it, for the body's projections to the fields it does own.
  let based := nextOff == 0 || w.item?.any (·.1 == 0)
  let base := if based then "" else "⟪0 ≤ p.off⟫ ⋆ "
  let pre := s!"/-- The node layout of `{name}`: `next` at offset {nextOff}{if w.item?.isSome then ", the item" else ""}, \
    the rest. -/\nabbrev {name}.node {layout}(p : Zig.Ptr) (v : {T}) (q : Option Zig.Ptr) : FAssn :=\n  \
    {base}up (pts {ptr nextOff} {nextAl} q) ⋆ {rest}\n\n"
  let LT := s!"List {paren T}"
  -- The nodes passed. A visit's are a segment to the cursor, which a node joins at its end (the
  -- update `listSeg_snoc_upd`: the node's atoms give the update the item and the next pointer).
  let (rel, prefixAt, postList) := match w.rev? with
    | some r => ("ys.reverse ++ zs", s!"listSeg {N} s.{r} none ys", s!"listSeg {N} r.2.{r} none xs.reverse")
    | none => ("ys ++ zs", s!"listSeg {N} s0.{cur} s.{cur} ys", s!"listSeg {N} s0.{cur} none xs")
  let mut facts : Array Fact := #[{ text := s!"xs = {rel}" }, { text := "zs.length = n" }]
  facts := facts ++ w.pinned.map fun f => { text := s!"s.{f} = s0.{f}" }
  let mut post := #[exitLabelFact ns again w.exits] ++ w.pinned.map fun f => s!"r.2.{f} = s0.{f}"
  for (a, width, acc) in w.accs do
    facts := facts ++ #[{ text := s!"s.{a}.toNat = s0.{a}.toNat + {acc.over "ys"}" },
      { text := s!"s0.{a}.toNat + {acc.over "xs"} < 2 ^ {width}" }]
    post := post.push s!"r.2.{a}.toNat = s0.{a}.toNat + {acc.over "xs"}"
  let rest := if w.plain then #[Owned.plain] else #[]
  return {
    name, again, binders := binders ++ layout ++ s!"(xs : {LT}) ",
    tbinders := tbinders ++ layout ++ s!"(xs : {LT}) ", args := args ++ layoutArgs ++ " xs ",
    run, triple, loc, entry := "", vargs := "", measEntry := "", measArgs := "", facts,
    owned := #[.atom prefixAt, .atom s!"listSeg {N} s.{cur} none zs"] ++ rest,
    meas := "", exit, postFacts := post, postCells := #[], ghost := true,
    exs := #[("ys", LT), ("zs", LT)], postOwned? := some (#[.atom postList] ++ rest), pre,
    fsymArgs := if w.rev?.isSome then "" else " [Zig.listSeg_snoc_upd]",
    doc := s!"/-- The invariant of `{name}`, a list walk that {if w.rev?.isSome then "reverses" else "visits"} the list `xs` at `{cur}` \
      (`{name}.node`): `zs` are the `n` nodes left.\n`s0` holds the locals at loop entry. -/\n" }

/-- The local that the repeating path `c` of an iteration writes, if it is the only one, with its
new value. -/
def soleWrite (fields : Array Name) (c : Path) : MetaM (Name × Sym) := do
  let changed := (c.st.locals.zip fields).filter fun (v, f) => v != .local f
  let #[(v, x)] := changed | throwError "a body that writes {changed.size} locals, not one index"
  return (x, v)

/-- The path `p` adds nothing and leaves every local as it was. -/
def Path.idle (fields : Array Name) (p : Path) : Bool :=
  p.st.checked.isEmpty && (p.st.locals.zip fields).all fun (v, f) => v == .local f

/-- **A search** (the prefix family, `ZigLean/Sep/Inv/Prefix.lean`): an index local `x` that goes
up by 1 while the item at `x` of the region at loop parameter `j` differs from a value `s` (a
literal or a loop parameter): `while (p[i] != s) i += 1` (`std.mem.findSentinel`). The body
reads that item and nothing else of memory, runs no add besides the index's step and writes no
other local; the exits change nothing. The invariant owns the region as `up (arr p a)` at its
items `a` and states the content fact as arithmetic over the library atom `prefixLen`: the items
below `x` differ from `s` (`x ≤ prefixLen (fun _ v => v ≠ s) a`), and some item is `s` (the
prefix ends inside `a`: an entry obligation, the client's). The measure is the items left before
the first `s`, and the exit post has `x` at it. The facts are Houdini's candidates. -/
def scanCand (ns : Name) (ctx : Ctx) (again : Expr → MetaM Bool) (paths : Array Path) (xs : Array Expr)
    (name againName binders tbinders args run triple loc exit : String) : MetaM Cand := do
  let (c, exits) ← splitPaths again paths
  let (x, v) ← soleWrite ctx.fields c
  unless v.split == (.local x, 1) do throwError "a search whose index `{x}` does not go up by 1"
  -- the test: the item at the index against a value, repeating while they differ
  let some (cnd, o) := c.st.cond | throwError "a search whose repeating path is not guarded by a test"
  let (item, sent) ← match cnd with
    | .ne a@(.pval ..) b | .ne b a@(.pval ..) => pure (a, b)
    | _ => throwError "a search whose test is not `!=` of an item"
  unless o do throwError "a search that repeats while the item equals the value (a `==` test)"
  let .pval j idx := item | throwError "a search's item"
  unless idx == .local x do throwError "a test of an item at another index than `{x}`"
  unless sent matches .lit _ || sent matches .param _ do
    throwError "a search for a value that is not a literal or a loop parameter"
  -- every access is a load of the item at `x` of that region, at one type and alignment
  let ops := paths.flatMap (·.st.scans)
  let some op := ops[0]? | throwError "a search that loads no item"
  unless ops.all fun o => o.param == j && o.idx == .local x && o.ty == op.ty && o.align == op.align &&
      o.size == op.size do
    throwError "a search that loads another item, or at another type"
  unless bitVecWidth? op.ty == some (8 * op.size) do throwError "an item whose size is not its word's"
  -- (the item rule `FTotalTriple.arr_load` loads at the type's natural alignment)
  unless [1, 2, 4, 8, 16].contains op.size && op.align == op.size do
    throwError "an item loaded at an alignment other than its size's ({toString op.align}, size {toString op.size})"
  for p in paths do
    unless p.st.cells.isEmpty && p.st.nodeOps.isEmpty && p.st.itemOps.isEmpty &&
        p.st.guards.isEmpty && !p.st.innerSteps && p.st.hdrs.isEmpty do
      throwError "a search that accesses other memory, checks an index or calls"
  unless c.st.checked.all (· == v) do throwError "an add besides the index's step"
  for p in exits do
    unless p.st.cond == some (cnd, !o) && p.idle ctx.fields do
      throwError "an exit guarded by another test, or that adds or changes a local"
  let pname := paramName xs
  let ty := toString (← ppExpr op.ty)
  let s ← match sent with
    | .lit n => pure s!"({n} : {ty})"
    | .param i => do
      unless ← isDefEq (← inferType xs[i]!) op.ty do throwError "a search for a value of another type"
      pname i
    | _ => throwError "a search's value"
  let a := s!"a{j}"
  let pl := s!"prefixLen (fun _ v => v ≠ {s}) {a}"
  let X := s!"s.{x}.toNat"
  let X0 := s!"s0.{x}.toNat"
  let pinned (sv : String) := (ctx.fields.filter (· != x)).map fun f => s!"{sv}.{f} = s0.{f}"
  let facts : Array Fact := ((pinned "s").map ({ text := · })) ++
    #[{ text := s!"{X0} ≤ {X}" }, { text := s!"{X} ≤ {X0}" }, { text := s!"{X} ≤ {pl}" },
      { text := s!"{pl} < {a}.length" }]
  let label := exitLabelFact ns againName (exitLabels exits)
  let plain := paths.any (·.st.tick)
  let owned := #[Owned.atom s!"up (arr {← pname j} {a})"] ++ if plain then #[Owned.plain] else #[]
  let entry := s!"({a} : List {paren ty}) "
  return {
    name, again := againName, binders, tbinders, args, run, triple, loc, entry, vargs := s!"{a} ",
    measEntry := entry, measArgs := s!"{a} ", facts, owned, meas := s!"{pl} - {X}", exit,
    postFacts := #[label] ++ pinned "r.2" ++ #[s!"r.2.{x}.toNat = {pl}"], postCells := #[],
    imports := #[`ZigLean.Sep.Mem.Arr, `ZigLean.Sep.Inv.Prefix], fam? := some "prefix",
    doc := s!"/-- The invariant of `{name}`, a search: `{x}` goes up by 1 while item `{x}` of \
      `{← pname j}` is not `{s}`.\n`s0` holds the locals at loop entry.\n`{a}` are the items of \
      `{← pname j}`; those below `{x}` are not `{s}` (`prefixLen`). -/\n" }

/-- `s` under its casts (each one keeps the value). -/
partial def Sym.core : Sym → Sym
  | .widen a | .toSigned _ a => a.core
  | s => s

/-- The test `c` with the outcome `o` as an equation of two values: whether they are equal on the
path, and the two. A wrapping difference compared with 0 (`a -% b != 0`) compares its operands. -/
def eqTest? (c : Sym) (o : Bool) : Option (Bool × Sym × Sym) := do
  let (eq, a, b) ← match c with
    | .eq a b => some (true, a, b)
    | .ne a b => some (false, a, b)
    | _ => none
  let (a, b) := match a, b with
    | .subWrap p q, .lit 0 | .lit 0, .subWrap p q => (p, q)
    | _, _ => (a, b)
  return (eq == o, a.core, b.core)

/-- The constructor that an exit returns, with its payload. -/
def exitCtor (res : Sym) : MetaM (Name × Option Sym) := do
  match res with
  | .ctor c a => return (c, some a)
  | .val e =>
    let some c := e.getAppFn.constName? | throwError "an exit that is not a constructor"
    match e.getAppArgs with
    | #[] => return (c, none)
    | #[a] => return (c, some (.val a))
    | _ => throwError "an exit constructor {c} with several fields"
  | _ => throwError "an exit that is not a constructor"

/-- The bound `b` of a loop's test as `Nat` text at the locals `sv`: an unchanged local, a word
parameter, a literal, or the length of a slice or array parameter. -/
def boundText (xs : Array Expr) (x : Name) (b : Sym) (sv : String) : MetaM String := do
  match b with
  | .local y => if y == x then throwError "a bound that is the counter" else return s!"{sv}.{y}.toNat"
  | .param i =>
    unless (bitVecWidth? (← inferType xs[i]!)).isSome do throwError "a bound that is not a word"
    return s!"{← paramName xs i}.toNat"
  | .lit n => return toString n
  | .slen i => return s!"{← paramName xs i}.len.toNat"
  | .asize i => return s!"{← paramName xs i}.size"
  | _ => throwError "a bound that is not a local, a parameter, a literal or a length"

/-- **A comparison** (the prefix family's bounded instance): an index local `x` goes up by 1 below a
bound while a test of the items at `x` holds, with a side exit where it fails: two items are equal
(`while (i < n) : (i += 1) if (a[i] != b[i]) return …`, `memcmp`, the loop of `std.mem.eql`), or an
item differs from (or equals) a value (a bounded scalar search). The test may compare the items'
wrapping difference with 0. An item is one of a region at a pointer or slice parameter, which the
invariant owns, or of an array parameter of a pure function. The body reads those items and nothing
else, and writes `x` only.

The content fact is `x ≤ prefixLen P as` (`P k v`: the test holds of item `v` at `k`); the entry
obligations are that the bound is within the items. The measure is the iterations left, `min` of the
bound and the prefix's end, minus `x`. The exit post says by which exit the loop left: at the bound
(which the prefix reaches), or at the prefix's end below it, with the side exit's payload as a value
of the items there. -/
def cmpCand (ns : Name) (ctx : Ctx) (again : Expr → MetaM Bool) (paths : Array Path) (xs : Array Expr)
    (name againName binders tbinders args run triple loc exit : String) : MetaM Cand := do
  let (c, exits) ← splitPaths again paths
  let (x, v) ← soleWrite ctx.fields c
  unless v.split == (.local x, 1) do throwError "a comparison whose index `{x}` does not go up by 1"
  let some (cnd, o) := c.st.cond | throwError "a comparison without a test"
  let some (rel, b) := relOf x cnd o | throwError "a comparison whose first test is not of its index `{x}`"
  unless rel == .lt || rel == .ne do throwError "a comparison under `{x} {rel.text} …`"
  let some (tst, ot) := c.st.cond2 | throwError "a comparison without a test of the items"
  let some (eq, l, r) := eqTest? tst ot | throwError "a second test that is not `==` or `!=`"
  -- the two exits: at the bound, and where the items' test fails
  let #[atBound] := exits.filter (·.st.cond2.isNone) | throwError "a comparison without one exit at its bound"
  let #[atSide] := exits.filter (·.st.cond2.isSome) | throwError "a comparison without one side exit"
  unless atBound.st.cond == some (cnd, !o) && atSide.st.cond == some (cnd, o) &&
      atSide.st.cond2 == some (tst, !ot) && exits.all (·.idle ctx.fields) do
    throwError "an exit guarded by another test, or that adds or changes a local"
  unless c.st.checked.all (· == v) do throwError "an add besides the index's step"
  for p in paths do
    unless p.st.cells.isEmpty && p.st.nodeOps.isEmpty && p.st.itemOps.isEmpty &&
        !p.st.innerSteps && p.st.hdrs.isEmpty do
      throwError "a comparison that accesses other memory or calls"
  let pname := paramName xs
  -- the regions, each with its items' type
  let mut regions : Array (Nat × String) := #[]
  for op in paths.flatMap (·.st.scans) do
    unless op.idx == .local x do throwError "an item at another index than `{x}`"
    unless bitVecWidth? op.ty == some (8 * op.size) do throwError "an item whose size is not its word's"
    unless [1, 2, 4, 8, 16].contains op.size && op.align == op.size do
      throwError "an item loaded at an alignment other than its size's ({toString op.align}, size {toString op.size})"
    let ty := toString (← ppExpr op.ty)
    match regions.find? (·.1 == op.param) with
    | some (_, ty') => unless ty == ty' do throwError "a region read at two item types"
    | none => regions := regions.push (op.param, ty)
  -- the items of the parameter `j`, as a list, and their number
  let items (j : Nat) : MetaM (String × String) := do
    if regions.any (·.1 == j) then return (s!"a{j}", s!"a{j}.length")
    unless (bitVecWidth? (← whnf (← inferType xs[j]!)).appArg!).isSome do
      throwError "items that are not words"
    return (s!"{← pname j}.toList", s!"{← pname j}.size")
  let item? (s : Sym) : Option Nat := match s with
    | .pval j i | .aval j i => if i == .local x then some j else none
    | _ => none
  let (first, others, pred) ← match item? l, item? r with
    | some i, some j =>
      unless eq do throwError "a comparison that goes on while two items differ"
      pure (i, #[j], s!"(fun k v => {(← items j).1}[k]? = some v)")
    | none, none => throwError "a second test that is not of an item at `{x}`"
    | i?, j? =>
      let j := (i? <|> j?).getD 0
      let ity ← if let some (_, ty) := regions.find? (·.1 == j) then pure ty
        else toString <$> ppExpr (← whnf (← inferType xs[j]!)).appArg!
      let s ← match if i?.isSome then r else l with
        | .lit n => pure s!"({n} : {ity})"
        | .param i => do
          unless toString (← ppExpr (← inferType xs[i]!)) == ity do
            throwError "an item compared with a value of another type"
          pname i
        | _ => throwError "an item compared with a value that is not a literal or a loop parameter"
      pure (j, #[], s!"(fun _ v => v {if eq then "=" else "≠"} {s})")
  let pl := s!"prefixLen {pred} {(← items first).1}"
  let bound ← boundText xs x b "s"
  let boundPost ← boundText xs x b "r.2"
  let X := s!"s.{x}.toNat"
  let X0 := s!"s0.{x}.toNat"
  let XR := s!"r.2.{x}.toNat"
  let pinned (sv : String) := (ctx.fields.filter (· != x)).map fun f => s!"{sv}.{f} = s0.{f}"
  let mut texts := pinned "s" ++ #[s!"{X0} ≤ {X}", s!"{X} ≤ {X0}", s!"{X} ≤ {bound}", s!"{X} ≤ {pl}"]
  for j in #[first] ++ others do
    let within := s!"{bound} ≤ {(← items j).2}"
    unless texts.contains within do texts := texts.push within
  -- the index checks: the bound within each length they check
  for (g, ok) in paths.flatMap (·.st.guards) do
    let .lt (.local y) len := g | throwError "a check that is not of the index `{x}`"
    unless ok && y == x do throwError "a check that is not of the index `{x}`"
    let within := s!"{bound} ≤ {← boundText xs x len "s"}"
    unless len == b || texts.contains within do texts := texts.push within
  -- a value of the items at the exit's index, as a term (a side exit's payload)
  let rec value : Sym → MetaM String
    | .val e => paren <$> ppLine e
    | .local f => return s!"r.2.{f}"
    | .param i => pname i
    | .toSigned m a => return s!"(BitVec.ofInt {m} (Zig.val false {← value a}))"
    | .subWrap a b => return s!"(Zig.subWrap {← value a} {← value b})"
    | .ctor d a => return s!"({relName ns d} {← value a})"
    | s => do
      let some j := item? s | throwError "an exit's payload that is not a value of the items"
      return s!"({(← items j).1}.getD {XR} 0)"
  let arm (p : Path) (facts : List String) : MetaM (Name × String × String) := do
    let (d, payload?) ← exitCtor p.res
    let label := s!".{d.componentsRev.head!}"
    match payload? with
    | none => return (d, label, " ∧ ".intercalate facts)
    | some a => return (d, s!"{label} w", " ∧ ".intercalate (facts ++ [s!"w = {← value a}"]))
  let (d, lb, atB) ← arm atBound [s!"{XR} = {boundPost}", s!"{boundPost} ≤ {pl}"]
  let (d', ls, atS) ← arm atSide [s!"{XR} = {pl}", s!"{pl} < {boundPost}"]
  let arms := if d == d' then s!"| {lb} => ({atB}) ∨ ({atS})" else s!"| {lb} => {atB}\n        | {ls} => {atS}"
  let owned ← regions.mapM fun (j, _) => do
    let isSlice := (← inferType xs[j]!).isConstOf `Zig.Slice
    return Owned.atom s!"up (arr {← pname j}{if isSlice then ".ptr" else ""} a{j})"
  let entry := String.join (regions.toList.map fun (j, ty) => s!"(a{j} : List {paren ty}) ")
  let vargs := String.join (regions.toList.map fun (j, _) => s!"a{j} ")
  return {
    name, again := againName, binders, tbinders, args, run, triple, loc, entry, vargs,
    measEntry := entry, measArgs := vargs, facts := texts.map ({ text := · }),
    owned := owned ++ if paths.any (·.st.tick) then #[Owned.plain] else #[],
    meas := s!"Min.min {paren bound} ({pl}) - {X}", exit,
    postFacts := pinned "r.2" ++ #[s!"(match r.1 with\n        {arms}\n        | _ => False)"], postCells := #[],
    imports := (if regions.isEmpty then #[] else #[`ZigLean.Sep.Mem.Arr]) ++ #[`ZigLean.Sep.Inv.Prefix],
    fam? := some "prefix-bounded",
    doc := s!"/-- The invariant of `{name}`, a comparison: `{x}` goes up by 1 below `{bound}` while \
      `{pred}` holds of item `{x}`.\n`s0` holds the locals at loop entry; the items below `{x}` pass \
      the test (`prefixLen`). -/\n" }

/-- How far a loop's counter moves in one iteration (the stride family). -/
inductive Stride where
  /-- By the literal `k ≥ 2`, up or down. -/
  | lit (k : Nat) (down : Bool)
  /-- Up by a value that the loop does not write. -/
  | sym (t : Sym)
  /-- Up by a chunk: the smaller of what is left to the bound and `cap`. -/
  | chunk (cap : Sym)

/-- The counter of a stride loop (a local that the repeating path tests and moves) and its stride;
none if the counter moves by 1 or no such local exists. -/
def strideOf? (fields : Array Name) (c : Path) : Option (Name × Stride) := do
  let (cnd, _) ← c.st.cond
  (c.st.locals.zip fields).findSome? fun (v, x) => do
    guard (v != .local x && cnd.mentions x)
    let (base, k) := v.split
    if base == .local x then
      guard (k.natAbs ≥ 2)
      return (x, .lit k.natAbs (k < 0))
    let t ← match v with
      | .add (.local y) t | .add t (.local y) => if y == x then some t.core else none
      | _ => none
    match t with
    | .min p q =>
      let left (s : Sym) := s.core matches .sub _ (.local _) && s.mentions x
      if left p && !q.mentions x then return (x, .chunk q.core)
      if left q && !p.mentions x then return (x, .chunk p.core)
      none
    | t => do guard !(t.mentions x); return (x, .sym t)

/-- **A stride loop**: a counter `x` that an iteration moves by something else than 1: by a literal
`k` (up under `<`/`<=`, down under `>`/`>=`), up by a value `t` that the loop does not write
(`while (i < n) : (i += step)`), or up by a chunk, `@min` of what is left to the bound and a cap (a
chunked copy). The body may add constants to cells when the number of iterations is a function of
the counter (a literal stride or cap); it writes no other local.

The invariant has the counter's distance from its entry value (a multiple of the stride, or the
bound for a chunk), that it passes the bound by less than one stride, and the facts that its step
needs: it does not wrap, and a stride that is not a literal is not 0 (entry obligations). Unlike a
counted loop's counter, `x` may start past its bound. The measure is the iterations left, or the
distance left for a stride that is not a literal. The exit post has the same facts past the bound,
which determine the counter. -/
def strideCand (ns : Name) (ctx : Ctx) (again : Expr → MetaM Bool) (paths : Array Path) (xs : Array Expr)
    (x : Name) (stride : Stride) (width : Nat)
    (name againName binders tbinders args run triple loc exit : String) : MetaM Cand := do
  let (c, exits) ← splitPaths again paths
  let (y, v) ← soleWrite ctx.fields c
  unless y == x do throwError "a stride loop that writes another local than its counter"
  let some (cnd, o) := c.st.cond | throwError "a stride loop without a test"
  let some (rel, b) := relOf x cnd o | throwError "a stride loop that is not guarded by a test of `{x}`"
  let down := stride matches .lit _ true
  let isChunk := stride matches .chunk _
  unless (if down then rel == .gt || rel == .ge else rel == .lt || rel == .le && !isChunk ||
      rel == .ne && isChunk) do
    throwError "a stride loop under `{x} {rel.text} …`"
  for p in exits do
    unless p.st.cond == some (cnd, !o) && p.idle ctx.fields && p.st.cells.all (!·.stored) do
      throwError "an exit guarded by another test, or that adds, writes or changes a local"
  for p in paths do
    unless p.st.nodeOps.isEmpty && p.st.itemOps.isEmpty && p.st.scans.isEmpty &&
        !p.st.innerSteps && p.st.hdrs.isEmpty && p.st.guards.isEmpty do
      throwError "a stride loop that accesses items or nodes, checks an index or calls"
    unless p.st.cells.all fun cell => cell.loc.item.isNone && c.st.cells.any (·.loc == cell.loc) do
      throwError "a stride loop that accesses an item, or a cell only at an exit"
  if let .chunk _ := stride then
    let what : Sym := .sub b (.local x)
    unless c.st.checked.contains what do throwError "a chunk that is not of what is left to the bound"
  -- a value that the loop does not write, at the entry locals
  let fixed : Sym → MetaM String
    | .lit n => return toString n
    | .local f => return s!"s0.{f}.toNat"
    | .param i => return s!"{← paramName xs i}.toNat"
    | _ => throwError "a stride that is not a literal, a parameter or a local"
  let bText ← boundText xs x b "s"
  let bPost ← boundText xs x b "r.2"
  let bEntry ← boundText xs x b "s0"
  let one := if rel == .le || rel == .gt then " + 1" else ""
  let X := s!"s.{x}.toNat"
  let X0 := s!"s0.{x}.toNat"
  let XR := s!"r.2.{x}.toNat"
  let (K, lit?) ← match stride with
    | .lit k _ => pure (toString k, some k)
    | .sym t => pure (← fixed t, none)
    | .chunk cap => pure (← fixed cap, match cap with | .lit k => some k | _ => none)
  if lit? == some 0 then throwError "a chunk of at most 0"
  -- at the counter `X` and the bound `B` (with the `+ 1` of `<=`/`>`): the counter's facts, the
  -- iterations left and those done
  let onWay (X B : String) : Array String :=
    let dist := if down then s!"({X0} - {X})" else s!"({X} - {X0})"
    let side := if down then s!"{X} ≤ {X0}" else s!"{X0} ≤ {X}"
    let mult := match stride, lit? with
      | .chunk _, some k => #[s!"({dist} % {k} = 0 ∨ {X} = {B})"]
      | _, some k => #[s!"{dist} % {k} = 0"]
      | _, none => #[]
    let near := if isChunk then #[] else
      #[if down then s!"({X} = {X0} ∨ {B} ≤ {X} + {K})" else s!"({X} = {X0} ∨ {X} < {B} + {K})"]
    #[side] ++ near ++ mult
  let left (X B : String) : String := match lit? with
    | none => s!"{B} - {X}"
    | some k => if down then s!"({X} + {k} - {paren B}) / {k}" else s!"({B} - {X} + {k - 1}) / {k}"
  let done (X : String) : String := match lit? with
    | some k => if down then s!"(({X0} - {X}) / {k})" else s!"(({X} - {X0} + {k - 1}) / {k})"
    | none => ""
  let B := s!"{bText}{one}"
  -- what the step needs: it does not wrap (a step down from a literal bound is decided here), a
  -- stride that is not a literal is positive
  let mut needs := if lit?.isNone then #[s!"0 < {K}"] else #[]
  match down, b, lit? with
  | true, .lit n, some k =>
    if n + (if one == "" then 0 else 1) < k then
      throwError "a stride that steps below 0 under `{x} {rel.text} {n}`"
  | true, _, _ => needs := needs.push s!"{K} ≤ {B}"
  | false, _, _ => needs := needs.push (if isChunk then s!"{X} ≤ {B}" else s!"{B} + {K} ≤ 2 ^ {width}")
  let pinned (sv : String) := (ctx.fields.filter (· != x)).map fun f => s!"{sv}.{f} = s0.{f}"
  let mut facts : Array Fact := (pinned "s" ++ onWay X B ++ needs).map ({ text := · })
  let atExit := if isChunk then s!"{XR} = {bPost}"
    else if down then s!"{XR} < {bPost}{one}" else s!"{bPost}{one} ≤ {XR}"
  let post := #[exitLabelFact ns againName (exitLabels exits)] ++ pinned "r.2" ++ #[atExit] ++
    onWay XR s!"{bPost}{one}"
  -- the cells: read only, or up by a constant per iteration
  let mut owned := #[]
  let mut postCells : Array (Nat × String) := #[]
  let mut entry := ""
  let mut vargs := ""
  let mut sums : Array Sym := #[v, .sub b (.local x)]
  for h : k in [0:c.st.cells.size] do
    let cell := c.st.cells[k]
    let p ← paramName xs cell.loc.param
    let ty := toString (← ppExpr cell.ty)
    entry := entry ++ s!"(v{k} : {ty}) "
    vargs := vargs ++ s!"v{k} "
    if !cell.stored then owned := owned.push (.read s!"up (pts {p} {cell.align} v{k})"); continue
    let mut inc := 0
    for t in cell.val.summands do
      if t == .cell cell.loc then continue
      let .lit n := t | throwError "a cell of a stride loop that does not go up by a constant"
      inc := inc + n
    unless (cell.val.summands.filter (· == .cell cell.loc)).size == 1 do
      throwError "a cell that does not go up from its value (the body overwrites it)"
    if lit?.isNone then
      throwError "a cell written in a loop whose stride is not a literal (its iterations are not a \
        linear function of the counter)"
    sums := sums ++ cell.val.partialSums (.cell cell.loc)
    let times := if inc == 1 then "" else s!"{inc} * "
    facts := facts.push { text := s!"v{k}.toNat + {times}({left X0 s!"{bEntry}{one}"}) < 2 ^ {cell.width}" }
    facts := facts.push { text := s!"v.toNat = v{k}.toNat + {times}{done X}", cell? := some (k, ty) }
    postCells := postCells.push (k, s!"v.toNat = v{k}.toNat + {times}{done XR}")
    owned := owned.push (.written k ty s!"up (pts {p} {cell.align} v)")
  unless c.st.checked.all sums.contains do
    throwError "an add or subtraction that the counter's and the cells' bounds do not cover"
  if paths.any (·.st.tick) then owned := owned.push .plain
  let how := match stride with
    | .chunk _ => s!"up by at most {K} per iteration, to `{bText}`"
    | _ => s!"{if down then "down" else "up"} by {K} per iteration while `{X} {rel.text} {bText}`"
  return {
    name, again := againName, binders, tbinders, args, run, triple, loc, entry, vargs, measEntry := "",
    measArgs := "", facts, owned, meas := left X B, exit, postFacts := post, postCells,
    fam? := some "stride",
    doc := s!"/-- The invariant of `{name}`, a stride loop: `{x}` goes {how}.\n`s0` holds the locals \
      at loop entry, `vₖ` a cell's value there. -/\n" }

/-- The recursive group of the definition `n` (a function whose calls through a vtable can reach itself, and the
bodies of its loops: `partial_fixpoint`), with the code of `n` by the group's equations. -/
def groupOf? (n : Name) : MetaM (Option Lean.Elab.PartialFixpoint.EqnInfo) :=
  return Lean.Elab.PartialFixpoint.eqnInfoExt.find? (← getEnv) n

/-- The code of the definition `n` as the translator writes it: a definition's value, and for a member of a
recursive group its equation's right side, which names the members (its value runs them through the group's
fixed point). `none` for any other constant. -/
def codeOf? (n : Name) : MetaM (Option Expr) := do
  if let some g ← groupOf? n then return some g.value
  let some (.defnInfo d) := (← getEnv).find? n | return none
  return some d.value

/-- The loops that `e` runs: each `Zig.loop (body …) again` as the body's definition and the
exit test, read off the term (no naming convention). A loop whose test is not a constant is an error, and
so is one whose body is not an applied definition. -/
def loopApps (e : Expr) : MetaM (Array (Name × Name)) := do
  let out ← IO.mkRef #[]
  e.forEachWhere (·.isAppOfArity `Zig.loop 7) fun l =>
    match l.getArg! 5 |>.getAppFn.constName?, l.getArg! 6 |>.constName? with
    | some b, some a => out.modify (·.push (b, a))
    | none, some a => throwError "a `Zig.loop` whose body is not an applied definition (its exit test: {a})"
    | _, none => throwError "a `Zig.loop` whose exit test is not a definition: {l}"
  out.get

/-- A parameter of a translated function that is a single-item pointer to a struct: its index, the pointer's
alignment, the struct's name, its fields as `(offset, name)` in declaration order, and by offset the item of each
field that is a slice or an optional pointer. -/
structure Pointee where
  param : Nat
  align : Nat
  struct : String
  fields : Array (Nat × String)
  items : Array (Nat × Item)
  deriving FromJson

/-- A translated function: its definition without the namespace, its name in the source, and its parameters
that point to structs. -/
structure SourceFn where
  definition : String
  source : String
  pointees : Array Pointee
  deriving FromJson

/-- What the compiler says of the program's names and types, in the source's names (`--headers`,
`scripts/invgen.py`: the canonical AIR of the module's functions). -/
structure Pointees where
  functions : Array SourceFn := #[]
  /-- The field names of each struct of the program. -/
  structs : Array (Array String) := #[]
  deriving FromJson, Inhabited

/-- `S` is a structure whose fields, in order, can be the translation of the source's `fields` (`Spells`). -/
def spelledFields (env : Environment) (S : Name) (fields : Array String) : Bool :=
  isStructure env S &&
    let names := getStructureFields env S
    names.size == fields.size && (fields.zip names).all fun (raw, n) => Spells raw n.getString!

/-- The structure of `among` that is the translation of the struct with the fields `fields` (`spelledFields`),
in a program with the structs `all`; an error if that is not one structure, or if it can be the translation of
another struct too. -/
def headerStruct (env : Environment) (among : Array Name) (fields : Array String) (all : Array (Array String)) :
    Except String Name := do
  let structs := among.filter (spelledFields env · fields)
  let #[S] := structs | throw s!"it is {structs.size} translated structures, not one"
  if let some other := all.find? fun o => o != fields && spelledFields env S o then
    throw s!"`{S}` can be the struct with the fields {other} as well"
  return S

/-- The definitions of `module` with their code (`codeOf?`). Left out are the compiler's copy of a recursive
definition (`f._unsafe_rec`) and a recursive group's fixed point, which runs the members' bodies unnamed: they
are read off the members. -/
def codesOf (module : Name) : MetaM (Array (Name × Expr)) := do
  let env ← getEnv
  let some idx := env.getModuleIdx? module | throwError "module {module} is not imported"
  let names := env.header.moduleData[idx.toNat]!.constNames
  let fixed ← names.filterMapM fun n => return (← groupOf? n).map (·.declNameNonRec)
  names.filterMapM fun n => do
    if let .str _ "_unsafe_rec" := n then return none
    if fixed.contains n then return none
    return (← codeOf? n).map (n, ·)

/-- The definition of `module` that runs the loop `body` (`Zig.loop (body xs) again`), with the
index of its parameter that each argument `xs` is (`none`: an argument that is not a parameter). -/
def applierOf (module body : Name) : MetaM (Option (Name × Array (Option Nat))) := do
  if ((← getEnv).getModuleIdx? module).isNone then return none
  for (n, code) in ← codesOf module do
    unless (← loopApps code).any (·.1 == body) do continue
    return ← lambdaTelescope (nameInsts 0 code) fun ys v => do
      let out ← IO.mkRef (none : Option (Array (Option Nat)))
      v.forEachWhere (·.isAppOfArity `Zig.loop 7) fun l => do
        let b := l.getArg! 5
        if b.getAppFn.constName? == some body then
          out.set (some (b.getAppArgs.map fun a => ys.idxOf? a.consumeMData))
      return (← out.get).map (n, ·)
  return none

/-- The header struct that parameter `j` of the definition `D` (a function, or a loop body run by
one) points to, by the compiler's type of the function's parameter (`pointees`): the translated
structure of `module` whose fields are the struct's, by name and in order (`headerStruct`). A loop body's
parameter is followed to the function that runs it. -/
partial def headerOf (ns module : Name) (pointees : Pointees) (D : Name) (j : Nat) :
    MetaM (Option Header) := do
  match pointees.functions.find? (·.definition == relName ns D) with
  | some fn =>
    let some p := fn.pointees.find? (·.param == j) | return none
    let env ← getEnv
    let some idx := env.getModuleIdx? module | return none
    let names := p.fields.map (·.2)
    let S ← match headerStruct env env.header.moduleData[idx.toNat]!.constNames names pointees.structs with
      | .ok S => pure S
      | .error why => throwError "the struct that parameter {j} of `{relName ns D}` points to (fields {names}): {why}"
    let fs ← withLocalDeclD `h (.const S []) fun h => (p.fields.zip (getStructureFields env S)).mapM
      fun ((off, _), f) => return (off, f, ← inferType (mkApp (.const (S ++ f) []) h))
    return some { struct := S, source := p.struct, align := p.align, fields := fs, items := p.items }
  | none =>
    let some (A, args) ← applierOf module D | return none
    let some (some j') := args[j]? | return none
    headerOf ns module pointees A j'

/-- The candidate invariant, measure and exit post of the loop `body` (the definition run by
`Zig.loop`) with exit test `again`; throws why there are none. -/
def candLoop (ns body again : Name) (module : Name := .anonymous) (pointees : Pointees := {}) : MetaM Cand := do
    let some (.defnInfo d) := (← getEnv).find? body | throwError "not a definition"
    lambdaTelescope (nameInsts 0 d.value) fun xs code => do
      let ty ← inferType code
      -- (a pure function's body, by its declared type: `Zig.M` is an abbreviation)
      let declTy ← instantiateForall d.type xs
      -- a body of `MM σ ε` (checked in `FTotalTriple`), of `CM Tgt σ ε` (in `CTriple`) or of a pure
      -- function's `M σ ε` (its run lifted into memory, `StateT.lift`, in `FTotalTriple`)
      let (σ, ε, triple, lift) ←
        if ty.isAppOfArity `Zig.MM 2 then pure (ty.getArg! 0, ty.getArg! 1, "FTotalTriple", false)
        else if ty.isAppOfArity `Zig.CM 3 then pure (ty.getArg! 1, ty.getArg! 2, "CTriple", false)
        else if declTy.isAppOfArity `Zig.M 2 then pure (declTy.getArg! 0, declTy.getArg! 1, "FTotalTriple", true)
        else throwError "not a loop body of `Zig.MM`, `Zig.CM` or `Zig.M`"
      let some structName := σ.constName? | throwError "locals that are not a structure"
      let exit ← match ε.constName? with
        | some n => pure (relName ns n)
        | none => toString <$> ppExpr ε
      unless isStructure (← getEnv) structName do throwError "locals that are not a structure"
      for x in xs do
        let n := (← x.fvarId!.getDecl).userName
        if n.hasMacroScopes || reserved n then throwError "a parameter named {n}"
      let fields := getStructureFields (← getEnv) structName
      -- the pointer parameters that point to a header struct (`headerOf`)
      let mut headers := #[]
      for h : j in [0:xs.size] do
        if (← inferType xs[j]).isConstOf `Zig.Ptr then
          if let some hd ← headerOf ns module pointees body j then headers := headers.push (j, hd)
      let ctx : Ctx := { structName, fields, params := xs.map (·.fvarId!),
                         arrays := ← arraysOf xs code, headers, terms := true }
      let st : St := { locals := fields.map .local }
      let paths ← exec ctx st code
      -- a term that the reading does not know may be the new value of a local only (a fold)
      for p in paths do
        let st := p.st
        let others := (#[st.cond, st.cond2].filterMap id ++ st.guards).map (·.1) ++ #[p.res] ++
          st.cells.map (·.val) ++ st.nodeOps.flatMap (fun o => #[o.node] ++ o.store?.toArray) ++
          st.itemOps.flatMap (fun o => #[o.idx] ++ o.store?.toArray) ++ st.scans.map (·.idx)
        if let some e := others.findSome? Sym.unread? then
          lambdaTelescope e fun _ b => throwError "an unsupported term: {b}"
      let isAgain (e : Expr) : MetaM Bool := do
        return (← whnf (mkApp (.const again []) e)).isConstOf ``Bool.true
      -- The text.
      -- (`binders`: of the definitions, all explicit, as `@[fsym_inv]` wants them; `tbinders`: of
      -- the check's theorem, where an instance parameter is an instance)
      let mut binders := ""
      let mut tbinders := ""
      let mut args := ""
      for x in xs do
        let decl ← x.fvarId!.getDecl
        let ty ← ppLine decl.type
        binders := binders ++ s!"({decl.userName} : {ty}) "
        tbinders := tbinders ++ (if decl.binderInfo.isInstImplicit then s!"[{decl.userName} : {ty}] "
          else s!"({decl.userName} : {ty}) ")
        args := args ++ s!"{decl.userName} "
      -- (qualified from the root, as in `Cand.check`; all of the parameters given)
      let run := s!"@_root_.{body} {args}"
      let loc := relName ns structName
      let fieldTy (f : Name) : MetaM Expr := withLocalDeclD `s (.const structName []) fun s =>
        inferType (mkApp (.const (structName ++ f) []) s)
      -- a loop that tests an optional pointer is a list walk, any other a counted loop
      if paths.any (·.st.cond.any (· matches (.isSome _, _))) then
        let w ← listWalk ctx isAgain fieldTy paths
        return { ← listCand ns (relName ns body) (relName ns again) binders tbinders args run triple loc
          exit w with lift }
      -- a loop with a second test is a comparison (the prefix family with a bound)
      if paths.any (·.st.cond2.isSome) then
        return { ← cmpCand ns ctx isAgain paths xs (relName ns body) (relName ns again) binders tbinders
          args run triple loc exit with lift }
      -- a loop whose counter moves by something else than 1
      if let #[c] := ← paths.filterM fun p => do
          match p.res with | .val e => isAgain e | _ => return false then
        if let some (x, stride) := strideOf? fields c then
          let some width := bitVecWidth? (← fieldTy x) | throwError "a counter that is not a word"
          return { ← strideCand ns ctx isAgain paths xs x stride width (relName ns body) (relName ns again)
            binders tbinders args run triple loc exit with lift }
      -- a loop that loads items of a region by a value index is a search (the prefix family)
      if paths.any (!·.st.scans.isEmpty) then
        return { ← scanCand ns ctx isAgain paths xs (relName ns body) (relName ns again) binders tbinders
          args run triple loc exit with lift }
      let c ← counted ctx isAgain paths
      let pname := paramName xs
      let x := c.counter
      -- The cells: each one the body accesses, and each item of an array up to the last one it
      -- accesses (an item it does not access is one it only reads).
      let mut cells := c.cells
      for (j, sz) in ctx.arrays do
        let items := cells.filter (·.1.loc.param == j)
        let some (first, _) := items[0]? | continue
        unless items.all (fun (cell, _) => cell.ty == first.ty && cell.align == first.align) do
          throwError "an array whose items are accessed at two types or alignments"
        unless first.width == 8 * sz do throwError "an array whose item size is not its word's"
        let last := items.foldl (fun m (cell, _) => max m (cell.loc.item.getD 0)) 0
        for i in [0:last + 1] do
          unless items.any (·.1.loc.item == some i) do
            let loc : Loc := { param := j, item := some i }
            cells := cells.push ({ first with loc, val := .cell loc, stored := false }, {})
      -- Each cell's type, and its entry value `vₖ` as a binder (the measure binds the bound's);
      -- then the rest `tⱼ` of each array `j` after the items the body reaches.
      let tys ← cells.mapM fun (cell, _) => return toString (← ppExpr cell.ty)
      let binder (k : Nat) := s!"(v{k} : {tys[k]!}) "
      let arrs := (ctx.arrays.filterMap fun (j, _) => (cells.findIdx? (·.1.loc.param == j)).map (j, ·))
      let entry := String.join ((List.range tys.size).map binder) ++
        String.join (arrs.toList.map fun (j, k) => s!"(t{j} : List {paren tys[k]!}) ")
      let vargs := String.join ((List.range tys.size).map (s!"v{·} ")) ++
        String.join (arrs.toList.map (s!"t{·.1} "))
      -- The headers the body reads, each one cell at its entry value `hᵢ`, and the item move's
      -- entry items `aᵢ` (its slice `hᵢ.f`).
      let hdrs := ctx.headers.filter fun (i, _) => paths.any (·.st.hdrs.contains i)
      let hdrBinder (i : Nat) (h : Header) := s!"(h{i} : {relName ns h.struct}) "
      let fieldOf (i k : Nat) : MetaM (Name × Expr) := do
        let some (_, h) := ctx.headers.find? (·.1 == i) | throwError "a header"
        let some (_, f, ty) := h.fields.find? (·.1 == k) | throwError "a header's field"
        return (f, ty)
      let moveText? ← c.move?.mapM fun m => do
        let (i, k) := m.slice
        return (i, s!"h{i}.{(← fieldOf i k).1}", toString (← ppExpr m.ty))
      let entry := entry ++ String.join (hdrs.toList.map fun (i, h) => hdrBinder i h) ++
        (moveText?.map fun (i, _, ty) => s!"(a{i} : List {paren ty}) ").getD ""
      let vargs := vargs ++ String.join (hdrs.toList.map (s!"h{·.1} ")) ++
        (moveText?.map (s!"a{·.1} ")).getD ""
      let boundCell? := cells.findIdx? fun (cell, _) => c.bound == .cell cell.loc
      let boundHdr? : Option (Nat × Header) := match c.bound with
        | .hfield i _ => hdrs.find? (·.1 == i)
        | _ => none
      let measEntry := (boundCell?.map binder).getD "" ++ (boundHdr?.map fun (i, h) => hdrBinder i h).getD ""
      let measArgs := (boundCell?.map (s!"v{·} ")).getD "" ++ (boundHdr?.map (s!"h{·.1} ")).getD ""
      let (bound, boundName) ← match c.bound with
        | .local y => pure (s!"s.{y}.toNat", y.toString)
        | .param i => do
          unless (bitVecWidth? (← inferType xs[i]!)).isSome do throwError "a bound that is not a word"
          let p ← pname i
          pure (s!"{p}.toNat", p)
        | .lit n => pure (toString n, toString n)
        | .slen i => do
          unless (← inferType xs[i]!).isConstOf `Zig.Slice do throwError "a length of a value that is not a slice"
          let p ← pname i
          pure (s!"{p}.len.toNat", s!"{p}.len")
        | .cell l => do
          let some k := boundCell? | throwError "a bound cell"
          pure (s!"v{k}.toNat", cellName (← pname l.param) l)
        | .hfield i k => do
          let (f, ty) ← fieldOf i k
          unless (bitVecWidth? ty).isSome do throwError "a bound that is not a word"
          pure (s!"h{i}.{f}.toNat", s!"{← pname i}.{f}")
        | .asize i => do pure (s!"{← pname i}.size", s!"{← pname i}.len")
        | _ => throwError "a bound"
      -- the bound at the locals `sv` (`bound` is at `s`)
      let boundAt (sv : String) := match c.bound with
        | .local y => s!"{sv}.{y}.toNat"
        | _ => bound
      -- `X` the counter, `X0` its entry value: the loop counts `total` iterations in all, and its
      -- measure is `left`.
      let X := s!"s.{x}.toNat"
      let X0 := s!"s0.{x}.toNat"
      -- the other locals at their entry values, at the locals `sv`
      -- (not the scratch locals: the body sets them before it reads them)
      -- (nor the accumulators and the stepped locals: their facts are their own)
      let moved := c.accs.map (·.1) ++ c.steps.map (·.1) ++ c.folds.map (·.1)
      let pinned (sv : String) := (fields.filter fun f => f != x && !c.scratch.contains f &&
          !moved.contains f).map
        fun f => s!"{sv}.{f} = s0.{f}"
      let mut facts : Array Fact := (pinned "s").map ({ text := · })
      -- The counter runs from `X0` to the value it exits at: the bound, or one past it for
      -- `<=`/`>=` (`one`), where the counter's last step must not wrap (`noWrap`; a literal bound
      -- that makes it false is outside the family). Which side of `X0` it stays on is left to
      -- Houdini: both are candidates (true at entry), and the step keeps one.
      let one := if c.incl then " + 1" else ""
      -- the iterations in all, with the bound `b`
      let totalOf (b : String) := if c.down then s!"{X0}{one} - {b}" else s!"{b}{one} - {X0}"
      let total := totalOf bound
      let (left, toExit) := if c.down then (s!"{X}{one} - {bound}", s!"{bound} ≤ {X}{one}")
        else (s!"{bound}{one} - {X}", s!"{X} ≤ {bound}{one}")
      facts := facts ++ #[{ text := s!"{X0} ≤ {X}" }, { text := s!"{X} ≤ {X0}" }, { text := toExit }]
      -- `total` at the exit's locals `r.2`
      let totalPost := totalOf (boundAt "r.2")
      if c.incl then
        let ty ← withLocalDeclD `s (.const structName []) fun s =>
          inferType (mkApp (.const (structName ++ x) []) s)
        let some w := bitVecWidth? ty | throwError "a counter that is not a word"
        let (noWrap, never) := match c.down, c.bound with
          | true, b => (s!"1 ≤ {bound}", b == Sym.lit 0)
          | false, .lit n => (s!"{bound} + 1 < 2 ^ {w}", n + 1 ≥ 2 ^ w)
          | false, _ => (s!"{bound} + 1 < 2 ^ {w}", false)
        if never then
          throwError "a test `{x} {c.rel.text} {boundName}` that holds until the counter's step wraps"
        facts := facts.push { text := noWrap }
      let scaled (k : Nat) (t : String) := if k == 1 then s!"({t})" else s!"{k} * ({t})"
      -- The exit post: the exit's label, the other locals at their entry values, the counter at
      -- its exit value and each written cell after all `total` iterations.
      let XR := s!"r.2.{x}.toNat"
      let label := exitLabelFact ns (relName ns again) c.exits
      let post := #[label] ++ pinned "r.2" ++
        #[if c.down then s!"{XR}{one} = {boundAt "r.2"}" else s!"{XR} = {boundAt "r.2"}{one}"]
      let mut owned := #[]
      let mut postCells : Array (Nat × String) := #[]
      let mut doc := #[]
      -- a value over the counter's value `u` at an iteration's start, as `Nat` text
      let leaf (s : Sym) : MetaM String := match s with
        | .local f => return if f == x then "u" else s!"s0.{f}.toNat"
        | .param i => return s!"{← pname i}.toNat"
        | .slen i => return s!"{← pname i}.len.toNat"
        | .asize i => return s!"{← pname i}.size"
        | .cell l => match cells.findIdx? (·.1.loc == l) with
          | some k => return s!"v{k}.toNat"
          | none => throwError "an increment that reads a cell"
        | _ => throwError "an increment that is not a value of the counter"
      for h : k in [0:cells.size] do
        let (cell, inc) := cells[k]
        let p ← pname cell.loc.param
        let ty := tys[k]!
        let name := cellName p cell.loc
        -- an array: one resource, at its first cell, with its items in order
        if cell.loc.item.isSome && !(cells.extract 0 k).any (·.1.loc.param == cell.loc.param) then
          let items := ((List.range cells.size).filterMap fun k' =>
            let c' := cells[k']!.1
            if c'.loc.param == cell.loc.param then some (c'.loc.item.getD 0, k', c'.stored) else none).toArray
          let items := items.qsort (·.1 < ·.1)
          owned := owned.push (.arr p (items.map fun (_, k', w) => (k', if w then some tys[k']! else none))
            s!"t{cell.loc.param}")
        if !cell.stored then
          if cell.loc.item.isNone then owned := owned.push (.read s!"up (pts {p} {cell.align} v{k})")
          doc := doc.push s!"\n`v{k}` is `{name}`, which the loop only reads."
          continue
        -- (the existential's variable of a written cell: `v` for `*p`, `wₖ` for an item)
        let var := if cell.loc.item.isSome then s!"w{k}" else "v"
        if inc.terms.isEmpty then
          let n := inc.k
          facts := facts.push { text := s!"v{k}.toNat + {scaled n total} < 2 ^ {cell.width}" }
          -- The cell's value after the iterations so far, counted up or down from `X0`: both are
          -- candidates (true at entry), Houdini keeps the one of the counter's direction (a cell
          -- that goes up by 0 keeps both, so it gets the one of the reading's direction only).
          let up := s!"{X} - {X0}"
          let down := s!"{X0} - {X}"
          for d in (if n != 0 then #[up, down] else if c.down then #[down] else #[up]) do
            facts := facts.push { text := s!"{var}.toNat = v{k}.toNat + {scaled n d}", cell? := some (k, ty), var }
          postCells := postCells.push (k, s!"{var}.toNat = v{k}.toNat + {scaled n totalPost}")
          doc := doc.push s!"\n`v{k}` is `{name}` there, which goes up by {n} per iteration."
        else
          -- An increment `g u` over the counter's value `u` (a loop that counts up, `counted`):
          -- with the library sum `tsum` (`ZigLean/Sep/Inv/TSum.lean`), the increments still to
          -- come are `tsum e g - tsum x g` (`e` the counter's exit value), and the cell plus
          -- them stays at its entry value plus all of them: a linear fact for `fsym_arith`.
          let ts ← inc.terms.mapM (·.natText leaf)
          let g := s!"(fun u => {" + ".intercalate (ts.toList ++ if inc.k == 0 then [] else [toString inc.k])})"
          let rest (e y : String) := s!"(tsum {paren e} {g} - tsum {paren y} {g})"
          let e := s!"{bound}{one}"
          let ePost := s!"{boundAt "r.2"}{one}"
          facts := facts.push { text := s!"v{k}.toNat + {rest e X0} < 2 ^ {cell.width}" }
          facts := facts.push { text := s!"{var}.toNat + {rest e X} = v{k}.toNat + {rest e X0}",
                                cell? := some (k, ty), var }
          postCells := postCells.push (k, s!"{var}.toNat = v{k}.toNat + {rest ePost X0}")
          doc := doc.push s!"\n`v{k}` is `{name}` there, which goes up by `{g} {x}` per iteration."
        if cell.loc.item.isNone then owned := owned.push (.written k ty s!"up (pts {p} {cell.align} {var})")
      -- The stepped locals and the accumulators (`counted`), each a function of the counter's
      -- distance `D` from its entry value (`dist`, at the exit `totalPost`).
      let dist := if c.down then s!"{X0} - {X}" else s!"{X} - {X0}"
      let mut postExtra : Array String := #[]
      let mut tsumAcc := false
      let mut withinItems : Array Nat := #[]
      for (a, g) in c.steps do
        -- A local of an enum stepped by a pure function that rotates the enum's tags
        -- (`rotation`): after `D` steps, its tag is `D` rotations from its entry tag.
        let (m, k) ← rotation g (← fieldTy a)
        facts := facts.push { text := s!"s.{a}.toBits.toNat = (s0.{a}.toBits.toNat + {k} * ({dist})) % {m}" }
        postExtra := postExtra.push s!"r.2.{a}.toBits.toNat = (s0.{a}.toBits.toNat + {k} * ({totalPost})) % {m}"
        doc := doc.push s!"\n`{a}` is stepped by `{relName ns g}`, which adds {k} to its tag modulo {m}."
      for (a, t) in c.accs do
        let some w := bitVecWidth? (← fieldTy a) | throwError "an accumulator `{a}` that is not a word"
        let t := match t with | .widen t => t | t => t
        let item? : Option (Nat × Option Name) := match t with
          | .aval j (.local y) => if y == x then some (j, none) else none
          | .pcall g (.aval j (.local y)) => if y == x then some (j, some g) else none
          | _ => none
        if let some (j, g?) := item? then
          -- A fold over the items of an array parameter at the counter (counting up): the
          -- accumulator plus the values of the items not yet read stays at its entry value plus
          -- those from the counter's entry value on. An item's value is the item itself (a word) or
          -- a pure callee's value at it (`summarize`: one arm per constructor that does not fail
          -- and whose value is not 0), and the items are where the callee does not fail.
          if c.down then throwError "an accumulator `{a}` of the items of a loop that counts down"
          let p ← pname j
          let ity := (← whnf (← inferType xs[j]!)).appArg!
          let (G, D?) ← match g? with
            | none => do
              unless (bitVecWidth? ity).isSome do throwError "an accumulator `{a}` of items that are not words"
              pure ("BitVec.toNat", none)
            | some g => do
              let (tn, arms) ← summarize g
              unless ity.isConstOf tn do throwError "a callee `{relName ns g}` of another type than the items"
              let pat (arm : Arm) : String := s!".{arm.ctor.componentsRev.head!}" ++ String.join (arm.fields.toList.map (s!" {·}"))
              let vals := arms.filter (·.val?.any (· != "0"))
              let G := s!"(fun{String.join (vals.toList.map fun arm => s!" | {pat arm} => {arm.val?.get!}")}" ++
                (if vals.size < arms.size then " | _ => 0)" else ")")
              let fails := arms.filter (·.val?.isNone)
              let D? := if fails.isEmpty then none else
                some s!"(∀ x ∈ {p}.toList, match x with | {" | ".intercalate (fails.toList.map fun arm =>
                  s!".{arm.ctor.componentsRev.head!} ..")} => False | _ => True)"
              pure (G, D?)
          let sumFrom (i : String) := s!"(({p}.toList.drop {i}).map {G}).sum"
          facts := facts.push { text := s!"s0.{a}.toNat + {sumFrom X0} < 2 ^ {w}" }
          facts := facts.push { text := s!"s.{a}.toNat + {sumFrom X} = s0.{a}.toNat + {sumFrom X0}" }
          if let some D := D? then facts := facts.push { text := D }
          -- the index checks: the counter's exit value is within the items
          unless c.bound == .asize j do facts := facts.push { text := s!"{bound}{one} ≤ {p}.size" }
          -- (at the exit's counter, whose value the post states: a caller that knows the items
          -- end there drops the rest)
          postExtra := postExtra.push s!"r.2.{a}.toNat + {sumFrom XR} = s0.{a}.toNat + {sumFrom X0}"
          doc := doc.push s!"\n`{a}` sums {if g?.isSome then s!"`{relName ns g?.get!}` of " else ""}the items of `{p}`."
        else
          -- A value `g u` of the counter's value `u` (counting up): as a cell's, with `tsum`.
          if c.down then throwError "an accumulator `{a}` that goes up by a value, in a loop that counts down"
          -- (a term over the items at the counter among its summands: `foldStep`)
          let (g, reads) ← foldStep structName xs (moved ++ c.scratch) x a (← fieldTy a) fun term =>
            t.natText fun s => match s with
              | .app .. | .subWrap .. | .min .. | .aval .. => do
                return s!"{paren (← term s (mkApp (mkConst ``BitVec) (mkNatLit w)))}.toNat"
              | .local f => do
                if f != x && (moved.contains f || c.scratch.contains f) then
                  throwError "an accumulator `{a}` that goes up by a value of the local `{f}`, which the body changes too"
                leaf s
              | .param _ | .slen _ | .asize _ => leaf s
              | _ => throwError "an accumulator `{a}` that goes up by a value outside the families"
          for j in reads do withinItems := withinItems.push j
          let gt := s!"(fun u => {g})"
          let rest (e y : String) := s!"(tsum {paren e} {gt} - tsum {paren y} {gt})"
          let e := s!"{bound}{one}"
          facts := facts.push { text := s!"s0.{a}.toNat + {rest e X0} < 2 ^ {w}" }
          facts := facts.push { text := s!"s.{a}.toNat + {rest e X} = s0.{a}.toNat + {rest e X0}" }
          postExtra := postExtra.push s!"r.2.{a}.toNat = s0.{a}.toNat + {rest s!"{boundAt "r.2"}{one}" X0}"
          tsumAcc := true
          doc := doc.push s!"\n`{a}` goes up by `{gt} {x}` per iteration."
      -- The folded locals: the entry value after the steps so far (`Folded`,
      -- `ZigLean/Sep/Inv/Fold.lean`), at the exit after all of them.
      for (a, v) in c.folds do
        if c.down then throwError "a local `{a}` that is folded in a loop that counts down"
        let T ← fieldTy a
        let (g, reads) ← foldStep structName xs (moved ++ c.scratch) x a T fun term => do
          return s!"(fun u (y : {← ppLine T}) => {← term v T})"
        for j in reads do withinItems := withinItems.push j
        facts := facts.push { text := s!"Folded {g} {X0} s0.{a} {X} s.{a}" }
        let last := boundAt "r.2" ++ one
        postExtra := postExtra.push s!"Folded {g} {X0} s0.{a} {if one.isEmpty then last else paren last} r.2.{a}"
        doc := doc.push s!"\n`{a}` is folded: `{g} {x} {a}` is its next value."
      -- (the index checks of the items that these terms read)
      for j in withinItems do
        let fact := s!"{bound}{one} ≤ {← pname j}.size"
        unless c.bound == .asize j && one == "" || facts.any (·.text == fact) do
          facts := facts.push { text := fact }
      for (i, h) in hdrs do
        owned := owned.push (.read s!"up (pts {← pname i} {h.align} h{i})")
        doc := doc.push s!"\n`h{i}` is `*{← pname i}`, a `{relName ns h.struct}` that the loop only reads."
      -- The item move (S2e): the slice's items over the entry items `aᵢ` after the moves so far
      -- (`arrMove`, `ZigLean/Sep/Inv/ArrMove.lean`), at the exit after all of them. Candidate
      -- facts: the distance fits below the counter's entry value (the first index `x₀ - d` does
      -- not wrap), the items are the slice's, and the exit value is within them (the index
      -- checks of the load and the store).
      let mut postOwned? := none
      if let (some m, some (i, f, _)) := (c.move?, moveText?) then
        let moved (to : String) := s!"up (arr {f}.ptr (arrMove a{i} {X0} {m.d} {to}))"
        facts := facts ++ #[{ text := s!"{m.d} ≤ {X0}" }, { text := s!"{bound}{one} ≤ {f}.len.toNat" },
          { text := s!"a{i}.length = {f}.len.toNat" }]
        postOwned? := some (owned.push (.atom (moved s!"{boundAt "r.2"}{one}")))
        owned := owned.push (.atom (moved X))
        doc := doc.push s!"\n`a{i}` are the items of `{f}` at loop entry; each iteration moves item \
          `{x}` to item `{x} - {m.d}` (`arrMove`)."
      if c.plain then
        owned := owned.push .plain
        postOwned? := postOwned?.map (·.push .plain)
      for f in c.scratch do
        doc := doc.push s!"\n`{f}` is not stated: the body sets it before it reads it."
      let name := relName ns body
      return {
        name, again := relName ns again, binders, tbinders, args, run, triple, loc, entry,
        vargs, measEntry, measArgs,
        facts, owned, meas := left, exit, postFacts := post ++ postExtra, postCells, innerSteps := c.innerSteps,
        lift,
        postOwned?,
        -- (the move's step and exit as caller's updates, until P09-E5 registers them)
        fsymArgs := if c.move?.isSome then " [Zig.arrMove_upd, Zig.arrMove_exit_upd]" else "",
        imports := (if arrs.isEmpty then #[] else #[`ZigLean.Sep.Mem.Arr]) ++
          (if c.move?.isSome then #[`ZigLean.Sep.Inv.ArrMove] else #[]) ++
          (if tsumAcc || cells.any (fun (cell, inc) => cell.stored && !inc.terms.isEmpty) then
            #[`ZigLean.Sep.Inv.TSum] else #[]) ++
          -- (also for the items by a total index in a sum's terms)
          (if c.folds.isEmpty && withinItems.isEmpty then #[] else #[`ZigLean.Sep.Inv.Fold]),
        doc := s!"/-- The invariant of `{name}`, a counted loop: `{x}` goes {if c.down then "down" else "up"} \
          by 1 while `{x} {c.rel.text} {boundName}`.\n`s0` holds the locals at loop entry.{String.join doc.toList} -/\n" }

/-- The credit-mode definitions of the loop of `c` with the kept facts `keep` (`Cand.creditOutput`:
the text after the plain-mode definitions, and the record's entry `{"count": …}`), if the walk of
the counted rule's step proves them (`walk … (credits? := …)`); else no definition and the entry
`{"none": why}`. A proof that counts the loop's steps then does not build: `fsym` does not take
the plain-mode invariant for it (fail closed). -/
def creditOf (ns : Name) (c : Cand) (keep : Array Bool) : MetaM (String × Json) := do
  unless c.ticks do
    return ("", Json.mkObj [("none", "the body takes no step (`Zig.tick`): there is nothing to count")])
  if c.innerSteps then
    return ("", Json.mkObj [("none", "the body runs an inner loop that takes steps: a body run takes \
      more than the one step that the counted loop rule pays with one credit")])
  withCurrHeartbeats <| tryCatchRuntimeEx
    (do
      let out := c.creditOutput keep
      discard <| walk ns c keep (credits? := some out)
      let count := if c.ghost then "zs.length" else c.meas
      return (s!"\n{out}", Json.mkObj [("count", count)]))
    fun ex => return ("", Json.mkObj [("none", ← reasonOf ex)])

/-- A loop's generated definitions (plain and credit mode) as text, its family, the pruning
decisions and the credit mode's record entry, and the library modules they name. -/
structure LoopOut where
  family : String
  text : String
  pruned : Array Json
  credits : Json
  imports : Array Name
  /-- Why the walk of the loop's step is left to the module's proofs (`none`: the generator walked it). -/
  unwalked? : Option String := none
  deriving Inhabited

/-- The output of the candidate `c`: pruned by `houdini`, walked once more with its exit post, then its
credit-mode definitions. -/
def finish (ns : Name) (c : Cand) : MetaM LoopOut := do
  let (keep, pruned) ← houdini ns c
  -- the output itself, with its exit post: a walk with no residual (else no invariant)
  discard <| walk ns c keep (final := true)
  -- the second invariant of the body, for the credit mode
  let (creditText, credits) ← creditOf ns c keep
  return { family := c.family, text := c.output keep ++ creditText, pruned, credits, imports := c.imports }

/-- A family of loops that is read in a module of its own (`Air2Lean/InvGenOffer.lean`, `InvGenKeep.lean`,
`InvGenConsume.lean`): the definitions of the loop `body` with the exit test `again` in the namespace
`ns`, from the given contracts, or `none` if the loop is not of the family's kind. It throws why a loop
of its kind has no invariant; the other families read that loop too (`genLoop`). -/
abbrev Family := (ns body again : Name) → (contracts : Array (Name × Name)) → MetaM (Option LoopOut)

/-- The invariant `body.inv`, measure `body.meas` and exit post `body.post` of the loop `body`
with exit test `again` (`candLoop`, pruned by `houdini`, the output walked once more with its exit
post) as source text with the pruning decisions, or why there are none; then its credit-mode
definitions `body.credits.inv` and `body.credits.post` with the record's entry for them
(`creditOf`). Each loop has its own heartbeat budget: the walks of the loops before it do not
count. `deps`: the generated definitions of the inner loops that the body runs (`Cand.deps`).
`families`: the families that are asked first, in turn; `last`: the ones that are asked after `candLoop`. A loop that
none takes has the reason of the first of them that read it as one of its kind (`candLoop`'s is the last one), or a
limit that another walk ended at: then none of them has refused it. -/
def genLoop (ns body again : Name) (contracts : Array (Name × Name) := #[]) (deps := "")
    (module : Name := .anonymous) (pointees : Pointees := {}) (families : Array Family := #[])
    (last : Array Family := #[]) : MetaM (Except String LoopOut) :=
  -- (a heartbeat or recursion limit, too, only costs this loop its invariant)
  withCurrHeartbeats <| tryCatchRuntimeEx
    (do
      let mut why : Option String := none
      let better (old : Option String) (new : String) : String :=
        match old with
        | some o => if isLimit new && !isLimit o then new else o
        | none => new
      let s ← saveState
      -- the first of the families that takes the loop, else the reason to give
      let ask (families : Array Family) (why : Option String) : MetaM (Except (Option String) LoopOut) := do
        let mut why := why
        for family in families do
          try
            if let some out ← family ns body again contracts then return .ok out
          catch ex =>
            s.restore
            why := some (better why (← reasonOf ex))
        return .error why
      match ← ask families none with
      | .ok out => return .ok out
      | .error e => why := e
      try
        if (← groupOf? body).isSome then
          throwError "its body is run through the recursion of a group of functions: only a statement of the \
            function that runs it gives it an invariant"
        let c := { ← candLoop ns body again module pointees with deps }
        -- a file generated with contracts holds the loops that call by them; the others are in
        -- the module's file generated without contracts
        if !contracts.isEmpty then
          throwError "no call by one of the given contracts (a loop of the file generated without them)"
        return .ok (← finish ns c)
      catch ex =>
        s.restore
        match ← ask last why with
        | .ok out => return .ok out
        | .error e => return .error (better e (← reasonOf ex)))
    fun ex => return .error (← reasonOf ex)

/-- A generated allocator state (`Air2Lean.InvGen.statesOf`): its struct (its creator where the
struct is not found), the function that makes an allocator of it, and the family with its text and
the library module that states it, or why there is none. -/
structure StateOut where
  struct : Name
  creator : Name
  result : Except String (String × String × Name)

/-- The loops of `module`, all with their bodies in the namespace `ns`, sorted. -/
def loopsOf (module ns : Name) : MetaM (Array (Name × Name)) := do
  let mut out : Array (Name × Name) := #[]
  for (_, code) in ← codesOf module do
    for l in ← loopApps code do
      if !out.contains l then out := out.push l
  if let some (b, _) := out.find? (!ns.isPrefixOf ·.1) then
    throwError "the loop body {b} is outside the namespace {ns}"
  return out.qsort (fun a b => a.1.toString < b.1.toString)

/-- The generated file for `module` (whose translated names are in `ns`), and the loops it has no
invariant for, with the reason. The record on its first line holds `generator` (the generator's
revision record) and `inputs` (the files read, as `[path, sha256]`) as given, and `output`, the
SHA-256 of the rest of the file: with them, `scripts/gen-integrity.py invgen` finds a stale or
hand-edited file without running the generator, except one made stale by a library change that
changes the pruning (the library is not hashed; `scripts/invgen.py check` finds it). Each loop's
entry in `loops` names its family and the facts Houdini pruned (`pruned`), or why it has no
invariant (`none`), and the function that runs the loop with its fingerprint (`function`,
`fingerprint`, from `fingerprints`: `[definition, fingerprint]` of the translated functions,
`docs/stable-generation.md`), so that a stale file says which loops' functions changed. `states`
(the module's allocator states, `Air2Lean.InvGen.statesOf`) follow the loops, each with its entry in
the record's `states`: its family or why it has no invariant, and the function that creates it. The
current environment must import `ZigLean.Sep.Fsym.AutoAll`: the pruning walks run `fsym`.
`shared`: the loops of the code structures of `module`, which is no translation then
(`Air2Lean/InvGenProtocol.lean`): the file is about them. -/
def generate (module ns : Name) (generator inputs : Json) (specs contracts : Array Name := #[])
    (fingerprints : Array (String × String)) (pointees : Pointees := {})
    (states : Array StateOut := #[]) (families last : Array Family := #[])
    (shared : Array (Name × Name) := #[]) :
    MetaM (String × Array (String × String)) := do
  let rules ← contracts.mapM fun r => return (← contractOf r, r)
  let all ← if shared.isEmpty then loopsOf module ns else pure shared
  if all.isEmpty && states.isEmpty then
    throwError "module {module} runs no `Zig.loop` and has no allocator state"
  -- The inner loops that each body runs. A loop is generated after them: the walks of its step
  -- apply their generated definitions (`Cand.deps`), or a given contract about the inner loop;
  -- without either it gets none.
  let inner ← all.mapM fun (b, _) => do
    let some code ← codeOf? b | return #[]
    return ((← loopApps code).map (·.1)).filter fun ib => !rules.any (·.1 == ib)
  let mut results : Std.HashMap Name (Except String LoopOut) := {}
  let mut pending := (List.range all.size).toArray
  while !pending.isEmpty do
    let (ready, wait) := pending.partition fun i => inner[i]!.all results.contains
    if ready.isEmpty then throwError "loops that run each other: {pending.map fun i => all[i]!.1}"
    for i in ready do
      let (b, a) := all[i]!
      let deps := inner[i]!.filterMap fun ib => match (results[ib]? : Option (Except String LoopOut)) with
        | some (Except.ok o) => some o.text
        | _ => none
      let r ← if deps.size < inner[i]!.size then
          pure (.error s!"a nested loop without generated definitions: \
            {(inner[i]!.filter fun ib => !(results[ib]?.any (· matches .ok _))).map (relName ns ·)}")
        else genLoop ns b a rules (String.join deps.toList) module pointees families last
      results := results.insert b r
    pending := wait
  -- (in the order of `loopsOf`; `libs`: the library modules the definitions name besides the
  -- ones every file imports)
  let mut libs : Array Name := #[]
  let mut loops := #[]
  let mut defs := #[]
  let mut skipped := #[]
  for (b, _) in all do
    let loop := relName ns b
    -- the function that runs the loop (the longest translated definition that names it, `F` of
    -- `F.loopN`) and its semantic fingerprint
    -- (without the quotes: the translator writes `«until»`, `relName` `until`)
    let bare (n : String) : String := (n.replace "«" "").replace "»" ""
    let owners := fingerprints.filter fun (d, _) => (bare loop).startsWith (bare d ++ ".")
    let some (d, fp) := owners.foldl (init := (none : Option (String × String)))
        fun best (d, fp) => if best.all (·.1.length < d.length) then some (d, fp) else best
      | throwError "no fingerprint of the function that runs the loop {loop}"
    let head : List (String × Json) :=
      [("loop", Json.str loop), ("function", Json.str d), ("fingerprint", Json.str fp)]
    match results[b]! with
    | .ok o =>
      loops := loops.push (Json.mkObj (head ++ [("family", Json.str o.family),
        ("pruned", Json.arr o.pruned), ("credits", o.credits)] ++
        (o.unwalked?.map fun why => ("unwalked", Json.str why)).toList))
      defs := defs.push o.text
      for m in o.imports do
        unless libs.contains m do libs := libs.push m
    | .error why =>
      loops := loops.push (Json.mkObj (head ++ [("none", Json.str why)]))
      skipped := skipped.push (loop, why)
  let mut stateRecords := #[]
  for st in states do
    let state := relName ns st.struct
    let f := relName ns st.creator
    let some (_, fp) := fingerprints.find? (·.1 == f) | throwError "no fingerprint of {f}"
    let head : List (String × Json) :=
      [("state", Json.str state), ("function", Json.str f), ("fingerprint", Json.str fp)]
    match st.result with
    | .ok (family, text, lib) =>
      stateRecords := stateRecords.push (Json.mkObj (head ++ [("family", Json.str family)]))
      defs := defs.push text
      unless libs.contains lib do libs := libs.push lib
    | .error why =>
      stateRecords := stateRecords.push (Json.mkObj (head ++ [("none", Json.str why)]))
      skipped := skipped.push (state, why)
  let body := s!"import {module}\n\
    {String.join ((specs.toList.filter (· != module)).map (s!"import {·}\n"))}\
    {String.join ((libs.qsort (·.toString < ·.toString)).toList.map (s!"import {·}\n"))}\
    import ZigLean.Sep.Core.Ghost\n\
    import ZigLean.Sep.Fsym.AutoAttr\n\
    import ZigLean.Sep.Inv.ListSeg\n\n\
    /-!\n\
    Generated by `air2lean-invgen` (`docs/invariant-synthesis.md`) from `{module}`: do not edit.\n\
    Untrusted: the proofs that use these definitions are checked by the kernel.\n\
    -/\n\n\
    set_option linter.unusedVariables false\n\n\
    namespace {ns}\n\
    {opens}\n\n\
    {"\n".intercalate defs.toList}\n\
    end {ns}\n"
  -- (a file generated with contracts: the modules that state them, and the rules)
  -- (and the allocator states, if the module has any)
  let extra : List (String × Json) := (if contracts.isEmpty then [] else [
    ("specs", Json.arr (specs.map (Json.str ·.toString))),
    ("contracts", Json.arr (contracts.map (Json.str ·.toString)))]) ++
    (if stateRecords.isEmpty then [] else [("states", Json.arr stateRecords)])
  let fields : List (String × Json) := [
    ("version", (3 : Nat)), ("generator", generator), ("inputs", inputs),
    ("module", module.toString), ("namespace", ns.toString), ("loops", Json.arr loops),
    ("output", Air2Lean.Revision.sha256 body.toUTF8)]
  let record := Json.mkObj (fields ++ extra)
  return (s!"-- air2lean-invgen: {record.compress}\n" ++ body, skipped)

end Air2Lean.InvGen
