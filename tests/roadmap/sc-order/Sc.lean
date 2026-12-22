import ZigLean.Mem.Unordered

/-! C10: what the model's atomics (`ZigLean/Mem/Thread.lean`, `ZigLean/Mem/Unordered.lean`) can and
cannot separate between `unordered`, relaxed, release/acquire and `seq_cst` (`docs/research/C10.md`).

`modelOutcomes t` is the model's outcome set of litmus test `t` of `sc.zig`: every interleaving
and, at each operation, every option the model offers (the harness of
`tests/roadmap/weak-ordering/Litmus.lean`). `scOutcomes t` is the outcome set of the sequential
interleavings of the same operations over a plain store: for a test whose operations are all
`seq_cst`, it is RC11's outcome set (every access is in the total SC order, which then agrees
with program order and reads-from).

The `#guard`s record what the model says about `seq_cst`:

* the model never misses an outcome that RC11 allows, on the family below and on every assignment
  of orders to the single operations of `mp`, `sb`, `s`, `r` and `2+2w` (soundness);
* it contains outcomes that RC11 forbids for the all-`seq_cst` tests (`sb`: both loads 0; `2+2w`:
  both locations end with the first thread's value; `iriw`: the readers disagree on the order of
  the writes), which is premise ORD-03; and
* its outcome sets are those of RC11 without the SC axiom, so `seq_cst` is `acq_rel` and a litmus
  proof cannot tell the two apart.

`lake env lean --run tests/roadmap/sc-order/Sc.lean FILE...` also checks observation files
(`sc.zig`): every observed outcome must be a model outcome, and for an all-`seq_cst` test also an
SC outcome (a hardware outcome outside it would be a miscompilation or a harness error). -/

open Zig

namespace Sc

inductive LOp where
  | st (loc : Nat) (v : Nat) (ord : AtomicOrder)
  | ld (loc : Nat) (reg : Nat) (ord : AtomicOrder)
  /-- A strong `cmpxchg` of `expected` to `new`; `reg` gets the value it read. -/
  | cas (loc : Nat) (reg : Nat) (expected new : Nat) (succ fail : AtomicOrder)
  /-- An `atomic_rmw .Xchg` of `new`; `reg` gets the value it read. -/
  | xchg (loc : Nat) (reg : Nat) (new : Nat) (ord : AtomicOrder)
  /-- An `unordered` store and load (`ZigLean/Mem/Unordered.lean`). -/
  | ust (loc : Nat) (v : Nat)
  | uld (loc : Nat) (reg : Nat)
  /-- The compare of a futex wait for the value `e` (`Thread.futexWait`; the test goes on as after a
  wake): `reg` gets 1 if the word is `e`, else 0. RC11 has no such event; the oracle takes a
  relaxed read, the weakest one it may be. -/
  | fcmp (loc : Nat) (reg : Nat) (e : Nat)
  deriving Inhabited

structure Test where
  name : String
  variant : String
  regs : Nat
  /-- The outcome is the registers followed by the final values of x and y (the last message of
  each location). -/
  final : Bool := false
  /-- Every operation is `seq_cst`: RC11's outcomes are the SC interleavings. -/
  allSc : Bool := false
  threads : List (List LOp)
  deriving Inhabited

def LOp.loc : LOp → Nat
  | .st l .. | .ld l .. | .cas l .. | .xchg l .. | .ust l .. | .uld l .. | .fcmp l .. => l

/-- The number of locations of `t`: x, y and any further one that it uses. -/
def Test.locs (t : Test) : Nat := t.threads.flatten.foldl (fun n op => Nat.max n (op.loc + 1)) 2

def x : Nat := 0
def y : Nat := 1
open AtomicOrder in
/-- `sc.zig`'s `tests`, in its order. -/
def tests : List Test := [
  { name := "sb", variant := "relaxed", regs := 2, threads :=
      [[.st x 1 relaxed, .ld y 0 relaxed], [.st y 1 relaxed, .ld x 1 relaxed]] },
  { name := "sb", variant := "release_acquire", regs := 2, threads :=
      [[.st x 1 release, .ld y 0 acquire], [.st y 1 release, .ld x 1 acquire]] },
  { name := "sb", variant := "seq_cst", regs := 2, allSc := true, threads :=
      [[.st x 1 seqCst, .ld y 0 seqCst], [.st y 1 seqCst, .ld x 1 seqCst]] },
  { name := "sb", variant := "mixed", regs := 2, threads :=
      [[.st x 1 seqCst, .ld y 0 seqCst], [.st y 1 release, .ld x 1 acquire]] },
  { name := "2+2w", variant := "relaxed", regs := 0, final := true, threads :=
      [[.st x 1 relaxed, .st y 2 relaxed], [.st y 1 relaxed, .st x 2 relaxed]] },
  { name := "2+2w", variant := "release", regs := 0, final := true, threads :=
      [[.st x 1 release, .st y 2 release], [.st y 1 release, .st x 2 release]] },
  { name := "2+2w", variant := "seq_cst", regs := 0, final := true, allSc := true, threads :=
      [[.st x 1 seqCst, .st y 2 seqCst], [.st y 1 seqCst, .st x 2 seqCst]] },
  { name := "iriw", variant := "acquire", regs := 4, threads :=
      [[.st x 1 release], [.st y 1 release], [.ld x 0 acquire, .ld y 1 acquire],
       [.ld y 2 acquire, .ld x 3 acquire]] },
  { name := "iriw", variant := "seq_cst", regs := 4, allSc := true, threads :=
      [[.st x 1 seqCst], [.st y 1 seqCst], [.ld x 0 seqCst, .ld y 1 seqCst],
       [.ld y 2 seqCst, .ld x 3 seqCst]] },
  { name := "sb", variant := "unordered", regs := 2, threads :=
      [[.ust x 1, .uld y 0], [.ust y 1, .uld x 1]] },
  { name := "mp", variant := "unordered", regs := 2, threads :=
      [[.ust x 1, .ust y 1], [.uld y 0, .uld x 1]] },
  { name := "2+2w", variant := "unordered", regs := 0, final := true, threads :=
      [[.ust x 1, .ust y 2], [.ust y 1, .ust x 2]] },
  { name := "corr", variant := "relaxed", regs := 2, threads :=
      [[.st x 1 relaxed, .st x 2 relaxed], [.ld x 0 relaxed, .ld x 1 relaxed]] },
  { name := "corr", variant := "unordered", regs := 2, threads :=
      [[.ust x 1, .ust x 2], [.uld x 0, .uld x 1]] },
  -- `seq_cst` accesses of x with a weaker access of y between them: RC11 allows `10` and `121`
  -- (docs/architecture-audit/2026-12-21-sc-floors-mixed-orders.md).
  { name := "mp", variant := "sc_x", regs := 2, threads :=
      [[.st x 1 seqCst, .st y 1 relaxed], [.ld y 0 relaxed, .ld x 1 seqCst]] },
  { name := "mp", variant := "sc_x_store_y", regs := 2, threads :=
      [[.st x 1 seqCst, .st y 1 seqCst], [.ld y 0 relaxed, .ld x 1 seqCst]] },
  { name := "s", variant := "sc_x", regs := 1, final := true, threads :=
      [[.st x 2 seqCst, .st y 1 relaxed], [.ld y 0 relaxed, .st x 1 seqCst]] }]

def cell (loc : Nat) : Ptr := ⟨some loc, 0⟩

def optionCount (m : Mem) (t : ThreadId) : LOp → Nat
  | .st loc _ ord => storeCount 32 ord 4 (cell loc) { m with current := t }
  | .ld loc _ ord => loadCount 32 ord 4 (cell loc) { m with current := t }
  | .cas loc _ e _ succ fail => casCount 32 succ fail 4 (cell loc) (BitVec.ofNat 32 e) { m with current := t }
  | .xchg loc _ _ ord => rmwCount 32 ord 4 (cell loc) { m with current := t }
  | .ust loc _ => unorderedStoreCount 4 4 (cell loc) { m with current := t }
  | .uld loc _ => unorderedCount 4 4 (cell loc) { m with current := t }
  | .fcmp .. => 1

def step (m : Mem) (regs : Array Nat) (t : ThreadId) (c : Nat) : LOp → Option (Mem × Array Nat)
  | .st loc v ord =>
    match ((atomicStoreAt (n := 32) c ord 4 (cell loc) (BitVec.ofNat 32 v)).run
        { m with current := t }).run with
    | some (.ok ((), m')) => some (m', regs)
    | _ => none
  | .ld loc reg ord =>
    match ((atomicLoadAt (n := 32) c ord 4 (cell loc)).run { m with current := t }).run with
    | some (.ok (v, m')) => some (m', regs.set! reg v.toNat)
    | _ => none
  | .cas loc reg e new succ fail =>
    match ((cmpxchgAt (n := 32) c succ fail 4 (cell loc) (BitVec.ofNat 32 e)
        (BitVec.ofNat 32 new)).run { m with current := t }).run with
    | some (.ok (none, m')) => some (m', regs.set! reg e)
    | some (.ok (some v, m')) => some (m', regs.set! reg v.toNat)
    | _ => none
  | .xchg loc reg new ord =>
    match ((atomicRmwAt (n := 32) c .xchg false ord 4 (cell loc) (BitVec.ofNat 32 new)).run
        { m with current := t }).run with
    | some (.ok (v, m')) => some (m', regs.set! reg v.toNat)
    | _ => none
  | .ust loc v =>
    match ((atomicStoreUnorderedAt (n := 32) c 4 (cell loc) (BitVec.ofNat 32 v)).run
        { m with current := t }).run with
    | some (.ok ((), m')) => some (m', regs)
    | _ => none
  | .fcmp loc reg e =>
    match ((Thread.futexWait (cell loc) (BitVec.ofNat 32 e) false).run { m with current := t }).run with
    | some (.ok (b, m')) => some (m', regs.set! reg b.toNat)
    | _ => none
  | .uld loc reg =>
    match ((atomicLoadUnorderedAt (n := 32) c 4 (cell loc)).run { m with current := t }).run with
    | some (.ok (v, m')) => some (m', regs.set! reg v.toNat)
    | _ => none

/-- The registers `regs` followed by the final reads of x and y: the main thread's option 0 is the
newest message, the last in modification order. -/
def finalRegs (m : Mem) (regs : Array Nat) : Option (Array Nat) := do
  let (m1, vx) ← step m #[0, 0] 0 0 (.ld x 0 .seqCst)
  let (_, vs) ← step m1 vx 0 0 (.ld y 1 .seqCst)
  pure (regs ++ vs)

partial def explore (final : Bool) (m : Mem) (regs : Array Nat) (progs : List (List LOp)) :
    List (Option (Array Nat)) :=
  if progs.all (·.isEmpty) then
    if final then [finalRegs m regs] else [some regs]
  else
  (progs.zipIdx.filterMap fun (ops, k) => ops.head?.map (·, k)).flatMap fun (op, k) =>
    let t := k + 1
    (List.range (optionCount m t op)).flatMap fun c =>
      match step m regs t c op with
      | some (m', regs') => explore final m' regs' (progs.set k (progs[k]!.tail))
      | none => [none]

def digits (rs : Array Nat) : String := String.join (rs.toList.map fun r => toString (Nat.min r 2))

/-- The model's outcomes of `t`, as digit strings (register order), or an error. -/
def modelOutcomes (t : Test) : Except String (List String) := do
  let cells : List (Array Byte × Nat × BlockKind) :=
    List.replicate t.locs (Array.replicate 4 (.int 0), 4, .global)
  let mut m := Mem.ofGlobals .fresh cells
  for _ in t.threads do
    match (Thread.fork.run m).run with
    | some (.ok (_, m')) => m := m'
    | _ => throw s!"{t.name} {t.variant}: fork failed"
  let results := explore t.final m (Array.replicate t.regs 0) t.threads
  if results.any (·.isNone) then throw s!"{t.name} {t.variant}: a model operation threw"
  return (results.filterMap id |>.map digits).eraseDups

/-- Sequentially consistent interleavings over a plain store, one value per location. -/
partial def scExplore (final : Bool) (mem : Array Nat) (regs : Array Nat) (progs : List (List LOp)) :
    List (Array Nat) :=
  if progs.all (·.isEmpty) then [if final then regs ++ mem.take 2 else regs] else
  (progs.zipIdx.filterMap fun (ops, k) => ops.head?.map (·, k)).flatMap fun (op, k) =>
    let rest := progs.set k (progs[k]!.tail)
    match op with
    | .st loc v _ => scExplore final (mem.set! loc v) regs rest
    | .ld loc reg _ => scExplore final mem (regs.set! reg mem[loc]!) rest
    | .cas loc reg e new _ _ =>
      scExplore final (if mem[loc]! == e then mem.set! loc new else mem) (regs.set! reg mem[loc]!) rest
    | .xchg loc reg new _ => scExplore final (mem.set! loc new) (regs.set! reg mem[loc]!) rest
    | .ust loc v => scExplore final (mem.set! loc v) regs rest
    | .uld loc reg => scExplore final mem (regs.set! reg mem[loc]!) rest
    | .fcmp loc reg e => scExplore final mem (regs.set! reg (mem[loc]! == e).toNat) rest

def scOutcomes (t : Test) : List String :=
  (scExplore t.final (Array.replicate t.locs 0) (Array.replicate t.regs 0) t.threads |>.map digits).eraseDups

def find (n v : String) : Test :=
  (tests.find? fun t => t.name == n && t.variant == v).getD (tests.head!)

def model (n v : String) : List String := (modelOutcomes (find n v)).toOption.getD []

-- The model over-approximates SC: every interleaving outcome is a model outcome.
#guard tests.all fun t => (scOutcomes t).all fun o => (model t.name t.variant).contains o

-- ORD-03, with counterexamples: RC11 forbids these outcomes for the all-`seq_cst` tests (each is
-- absent from the interleavings), and the model produces them.
#guard [("sb", "00"), ("2+2w", "11"), ("iriw", "1010")].all fun (n, o) =>
  !(scOutcomes (find n "seq_cst")).contains o && (model n "seq_cst").contains o

-- Release/acquire (release stores for `2+2w`, and `sb` mixed with one non-`seq_cst` thread) allow
-- them in RC11, and the model agrees. So do `seq_cst` accesses of x around a weaker access of y.
#guard [("sb", "release_acquire", "00"), ("2+2w", "release", "11"), ("iriw", "acquire", "1010"),
    ("sb", "mixed", "00"), ("mp", "sc_x", "10"), ("mp", "sc_x_store_y", "10"),
    ("s", "sc_x", "121")].all fun (n, v, o) => (model n v).contains o

-- `unordered` (phase 3) has no read-read coherence: a thread can read 2 and then 1 (`21`), or 1 and
-- then 0. No relaxed load can, so a litmus test tells the two apart.
#guard ["10", "20", "21"].all fun o =>
  (model "corr" "unordered").contains o && !(model "corr" "relaxed").contains o

def key (t : Test) : String := s!"{t.name} {t.variant}"

/-! ## The RC11 oracle (C10 phase 1)

`oracle t` is the outcome set of `t` under RC11 (Lahav, Vafeiadis, Kang, Hur, Dreyer, "Repairing
Sequential Consistency in C/C++11", PLDI 2017), computed axiomatically and independently of the
model: it enumerates every candidate execution (whether each `cmpxchg` succeeds, a reads-from
choice for every read, a modification order for every location, the initial writes first) and
keeps the consistent ones. With no fences and no non-atomic accesses (the family below),
consistency is

* coherence: `hb ; eco?` is irreflexive, `hb = (po ∪ sw)⁺`, `eco = (rf ∪ mo ∪ fr)⁺`;
* atomicity: an RMW (a successful `cmpxchg`) is immediately after the write it read in `mo`;
* no thin air: `po ∪ rf` is acyclic;
* SC: `psc = [E_sc] ; scb ; [E_sc]` is acyclic, with
  `scb = po ∪ po≠loc ; hb ; po≠loc ∪ hb|loc ∪ mo ∪ fr`;

and a `cmpxchg` succeeds exactly when it reads its expected value, with its success order, else
it is a read with its failure order. `sw` is `[W_rel] ; rs ; rf ; [R_acq]` with the release
sequence of C++20 (`rs = [W] ; (rf ; rmw)*`), the one LLVM and so Zig inherit; `rsPoLoc` selects
RC11's original `rs = [W] ; po|loc? ; [W] ; (rf ; rmw)*`, which also lets a later same-thread
write to the location carry the release (`mp+rs` below shows the difference). The initial writes
are `po`-before every event and not `seq_cst`. `scAxiom := false` drops the SC axiom, the only
rule that tells `seq_cst` from `acq_rel`: that is the reading of premise ORD-03.

**`unordered`** (premise ORD-08, not a C11 order). An `unordered` access is an event whose order is
weaker than relaxed: it is in no `sw` and not `seq_cst`, and an `unordered` store is in its
location's `mo`. Coherence asks less of a pair `hb a b` with an `unordered` event (`excused`): a
load `a` may have read a write that is `mo`-after the write that `b` is, or read, when `a` or `b`
is `unordered`. So `unordered` keeps `mo` consistent with `hb`, a read reads no write that a later
write that happened before it hides, and no write that happens after it; it loses the coherence of
a read with the thread's later reads and writes.

This is test evidence, not a judgment and not part of the trusted base: it is an executable
reference that the model's outcome sets are compared with, over a finite family. -/

/-- An event of a candidate execution: an initial write (`thread = none`), a store, a load or a
`cmpxchg` (a read, and a write if it succeeds). -/
structure Ev where
  thread : Option Nat
  idx : Nat
  write : Bool
  read : Bool := false
  loc : Nat
  /-- A write's value. -/
  val : Nat := 0
  /-- A read's register. -/
  reg : Nat := 0
  /-- A `cmpxchg`'s expected value. -/
  exp : Option Nat := none
  ord : AtomicOrder
  /-- An `unordered` access (then `ord` is `relaxed`). -/
  unord : Bool := false
  /-- A futex compare: its register gets 1 if the read value is this one, else 0. -/
  cmp : Option Nat := none
  deriving Inhabited

/-- Release and acquire as C11 reads the orders (`acq_rel` is both; `seq_cst` is both). -/
def relOrd (o : AtomicOrder) : Bool := o == .release || o == .acqRel || o == .seqCst
def acqOrd (o : AtomicOrder) : Bool := o == .acquire || o == .acqRel || o == .seqCst

def LOp.isCas : LOp → Bool
  | .cas .. => true
  | _ => false

def casCountOf (t : Test) : Nat := (t.threads.map fun ops => (ops.filter LOp.isCas).length).sum

/-- The event of operation `i` of thread `k`; a `cmpxchg` succeeds if `ok`. -/
def LOp.event (k i : Nat) (ok : Bool) : LOp → Ev
  | .st loc v ord =>
    { thread := some k, idx := i, write := true, loc, val := v, ord }
  | .ld loc r ord =>
    { thread := some k, idx := i, write := false, read := true, loc, reg := r, ord }
  | .cas loc r e new succ fail =>
    { thread := some k, idx := i, write := ok, read := true, loc, val := new, reg := r,
      exp := some e, ord := if ok then succ else fail }
  | .xchg loc r new ord =>
    { thread := some k, idx := i, write := true, read := true, loc, val := new, reg := r, ord }
  | .ust loc v =>
    { thread := some k, idx := i, write := true, loc, val := v, ord := .relaxed, unord := true }
  | .uld loc r =>
    { thread := some k, idx := i, write := false, read := true, loc, reg := r, ord := .relaxed,
      unord := true }
  | .fcmp loc r e =>
    { thread := some k, idx := i, write := false, read := true, loc, reg := r, ord := .relaxed,
      cmp := some e }


/-- The events of `t` when its `cmpxchg`s succeed as `oks` says (in thread, then program order). -/
def events (t : Test) (oks : List Bool) : Array Ev := Id.run do
  let mut evs : Array Ev := (List.range t.locs).toArray.map fun l =>
    { thread := none, idx := 0, write := true, loc := l, ord := .relaxed }
  let mut oks := oks
  for (ops, k) in t.threads.zipIdx do
    for (op, i) in ops.zipIdx do
      evs := evs.push (op.event k i (oks.headD false))
      if op.isCas then oks := oks.tail
  return evs

/-- A binary relation over the events `0..n-1`, as a matrix. -/
abbrev Rel := Array (Array Bool)

def Rel.of (n : Nat) (f : Nat → Nat → Bool) : Rel :=
  (Array.range n).map fun a => (Array.range n).map fun b => f a b

def Rel.at (r : Rel) (a b : Nat) : Bool := (r[a]?.bind (·[b]?)).getD false

/-- The transitive closure (Warshall). -/
def Rel.plus (r : Rel) : Rel := Id.run do
  let n := r.size
  let mut m := r
  for k in [0:n] do
    for a in [0:n] do
      if m.at a k then
        m := m.set! a ((Array.range n).map fun b => m.at a b || m.at k b)
  return m

def Rel.irreflexive (r : Rel) : Bool := (List.range r.size).all fun a => !r.at a a
def Rel.acyclic (r : Rel) : Bool := r.plus.irreflexive

/-- Every way to pick one element of each list. -/
def choices {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | xs :: rest => xs.flatMap fun x => (choices rest).map (x :: ·)

/-- Every way to put `a` into `xs`. -/
def insertions {α : Type} (a : α) : List α → List (List α)
  | [] => [[a]]
  | x :: xs => (a :: x :: xs) :: (insertions a xs).map (x :: ·)

def perms {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (perms xs).flatMap (insertions x)

/-- RC11 consistency of the candidate execution `rf` (the write each read reads, by event index)
and `mo` (per location, the writes in modification order, the initial write first). `rsPoLoc`: RC11's
original release sequence. `scAxiom`: the SC axiom counts. -/
def consistent (ev : Array Ev) (rf : Nat → Option Nat) (mo : List (List Nat))
    (rsPoLoc scAxiom : Bool) : Bool :=
  let n := ev.size
  let e : Nat → Ev := fun a => ev[a]!
  let po := Rel.of n fun a b => match (e a).thread, (e b).thread with
    | none, some _ => true
    | some i, some j => i == j && (e a).idx < (e b).idx
    | _, _ => false
  let rfR := Rel.of n fun a b => (e b).read && rf b == some a
  let moR := Rel.of n fun a b => mo.any fun ws =>
    match ws.idxOf? a, ws.idxOf? b with
    | some i, some j => i < j
    | _, _ => false
  let fr := Rel.of n fun a b => (e a).read && a != b && (List.range n).any fun w => rfR.at w a && moR.at w b
  let sameLoc := fun a b => (e a).loc == (e b).loc
  let rmw := fun a => (e a).read && (e a).write
  -- `w` is in the release sequence headed by the write `a`.
  let rsBase := fun a w => a == w || (rsPoLoc && po.at a w && (e w).write && sameLoc a w)
  let rec rs : Nat → Nat → Nat → Bool
    | 0, a, w => rsBase a w
    | k + 1, a, w => rsBase a w || (rmw w && match rf w with
      | some v => rs k a v
      | none => false)
  let sw := Rel.of n fun a b => (e a).write && relOrd (e a).ord && (e b).read && acqOrd (e b).ord &&
    (List.range n).any fun w => rs n a w && rfR.at w b
  let hb := (Rel.of n fun a b => po.at a b || sw.at a b).plus
  let eco := (Rel.of n fun a b => rfR.at a b || moR.at a b || fr.at a b).plus
  let excused := fun a b => (e a).read && !(e a).write && ((e a).unord || (e b).unord) && !rfR.at b a
  let coherent := (List.range n).all fun a => !hb.at a a &&
    (List.range n).all fun b => !(hb.at a b && eco.at b a) || excused a b
  let atomic := (List.range n).all fun a => !rmw a || match rf a with
    | some w => moR.at w a && (List.range n).all fun c => !(moR.at w c && moR.at c a)
    | none => false
  let values := (List.range n).all fun a => match (e a).exp, rf a with
    | some x, some w => ((e w).val == x) == (e a).write
    | _, _ => true
  let noThinAir := (Rel.of n fun a b => po.at a b || rfR.at a b).acyclic
  let isSc := fun a => (e a).thread.isSome && (e a).ord == AtomicOrder.seqCst
  let poNl := fun a b => po.at a b && !sameLoc a b
  let scb := fun a b => po.at a b || hb.at a b && sameLoc a b || moR.at a b || fr.at a b ||
    (List.range n).any fun c => poNl a c && (List.range n).any fun d => hb.at c d && poNl d b
  let psc := Rel.of n fun a b => isSc a && isSc b && scb a b
  values && atomic && coherent && noThinAir && (!scAxiom || psc.acyclic)

/-- RC11's outcomes of `t`, as digit strings (registers, then the final x and y for a `final`
test), sorted. -/
def oracleWith (rsPoLoc scAxiom : Bool) (t : Test) : List String :=
  let outs := (choices (List.replicate (casCountOf t) [true, false])).flatMap fun oks =>
    let ev := events t oks
    let idxs := List.range ev.size
    let reads := idxs.filter fun a => ev[a]!.read
    let writesOf := fun l => idxs.filter fun a => ev[a]!.write && ev[a]!.loc == l
    let rfs := choices (reads.map fun r => (writesOf ev[r]!.loc).filter (· != r))
    let mos := choices ((List.range t.locs).map fun l =>
      let ws := writesOf l
      (perms (ws.drop 1)).map (ws.take 1 ++ ·))
    rfs.flatMap fun picks =>
      let rf := fun b => (reads.zip picks).lookup b
      mos.filterMap fun mo =>
        if !consistent ev rf mo rsPoLoc scAxiom then none else
        let regs := reads.foldl (fun rs b => match rf b with
          | some w => rs.set! ev[b]!.reg (match ev[b]!.cmp with
            | some e => (ev[w]!.val == e).toNat
            | none => ev[w]!.val)
          | none => rs) (Array.replicate t.regs 0)
        let fin := (mo.take 2).map fun ws => (ws.getLast?.map fun w => ev[w]!.val).getD 0
        some (digits (if t.final then regs ++ fin.toArray else regs))
  outs.eraseDups.mergeSort

def oracle : Test → List String := oracleWith false true

def LOp.isSc : LOp → Bool
  | .st _ _ o | .ld _ _ o => o == .seqCst
  | .cas _ _ _ _ s f => s == .seqCst && f == .seqCst
  | .xchg _ _ _ o => o == .seqCst
  | .ust .. | .uld .. | .fcmp .. => false

/-- The op with its load or its store `unordered`, as `uld` and `ust` say. -/
def LOp.unorder (uld ust : Bool) : LOp → LOp
  | .st loc v ord => if ust then .ust loc v else .st loc v ord
  | .ld loc r ord => if uld then .uld loc r else .ld loc r ord
  | op => op

/-- An operation with no `seq_cst`: RC11's SC axiom does not see it. -/
def LOp.noSc : LOp → Bool
  | .st _ _ o | .ld _ _ o | .xchg _ _ _ o => o != .seqCst
  | .cas _ _ _ _ s f => s != .seqCst && f != .seqCst
  | .ust .. | .uld .. | .fcmp .. => true

/-- The litmus shapes of the family, each a function of the store and the load order. -/
def shapes : List (String × Nat × Bool × (AtomicOrder → AtomicOrder → List (List LOp))) := [
  ("sb", 2, false, fun s l => [[.st x 1 s, .ld y 0 l], [.st y 1 s, .ld x 1 l]]),
  ("mp", 2, false, fun s l => [[.st x 1 s, .st y 1 s], [.ld y 0 l, .ld x 1 l]]),
  ("lb", 2, false, fun s l => [[.ld x 0 l, .st y 1 s], [.ld y 1 l, .st x 1 s]]),
  ("s", 1, true, fun s l => [[.st x 2 s, .st y 1 s], [.ld y 0 l, .st x 1 s]]),
  ("r", 1, true, fun s l => [[.st x 1 s, .st y 1 s], [.st y 2 s, .ld x 0 l]]),
  ("2+2w", 0, true, fun s _ => [[.st x 1 s, .st y 2 s], [.st y 1 s, .st x 2 s]]),
  ("wrc", 3, false, fun s l => [[.st x 1 s], [.ld x 0 l, .st y 1 s], [.ld y 1 l, .ld x 2 l]]),
  ("rwc", 3, false, fun s l => [[.st x 1 s], [.ld x 0 l, .ld y 1 l], [.st y 1 s, .ld x 2 l]]),
  ("iriw", 4, false, fun s l => [[.st x 1 s], [.st y 1 s], [.ld x 0 l, .ld y 1 l],
    [.ld y 2 l, .ld x 3 l]]),
  ("corr", 2, false, fun s l => [[.st x 1 s, .st x 2 s], [.ld x 0 l, .ld x 1 l]]),
  ("cowr", 1, true, fun s l => [[.st x 1 s, .ld x 0 l], [.st x 2 s]]),
  ("corw", 1, true, fun s l => [[.ld x 0 l, .st x 1 s], [.st x 2 s]])]

open AtomicOrder in
/-- The (store, load) orders of each shape: all relaxed, release/acquire, all `seq_cst`, and the
two mixes in which only the stores or only the loads are `seq_cst`. -/
def variants : List (String × AtomicOrder × AtomicOrder) :=
  [("relaxed", relaxed, relaxed), ("release_acquire", release, acquire), ("seq_cst", seqCst, seqCst),
   ("sc_stores", seqCst, acquire), ("sc_loads", release, seqCst)]

open AtomicOrder in
/-- The variants with `unordered` accesses: whether the loads and the stores are `unordered`, and
the (store, load) orders of the others. All `unordered`, and one side `unordered` with the other
relaxed or `seq_cst`. -/
def unorderedVariants : List (String × Bool × Bool × AtomicOrder × AtomicOrder) :=
  [("unordered", true, true, relaxed, relaxed), ("unordered_loads", true, false, relaxed, relaxed),
   ("unordered_stores", false, true, relaxed, relaxed),
   ("sc_stores_unordered_loads", true, false, seqCst, relaxed),
   ("unordered_stores_sc_loads", false, true, relaxed, seqCst)]

/-- `unordered` accesses beside RMWs and synchronization: `xchg+ust` and `xchg+xchg+ust` (an
`unordered` store does not come between an RMW and the message it read), `mp+uld` (after the
acquire load that read the release store, an `unordered` load reads what happened before it),
`corr+ust` (an `unordered` store between two relaxed loads does not undo what the first one read),
and `ld+uld` and `uld+ld` (a relaxed and an `unordered` load of x have no coherence, in either
order; only tests with both kinds in one thread show it, as an `unordered` load leaves no view). -/
def unorderedShapes : List (String × Nat × Bool × List (List LOp)) := [
  ("ld+uld", 2, false, [[.st x 1 .relaxed, .st x 2 .relaxed], [.ld x 0 .relaxed, .uld x 1]]),
  ("uld+ld", 2, false, [[.st x 1 .relaxed, .st x 2 .relaxed], [.uld x 0, .ld x 1 .relaxed]]),
  ("corr+ust", 2, true, [[.st x 1 .relaxed], [.ld x 0 .relaxed, .ust x 2, .ld x 1 .relaxed]]),
  ("xchg+ust", 1, true, [[.xchg x 0 1 .relaxed], [.ust x 2]]),
  ("xchg+xchg+ust", 2, true, [[.xchg x 0 1 .relaxed], [.xchg x 1 2 .relaxed], [.ust x 2]]),
  ("mp+uld", 2, false, [[.ust x 1, .st y 1 .release], [.ld y 0 .acquire, .uld x 1]])]

open AtomicOrder in
/-- `cmpxchg` mixed with `seq_cst` loads and stores: `sb+cas` (its first store is a `cmpxchg` that
succeeds), `sb+cas-r` (the second load is a
`cmpxchg` that may succeed) and `sb+cas-fail` (the second load is a `cmpxchg` that always fails, a
read with the failure order), `cas+cas` (two `cmpxchg`s of the initial value: at most one
succeeds, RMW atomicity), each with the orders `seq_cst`/`seq_cst`, `seq_cst`/`monotonic` and
`acq_rel`/`acquire`. -/
def casShapes : List (String × Nat × (AtomicOrder → AtomicOrder → List (List LOp))) := [
  ("sb+cas", 3, fun s f => [[.cas x 2 0 1 s f, .ld y 0 seqCst], [.st y 1 seqCst, .ld x 1 seqCst]]),
  ("sb+cas-r", 2, fun s f => [[.st x 1 seqCst, .ld y 0 seqCst], [.st y 1 seqCst, .cas x 1 0 2 s f]]),
  ("sb+cas-fail", 2, fun s f =>
    [[.st x 1 seqCst, .ld y 0 seqCst], [.st y 1 seqCst, .cas x 1 5 2 s f]]),
  ("cas+cas", 2, fun s f => [[.cas x 0 0 1 s f], [.cas x 1 0 2 s f]])]

open AtomicOrder in
def casVariants : List (String × AtomicOrder × AtomicOrder) :=
  [("seq_cst", seqCst, seqCst), ("seq_cst_relaxed", seqCst, relaxed), ("acq_rel", acqRel, acquire)]

open AtomicOrder in
/-- An exchange (an RMW that always writes) mixed with `seq_cst` loads and stores: `sb+xchg` (the
first store is an exchange) and `sb+xchg-r` (the second load is an exchange), with the exchange
`seq_cst` or `acq_rel`. -/
def xchgShapes : List (String × Nat × (AtomicOrder → List (List LOp))) := [
  ("sb+xchg", 3, fun o => [[.xchg x 2 1 o, .ld y 0 seqCst], [.st y 1 seqCst, .ld x 1 seqCst]]),
  ("sb+xchg-r", 2, fun o => [[.st x 1 seqCst, .ld y 0 seqCst], [.st y 1 seqCst, .xchg x 1 2 o]])]

open AtomicOrder in
/-- Programs whose weak outcome RC11 allows and a plausible SC rule excludes (the options for a
corrected SC order, docs/research/C10.md):
* `isa2`: the last load reads the relaxed 1, which was written after the `seq_cst` 2 but is older in
  modification order. A rule "a `seq_cst` load reads the newest `seq_cst` message or a later one"
  excludes it, also when it holds only for threads without a weaker read.
* `sb+relay`: a store buffering in which each writer hands over to the other reader by a relaxed
  flag (locations 2 and 3). A rule that lifts the bound only for a `seq_cst` store that is in the
  reader's own past excludes it.
* `rwc`: the second thread reads the `seq_cst` store by an acquire load. A rule that keeps the bound
  after an acquire read excludes it. -/
def scRuleTests : List Test := [
  { name := "rwc", variant := "sc_acquire", regs := 3, threads :=
      [[.st x 1 seqCst], [.ld x 0 acquire, .ld y 1 seqCst], [.st y 1 seqCst, .ld x 2 seqCst]] },
  { name := "isa2", variant := "sc_x", regs := 2, final := true, threads :=
      [[.st x 2 seqCst, .st y 1 relaxed], [.ld y 0 relaxed, .st x 1 relaxed], [.ld x 1 seqCst]] },
  { name := "sb+relay", variant := "sc_xy", regs := 4, threads :=
      [[.st x 1 seqCst, .st 2 1 relaxed], [.ld 2 0 relaxed, .ld y 1 seqCst],
       [.st y 1 seqCst, .st 3 1 relaxed], [.ld 3 2 relaxed, .ld x 3 seqCst]] },
  { name := "sb+futex", variant := "relaxed_store", regs := 2, threads :=
      [[.st x 1 seqCst, .fcmp y 0 0], [.st y 1 relaxed, .ld x 1 seqCst]] },
  { name := "sb+futex", variant := "seq_cst_store", regs := 2, threads :=
      [[.st x 1 seqCst, .fcmp y 0 0], [.st y 1 seqCst, .ld x 1 seqCst]] },
  { name := "sb+futex", variant := "xchg", regs := 3, threads :=
      [[.st x 1 seqCst, .fcmp y 0 0], [.xchg y 2 1 relaxed, .ld x 1 seqCst]] },
  { name := "sb+futex", variant := "store_first", regs := 2, final := true, threads :=
      [[.st x 1 seqCst, .fcmp y 0 0], [.st y 1 relaxed, .st x 2 seqCst]] },
  { name := "mp+relay", variant := "sc_xy", regs := 3, threads :=
      [[.st x 1 seqCst, .st 2 1 relaxed], [.ld 2 0 relaxed, .st y 1 seqCst],
       [.ld y 1 seqCst, .ld x 2 seqCst]] },
  { name := "sb+flag", variant := "sc_xy", regs := 3, threads :=
      [[.ld 2 0 relaxed, .st x 1 seqCst, .ld y 1 seqCst], [.st y 1 seqCst, .ld x 2 seqCst],
       [.st 2 1 relaxed]] }]

open AtomicOrder in
/-- The family: every shape in every variant, the tests of `sc.zig` (whose mixes are per thread),
`mp+rs`, the release sequence case, the `cmpxchg` rows and `scRuleTests`. -/
def family : List Test :=
  (shapes.flatMap fun (name, regs, final, th) => variants.map fun (v, s, l) =>
    { name, variant := v, regs, final, allSc := (th s l).all (·.all LOp.isSc), threads := th s l }) ++
  (shapes.flatMap fun (name, regs, final, th) => unorderedVariants.map fun (v, uld, ust, s, l) =>
    { name, variant := v, regs, final, threads := (th s l).map (·.map (LOp.unorder uld ust)) }) ++
  (unorderedShapes.map fun (name, regs, final, threads) =>
    { name, variant := "unordered", regs, final, threads }) ++
  (tests.filter fun t => t.variant == "mixed") ++
  [{ name := "mp+rs", variant := "release_acquire", regs := 2, threads :=
      [[.st x 1 relaxed, .st y 1 release, .st y 2 relaxed], [.ld y 0 acquire, .ld x 1 relaxed]] }] ++
  (casShapes.flatMap fun (name, regs, th) => casVariants.map fun (v, s, f) =>
    { name, variant := v, regs, allSc := (th s f).all (·.all LOp.isSc), threads := th s f }) ++
  (xchgShapes.flatMap fun (name, regs, th) => [("seq_cst", seqCst), ("acq_rel", acqRel)].map
    fun (v, o) => { name, variant := v, regs, allSc := (th o).all (·.all LOp.isSc), threads := th o }) ++
  scRuleTests

open AtomicOrder in
/-- A load or a store at each order of its kind, with a short name of the order. -/
def LOp.perOrder : LOp → List (String × LOp)
  | .st l v _ => ("uo", .ust l v) ::
    [("rlx", relaxed), ("rel", release), ("sc", seqCst)].map fun (n, o) => (n, .st l v o)
  | .ld l r _ => ("uo", .uld l r) ::
    [("rlx", relaxed), ("acq", acquire), ("sc", seqCst)].map fun (n, o) => (n, .ld l r o)
  | op => [("", op)]

/-- Every assignment of orders to the single loads and stores of `t`. -/
def perOp (t : Test) : List Test :=
  (choices (t.threads.map fun ops => choices (ops.map LOp.perOrder))).map fun ths =>
    let threads := ths.map (·.map (·.2))
    { t with threads, allSc := threads.all (·.all LOp.isSc),
             variant := ",".intercalate (ths.map fun ops => ".".intercalate (ops.map (·.1))) }

/-- The two-thread, two-location shapes at every order of every operation (1280 tests). `family` gives
all stores one order and all loads one order (or mixes per thread), so it has no test in which two
`seq_cst` accesses of a location surround weaker accesses of the other one; there RC11's SC order
may contradict the order of execution. -/
def perOpFamily : List Test :=
  (shapes.filter (["mp", "sb", "s", "r", "2+2w"].contains ·.1)).flatMap fun (name, regs, final, th) =>
    perOp { name, variant := "", regs, final, threads := th .relaxed .relaxed }

def sameSet (a b : List String) : Bool := a.all b.contains && b.all a.contains

/-- One row of the comparison: the test, the model's outcomes, RC11's, and RC11's without the SC
axiom. -/
structure Row where
  test : Test
  model : List String
  rc11 : List String
  rc11NoSc : List String
  deriving Inhabited

def rowOf (t : Test) : Row :=
  let rc11 := oracle t
  { test := t, model := ((modelOutcomes t).toOption.getD []).mergeSort, rc11,
    rc11NoSc := if t.threads.all (·.all LOp.noSc) then rc11 else oracleWith false false t }

def rows : List Row := family.map rowOf

def perOpRows : List Row := perOpFamily.map rowOf

#guard perOpFamily.length == 1280

-- Every load writes a register of its test (the outcome has a digit for each).
#guard (family ++ perOpFamily).all fun t => t.threads.all (·.all fun
  | .ld _ r _ | .cas _ r _ _ _ _ | .xchg _ r _ _ | .uld _ r | .fcmp _ r _ => r < t.regs
  | .st .. | .ust .. => true)

/-- The model's outcomes that RC11 forbids, per test. -/
def divergence : List (String × List String) := rows.filterMap fun r =>
  match r.model.filter (!r.rc11.contains ·) with
  | [] => none
  | extra => some (key r.test, extra)

-- The oracle against the independent interleaving oracle: for an all-`seq_cst` test RC11's
-- outcomes are the sequentially consistent interleavings.
#guard rows.all fun r => !r.test.allSc || sameSet r.rc11 (scOutcomes r.test)
-- The model never misses an RC11 outcome (the soundness direction), for every test of the family.
#guard rows.all fun r => !r.model.isEmpty && r.rc11.all r.model.contains
-- The same at every order of every single operation. A read floor that takes the scheduler's order
-- as the SC order passes the guard above and fails this one.
#guard perOpRows.all fun r => !r.model.isEmpty && r.rc11.all r.model.contains
-- The model is RC11 without the SC axiom (`seq_cst` is `acq_rel`, ORD-03) and nothing else: equal
-- outcome sets.
#guard (rows ++ perOpRows).all fun r => r.model == r.rc11NoSc
-- The divergence that ORD-03 records, exactly: the outcomes that only the SC axiom forbids.
-- (`2+2w` has no load, so its `sc_stores_unordered_loads` is `sc_stores` again.)
#guard divergence == [("sb seq_cst", ["00"]), ("r seq_cst", ["012"]), ("2+2w seq_cst", ["11"]),
  ("2+2w sc_stores", ["11"]), ("rwc seq_cst", ["100"]), ("iriw seq_cst", ["1010"]),
  ("2+2w sc_stores_unordered_loads", ["11"]),
  ("sb+cas seq_cst", ["000"]), ("sb+cas seq_cst_relaxed", ["000"]), ("sb+cas-r seq_cst", ["00"]),
  ("sb+cas-r seq_cst_relaxed", ["00"]), ("sb+cas-fail seq_cst", ["00"]),
  ("sb+xchg seq_cst", ["000"]), ("sb+xchg-r seq_cst", ["00"])]
-- The outcomes that `scRuleTests` are about: RC11 allows each, and `cmpxchg` with the failure order
-- `monotonic` may fail on an old value although its success order is `seq_cst`.
#guard [("isa2", "sc_x", "1121"), ("sb+relay", "sc_xy", "1010"), ("rwc", "sc_acquire", "100"),
    ("sb+cas-fail", "seq_cst_relaxed", "00")].all fun (n, v, o) =>
  rows.any fun r => r.test.name == n && r.test.variant == v && r.rc11.contains o
-- `sb+flag`: a relaxed read before the store buffering. RC11 still forbids `r1 = r2 = 0`, whether
-- the flag was read or not; a rule that drops the bound after a weaker read allows `100`.
#guard let out := oracle { name := "sb+flag", variant := "sc_xy", regs := 3, threads :=
      [[.ld 2 0 .relaxed, .st x 1 .seqCst, .ld y 1 .seqCst], [.st y 1 .seqCst, .ld x 2 .seqCst],
       [.st 2 1 .relaxed]] }
  !out.contains "100" && !out.contains "000" && out.contains "111"
-- `mp+rs`: RC11's original release sequence forbids `20` (the acquire load read the relaxed
-- same-thread store after the release store, then x = 0); C++20's, the model's, allows it.
#guard let r := rows.find? (·.test.name == "mp+rs") |>.get!
  !(oracleWith true true r.test).contains "20" && r.rc11.contains "20"

def parseLine (line : String) : Option (String × List (String × Nat)) :=
  match line.trimAscii.toString.splitOn " " with
  | "litmus" :: name :: variant :: "rounds" :: _ :: rest =>
    let pairs := rest.filterMap fun p => match p.splitOn ":" with
      | [o, c] => c.toNat?.map (o, ·)
      | _ => none
    if pairs.length == rest.length then some (s!"{name} {variant}", pairs) else none
  | _ => none

def main (files : List String) : IO UInt32 := do
  if files.isEmpty then
    IO.eprintln "usage: Sc.lean FILE..."
    return 2
  let mut bad : List String := []
  for file in files do
    let lines := ((← IO.FS.readFile file).splitOn "\n").filter (·.startsWith "litmus ")
    for t in tests do
      match modelOutcomes t with
      | .error e => bad := bad ++ [e]
      | .ok os =>
        match lines.filterMap parseLine |>.filter (·.1 == key t) with
        | [(_, obs)] =>
          for (o, c) in obs do
            let sc := (scOutcomes t).contains o
            if !os.contains o then
              bad := bad ++ [s!"{file}: {key t}: outcome {o} ({c} rounds) is not a model outcome {os}"]
            else if t.allSc && !sc then
              bad := bad ++ [s!"{file}: {key t}: outcome {o} ({c} rounds) is not sequentially \
                consistent"]
            else
              IO.println s!"match {file}: {key t} {o} ({c} rounds){if sc then "" else " [not SC]"}"
        | [] => bad := bad ++ [s!"{file}: no line for {key t}"]
        | _ => bad := bad ++ [s!"{file}: more than one line for {key t}"]
  for t in tests do
    IO.println s!"{key t}: model {(modelOutcomes t).toOption.getD []} sc {scOutcomes t}"
  for r in rows do
    let extra := r.model.filter (!r.rc11.contains ·)
    IO.println s!"oracle {key r.test}: {if extra.isEmpty then "agree" else s!"diverge {extra}"}"
  if bad.isEmpty then
    IO.println s!"sc order: {files.length} file(s) pass"
    return 0
  for b in bad do IO.eprintln s!"error: {b}"
  return 1

end Sc

def main (args : List String) : IO UInt32 := Sc.main args
