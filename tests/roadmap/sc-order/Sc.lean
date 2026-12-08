import ZigLean.Mem.Thread

/-! C10: what the model's atomics (`ZigLean/Mem/Thread.lean`) can and cannot separate between
relaxed, release/acquire and `seq_cst` (`docs/research/C10.md`).

`modelOutcomes t` is the model's outcome set of litmus test `t` of `sc.zig`: every interleaving
and, at each operation, every option the model offers (the harness of
`tests/roadmap/weak-ordering/Litmus.lean`). `scOutcomes t` is the outcome set of the sequential
interleavings of the same operations over a plain store: for a test whose operations are all
`seq_cst`, it is RC11's outcome set (every access is in the total SC order, which then agrees
with program order and reads-from).

The `#guard`s record the facts the research rests on:

* the model contains every sequentially consistent outcome (it over-approximates);
* it contains outcomes that RC11 forbids for the all-`seq_cst` tests (`sb`: both loads 0; `2+2w`:
  both locations end with the first thread's value; `iriw`: the readers disagree on the order of
  the writes), which is premise ORD-03; and
* its outcome set for `seq_cst` equals that for release/acquire, so a litmus proof cannot tell the
  two apart.

`lake env lean --run tests/roadmap/sc-order/Sc.lean FILE...` also checks observation files
(`sc.zig`): every observed outcome must be a model outcome, and for an all-`seq_cst` test also an
SC outcome (a hardware outcome outside it would be a miscompilation or a harness error). -/

open Zig

namespace Sc

inductive LOp where
  | st (loc : Nat) (v : Nat) (ord : AtomicOrder)
  | ld (loc : Nat) (reg : Nat) (ord : AtomicOrder)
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
       [.ld y 2 seqCst, .ld x 3 seqCst]] }]

def cell (loc : Nat) : Ptr := ⟨some loc, 0⟩

def optionCount (m : Mem) (t : ThreadId) : LOp → Nat
  | .st loc _ ord => storeCount 32 ord 4 (cell loc) { m with current := t }
  | .ld loc _ ord => loadCount 32 ord 4 (cell loc) { m with current := t }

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
    [(Array.replicate 4 (.int 0), 4, .global), (Array.replicate 4 (.int 0), 4, .global)]
  let mut m := Mem.ofGlobals .fresh cells
  for _ in t.threads do
    match (Thread.fork.run m).run with
    | some (.ok (_, m')) => m := m'
    | _ => throw s!"{t.name} {t.variant}: fork failed"
  let results := explore t.final m (Array.replicate t.regs 0) t.threads
  if results.any (·.isNone) then throw s!"{t.name} {t.variant}: a model operation threw"
  return (results.filterMap id |>.map digits).eraseDups

/-- Sequentially consistent interleavings over a plain store `(x, y)`. -/
partial def scExplore (final : Bool) (mem : Array Nat) (regs : Array Nat) (progs : List (List LOp)) :
    List (Array Nat) :=
  if progs.all (·.isEmpty) then [if final then regs ++ mem else regs] else
  (progs.zipIdx.filterMap fun (ops, k) => ops.head?.map (·, k)).flatMap fun (op, k) =>
    let rest := progs.set k (progs[k]!.tail)
    match op with
    | .st loc v _ => scExplore final (mem.set! loc v) regs rest
    | .ld loc reg _ => scExplore final mem (regs.set! reg mem[loc]!) rest

def scOutcomes (t : Test) : List String :=
  (scExplore t.final #[0, 0] (Array.replicate t.regs 0) t.threads |>.map digits).eraseDups

def find (n v : String) : Test :=
  (tests.find? fun t => t.name == n && t.variant == v).getD (tests.head!)

def model (n v : String) : List String := (modelOutcomes (find n v)).toOption.getD []

-- The model over-approximates SC: every interleaving outcome is a model outcome.
#guard tests.all fun t => (scOutcomes t).all fun o => (model t.name t.variant).contains o

-- ORD-03, with counterexamples: RC11 forbids these outcomes for the all-`seq_cst` tests (each is
-- absent from the interleavings), and the model produces them.
#guard [("sb", "00"), ("2+2w", "11"), ("iriw", "1010")].all fun (n, o) =>
  !(scOutcomes (find n "seq_cst")).contains o && (model n "seq_cst").contains o

-- Release/acquire (release stores for `2+2w`, and `sb` mixed with one non-`seq_cst` thread)
-- genuinely allow them in RC11, and the model agrees: only the `seq_cst` variants have too many.
#guard [("sb", "release_acquire", "00"), ("2+2w", "release", "11"), ("iriw", "acquire", "1010"),
    ("sb", "mixed", "00")].all fun (n, v, o) => (model n v).contains o

-- The model cannot tell `seq_cst` from release/acquire: equal outcome sets.
#guard model "sb" "seq_cst" == model "sb" "release_acquire"
#guard model "iriw" "seq_cst" == model "iriw" "acquire"
#guard model "2+2w" "seq_cst" == model "2+2w" "release"

def key (t : Test) : String := s!"{t.name} {t.variant}"

/-! ## The RC11 oracle (C10 phase 1)

`oracle t` is the outcome set of `t` under RC11 (Lahav, Vafeiadis, Kang, Hur, Dreyer, "Repairing
Sequential Consistency in C/C++11", PLDI 2017), computed axiomatically and independently of the
model: it enumerates every candidate execution (a reads-from choice for every read, a
modification order for every location, the initial writes first) and keeps the consistent ones.
With no fences, no RMWs and no non-atomic accesses (the family below), consistency is

* coherence: `hb ; eco?` is irreflexive, `hb = (po ∪ sw)⁺`, `eco = (rf ∪ mo ∪ fr)⁺`;
* no thin air: `po ∪ rf` is acyclic;
* SC: `psc = [E_sc] ; scb ; [E_sc]` is acyclic, with
  `scb = po ∪ po≠loc ; hb ; po≠loc ∪ hb|loc ∪ mo ∪ fr`.

`sw` is `[W_rel] ; rs ; rf ; [R_acq]` with the release sequence of C++20 (`rs = [W] ; (rf ; rmw)*`,
which is the identity without RMWs), the one LLVM and so Zig inherit; `rsPoLoc` selects RC11's
original `rs = [W] ; po|loc? ; [W]`, which also lets a later same-thread write to the location
carry the release (`mp+rs` below shows the difference). The initial writes are `po`-before every
event and not `seq_cst`.

This is test evidence, not a judgment and not part of the trusted base: it is an executable
reference that the model's outcome sets are compared with, over a finite family. -/

/-- An event of a candidate execution: an initial write (`thread = none`), a store or a load. -/
structure Ev where
  thread : Option Nat
  idx : Nat
  write : Bool
  loc : Nat
  /-- A write's value; a load's register. -/
  arg : Nat
  ord : AtomicOrder
  deriving Inhabited

/-- Release and acquire as C11 reads the orders (`acq_rel` is both; `seq_cst` is both). -/
def relOrd (o : AtomicOrder) : Bool := o == .release || o == .acqRel || o == .seqCst
def acqOrd (o : AtomicOrder) : Bool := o == .acquire || o == .acqRel || o == .seqCst

def locs : Nat := 2

def events (t : Test) : Array Ev :=
  let init := (List.range locs).map fun l =>
    ({ thread := none, idx := 0, write := true, loc := l, arg := 0, ord := .relaxed } : Ev)
  let ops := t.threads.zipIdx.flatMap fun (ops, k) => ops.zipIdx.map fun (op, i) =>
    match op with
    | .st loc v ord => ({ thread := some k, idx := i, write := true, loc, arg := v, ord } : Ev)
    | .ld loc r ord => { thread := some k, idx := i, write := false, loc, arg := r, ord }
  (init ++ ops).toArray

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
original release sequence. -/
def consistent (ev : Array Ev) (rf : Nat → Option Nat) (mo : List (List Nat)) (rsPoLoc : Bool) :
    Bool :=
  let n := ev.size
  let e : Nat → Ev := fun a => ev[a]!
  let po := Rel.of n fun a b => match (e a).thread, (e b).thread with
    | none, some _ => true
    | some i, some j => i == j && (e a).idx < (e b).idx
    | _, _ => false
  let rfR := Rel.of n fun a b => !(e b).write && rf b == some a
  let moR := Rel.of n fun a b => mo.any fun ws =>
    match ws.idxOf? a, ws.idxOf? b with
    | some i, some j => i < j
    | _, _ => false
  let fr := Rel.of n fun a b => !(e a).write && (List.range n).any fun w => rfR.at w a && moR.at w b
  let sameLoc := fun a b => (e a).loc == (e b).loc
  let rs := fun a w => a == w || (rsPoLoc && po.at a w && (e w).write && sameLoc a w)
  let sw := Rel.of n fun a b => (e a).write && relOrd (e a).ord && !(e b).write && acqOrd (e b).ord &&
    (List.range n).any fun w => rs a w && rfR.at w b
  let hb := (Rel.of n fun a b => po.at a b || sw.at a b).plus
  let eco := (Rel.of n fun a b => rfR.at a b || moR.at a b || fr.at a b).plus
  let coherent := (List.range n).all fun a => !hb.at a a &&
    (List.range n).all fun b => !(hb.at a b && eco.at b a)
  let noThinAir := (Rel.of n fun a b => po.at a b || rfR.at a b).acyclic
  let isSc := fun a => (e a).thread.isSome && (e a).ord == AtomicOrder.seqCst
  let poNl := fun a b => po.at a b && !sameLoc a b
  let scb := fun a b => po.at a b || hb.at a b && sameLoc a b || moR.at a b || fr.at a b ||
    (List.range n).any fun c => poNl a c && (List.range n).any fun d => hb.at c d && poNl d b
  let psc := Rel.of n fun a b => isSc a && isSc b && scb a b
  coherent && noThinAir && psc.acyclic

/-- RC11's outcomes of `t`, as digit strings (registers, then the final x and y for a `final`
test), sorted. -/
def oracleWith (rsPoLoc : Bool) (t : Test) : List String :=
  let ev := events t
  let idxs := List.range ev.size
  let reads := idxs.filter fun a => !ev[a]!.write
  let writesOf := fun l => idxs.filter fun a => ev[a]!.write && ev[a]!.loc == l
  let rfs := choices (reads.map fun r => writesOf ev[r]!.loc)
  let mos := choices ((List.range locs).map fun l =>
    let ws := writesOf l
    (perms (ws.drop 1)).map (ws.take 1 ++ ·))
  let outs := rfs.flatMap fun picks =>
    let rf := fun b => (reads.zip picks).lookup b
    mos.filterMap fun mo =>
      if !consistent ev rf mo rsPoLoc then none else
      let regs := reads.foldl (fun rs b => match rf b with
        | some w => rs.set! ev[b]!.arg ev[w]!.arg
        | none => rs) (Array.replicate t.regs 0)
      let fin := mo.map fun ws => (ws.getLast?.map fun w => ev[w]!.arg).getD 0
      some (digits (if t.final then regs ++ fin.toArray else regs))
  outs.eraseDups.mergeSort

def oracle : Test → List String := oracleWith false

/-- ORD-03 as a program transformation: every `seq_cst` access read as `acq_rel`. -/
def weaken (t : Test) : Test :=
  let w := fun o => if o == AtomicOrder.seqCst then AtomicOrder.acqRel else o
  { t with allSc := false, threads := t.threads.map (·.map fun
    | .st l v o => .st l v (w o)
    | .ld l r o => .ld l r (w o)) }

def LOp.isSc : LOp → Bool
  | .st _ _ o | .ld _ _ o => o == .seqCst

def usesSc (t : Test) : Bool := t.threads.any (·.any LOp.isSc)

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
  ("cowr", 1, true, fun s l => [[.st x 1 s, .ld x 0 l], [.st x 2 s]])]

open AtomicOrder in
/-- The (store, load) orders of each shape: all relaxed, release/acquire, all `seq_cst`, and the
two mixes in which only the stores or only the loads are `seq_cst`. -/
def variants : List (String × AtomicOrder × AtomicOrder) :=
  [("relaxed", relaxed, relaxed), ("release_acquire", release, acquire), ("seq_cst", seqCst, seqCst),
   ("sc_stores", seqCst, acquire), ("sc_loads", release, seqCst)]

open AtomicOrder in
/-- The family: every shape in every variant, the tests of `sc.zig` (whose mixes are per thread),
and `mp+rs`, the release sequence case. -/
def family : List Test :=
  (shapes.flatMap fun (name, regs, final, th) => variants.map fun (v, s, l) =>
    { name, variant := v, regs, final, allSc := (th s l).all (·.all LOp.isSc), threads := th s l }) ++
  (tests.filter fun t => t.variant == "mixed") ++
  [{ name := "mp+rs", variant := "release_acquire", regs := 2, threads :=
      [[.st x 1 relaxed, .st y 1 release, .st y 2 relaxed], [.ld y 0 acquire, .ld x 1 relaxed]] }]

def sameSet (a b : List String) : Bool := a.all b.contains && b.all a.contains

/-- One row of the comparison: the test, the model's outcomes, RC11's, and RC11's with
`seq_cst` read as `acq_rel`. -/
structure Row where
  test : Test
  model : List String
  rc11 : List String
  rc11Weak : List String

def rows : List Row := family.map fun t =>
  let rc11 := oracle t
  { test := t, model := ((modelOutcomes t).toOption.getD []).mergeSort, rc11,
    rc11Weak := if usesSc t then oracle (weaken t) else rc11 }

-- Every load writes a register of its test (the outcome has a digit for each).
#guard family.all fun t => t.threads.all (·.all fun
  | .ld _ r _ => r < t.regs
  | .st .. => true)

/-- The model's outcomes that RC11 forbids, per test. -/
def divergence : List (String × List String) := rows.filterMap fun r =>
  match r.model.filter (!r.rc11.contains ·) with
  | [] => none
  | extra => some (key r.test, extra)

-- The oracle against the independent interleaving oracle: for an all-`seq_cst` test RC11's
-- outcomes are the sequentially consistent interleavings.
#guard family.all fun t => !t.allSc || sameSet (oracle t) (scOutcomes t)
-- The model never misses an RC11 outcome (the soundness direction), for every test.
#guard rows.all fun r => !r.model.isEmpty && r.rc11.all r.model.contains
-- Without `seq_cst` the model is RC11: equal outcome sets.
#guard rows.all fun r => usesSc r.test || r.model == r.rc11
-- With `seq_cst` the model is RC11 with `seq_cst` read as `acq_rel` and nothing else (ORD-03).
#guard rows.all fun r => r.model == r.rc11Weak
-- The divergence that ORD-03 records, exactly: the SC-forbidden outcomes of the all-`seq_cst`
-- tests and of the mixes whose `seq_cst` accesses alone forbid them. Phase 2 (the SC floors)
-- must empty this list without changing any other row.
#guard divergence == [("sb seq_cst", ["00"]), ("r seq_cst", ["012"]), ("2+2w seq_cst", ["11"]),
  ("2+2w sc_stores", ["11"]), ("rwc seq_cst", ["100"]), ("iriw seq_cst", ["1010"])]
-- `mp+rs`: RC11's original release sequence forbids `20` (the acquire load read the relaxed
-- same-thread store after the release store, then x = 0); C++20's, the model's, allows it.
#guard let t := family.getLast!; !(oracleWith true t).contains "20" && (oracle t).contains "20"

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
