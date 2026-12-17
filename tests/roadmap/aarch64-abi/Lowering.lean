/-! T04, instruction-level ordering strength: the `lower` rows of
`tests/roadmap/aarch64-abi/expected/<zig>/<triple>-<mode>.txt` (`docs/aarch64-abi.md`, §Lowering
of atomics) against what the model's atomics need from the compiled code.

`scripts/aarch64-abi.py` builds `lowering.zig` with `-femit-asm` at the baseline and at each other
CPU of the profile, and writes one row per function:
`lower <cpu> <kind> <type> <op> <orderings> <tokens>`, and one `lower <cpu> helper <symbol>
<tokens>` row for each outline-atomics helper the functions call. A token is an access of the
cell (`<mnemonic>:<w|x>`), an encoded instruction (`inst:<hex>`), a barrier (`dmb:<option>`), a
branch to a local label (`<mnemonic>>L<k>`), a label (`L<k>:`), a call (`bl><symbol>`) or a jump out
(`jmp><symbol>`), `ret` or `clrex`.

The model's atomics (premise ORD-01) are an RC11 approximation: `seq_cst` is `acq_rel` plus the SC
floors of C10 (`cmpxchg` keeps the `acq_rel` reading, ORD-03). ORD-06 rests on the standard
C11-to-ARMv8 mapping being sound for RC11. This file checks that the compiled code is at least that
mapping, for every row:

* every path of the function from its entry to a `ret` (a branch back to a place already on the
  path is a retry and ends the path; every write between that place and the branch must be a
  conditional one, a store-exclusive or a compare-and-swap, so the retried attempt wrote
  nothing) ends with one access that does the operation atomically: a single read or write of
  the cell's width (a 16-byte `ldp`/`stp` only with `lse2`), an exclusive pair (an exclusive load,
  then an exclusive store), a single read-modify-write instruction (LSE, `cas`, `casp`, `swp`) or a
  call of a checked helper; only reads come before it;
* a read-modify-write (and a `cmpxchg` that is not weak) never ends a path with a store-exclusive
  or a `cas` that may have failed: its retry branch must follow it;
* the read is an acquire (`ldar`, `ldapr`, an `a` variant) or a `dmb ish`/`dmb ishld` follows it,
  when the ordering has acquire semantics (`acquire`, `acq_rel`, `seq_cst`; a `cmpxchg` when its
  success or failure ordering has); the write is a release (`stlr`, an `l` variant) or a
  `dmb ish` comes before it, when the ordering has release semantics;
* for `seq_cst` (a `cmpxchg` when its success ordering is), RCsc: the read (not a store's) is an
  RCsc acquire (`ldar`, `ldaxr`/`ldaxp`, an `a` variant; not `ldapr`) or a `dmb ish` comes before
  it, and the write (not a load's write-back) is a release or a `dmb ish` follows it; a called
  helper's body passes this too;
* every access has the cell's size;
* a helper's body is itself checked as its name says (`__aarch64_<op><bytes>_<ordering>`).

It also fails on a missing, repeated or unknown row, an unknown token or instruction, a helper row
nobody calls and a call without a helper row. Declared divergences (`divergentHelpers`,
`divergentRows`) are printed, never counted as a match, and fail the check when they pass.

`lake env lean --run tests/roadmap/aarch64-abi/Lowering.lean TRIPLE FILE...` -/

namespace T04Lowering

/-! ## Instructions -/

/-- One access of the cell. `cond`: the write may not happen (a store-exclusive, a `cas`). -/
structure Access where
  read : Bool
  write : Bool
  excl : Bool := false
  /-- One instruction that reads and writes atomically. -/
  rmw : Bool := false
  cond : Bool := false
  acq : Bool := false
  /-- An RCpc acquire (`ldapr`, `ldapur`): unlike `ldar` it may be satisfied before an earlier
  release (Arm ARM: Barrier-ordered-before names Load-Acquire, not Load-AcquirePC). -/
  rcpc : Bool := false
  rel : Bool := false
  size : Nat
  deriving Repr, BEq, Inhabited

inductive Ins where
  | acc (a : Access)
  /-- `full`: `dmb ish`; else `dmb ishld` (orders earlier reads before later accesses). -/
  | fence (full : Bool)
  | br (cond : Bool) (label : String)
  | label (name : String)
  | ret
  | call (helper : String) (jump : Bool)
  | nop
  deriving Repr, BEq, Inhabited


def sizeOfSuffix (s : String) (reg : String) : Option Nat :=
  match s, reg with
  | "b", "w" => some 1 | "h", "w" => some 2 | "", "w" => some 4 | "", "x" => some 8 | _, _ => none

/-- The single-register loads and stores, by mnemonic without its size suffix: read?, exclusive?,
acquire (`ldar`, `ldapr`, `ldaxr`) or release (`stlr`, `stlxr`). -/
def plainForms : List (String × Bool × Bool × Bool) :=
  [("ldr", true, false, false), ("ldur", true, false, false), ("ldar", true, false, true),
   ("ldapr", true, false, true), ("ldapur", true, false, true), ("ldxr", true, true, false),
   ("ldaxr", true, true, true), ("str", false, false, false), ("stur", false, false, false),
   ("stlr", false, false, true), ("stlur", false, false, true), ("stxr", false, true, false),
   ("stlxr", false, true, true)]

/-- The pair loads and stores (16 bytes with `x` registers, 8 with `w`). -/
def pairForms : List (String × Bool × Bool × Bool) :=
  [("ldp", true, false, false), ("ldxp", true, true, false), ("ldaxp", true, true, true),
   ("stp", false, false, false), ("stxp", false, true, false), ("stlxp", false, true, true)]

/-- The read-modify-write families: `cas`, `casp`, `swp`, `ld<op>`, `st<op>` (no result, so no
acquire), each with an ordering suffix (`a`, `l`, `al`) and a size suffix (`b`, `h`). -/
def rmwBases : List String :=
  ["casp", "cas", "swp"] ++ (["add", "clr", "eor", "set", "smax", "smin", "umax", "umin"].flatMap
    fun op => ["ld" ++ op, "st" ++ op])

def decodeRmw (m reg : String) : Option Access := do
  let base ← rmwBases.find? (m.startsWith ·)
  let rest := (m.drop base.length).toString
  let orders := ["", "a", "l", "al"]
  let sizes := ["", "b", "h"]
  let (o, s) ← (orders.flatMap fun o => sizes.map (o, ·)).find? fun (o, s) => o ++ s == rest
  if base == "casp" && s != "" then none
  let size ← if base == "casp" then (if reg == "x" then some 16 else if reg == "w" then some 8 else none)
    else sizeOfSuffix s reg
  -- `st<op>` has no acquire form: it returns nothing.
  if base.startsWith "st" && (o == "a" || o == "al") then none
  pure { read := true, write := true, rmw := true, cond := base.startsWith "cas",
         acq := o == "a" || o == "al", rel := o == "l" || o == "al", size }

def decodeAccess (tok : String) : Option Access := do
  let [m, reg] := tok.splitOn ":" | none
  if let some a := decodeRmw m reg then return a
  for (base, read, excl, ordered) in pairForms do
    if m == base then
      let size ← if reg == "x" then some 16 else if reg == "w" then some 8 else none
      return { read, write := !read, excl, cond := excl && !read, acq := read && ordered,
               rel := !read && ordered, size }
  -- `ldrsb`/`ldrsh` (sign-extending) are reads of 1 and 2 bytes.
  for (base, size) in [("ldrsb", 1), ("ldrsh", 2), ("ldursb", 1), ("ldursh", 2)] do
    if m == base then return { read := true, write := false, size }
  for (base, read, excl, ordered) in plainForms do
    for s in ["", "b", "h"] do
      if m == base ++ s then
        let size ← sizeOfSuffix s reg
        return { read, write := !read, excl, cond := excl && !read, acq := read && ordered,
                 rcpc := base.startsWith "ldap", rel := !read && ordered, size }
  none

def hexVal? (s : String) : Option Nat :=
  s.toList.foldlM (init := 0) fun n c =>
    if c.isDigit then some (16 * n + (c.toNat - '0'.toNat))
    else if 'a' ≤ c && c ≤ 'f' then some (16 * n + (c.toNat - 'a'.toNat + 10)) else none

/-- An LSE instruction from its encoding (Arm ARM C6.2: CAS, CASP, SWP, LD<op>/ST<op>). -/
def decodeInst (w : Nat) : Option Access :=
  let bit (i : Nat) := (w >>> i) % 2 == 1
  let field (i n : Nat) := (w >>> i) % (2 ^ n)
  let size := 2 ^ field 30 2
  if field 23 7 == 0b0010001 && bit 21 && field 10 5 == 0b11111 then
    some { read := true, write := true, rmw := true, cond := true, acq := bit 22, rel := bit 15, size }
  else if !bit 31 && field 23 7 == 0b0010000 && bit 21 && field 10 5 == 0b11111 then
    some { read := true, write := true, rmw := true, cond := true, acq := bit 22, rel := bit 15,
           size := if bit 30 then 16 else 8 }
  else if field 24 6 == 0b111000 && bit 21 && (field 10 6 == 0b100000 || (!bit 15 && field 10 2 == 0)) then
    some { read := true, write := true, rmw := true, acq := bit 23, rel := bit 22, size }
  else none

def decode (tok : String) : Except String Ins := do
  if tok == "ret" then return .ret
  if tok == "clrex" || tok == "isb" then return .nop
  if tok.endsWith ":" then return .label (tok.dropEnd 1).toString
  if tok == "dmb:ish" || tok == "dmb:sy" || tok == "dsb:ish" || tok == "dsb:sy" then return .fence true
  if tok == "dmb:ishld" then return .fence false
  match tok.splitOn ">" with
  | ["bl", h] => return .call h false
  | ["jmp", h] => return .call h true
  | [m, l] =>
    if m == "b" then return .br false l
    if m.startsWith "b." || ["cbz", "cbnz", "tbz", "tbnz"].contains m then return .br true l
    throw s!"unknown branch `{tok}`"
  | _ => pure ()
  if tok.startsWith "inst:" then
    let some w := hexVal? (tok.drop 5).toString | throw s!"malformed `{tok}`"
    let some a := decodeInst w | throw s!"`{tok}` is not an instruction this check knows"
    return .acc a
  let some a := decodeAccess tok | throw s!"unknown instruction `{tok}`"
  return .acc a

/-! ## Paths -/

inductive Ev where
  | acc (a : Access) (guarded : Bool)
  | fence (full : Bool)
  | call (helper : String)
  deriving Repr, BEq, Inhabited

/-- Marks the conditional writes from event `k` on as having taken effect. -/
def guardFrom (k : Nat) (evs : Array Ev) : Array Ev :=
  evs.mapIdx fun j e => match e with
    | .acc a _ => if j ≥ k && a.cond then .acc a true else e
    | _ => e

/-- The paths from position `i`; `onPath` maps each position on the path so far to the number of
events before it; `fuel` bounds the work. -/
partial def walk (code : Array Ins) (i : Nat) (onPath : List (Nat × Nat)) (evs : Array Ev)
    (fuel : Nat) : Except String (List (Array Ev)) := do
  if fuel == 0 then throw "too many paths"
  let some ins := code[i]? | throw "a path runs past the end of the function"
  let here := (i, evs.size) :: onPath
  match ins with
  | .ret => pure [evs]
  | .nop | .label _ => walk code (i + 1) here evs (fuel - 1)
  | .acc a => walk code (i + 1) here (evs.push (.acc a false)) (fuel - 1)
  | .fence f => walk code (i + 1) here (evs.push (.fence f)) (fuel - 1)
  | .call h jump =>
    let evs := evs.push (.call h)
    if jump then pure [evs] else walk code (i + 1) here evs (fuel - 1)
  | .br cond l =>
    let some t := (List.range code.size).find? (fun j => code[j]! == .label l)
      | throw s!"branch to an unknown label {l}"
    let next := if cond then [i + 1] else []
    match here.lookup t with
    | some k =>
      -- A retry: back to `t`, whose events start at `k`. The path goes on only on the other edge,
      -- where the loop's conditional writes took effect.
      unless cond do throw s!"unconditional branch back to {l}: the operation never ends"
      let loop := evs.toList.drop k
      if loop.any (fun e => match e with | .acc a _ => a.write && !a.cond | .call _ => true | _ => false) then
        throw s!"a loop back to {l} contains a write that always happens or a call"
      next.foldlM (init := []) fun out n => return out ++ (← walk code n here (guardFrom k evs) (fuel - 1))
    | none =>
      (next ++ [t]).foldlM (init := []) fun out n => return out ++ (← walk code n here evs (fuel - 1))

/-- Every path from the entry to a `ret` (or a jump out), as its events. A branch to a position
already on the path ends it; it must be conditional, every write between the target and the
branch conditional, and those writes are then `guarded`: on the path that goes on, they took
effect. -/
def paths (code : Array Ins) : Except String (List (List Ev)) := do
  let ps ← walk code 0 [] #[] 10000
  pure (ps.map Array.toList)

/-! ## The requirement of each operation -/

inductive Kind | load | store | rmw | cmpxchg (weak : Bool)
  deriving Repr, BEq

structure Need where
  kind : Kind
  acq : Bool
  rel : Bool
  /-- `seq_cst` (a `cmpxchg` whose success ordering is): the access is RCsc, see `checkPath`. -/
  sc : Bool := false
  size : Nat

/-- An outline-atomics helper `aarch64_<op><bytes>_<relax|acq|rel|acq_rel>` as the access it
stands for (when its body passes as that). -/
def helperAccess (name : String) : Option (Need × Access) := do
  let rest ← if name.startsWith "aarch64_" then some (name.drop 8).toString else none
  let found : Option (String × String) := ["cas", "swp", "ldadd", "ldclr", "ldeor", "ldset"].findSome?
    fun op => if rest.startsWith op then some (op, (rest.drop op.length).toString) else none
  let (op, more) ← found
  let bytes :: ordParts := more.splitOn "_" | none
  let ord := "_".intercalate ordParts
  let size ← bytes.toNat?
  unless [1, 2, 4, 8, 16].contains size && (size != 16 || op == "cas") do none
  let (acq, rel) ← match ord with
    | "relax" => some (false, false) | "acq" => some (true, false) | "rel" => some (false, true)
    | "acq_rel" => some (true, true) | _ => none
  let kind := if op == "cas" then Kind.cmpxchg false else .rmw
  pure ({ kind, acq, rel, size },
        { read := true, write := true, rmw := true, cond := op == "cas", acq, rel, size })

/-- The declared divergences: outline-atomics helpers (by name prefix) whose body is weaker than
their name on some path, with that path's problem. Each is printed as a divergence, never counted
as a match, and so is every function that calls it; the check fails if one passes (the list is
stale) or fails with another problem.

`__aarch64_cas16_*` (every Zig version; `docs/architecture-audit/2026-12-08-outline-cas16-torn-read.md`):
the load-exclusive/store-exclusive fallback returns when the comparison fails, without a
store-exclusive, so the 16 bytes it returns (and compared) need not be one value of the cell
(Arm ARM: an `ldxp`/`ldaxp` is single-copy atomic only with a successful `stxp`/`stlxp`). LLVM's
inline lowering of the same `cmpxchg` stores the value back on failure for this reason. The
translator rejects every `cmpxchg` that reaches it (`OUTLINE_ATOMIC`, `Dialect.cas16ViaHelper`). -/
def divergentHelpers : List (String × String) :=
  [("aarch64_cas16_", "a 16-byte exclusive load without its store-exclusive is not single-copy atomic")]

def callsDivergent : String := "calls a declared divergence: "

def scReadWeak : String := "a seq_cst read that is neither an RCsc acquire nor after a dmb ish"
def scWriteWeak : String := "a seq_cst write that is neither a release nor followed by a dmb ish"

/-- The declared divergences of functions: a row (`<kind> <type> <op> <orderings>`) whose body is
weaker than the model needs at every CPU with the feature, with that problem; printed and never
counted as a match like `divergentHelpers`. At a CPU without the feature the row must pass.

`load u128 - seq_cst` with `lse2` (every Zig version, aarch64-macos's baseline `apple_m1` and any
aarch64-linux CPU with `lse2`; `docs/architecture-audit/2026-12-14-sc-load-128-lse2.md`):
`ldp` then `dmb ish`. The barrier orders the read before later accesses, not after an earlier
`seq_cst` store: a 1- to 8-byte one is a bare `stlr`, which Arm orders only before a later
Load-Acquire. Store buffering between them is allowed, which the SC floors (C10) exclude. The
translator rejects every such load that reaches it (`SEQ_CST_LOWERING`, `Dialect.scLoad16ViaLdp`). -/
def divergentRows : List (String × String × String) :=
  [("load u128 - seq_cst", "lse2", scReadWeak)]

/-- A full barrier (`dmb ish`) among the events. -/
def fullFence (evs : List Ev) : Bool := evs.any (· == .fence true)

/-- What is wrong with one path, if anything. `lse2`: the CPU's 16-byte `ldp`/`stp` are
single-copy atomic. `helpers`: the checked helpers, each with whether its body also passes as
`seq_cst`. -/
def checkPath (need : Need) (lse2 : Bool) (helpers : List (String × Bool)) (evs : List Ev)
    (divergent : List String := []) : Except String Unit := do
  -- Calls become the access they stand for.
  let evs ← evs.mapM fun e => match e with
    | .call h => do
      let some (_, a) := helperAccess h | throw s!"call of `{h}`, which is not an outline-atomics helper"
      if divergent.contains h then throw s!"{callsDivergent}{h}"
      let some rcsc := helpers.lookup h | throw s!"call of `{h}`, whose body is not recorded"
      if need.sc && !rcsc then throw s!"a seq_cst call of `{h}`, whose body is not RCsc"
      pure (Ev.acc a true)
    | e => pure e
  let accs := evs.filterMap fun e => match e with | .acc a g => some (a, g) | _ => none
  for (a, _) in accs do
    unless a.size == need.size do throw s!"an access of {a.size} bytes to a {need.size}-byte cell"
  let n := accs.length
  if n == 0 then throw "a path without an access of the cell"
  -- The committing access: the last one, or the last two for an exclusive pair.
  let (last, lastGuarded) := accs.getLast!
  let pair := n ≥ 2 && last.excl && last.write && (accs[n - 2]!.1.excl && accs[n - 2]!.1.read)
  let commitStart := if pair then n - 2 else n - 1
  for (a, _) in accs.take commitStart do
    unless a.read && !a.write do throw "a write before the access that does the operation"
  let readAcc : Option Access :=
    if pair then some accs[n - 2]!.1 else if last.read then some last else none
  let writeAcc : Option (Access × Bool) :=
    if last.write then some (last, lastGuarded) else none
  -- Atomicity of the access for its size.
  let wide (a : Access) := a.size == 16 && !a.rmw && !a.excl
  let single := !pair && !last.rmw
  if single && wide last && !lse2 then
    throw "a 16-byte `ldp`/`stp` without lse2 is not single-copy atomic"
  if single && last.excl && last.write then throw "a store-exclusive without its exclusive load"
  if single && last.excl && last.size == 16 then
    throw "a 16-byte exclusive load without its store-exclusive is not single-copy atomic"
  match need.kind with
  | .load => unless last.read || pair || last.rmw do throw "a load whose last access is a write"
  | .store => unless last.write do throw "a store whose last access is a read"
  | .rmw => unless pair || last.rmw do throw "a read-modify-write that is not one atomic access"
  | .cmpxchg _ => unless pair || last.rmw || (last.read && !last.write) do
      throw "a cmpxchg that is not one atomic access"
  -- A conditional write that may have failed: a `cas` reads atomically whether it writes or not,
  -- so it may end a load (as a read) or a cmpxchg; a store-exclusive only a weak cmpxchg, and a
  -- 16-byte one not even that: its exclusive load is single-copy atomic only with it. A
  -- read-modify-write or a store must have written.
  if let some (w, g) := writeAcc then
    if w.cond && !g then
      match need.kind, w.rmw with
      | .load, true | .cmpxchg _, true => pure ()
      | .cmpxchg true, false =>
        if need.size == 16 then
          throw "a weak 16-byte cmpxchg that may return the value of an exclusive pair whose store failed"
      | .cmpxchg false, false => throw "a strong cmpxchg whose store-exclusive may fail"
      | _, _ => throw "a conditional write that may fail without a retry"
  -- Ordering: find the positions of the committing accesses among the events.
  let idx := (List.range evs.length).filter fun i => match evs[i]! with | .acc _ _ => true | _ => false
  let readPos := idx[commitStart]!
  let writePos := idx[n - 1]!
  if need.acq then
    if let some r := readAcc then
      let fenced := (evs.drop (readPos + 1)).any (· matches .fence _)
      unless r.acq || fenced do throw "an acquire whose read is neither an acquire nor followed by a barrier"
  if need.rel then
    if let some (w, _) := writeAcc then
      let fenced := fullFence (evs.take writePos)
      unless w.rel || fenced do throw "a release whose write is neither a release nor after a dmb ish"
  -- `seq_cst` (C10's SC floors): a `seq_cst` write and a later `seq_cst` read of another cell stay
  -- in order. Arm orders a write before a later read only when the write is a Store-Release and
  -- the read a Load-Acquire (RCsc: not `ldapr`), or with a `dmb ish` between. Each operation is
  -- compiled alone and meets any other, so each brings its half: a read (not a store's) is an
  -- RCsc acquire or comes after a `dmb ish`; a write (not a load's write-back) is a release or a
  -- `dmb ish` follows it. A `cmpxchg`'s read is held to this on its failure path too.
  if need.sc && need.kind != .store then
    if let some r := readAcc then
      unless (r.acq && !r.rcpc) || fullFence (evs.take readPos) do throw scReadWeak
  if need.sc && need.kind != .load then
    if let some (w, _) := writeAcc then
      unless w.rel || fullFence (evs.drop (writePos + 1)) do throw scWriteWeak
  pure ()

/-- Every path of the function `toks` passes `checkPath`. -/
def checkFunction (need : Need) (lse2 : Bool) (helpers : List (String × Bool)) (toks : List String)
    (divergent : List String := []) : Except String Unit := do
  let code ← toks.mapM decode
  let ps ← paths code.toArray
  if ps.isEmpty then throw "no path reaches `ret`"
  for p in ps do checkPath need lse2 helpers p divergent

/-- A body's check against its declared divergence (the problem it must fail with), if it has one:
`none` a match, `some e` the declared divergence `e`; an error is a problem. -/
def classify (r : Except String Unit) (declared : Option String) : Except String (Option String) :=
  match r, declared with
  | .ok (), none => pure none
  | .ok (), some _ => throw "declared divergence now passes (stale)"
  | .error e, some why => if e == why then pure (some e) else throw e
  | .error e, none => throw e

/-! ## The rows -/

def orderAcq (o : String) : Bool := ["acquire", "acq_rel", "seq_cst"].contains o
def orderRel (o : String) : Bool := ["release", "acq_rel", "seq_cst"].contains o
def orderSc (o : String) : Bool := o == "seq_cst"

def cellSize (ty : String) : Option Nat :=
  [("8", 1), ("16", 2), ("24", 4), ("32", 4), ("40", 8), ("64", 8), ("128", 16)].lookup (ty.drop 1).toString

def needOf (kind ty op orders : String) : Option Need := do
  let size ← cellSize ty
  -- A `cmpxchg` is `seq_cst` by its success ordering: the failure ordering is never stronger.
  match kind, orders.splitOn "/" with
  | "load", [o] => if op == "-" then some { kind := .load, acq := orderAcq o, rel := false, sc := orderSc o, size } else none
  | "store", [o] => if op == "-" then some { kind := .store, acq := false, rel := orderRel o, sc := orderSc o, size } else none
  | "rmw", [o] => some { kind := .rmw, acq := orderAcq o, rel := orderRel o, sc := orderSc o, size }
  | "cmpxchg", [s, f] => some { kind := .cmpxchg false, acq := orderAcq s || orderAcq f, rel := orderRel s, sc := orderSc s, size }
  | "cmpxchgweak", [s, f] => some { kind := .cmpxchg true, acq := orderAcq s || orderAcq f, rel := orderRel s, sc := orderSc s, size }
  | _, _ => none

/-- Every function of `lowering.zig`: `<kind> <type> <op> <orderings>`. -/
def expectedFunctions : List String :=
  let unsigned := ["u8", "u16", "u24", "u32", "u40", "u64", "u128"]
  let signed := ["i8", "i16", "i24", "i32", "i40", "i64", "i128"]
  let orders := ["unordered", "monotonic", "acquire", "release", "acq_rel", "seq_cst"]
  let rmws := ["monotonic", "acquire", "release", "acq_rel", "seq_cst"]
  let failures := ["monotonic", "acquire", "seq_cst"]
  let ops := ["Xchg", "Add", "Sub", "And", "Nand", "Or", "Xor", "Max", "Min"]
  let rank (o : String) := (List.range orders.length).find? (orders[·]! == o) |>.getD 0
  unsigned.flatMap (fun t =>
    (["unordered", "monotonic", "acquire", "seq_cst"].map (s!"load {t} - " ++ ·)) ++
    (["unordered", "monotonic", "release", "seq_cst"].map (s!"store {t} - " ++ ·)) ++
    (ops.flatMap fun op => rmws.map (s!"rmw {t} {op} " ++ ·)) ++
    (["cmpxchg", "cmpxchgweak"].flatMap fun k => rmws.flatMap fun s =>
      (failures.filter (rank · ≤ rank s)).map fun f => s!"{k} {t} - {s}/{f}")) ++
  signed.flatMap fun t => ["Max", "Min"].flatMap fun op => rmws.map (s!"rmw {t} {op} " ++ ·)

def main (args : List String) : IO UInt32 := do
  let triple :: paths := args
    | IO.eprintln "usage: Lowering.lean aarch64-linux-gnu|aarch64-macos-none FILE..."; return 2
  let mut failed := false
  for path in paths do
    let lines := ((← IO.FS.readFile path).splitOn "\n").filter (!·.isEmpty) |>.map
      (·.splitOn " " |>.filter (!·.isEmpty))
    let os := lines.findSome? fun l => match l with | ["meta", "os", o] => some o | _ => none
    unless os == some (if triple == "aarch64-linux-gnu" then "linux" else "macos") do
      IO.eprintln s!"lowering: {path}: not a {triple} file"; return 1
    let feature (cpu f : String) : Bool :=
      let base := lines.findSome? fun l => match l with
        | ["feature", f', v] => if f' == f then some (v == "1") else none | _ => none
      let other := lines.findSome? fun l => match l with
        | ["cpu", c, "feature", f', v] => if c == cpu && f' == f then some (v == "1") else none | _ => none
      if cpu == "baseline" then base.getD false else (other <|> base).getD false
    let cpus := "baseline" :: ((lines.filterMap fun l => match l with
      | "cpu" :: c :: _ => some c | _ => none).eraseDups)
    let rows := lines.filterMap fun l => match l with
      | "lower" :: rest => some rest | _ => none
    let mut bad : List String := []
    let mut checked := 0
    let mut helpersChecked := 0
    let mut divergences : List String := []
    for cpu in cpus do
      let mine := rows.filterMap fun r => match r with
        | c :: rest => if c == cpu then some rest else none | _ => none
      let lse2 := feature cpu "lse2"
      -- Helpers first: each body checked as its name says.
      -- Each checked helper with whether a `seq_cst` operation may call it (its body is RCsc too).
      let mut helpers : List (String × Bool) := []
      let mut divergent : List String := []
      let helperRows := mine.filterMap fun r => match r with
        | "helper" :: name :: toks => some (name, toks) | _ => none
      if helperRows.length != (helperRows.map (·.1)).eraseDups.length then
        bad := bad ++ [s!"{cpu}: a helper row twice"]
      for (name, toks) in helperRows do
        let declared := (divergentHelpers.find? fun (pre, _) => name.startsWith pre).map (·.2)
        let some (need, _) := helperAccess name
          | bad := bad ++ [s!"{cpu} helper {name}: not an outline-atomics helper"]; continue
        match classify (checkFunction need lse2 [] toks) declared with
        | .ok none =>
          helpers := helpers ++ [(name, (checkFunction { need with sc := true } lse2 [] toks) matches .ok _)]
        | .ok (some e) =>
          divergent := divergent ++ [name]
          divergences := divergences ++ [s!"{cpu} helper {name}: {e}"]
        | .error e => bad := bad ++ [s!"{cpu} helper {name}: {e}"]
      helpersChecked := helpersChecked + helpers.length
      let fns := mine.filter (·.head? != some "helper")
      let keys := fns.map fun r => " ".intercalate (r.take 4)
      unless keys.length == keys.eraseDups.length do bad := bad ++ [s!"{cpu}: a function row twice"]
      for k in expectedFunctions do
        unless keys.contains k do bad := bad ++ [s!"{cpu} {k}: no row"]
      let mut called : List String := []
      for r in fns do
        let key := " ".intercalate (r.take 4)
        match r with
        | kind :: ty :: op :: orders :: toks =>
          unless expectedFunctions.contains key do bad := bad ++ [s!"{cpu} {key}: unknown function"]
          let some need := needOf kind ty op orders | bad := bad ++ [s!"{cpu} {key}: malformed"]; continue
          called := called ++ toks.filterMap fun t => match t.splitOn ">" with
            | ["bl", h] | ["jmp", h] => some h | _ => none
          let declared := (divergentRows.find? fun (k, f, _) => k == key && feature cpu f).map (·.2.2)
          match classify (checkFunction need lse2 helpers toks divergent) declared with
          | .ok none => checked := checked + 1
          | .ok (some e) => divergences := divergences ++ [s!"{cpu} {key}: {e}"]
          | .error e =>
            if e.startsWith callsDivergent then divergences := divergences ++ [s!"{cpu} {key}: {e}"]
            else bad := bad ++ [s!"{cpu} {key}: {e}"]
        | _ => bad := bad ++ [s!"{cpu} {" ".intercalate r}: malformed"]
      for h in helpers.map (·.1) ++ divergent do
        unless called.contains h do bad := bad ++ [s!"{cpu} helper {h}: no function calls it"]
    let unknownCpu := (rows.filterMap (·.head?)).eraseDups.filter (!cpus.contains ·)
    unless unknownCpu.isEmpty do bad := bad ++ [s!"`lower` rows of CPUs {unknownCpu} that the file does not observe"]
    for d in divergences do IO.println s!"lowering: {path}: divergence (not a match) {d}"
    for b in bad do IO.eprintln s!"lowering: {path}: {b}"
    if bad.isEmpty then
      IO.println s!"lowering: {path}: {checked} atomic operations at {cpus.length} CPUs ({expectedFunctions.length} each) \
        and {helpersChecked} outline-atomics helpers are at least the ARMv8 mapping of their orderings; \
        {divergences.length} declared divergences"
    else failed := true
  return if failed then 1 else 0

end T04Lowering

def main (args : List String) : IO UInt32 := T04Lowering.main args
