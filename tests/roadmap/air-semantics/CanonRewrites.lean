import Air2Lean.Air.Normalize
import Air2Lean.Sem

/-!
The side conditions of the Canon rewrites that have no preservation theorem (V02; the killing
check of the `canon` mutants of `mutations.py`, Q02).

Each certificate names these rewrites as trusted (`trusted-Canon`, docs/air-semantics.md): the
theorems are over the canonical AIR. Until a rewrite has its theorem, this file holds for each one
a hand-built raw function on which the rewrite's own condition decides the outcome:

* a rewrite that drops, forwards or moves an instruction must leave unchanged a function that
  differs from its pattern in exactly the condition that makes the rewrite meaning-preserving
  (a read before the copy's store, a whole-array load with its item, an item pointer with a second
  use, a signed `0 <= x`,
  a pointer comparison repeated after a call or an atomic op, a read placeholder or lane pointer, a load that is
  no pointer formation);
* a rewrite that only renames or renumbers must give the one right result (an integer `bit_and`
  stays, an `arg` takes its runtime slot, a call receives the error return trace, a trace that is set
  after a use of it is rejected), and decoding must rank and resolve the trace (`decodeRaw`) and accept
  a canonical function only where it decodes as itself (`decodesAsItself`), which binds `argRanks` and
  `errTraces` (`CanonTags.lean`).

These are negative tests of the rewrites, not preservation proofs: the rewrites stay trusted.
`lean --run` prints one `check ok <name>` or `check FAILED <name>` line per check and fails when
any check failed.
-/

namespace CanonRewrites

open Air2Lean Air2Lean.Raw

def tU8 : TyId := 0
def tI32 : TyId := 1
def tBool : TyId := 2
def tVoid : TyId := 3
def tNoret : TyId := 4
def tPU8 : TyId := 5
def tPConst : TyId := 6
def tCPtr : TyId := 7
def tU64 : TyId := 8
def tArr : TyId := 9
def tPArr : TyId := 10
def tLane : TyId := 11
def tTrace : TyId := 12
/-- `*align(2) const u8`, the bit-pointer `*align(1:0:1) const u8`, `*allowzero const u8`,
`[*c]const u8` and `*volatile u8`. -/
def tPAligned : TyId := 13
def tPBits : TyId := 14
def tPZero : TyId := 15
def tPC : TyId := 16
def tPVolatile : TyId := 17
/-- `*align(2) u8`. -/
def tPU8Aligned : TyId := 18
/-- `[8]u8` and `*[8]u8`, a bit-pointer to a `[4]u8`, `struct { x: u8, a: [4]u8 }` and a pointer to
it, and `*volatile [4]u8`. -/
def tArr8 : TyId := 19
def tPArr8 : TyId := 20
def tPArrBits : TyId := 21
def tStruct : TyId := 22
def tPStruct : TyId := 23
def tPArrVolatile : TyId := 24
/-- `*align(2) [4]u8` and `[]align(2) u8`. -/
def tPArrAligned : TyId := 25
def tSliceAligned : TyId := 26
/-- `[]align(2) S` and `*align(2) S` of the struct above. -/
def tSliceStruct : TyId := 27
def tPStructAligned : TyId := 28
/-- `@Vector(4, bool)`, a pointer to it, its lane 1 and its runtime lane as Zig exports them (bit-pointers),
and lane 1 with a plain pointer type. -/
def tVec : TyId := 29
def tPVec : TyId := 30
def tLaneOne : TyId := 31
def tLaneRun : TyId := 32
def tLanePlain : TyId := 33

def types : Array Ty := #[
  .int false 8, .int true 32, .bool, .void, .noreturn, .ptr "one" false tU8, .ptr "one" true tU8,
  .ptr "c" false tU8, .int false 64, .array 4 tU8 false, .ptr "one" false tArr,
  .ptr "one" false tU8, .optional tPU8, .ptr "one" true tU8, .ptr "one" true tU8, .ptr "one" true tU8,
  .ptr "c" true tU8, .ptr "one" false tU8, .ptr "one" false tU8, .array 8 tU8 false,
  .ptr "one" false tArr8, .ptr "one" false tArr, .struct "S" "auto" #[("x", tU8), ("a", tArr)],
  .ptr "one" false tStruct, .ptr "one" false tArr, .ptr "one" false tArr, .ptr "slice" false tU8,
  .ptr "slice" false tStruct, .ptr "one" false tStruct, .vector 4 tBool, .ptr "one" false tVec,
  .ptr "one" false tBool, .ptr "one" false tBool, .ptr "one" false tBool]

def ptrLayout : Layout := { size := some 8, align := some 8, ptrAlign := some 1 }

def layouts : Array Layout := #[
  { size := some 1, align := some 1 }, { size := some 4, align := some 4 },
  { size := some 1, align := some 1 }, { size := some 0, align := some 1 }, {}, ptrLayout, ptrLayout,
  ptrLayout, { size := some 8, align := some 8 }, { size := some 4, align := some 1 }, ptrLayout,
  { ptrLayout with runtimeLane := true }, { size := some 8, align := some 8 },
  { ptrLayout with ptrAlign := some 2 }, { ptrLayout with hostSize := 1 },
  { ptrLayout with allowzero := true }, ptrLayout, { ptrLayout with isVolatile := true },
  { ptrLayout with ptrAlign := some 2 }, { size := some 8, align := some 1 }, ptrLayout,
  { ptrLayout with hostSize := 5 }, { size := some 5, align := some 1, offsets := #[0, 1] }, ptrLayout,
  { ptrLayout with isVolatile := true }, { ptrLayout with ptrAlign := some 2 },
  { size := some 16, align := some 8, ptrAlign := some 2 }, { size := some 16, align := some 8, ptrAlign := some 2 },
  { ptrLayout with ptrAlign := some 2 }, { size := some 1, align := some 1 }, ptrLayout,
  { ptrLayout with vectorIndex := some 1, hostSize := 4 }, { ptrLayout with runtimeLane := true, hostSize := 4 },
  { ptrLayout with vectorIndex := some 1 }]

def inst (id : InstId) (tag : String) (ty : TyId) (args : Array Val := #[]) : RawInst :=
  { id, tag, ty := some ty, args, body := #[], thenBody := #[], elseBody := #[], cases := #[],
    target := none, param := none, callee := none, index := none, name := none, line := none,
    order := none, rmwOp := none, successOrder := none, failureOrder := none, op := none,
    mask := #[], asm := none, unsupported := false }

def arg (id : InstId) (ty : TyId) (param : Nat) : RawInst := { inst id "arg" ty with param := some param }

def ret (id : InstId) (v : Val) : RawInst := inst id "ret" tNoret #[v]

def fn (version : ZigVersion) (params : Array TyId) (body : Array RawInst) : RawFunc :=
  { schema := 12, version? := some version,
    profile := { name := "abi64-le-v1", schema := 12, zigVersion := version.toString },
    name := "canon.f", params, ret := tU8, body, types, layouts, globals := #[] }

/-- Sema's safety check of the condition `c`: `block { cond_br c { br } else { unreach } }`, the
block `id` and the three instructions after it. -/
def check (id : InstId) (c : InstId) : RawInst :=
  { inst id "block" tVoid with
    body := #[{ inst (id + 1) "cond_br" tNoret #[.inst c] with
      thenBody := #[{ inst (id + 2) "br" tNoret #[.void] with target := some id }],
      elseBody := #[inst (id + 3) "unreach" tNoret] }] }

def tagOf (f : RawFunc) (id : InstId) : Option String := ((flatten f.body).find? (·.id == id)).map (·.tag)

/-- `a & b` at the type `t`, as Zig 0.17.1 writes it. -/
def bitAnd (t : TyId) : RawFunc :=
  fn .v0_17_1 #[t, t] #[arg 0 t 0, arg 1 t 1, inst 2 "bit_and" t #[.inst 0, .inst 1], ret 3 (.inst 2)]

/-- A runtime parameter after a `void` one and five `comptime` ones: source index 5, slot 1. -/
def ranked : RawFunc := fn .v0_16_0 #[tVoid, tU8] #[arg 0 tU8 5, ret 1 (.inst 0)]

/-- `canon.g()`, which takes the error return trace. -/
def tracedCall : RawInst :=
  { inst 0 "call" tU8 with callee := some (.func "canon.g" false), errTrace := some (some tTrace) }

/-- A function with the hidden trace parameter that calls one that takes it too. -/
def traced : RawFunc :=
  { fn .v0_16_0 #[] #[tracedCall, ret 1 (.inst 0)] with errTrace := some (some tTrace) }

/-- `traced` with a trace of its own, the pointer `%2`, set before the call, or after it (`late`). -/
def tracedOwn (late : Bool) (t : TyId := tPU8) : RawFunc :=
  let set := #[inst 2 "alloc" t, inst 3 "set_err_return_trace" tVoid #[.inst 2]]
  { traced with body := (if late then #[tracedCall] ++ set else set ++ #[tracedCall]).push (ret 1 (.inst 0)) }

/-- What `errTraces` makes of `f`: the parameters, and each instruction's ID, tag, parameter and operands. -/
def resolved (f : RawFunc) : Option (Array TyId × Array (InstId × String × Option Nat × Array Val)) :=
  (errTraces f).toOption.map fun f => (f.params, f.body.map fun i => (i.id, i.tag, i.param, i.args))

/-- A placeholder (`bitcast` of 0 to `*u8`) that a `load` reads. -/
def readPlaceholder : RawFunc :=
  fn .v0_16_0 #[] #[inst 0 "bitcast" tPU8 #[.int tU64 0], inst 1 "load" tU8 #[.inst 0], ret 2 (.inst 1)]

/-- A runtime lane pointer that a `load` reads. -/
def readLanePtr : RawFunc :=
  fn .v0_15_2 #[tPArr] #[arg 0 tPArr 0, inst 1 "ptr_elem_ptr" tLane #[.inst 0, .int tU64 1],
    inst 2 "load" tU8 #[.inst 1], ret 3 (.inst 2)]

/-- A local read through a const pointer before its one store: the read is of undefined bytes. -/
def readBeforeStore : RawFunc :=
  fn .v0_16_0 #[tU8] #[arg 0 tU8 0, inst 1 "alloc" tPU8, inst 2 "bitcast" tPConst #[.inst 1],
    inst 3 "load" tU8 #[.inst 2], inst 4 "store" tVoid #[.inst 1, .inst 0], ret 5 (.inst 3)]

/-- A copy of the parameter in an `alloc` of the type `t`, read once through a cast to the type `c`. -/
def copyThrough (t c : TyId) : RawFunc :=
  fn .v0_16_0 #[tU8] #[arg 0 tU8 0, inst 1 "alloc" t, inst 2 "store" tVoid #[.inst 1, .inst 0],
    inst 3 "bitcast" c #[.inst 1], inst 4 "load" tU8 #[.inst 3], ret 5 (.inst 4)]

/-- `const p = &x; return p.*` for a copy `x` of the parameter, where `p`'s own address is taken too: `%4` is a copy
that holds the address `%3` of the copy `%1`. The type 34 is `**const u8`, 35 is `*const *const u8`. `rest` stands
before the return. -/
def copyOfAddress (forwarded : Bool) (rest : Array RawInst := #[]) : RawFunc :=
  let outer (l : Array RawInst) : Array RawInst := if forwarded then #[] else l
  let f := fn .v0_16_0 #[tU8] (#[arg 0 tU8 0, inst 1 "alloc" tPU8, inst 2 "store" tVoid #[.inst 1, .inst 0],
    inst 3 "bitcast" tPConst #[.inst 1]] ++
    outer #[inst 4 "alloc" 34, inst 5 "store" tVoid #[.inst 4, .inst 3], inst 6 "bitcast" 35 #[.inst 4],
      inst 7 "load" tPConst #[.inst 6]] ++
    #[inst 8 "load" tU8 #[.inst (if forwarded then 3 else 7)]] ++ rest ++ #[ret 9 (.inst 8)])
  { f with types := types ++ #[.ptr "one" false tPConst, .ptr "one" true tPConst],
           layouts := layouts ++ #[{ ptrLayout with ptrAlign := some 8 }, { ptrLayout with ptrAlign := some 8 }] }

/-- The same for a copy `x` of a slice, whose item pointer the function reads: `const p = &x; p.ptr[0]`, or with
`part` `const p = &x.ptr; p.*[0]`. The pointer to it stays in the function, and is a use of a read-only copy in the
semantics too (`Sem.itemsPart?`). The types from 34: `*[]align(2) u8`, `*const` that, `**const` that, `*const` that,
`[*]align(2) u8`, `*const` that, `**const` that and `*const` that. -/
def copyOfItems (part : Bool) : RawFunc :=
  let items (id b : InstId) := inst id "ptr_slice_ptr_ptr" 39 #[.inst b]
  let f := fn .v0_16_0 #[tSliceAligned] (#[arg 0 tSliceAligned 0, inst 1 "alloc" 34, inst 2 "store" tVoid #[.inst 1, .inst 0],
    inst 3 "bitcast" 35 #[.inst 1]] ++
    (if part then #[items 8 3, inst 4 "alloc" 40, inst 5 "store" tVoid #[.inst 4, .inst 8], inst 6 "bitcast" 41 #[.inst 4],
        inst 7 "load" 39 #[.inst 6], inst 10 "load" 38 #[.inst 7]]
      else #[inst 4 "alloc" 36, inst 5 "store" tVoid #[.inst 4, .inst 3], inst 6 "bitcast" 37 #[.inst 4],
        inst 7 "load" 35 #[.inst 6], items 8 7, inst 10 "load" 38 #[.inst 8]]) ++
    #[inst 11 "ptr_elem_val" tU8 #[.inst 10, .int tU64 0], ret 9 (.inst 11)])
  let p : Layout := { ptrLayout with ptrAlign := some 8 }
  { f with types := types ++ #[.ptr "one" false tSliceAligned, .ptr "one" true tSliceAligned, .ptr "one" false 35, .ptr "one" true 35,
             .ptr "many" false tU8, .ptr "one" true 38, .ptr "one" false 39, .ptr "one" true 39],
           layouts := layouts ++ #[p, p, p, p, { ptrLayout with ptrAlign := some 2 }, p, p, p] }

/-- Is the local 1 of `f` a read-only copy in the semantics? -/
def isCopy (f : RawFunc) : Bool :=
  (normalizeCanonical f).toOption.any fun g => Sem.copyAlloc g 1 34

/-- The copy forwarded. -/
def copyForwarded : RawFunc := fn .v0_16_0 #[tU8] #[arg 0 tU8 0, ret 5 (.inst 0)]

/-- Item 2 of a whole-array load through `p`, with `between` after the load. The function has the local
`%2 : *[4]u8`, a copy of its first parameter; the second parameter `%1` is another `*[4]u8`. -/
def wholeRead (p : InstId := 2) (between : Array RawInst := #[]) : RawFunc :=
  fn .v0_15_2 #[tArr, tPArr] (#[arg 0 tArr 0, arg 1 tPArr 1, inst 2 "alloc" tPArr,
      inst 3 "store" tVoid #[.inst 2, .inst 0], inst 10 "load" tArr #[.inst p]] ++ between ++
    #[inst 12 "array_elem_val" tU8 #[.inst 10, .int tU64 2], ret 13 (.inst 12)])

/-- Item 0 of the parameter, of the type `base`, by the formation `tag` with the item pointer type
`t` and the `load` directly after it, then `after`. -/
def itemPair (tag : String) (base t : TyId) (after : Array RawInst := #[]) : RawFunc :=
  fn .v0_16_0 #[base] (#[arg 0 base 0, inst 1 tag t #[.inst 0, .int tU64 0], inst 2 "load" tU8 #[.inst 1]] ++
    after ++ #[ret 3 (.inst 2)])

/-- `itemPair` as the one item read `tag`. -/
def itemPairRead (tag : String) (base : TyId) : RawFunc :=
  fn .v0_16_0 #[base] #[arg 0 base 0, inst 2 tag tU8 #[.inst 0, .int tU64 0], ret 3 (.inst 2)]

/-- The parameter, a pointer to `@Vector(4, bool)`, then `i` that nothing reads. -/
def onVec (version : ZigVersion) (i : Array RawInst) : RawFunc :=
  fn version #[tPVec, tU64] (#[arg 0 tPVec 0, arg 1 tU64 1] ++ i ++ #[ret 3 (.int tU8 0)])

/-- Field `x` of item 0 of a slice of structs, read through the item pointer of the type `t`. -/
def itemField (t : TyId) : RawFunc :=
  fn .v0_16_0 #[tSliceStruct] #[arg 0 tSliceStruct 0, inst 1 "slice_elem_ptr" t #[.inst 0, .int tU64 0],
    inst 2 "struct_field_ptr_index_0" tPU8 #[.inst 1], inst 3 "load" tU8 #[.inst 2], ret 4 (.inst 3)]

/-- The check `0 <= x` of a signed `x`: false for a negative one. -/
def signedCheck : RawFunc :=
  fn .v0_15_2 #[tI32] #[arg 0 tI32 0, inst 1 "cmp_lte" tBool #[.int tI32 0, .inst 0], check 2 1,
    ret 6 (.int tU8 0)]

/-- Two pointers compared with `cmp_lt`, `early`, that comparison's check, `between`, then the same
comparison and its check. -/
def ptrDup (between : Array RawInst) (early : Array RawInst := #[]) : RawFunc :=
  fn .v0_15_2 #[tPU8, tPU8] (#[arg 0 tPU8 0, arg 1 tPU8 1, inst 2 "cmp_lt" tBool #[.inst 0, .inst 1]] ++
    early ++ #[check 3 2] ++ between ++
    #[inst 10 "cmp_lt" tBool #[.inst 0, .inst 1], check 11 10, ret 15 (.int tU8 0)])

def callG (id : InstId) : RawInst := { inst id "call" tVoid with callee := some (.func "canon.g" false) }

/-- A call between the two pointer comparisons' checks: the call may move a block, so the second
comparison may differ from the first. -/
def ptrDupPastCall : RawFunc := ptrDup #[callG 7]

/-- The call between the first comparison and its check: the first comparison ran before the
call, the second after it. -/
def ptrDupCompareBeforeCall : RawFunc := ptrDup #[] #[callG 7]

def atomicLoad (id : InstId) (p : Val) : RawInst :=
  { inst id "atomic_load" tU8 #[p] with order := some "seq_cst" }

/-- An atomic load between the two pointer comparisons' checks: in a concurrent function the thread
stops there, and goes on from the memory that the other threads left (`CanonConc.sync_not_ub`). -/
def ptrDupPastAtomic : RawFunc := ptrDup #[atomicLoad 7 (.inst 0)]

/-- A load through a C pointer, a safety check, then the loaded value: the load is no pointer
formation (it reads the memory), so it stays before the check. -/
def loadBeforeCheck : RawFunc :=
  fn .v0_16_0 #[tCPtr, tBool] #[arg 0 tCPtr 0, arg 1 tBool 1, inst 2 "load" tU8 #[.inst 0],
    check 4 1, ret 8 (.inst 2)]

/-- A pointer formed from a C pointer, a call, a safety check, then a load through the pointer:
the model forms a pointer on the memory, which the call may change. -/
def formationBeforeCall : RawFunc :=
  fn .v0_16_0 #[tCPtr, tBool] #[arg 0 tCPtr 0, arg 1 tBool 1,
    inst 2 "ptr_add" tCPtr #[.inst 0, .int tU64 1],
    { inst 3 "call" tVoid with callee := some (.func "canon.g" false) }, check 4 1,
    inst 8 "load" tU8 #[.inst 2], ret 9 (.inst 8)]

/-- `formationBeforeCall` with an atomic load for the call. -/
def formationBeforeAtomic : RawFunc :=
  fn .v0_16_0 #[tCPtr, tBool, tPU8] #[arg 0 tCPtr 0, arg 1 tBool 1, arg 5 tPU8 2,
    inst 2 "ptr_add" tCPtr #[.inst 0, .int tU64 1], atomicLoad 3 (.inst 5), check 4 1,
    inst 8 "load" tU8 #[.inst 2], ret 9 (.inst 8)]

def unchanged (name : String) (rewrite : RawFunc → RawFunc) (f : RawFunc) : String × Bool :=
  (name, rewrite f == f)

def checks : List (String × Bool) := [
  ("boolOps.int.bit_and", tagOf (boolOps (bitAnd tU8)) 2 == some "bit_and"),
  ("boolOps.bool.bit_and", tagOf (boolOps (bitAnd tBool)) 2 == some "bool_and"),
  ("argRanks.slot", ((argRanks ranked).toOption.map fun f => f.body.map (·.param)) == some #[some 1, none]),
  -- Decoding ranks (`decodeRaw`), and only a ranked function decodes as itself.
  ("decode.ranks", ((decodeRaw ranked).toOption.map fun f => f.body.map (·.param)) == some #[some 1, none]),
  ("decode.self.unranked", !decodesAsItself ranked),
  ("decode.self.ranked", (argRanks ranked).toOption.any decodesAsItself),
  ("decode.traces", ((decodeRaw traced).toOption.map (·.params)) == some #[tTrace]),
  ("decode.self.traced", !decodesAsItself traced),
  ("decode.self.resolved", (errTraces traced).toOption.any decodesAsItself),
  -- The trace parameter is the new last one (instruction 2), a local holds it, and the call passes
  -- the value that it reads from the local.
  ("errTraces.call", resolved traced == some (#[tTrace], #[(2, "arg", some 0, #[]),
      (3, "alloc", none, #[]), (4, "store", none, #[.inst 3, .inst 2]), (5, "bitcast", none, #[.inst 3]),
      (6, "load", none, #[.inst 5]), (0, "call", none, #[.inst 6]), (1, "ret", none, #[.inst 0])])),
  -- The function's own trace (a pointer, so wrapped for the callee) takes the place of the parameter's.
  ("errTraces.set", resolved (tracedOwn false) == some (#[tTrace], #[(4, "arg", some 0, #[]),
      (2, "alloc", none, #[]), (5, "alloc", none, #[]), (6, "store", none, #[.inst 5, .inst 2]),
      (7, "bitcast", none, #[.inst 5]), (9, "load", none, #[.inst 7]), (8, "wrap_optional", none, #[.inst 9]),
      (0, "call", none, #[.inst 8]), (1, "ret", none, #[.inst 0])])),
  ("errTraces.set.late", (resolved (tracedOwn true)).isNone),
  ("errTraces.set.optional", (resolved (tracedOwn false tTrace)).isNone),
  unchanged "dropDeadAllocPlaceholders.read" dropDeadAllocPlaceholders readPlaceholder,
  unchanged "dropDeadRuntimeLanePtrs.read" dropDeadRuntimeLanePtrs readLanePtr,
  unchanged "forwardReadOnlyCopies.read.before.store" forwardReadOnlyCopies readBeforeStore,
  -- A cast is a plain view of the copy, or the `alloc` stays.
  ("forwardReadOnlyCopies.plain", forwardReadOnlyCopies (copyThrough tPU8 tPConst) == copyForwarded),
  ("forwardReadOnlyCopies.laxer.align", forwardReadOnlyCopies (copyThrough tPU8Aligned tPConst) == copyForwarded),
  unchanged "forwardReadOnlyCopies.stricter.align" forwardReadOnlyCopies (copyThrough tPU8 tPAligned),
  unchanged "forwardReadOnlyCopies.bit.pointer" forwardReadOnlyCopies (copyThrough tPU8 tPBits),
  unchanged "forwardReadOnlyCopies.allowzero" forwardReadOnlyCopies (copyThrough tPU8 tPZero),
  unchanged "forwardReadOnlyCopies.c.pointer" forwardReadOnlyCopies (copyThrough tPU8 tPC),
  unchanged "forwardReadOnlyCopies.volatile.alloc" forwardReadOnlyCopies (copyThrough tPVolatile tPConst),
  -- A copy of another local's address stays if that local would be a copy itself without it, and so no block.
  unchanged "forwardReadOnlyCopies.local.address" forwardReadOnlyCopies (copyOfAddress false),
  unchanged "forwardReadOnlyCopies.local.items" forwardReadOnlyCopies (copyOfItems false),
  unchanged "forwardReadOnlyCopies.local.items.address" forwardReadOnlyCopies (copyOfItems true),
  -- Without the outer copy, the inner one is a value in the semantics.
  ("forwardReadOnlyCopies.local.items.class", !isCopy (copyOfItems false) && !isCopy (copyOfItems true) &&
    isCopy (forwardCopies {} (copyOfItems false)).1 && isCopy (forwardCopies {} (copyOfItems true)).1),
  ("forwardReadOnlyCopies.block.address",
    let compared := #[inst 10 "cmp_eq" tBool #[.inst 3, .inst 3]]
    forwardReadOnlyCopies (copyOfAddress false compared) == copyOfAddress true compared),
  -- A whole-array load and its item stay, whatever the address: the load reads the other items too
  -- (docs/architecture-audit/2026-12-24-narrowed-reads.md). Of a local, with the check of the index
  -- between the two, and through a parameter.
  unchanged "itemReads.whole.local" itemReads wholeRead,
  unchanged "itemReads.whole.checked" itemReads
    (wholeRead (between := #[inst 20 "cmp_lt" tBool #[.int tU64 2, .int tU64 4], check 21 20])),
  unchanged "itemReads.whole.parameter" itemReads (wholeRead (p := 1)),
  -- An item pointer with a second use stays, and with it the `load`.
  unchanged "itemReads.second.use" itemReads
    (itemPair "ptr_elem_ptr" tPArrAligned tPU8 #[inst 4 "store" tVoid #[.inst 1, .int tU8 7]]),
  -- An item pointer with the alignment that the item read loads with is folded; one with the
  -- `align(2)` of its base is not (`itemPtrAligned`): its `load` checks more.
  ("itemReads.ptr.item.align",
    itemReads (itemPair "ptr_elem_ptr" tPArrAligned tPU8) == itemPairRead "ptr_elem_val" tPArrAligned),
  unchanged "itemReads.ptr.stricter.align" itemReads (itemPair "ptr_elem_ptr" tPArrAligned tPU8Aligned),
  ("itemReads.slice.item.align",
    itemReads (itemPair "slice_elem_ptr" tSliceAligned tPU8) == itemPairRead "slice_elem_val" tSliceAligned),
  unchanged "itemReads.slice.stricter.align" itemReads (itemPair "slice_elem_ptr" tSliceAligned tPU8Aligned),
  -- 0.17.1's cast to a lane pointer: `ptr_elem_ptr` with the lane in the type, no type added.
  ("laneElemPtrs.lane", laneElemPtrs (onVec .v0_17_1 #[inst 2 "ptr_cast" tLaneOne #[.inst 0]]) ==
    onVec .v0_17_1 #[inst 2 "ptr_elem_ptr" tLaneOne #[.inst 0, .void]]),
  unchanged "laneElemPtrs.not.lane" laneElemPtrs (onVec .v0_17_1 #[inst 2 "ptr_cast" tPU8 #[.inst 0]]),
  -- An item of a slice is in no copy: one read as a whole is left to `itemReads`, and a read of a
  -- part of one keeps its pointers, as a read of the whole item reads the other parts too.
  unchanged "forwardReadOnlyCopies.slice.item" forwardReadOnlyCopies (itemPair "slice_elem_ptr" tSliceAligned tPU8),
  unchanged "forwardReadOnlyCopies.slice.item.field" forwardReadOnlyCopies (itemField tPStruct),
  unchanged "forwardReadOnlyCopies.slice.stricter.align" forwardReadOnlyCopies (itemField tPStructAligned),
  unchanged "dropTrueChecks.signed" dropTrueChecks signedCheck,
  unchanged "dropTrueChecks.ptr.past.call" dropTrueChecks ptrDupPastCall,
  unchanged "dropTrueChecks.ptr.compared.before.call" dropTrueChecks ptrDupCompareBeforeCall,
  unchanged "dropTrueChecks.ptr.past.atomic" dropTrueChecks ptrDupPastAtomic,
  unchanged "sinkPastChecks.load" sinkPastChecks loadBeforeCheck,
  unchanged "sinkPastChecks.call" sinkPastChecks formationBeforeCall,
  unchanged "sinkPastChecks.atomic" sinkPastChecks formationBeforeAtomic]

end CanonRewrites

def main : IO Unit := do
  let mut failed := 0
  for (name, ok) in CanonRewrites.checks do
    if ok then IO.println s!"check ok {name}"
    else
      failed := failed + 1
      IO.println s!"check FAILED {name}"
  IO.println s!"checks: {CanonRewrites.checks.length}, failed: {failed}"
  if failed != 0 then throw (IO.userError s!"{failed} Canon rewrite checks failed")
