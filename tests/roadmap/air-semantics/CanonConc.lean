import Air2Lean.CanonCertificate
import Air2Lean.SemTree
import Air2Lean.Air.Normalize

/-!
The Canon rewrites in concurrent functions (V02): the boundaries of the theorems.

The theorems about the rewrites hold in every body monad (`Sem.LawfulBody`), so in `Zig.ConcM` as in
`Zig.MemM`. `Raw.itemReads` has a third pattern besides the item pointers of `Air2Lean/SemItem.lean`:
a `load` of a whole array directly before the `array_elem_val` that reads one item of it becomes a
`ptr_elem_val` of that item, only in a local that no other thread can reach (`Raw.localPlaces`,
docs/architecture-audit/2026-12-24-narrowed-reads.md). At any other address the pair stays. The reason,
with the pair of a parameter folded by hand (`wholeAfter`):

* `whole_race`: another thread wrote item 1 without synchronisation. The function before the fold
  reads all four items, so it is a data race (`.illegal`); the function after it reads item 0 and
  returns. (`CanonItemReads.lean` has the result, here is the race record too.)
* `whole_not_ub`: with no race yet, both return, and the race record (`Zig.Mem.footprint`) differs:
  four bytes read against one. So the fold is not even `≼`: a later write of item 1 by another
  thread races with the function before the fold only (`later_race`). `whole_not_ubC` is the same in
  `Zig.ConcM`.

The race record of a local differs in the same way, so no theorem in `=`, `⊑` or `≼` covers the pattern
where it does fire, and the rewrite stays on the `trusted-Canon` line there (`main`).

`sync_not_ub` is a boundary of `dropTrueChecks` that only a concurrent body has: a duplicate comparison
of two pointers past an atomic op is in no relation, and the rewrite keeps it. `main` binds the
rewrites that do fire next to a sync op.
-/

namespace CanonConc

open Air2Lean Air2Lean.Sem
open Lean.Order

def types : Array Ty := #[
  .void, .noreturn, .int false 8, .ptr "one" false 2, .int false 64, .array 4 2 false,
  .ptr "one" false 5, .bool, .ptr "many" false 2]

def ptrLayout : Layout := { size := some 8, align := some 8, ptrAlign := some 1 }

def layouts : Array Layout := #[
  { size := some 0, align := some 1 }, {}, { size := some 1, align := some 1 }, ptrLayout,
  { size := some 8, align := some 8 }, { size := some 4, align := some 1 }, ptrLayout,
  { size := some 1, align := some 1 }, ptrLayout]

def profile : BuildProfile :=
  { name := "abi64-le-v1", schema := 12, zigVersion := ZigVersion.v0_15_2.toString }

def fn (params : Array TyId) (ret : TyId) (body : Array Inst) : Func :=
  { dialect := .ofVersion .v0_15_2, name := "canon.f", params, ret, body, types, layouts,
    globals := #[], libmKey := profile.libmKey }

/-- `p.*[i]` of a `*[4]u8` as 0.15.2 emits it: the whole array, then the item. -/
def wholeBefore : Func :=
  fn #[6, 4] 2 #[⟨0, 6, .arg 0⟩, ⟨1, 4, .arg 1⟩, ⟨2, 5, .load (.inst 0)⟩,
    ⟨3, 2, .arrayElemVal (.inst 2) (.inst 1)⟩, ⟨4, 1, .ret (.inst 3)⟩]

/-- `wholeBefore` with the pair folded, which `Raw.itemReads` does not do (`main`). -/
def wholeAfter : Func :=
  fn #[6, 4] 2 #[⟨0, 6, .arg 0⟩, ⟨1, 4, .arg 1⟩, ⟨3, 2, .ptrElemVal (.inst 0) (.inst 1)⟩,
    ⟨4, 1, .ret (.inst 3)⟩]

/-- The array at block 0, and the index 0. -/
def wholeArgs : List Value := [.ptr ⟨some 0, 0⟩, .int false 64 0]

/-- Four defined bytes. The main thread runs next to thread 1, which is not joined; `fp`: the
accesses so far. -/
def memWith (fp : Array Zig.FootprintEntry) : Zig.Mem :=
  { blocks := #[{ bytes := #[.int 7, .int 7, .int 7, .int 7], align := 1, kind := .heap, live := true,
                  addr := 4096 }]
    clocks := #[#[1, 0], #[0, 1]]
    threads := #[{ spawner := 0, joined := true }, { spawner := 0, joined := false }]
    footprint := fp }

/-- Thread 1 wrote item 1, with no synchronisation after it. -/
def racing : Zig.Mem :=
  memWith #[{ tid := 1, clock := #[0, 1], block := 0, off := 1, len := 1, kind := .write }]

/-- Thread 1 runs next and writes item 1. -/
def writeItem1 : Zig.MemM Unit := do
  modify fun m => { m with current := 1 }
  Zig.recordAccess 0 1 1 .write

/-- What `x` does on the memory `m`: stuck (`none`), an error, or the byte ranges on the race record
after it. -/
def outcome {α : Type} (x : Zig.MemM α) (m : Zig.Mem) :
    Option (Except Zig.Error (Array (Nat × Nat))) :=
  match (x.run m).run with
  | none => none
  | some (.error e) => some (.error e)
  | some (.ok (_, m')) => some (.ok (m'.footprint.map fun e => (e.off, e.len)))

/-- The fold hides the race of the whole-array load with a write of another item. -/
theorem whole_race (prog : Prog) (hf : prog.framed "canon.f" = false) (o : Oracle) :
    outcome (execFunc prog o wholeBefore wholeArgs) racing = some (.error .illegal) ∧
      outcome (execFunc prog o wholeAfter wholeArgs) racing = some (.ok #[(1, 1), (0, 1)]) := by
  constructor <;> cases ht : prog.entryTicked "canon.f" <;>
    simp only [outcome, execFunc, wholeBefore, wholeAfter, wholeArgs, fn, argsOk, ht, hf, air_sem, types] <;>
    first | decide +kernel | (simp; clear hf ht o prog; decide +kernel)

/-- Without a race both functions return, with four bytes and with one byte on the race record. -/
theorem whole_record (prog : Prog) (hf : prog.framed "canon.f" = false) (o : Oracle) :
    outcome (execFunc prog o wholeBefore wholeArgs) (memWith #[]) = some (.ok #[(0, 4)]) ∧
      outcome (execFunc prog o wholeAfter wholeArgs) (memWith #[]) = some (.ok #[(0, 1)]) := by
  constructor <;> cases ht : prog.entryTicked "canon.f" <;>
    simp only [outcome, execFunc, wholeBefore, wholeAfter, wholeArgs, fn, argsOk, ht, hf, air_sem, types] <;>
    first | decide +kernel | (simp; clear hf ht o prog; decide +kernel)

/-- So the fold is not even `≼`. -/
theorem whole_not_ub (prog : Prog) (hf : prog.framed "canon.f" = false) (o : Oracle) :
    ¬ UbM (execFunc prog o wholeBefore wholeArgs) (execFunc prog o wholeAfter wholeArgs) := by
  intro h
  obtain ⟨hb, ha⟩ := whole_record prog hf o
  rcases ubM_memM.mp h (memWith #[]) with h | h | h <;> simp only [outcome, h] at hb
  · cases hb
  · cases hb
  · rw [← outcome, ha] at hb
    exact absurd hb (by decide)

/-- After `whole_record`'s runs thread 1 writes item 1: a race with the function before the fold
only. The record of the write is checked as `Zig.recordAccess` does it. -/
theorem later_race (prog : Prog) (hf : prog.framed "canon.f" = false) (o : Oracle) :
    outcome (execFunc prog o wholeBefore wholeArgs >>= fun _ => writeItem1) (memWith #[]) =
        some (.error .illegal) ∧
      outcome (execFunc prog o wholeAfter wholeArgs >>= fun _ => writeItem1) (memWith #[]) =
        some (.ok #[(0, 1), (1, 1)]) := by
  constructor <;> cases ht : prog.entryTicked "canon.f" <;>
    simp only [outcome, writeItem1, execFunc, wholeBefore, wholeAfter, wholeArgs, fn, argsOk, ht, hf, air_sem,
      types] <;>
    first | decide +kernel | (simp; clear hf ht o prog; decide +kernel)

/-- `outcome` of a run in `Zig.ConcM` that ends before its first sync op. -/
def outcomeC {α : Type} (x : Zig.ConcM Empty α) (m : Zig.Mem) :
    Option (Except Zig.Error (Array (Nat × Nat))) :=
  match x 0 m with
  | .leaf none => none
  | .leaf (some (.error e)) => some (.error e)
  | .leaf (some (.ok (_, m'))) => some (.ok (m'.footprint.map fun e => (e.off, e.len)))

theorem whole_recordC (prog : Prog) (hf : prog.framed "canon.f" = false)
    (o : Oracle (Zig.ConcM Empty)) :
    outcomeC (execFunc prog o wholeBefore wholeArgs) (memWith #[]) = some (.ok #[(0, 4)]) ∧
      outcomeC (execFunc prog o wholeAfter wholeArgs) (memWith #[]) = some (.ok #[(0, 1)]) := by
  constructor <;> cases ht : prog.entryTicked "canon.f" <;>
    simp only [outcomeC, execFunc, wholeBefore, wholeAfter, wholeArgs, fn, argsOk, ht, hf, air_sem, types] <;>
    first | decide +kernel | (simp; clear hf ht o prog; decide +kernel)

/-- `whole_not_ub` for a concurrent body. -/
theorem whole_not_ubC (prog : Prog) (hf : prog.framed "canon.f" = false)
    (o : Oracle (Zig.ConcM Empty)) :
    ¬ UbM (execFunc prog o wholeBefore wholeArgs) (execFunc prog o wholeAfter wholeArgs) := by
  intro h
  obtain ⟨hb, ha⟩ := whole_recordC prog hf o
  have h := h 0 (memWith #[])
  rw [run_noIllegalC] at h
  revert h hb ha
  unfold outcomeC
  generalize execFunc prog o wholeBefore wholeArgs 0 (memWith #[]) = x
  generalize execFunc prog o wholeAfter wholeArgs 0 (memWith #[]) = y
  intro hb ha h
  cases x with | leaf r =>
  match r, hb with
  | some (.ok r), hb =>
    cases h with
    | leaf => rw [ha] at hb; exact absurd hb (by decide)

/-! ## A duplicate pointer comparison past a sync op

`DupCheck.execFunc_dupTyped` asks for still instructions between two comparisons of pointers. An atomic
op is not one: the thread stops there, and goes on from a memory that another thread left. -/

/-- The safety check `%i` of the condition `%c`. -/
def check (i c : InstId) : Inst :=
  ⟨i, 0, .block #[⟨i + 1, 1, .condBr (.inst c) #[⟨i + 2, 1, .br i .void⟩] #[⟨i + 3, 1, .unreach⟩]⟩]⟩

/-- `%4 = cmp_lt(%0, %1)` and its check, an atomic load, then the same comparison and its check. -/
def syncBefore : Func :=
  fn #[8, 8, 3] 8 #[⟨0, 8, .arg 0⟩, ⟨1, 8, .arg 1⟩, ⟨2, 3, .arg 2⟩, ⟨4, 7, .cmp .lt (.inst 0) (.inst 1)⟩,
    check 5 4, ⟨3, 2, .atomicLoad (.inst 2) .seqCst⟩, ⟨10, 7, .cmp .lt (.inst 0) (.inst 1)⟩, check 11 10,
    ⟨9, 1, .ret (.inst 0)⟩]

def syncAfter : Func :=
  fn #[8, 8, 3] 8 #[⟨0, 8, .arg 0⟩, ⟨1, 8, .arg 1⟩, ⟨2, 3, .arg 2⟩, ⟨4, 7, .cmp .lt (.inst 0) (.inst 1)⟩,
    check 5 4, ⟨3, 2, .atomicLoad (.inst 2) .seqCst⟩, ⟨9, 1, .ret (.inst 0)⟩]

/-- The starts of two blocks, and the first again for the atomic load. -/
def syncArgs : List Value := [.ptr ⟨some 0, 0⟩, .ptr ⟨some 1, 0⟩, .ptr ⟨some 0, 0⟩]

/-- Two live blocks of one defined byte: the first at `addr`, the second at 8192. -/
def memAt (addr : Nat) : Zig.Mem :=
  { blocks := #[{ bytes := #[.int 7], align := 1, kind := .heap, live := true, addr },
                { bytes := #[.int 7], align := 1, kind := .heap, live := true, addr := 8192 }] }

/-- What a run that has ended did: stuck (`none`), an error, or a value (`some none`). -/
def ended {α : Type} : {n : Nat} → Zig.CoN Empty (α × Zig.Mem) n → Option (Option Zig.Error)
  | _, .leaf (some (.error e)) => some (some e)
  | _, .leaf (some (.ok _)) => some none
  | _, _ => none

/-- What `x` does with one sync op: it starts on `m`, stops at the op, and goes on from `m'` with the
answer 0. `none`: another shape, or stuck. -/
def resumed {α : Type} (x : Zig.ConcM Empty α) (m m' : Zig.Mem) : Option (Option Zig.Error) :=
  match x 1 m with
  | .sync (.pick _) _ k => ended (k (0 : Nat) m')
  | _ => none

theorem ended_ub {α : Type} {n : Nat} {a b : Zig.CoN Empty (α × Zig.Mem) n} (h : cutTree a ⊑ b)
    (ha : ended a = some (some .unreachable)) : ended b = some (some .unreachable) := by
  cases a with
  | sync => cases ha
  | leaf r =>
    rcases cutTree_leaf (Tgt := Empty) (n := n) r with ⟨-, hr⟩ | e
    · subst hr; cases ha
    · rw [e] at h
      change Zig.CoN.le _ _ at h
      cases h with
      | bot => cases ha
      | leaf => exact ha

/-- `≼` holds on every branch of the tree: a check that fails after the sync op fails in both. -/
theorem not_ubC {α : Type} {x y : Zig.ConcM Empty α} (m m' : Zig.Mem)
    (hx : resumed x m m' = some (some .unreachable)) (hy : resumed y m m' = some none) : ¬ UbM x y := by
  intro h
  have h := h 1 m
  rw [run_noIllegalC] at h
  revert h hx hy
  unfold resumed
  generalize x 1 m = a
  generalize y 1 m = b
  intro hx hy h
  cases a with
  | leaf => cases hx
  | sync op _ k =>
    cases op <;> first | (cases hx; done) | skip
    change Zig.CoN.le _ _ at h
    cases h with
    | sync _ _ _ _ hk =>
      have h' := ended_ub (hk (0 : Nat) m') hx
      cases h'.symm.trans hy

theorem sync_resumed (prog : Prog) (hf : prog.framed "canon.f" = false) (o : Oracle (Zig.ConcM Empty)) :
    resumed (execFunc prog o syncBefore syncArgs) (memAt 4096) (memAt 16384) = some (some .unreachable) ∧
      resumed (execFunc prog o syncAfter syncArgs) (memAt 4096) (memAt 16384) = some none := by
  constructor <;> cases ht : prog.entryTicked "canon.f" <;>
    simp only [resumed, execFunc, syncBefore, syncAfter, check, syncArgs, fn, argsOk, ht, hf, air_sem,
      types, layouts] <;>
    first | decide +kernel | (simp; clear hf ht o prog; decide +kernel)

/-- Dropping a duplicate pointer comparison past an atomic op is in no relation. -/
theorem sync_not_ub (prog : Prog) (hf : prog.framed "canon.f" = false) (o : Oracle (Zig.ConcM Empty)) :
    ¬ UbM (execFunc prog o syncBefore syncArgs) (execFunc prog o syncAfter syncArgs) :=
  not_ubC _ _ (sync_resumed prog hf o).1 (sync_resumed prog hf o).2

/-! ## The native binding on concurrent functions -/

open Air2Lean.Raw

def inst (id : InstId) (tag : String) (ty : TyId) (args : Array Val := #[]) : RawInst :=
  { id, tag, ty := some ty, args, body := #[], thenBody := #[], elseBody := #[], cases := #[],
    target := none, param := none, callee := none, index := none, name := none, line := none,
    order := none, rmwOp := none, successOrder := none, failureOrder := none, op := none,
    mask := #[], asm := none, unsupported := false }

def rawFn (params : Array TyId) (ret : TyId) (body : Array RawInst) : RawFunc :=
  { schema := 12, version? := some .v0_15_2,
    profile, name := "canon.f", params, ret, body, types, layouts, globals := #[] }

def rawCheck (i c : InstId) : RawInst :=
  { inst i "block" 0 with body := #[{ inst (i + 1) "cond_br" 1 #[.inst c] with
      thenBody := #[{ inst (i + 2) "br" 1 #[.void] with target := some i }],
      elseBody := #[inst (i + 3) "unreach" 1] }] }

def arg (i : Nat) (t : TyId) : RawInst := { inst i "arg" t with param := some i }

/-- `%3`: an atomic load of the byte at `%2`. -/
def rawSync : RawInst := { inst 3 "atomic_load" 2 #[.inst 2] with order := some "seq_cst" }

/-- `wholeBefore` as raw AIR. -/
def rawWhole : RawFunc :=
  rawFn #[6, 4] 2 #[arg 0 6, arg 1 4, inst 2 "load" 5 #[.inst 0],
    inst 3 "array_elem_val" 2 #[.inst 2, .inst 1], inst 4 "ret" 1 #[.inst 3]]

/-- An atomic load, then `wholeBefore`'s pair on a local array. -/
def rawLocal : RawFunc :=
  rawFn #[5, 4, 3] 2 #[arg 0 5, arg 1 4, arg 2 3, inst 5 "alloc" 6, inst 6 "store" 0 #[.inst 5, .inst 0],
    rawSync, inst 7 "load" 5 #[.inst 5], inst 8 "array_elem_val" 2 #[.inst 7, .inst 1],
    inst 9 "ret" 1 #[.inst 8]]

/-- An atomic load, then an item pointer and its `load`. -/
def rawPair : RawFunc :=
  rawFn #[6, 4, 3] 2 #[arg 0 6, arg 1 4, arg 2 3, rawSync, inst 5 "ptr_elem_ptr" 3 #[.inst 0, .inst 1],
    inst 6 "load" 2 #[.inst 5], inst 7 "ret" 1 #[.inst 6]]

/-- The atomic load between the item pointer and its `load`. -/
def rawSplit : RawFunc :=
  rawFn #[6, 4, 3] 2 #[arg 0 6, arg 1 4, arg 2 3, inst 5 "ptr_elem_ptr" 3 #[.inst 0, .inst 1], rawSync,
    inst 6 "load" 2 #[.inst 5], inst 7 "ret" 1 #[.inst 6]]

/-- `syncBefore` as raw AIR, with operands of the type `t`. -/
def rawDup (t : TyId) : RawFunc :=
  rawFn #[t, t, 3] t #[arg 0 t, arg 1 t, arg 2 3, inst 4 "cmp_lt" 7 #[.inst 0, .inst 1], rawCheck 5 4,
    rawSync, inst 10 "cmp_lt" 7 #[.inst 0, .inst 1], rawCheck 11 10, inst 9 "ret" 1 #[.inst 0]]

/-- The relation in which `rewrite`, which must fire on `raw`, is natively bound. -/
def rel (rewrite : RawFunc → RawFunc) (raw : RawFunc) : Except String (Option Sem.Rel) := do
  let pre ← normalizeCanonical raw
  let post ← normalizeCanonical (rewrite raw)
  if CanonCertificate.sameFunction pre post then throw s!"{raw.name}: the rewrite did not fire"
  pure (CanonCertificate.boundRel pre post)

end CanonConc

open Air2Lean CanonConc

def main : IO Unit := do
  let expect (label : String) (ok : Bool) : IO Unit :=
    if ok then IO.println s!"native-conc-binding: {label}"
    else throw (IO.userError s!"native conc binding: {label}")
  let decode (raw : Raw.RawFunc) := IO.ofExcept (normalizeCanonical raw)
  let same (a b : Func) := CanonCertificate.sameFunction a b
  -- The whole-array load: the rewrite keeps it at a parameter, and the fold made by hand does not bind
  -- (`whole_not_ubC`). In a local the rewrite fires and nothing binds it.
  expect "conc.whole.input" (same (← decode rawWhole) wholeBefore)
  expect "conc.whole.kept" (Raw.itemReads rawWhole == rawWhole)
  expect "conc.whole.unbound" ((CanonCertificate.boundRel wholeBefore wholeAfter) == none)
  expect "conc.local.trusted" ((← IO.ofExcept (rel Raw.itemReads rawLocal)) == none)
  -- An item pointer and its `load` after a sync op: bound in `≼`. With the sync op between them the
  -- rewrite leaves them alone.
  expect "conc.pair.bound" ((← IO.ofExcept (rel Raw.itemReads rawPair)) == some .ub)
  expect "conc.split.kept" (Raw.itemReads rawSplit == rawSplit)
  -- A duplicate comparison past a sync op: of integers it is dropped and bound in `=`; of pointers
  -- the rewrite keeps it, and the drop made by hand does not bind (`sync_not_ub`).
  expect "conc.integers.bound" ((← IO.ofExcept (rel Raw.dropTrueChecks (rawDup 2))) == some .eq)
  expect "conc.pointers.input" (same (← decode (rawDup 8)) syncBefore)
  expect "conc.pointers.kept" (Raw.dropTrueChecks (rawDup 8) == rawDup 8)
  expect "conc.pointers.unbound" ((CanonCertificate.boundRel syncBefore syncAfter) == none)
  -- A pointer formation is not moved past a sync op.
  expect "conc.sink.kept" (Raw.sinkPastChecks rawSplit == rawSplit)
