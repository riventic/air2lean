import Air2Lean.CanonCertificate
import Air2Lean.Air.Normalize

/-!
The report lines of a certificate (V02, docs/air-semantics.md §Canonicalization), through the
certificate path (`normalizeTraced`, `CanonCertificate.reportLines`): each fired Canon rewrite is
on the line of the relation that its pair is bound in (`CanonCertificate.boundRel`), whichever
rewrite it is.

* bound only up to `≼` (illegal behaviour admitted before): on `ub-refined-Canon`, not on
  `trusted-Canon` and not off both lines. An item pointer folded with its `load` (`itemReads`),
  also of a C pointer and with debug information between the two (`Drop.execFunc_noDebug`),
  an unread runtime lane pointer (`dropDeadRuntimeLanePtrs`), Sema's placeholder and a pointer formed
  from it (`dropDeadAllocPlaceholders`), and a pointer
  formation and its cast moved past a null check (`sinkPastChecks`).
* bound in nothing that says something about the run: on `trusted-Canon`. A lane pointer that is not
  formed from its vector, which `Sem` leaves stuck.
* bound in `=`: on neither line. 0.17.1's cast to a lane pointer as `ptr_elem_ptr` (`laneElemPtrs`).
* bound in `⊑`: on neither line. A function without its `0 <= x` and its repeated check
  (`dropTrueChecks`); without the only check of a comparison, or where the drop changes a local's
  class, bound in nothing. A read-only copy read by whole `load`s (`forwardReadOnlyCopies`).
  One of the address of a local that the forwarding turns from a block into a register local is
  bound in nothing (`Copies.fwdOk`): on `trusted-Canon`.

The killing check of the `cert` mutants of `mutations.py` (Q02). `lean --run` prints one
`check ok <name>` or `check FAILED <name>` line per check and fails when any check failed.
-/

namespace CanonLines

open Air2Lean Air2Lean.Raw

/-- 0 `void`, 1 `noreturn`, 2 `u8`, 3 `*u8`, 4 `usize`, 5 `bool`, 6 `@Vector(4, bool)`,
7 `*@Vector(4, bool)`, 8 its lane pointer as exported, 9 `[4]u8`, 10 `*[4]u8`, 11 the lane
pointer without `host_size`, 12 `*const u8`, 13 `**u8`, 14 `*const *u8`, 15 `[*c]u8`,
16 `*allowzero u8`, 17 the pointer to lane 1 of the vector. -/
def types : Array Ty := #[
  .void, .noreturn, .int false 8, .ptr "one" false 2, .int false 64, .bool, .vector 4 5,
  .ptr "one" false 6, .ptr "one" false 5, .array 4 2 false, .ptr "one" false 9, .ptr "one" false 5,
  .ptr "one" true 2, .ptr "one" false 3, .ptr "one" true 3, .ptr "c" false 2, .ptr "one" false 2,
  .ptr "one" false 5]

def ptrLayout : Layout := { size := some 8, align := some 8, ptrAlign := some 1 }

def layouts : Array Layout := #[
  { size := some 0, align := some 1 }, {}, { size := some 1, align := some 1 }, ptrLayout,
  { size := some 8, align := some 8 }, { size := some 1, align := some 1 },
  { size := some 1, align := some 1 }, ptrLayout, { ptrLayout with runtimeLane := true, hostSize := 4 },
  { size := some 4, align := some 1 }, ptrLayout, { ptrLayout with runtimeLane := true },
  ptrLayout, { ptrLayout with ptrAlign := some 8 }, { ptrLayout with ptrAlign := some 8 },
  { ptrLayout with allowzero := true }, { ptrLayout with allowzero := true },
  { ptrLayout with vectorIndex := some 1, hostSize := 4 }]

def inst (id : InstId) (tag : String) (ty : TyId) (args : Array Val := #[]) : RawInst :=
  { id, tag, ty := some ty, args, body := #[], thenBody := #[], elseBody := #[], cases := #[],
    target := none, param := none, callee := none, index := none, name := none, line := none,
    order := none, rmwOp := none, successOrder := none, failureOrder := none, op := none,
    mask := #[], asm := none, unsupported := false }

def arg (id : InstId) (ty : TyId) (param : Nat) : RawInst := { inst id "arg" ty with param := some param }

def fn (params : Array TyId) (ret : TyId) (body : Array RawInst) : RawFunc :=
  { schema := 12, version? := some .v0_15_2,
    profile := { name := "abi64-le-v1", schema := 12, zigVersion := ZigVersion.v0_15_2.toString },
    name := "canon.f", params, ret, body, types, layouts, globals := #[] }

/-- `p[i]` of `p: *[4]u8`: the item pointer and its `load`, folded into one item read. -/
def item : RawFunc :=
  fn #[10, 4] 2 #[arg 0 10 0, arg 1 4 1, inst 2 "ptr_elem_ptr" 3 #[.inst 0, .inst 1],
    inst 3 "load" 2 #[.inst 2], inst 4 "ret" 1 #[.inst 3]]

/-- `item` with the pointer's name and a source line between the pointer and its `load`. -/
def spacedItem : RawFunc :=
  { item with body := item.body.extract 0 3 ++
    #[{ inst 5 "dbg_var_val" 0 #[.inst 2] with name := some "p" },
      { inst 6 "dbg_stmt" 0 with line := some 7 }] ++ item.body.extract 3 5 }

/-- `p[i]` of `p: [*c]u8`. -/
def cItem : RawFunc :=
  fn #[15, 4] 2 #[arg 0 15 0, arg 1 4 1, inst 2 "ptr_elem_ptr" 16 #[.inst 0, .inst 1],
    inst 3 "load" 2 #[.inst 2], inst 4 "ret" 1 #[.inst 3]]

/-- A decoded function in which a source line and a `store` share the ID 3, and the same function
without the two: the `store` is no debug information. -/
def sharedId : Func × Func :=
  let f : Func :=
    { dialect := .ofVersion .v0_15_2, name := "canon.f", params := #[3], ret := 0, types, layouts,
      globals := #[], libmKey := item.profile.libmKey,
      body := #[⟨0, 3, .arg 0⟩, ⟨3, 0, .line 7⟩, ⟨3, 0, .store (.inst 0) (.int 2 1)⟩, ⟨4, 1, .ret .void⟩] }
  (f, { f with body := f.body.filter (·.id != 3) })

/-- Sema's placeholder of a comptime-resolved local (`bitcast` of 0 to `*u8`), unread. -/
def placeholder : RawFunc :=
  fn #[] 0 #[inst 0 "bitcast" 3 #[.int 4 0], inst 1 "ret" 1 #[.void]]

/-- The placeholder of a `[4]u8` with the unread pointer to its item 1. -/
def placeholderItem : RawFunc :=
  fn #[] 0 #[inst 0 "bitcast" 10 #[.int 4 0], inst 1 "ptr_elem_ptr" 3 #[.inst 0, .int 4 1], inst 2 "ret" 1 #[.void]]

/-- The placeholder of a `u8` with an unread field pointer of the type `t`: the pointee has no such field, as
that of a comptime-known optional has none where Sema leaves the pointer to a field of its payload. -/
def placeholderField (t : TyId) : RawFunc :=
  fn #[] 0 #[inst 0 "bitcast" 3 #[.int 4 0], { inst 1 "struct_field_ptr" t #[.inst 0] with index := some 1 },
    inst 2 "ret" 1 #[.void]]

/-- `&v[1]` of `v: *@Vector(4, bool)` as Zig 0.17.1 writes it, passed to a function. -/
def laneCast (base : TyId) : RawFunc :=
  { fn #[base] 17 #[arg 0 base 0, inst 1 "ptr_cast" 17 #[.inst 0], inst 2 "ret" 1 #[.inst 1]] with
    version? := some .v0_17_1,
    profile := { name := "abi64-le-v1", schema := 12, zigVersion := ZigVersion.v0_17_1.toString } }

/-- An unread runtime lane pointer of type `lane`, formed from a pointer of the type `base`. -/
def lanePtr (lane : TyId) (base : TyId := 7) : RawFunc :=
  fn #[base, 4] 0 #[arg 0 base 0, arg 1 4 1, inst 2 "ptr_elem_ptr" lane #[.inst 0, .inst 1],
    inst 3 "ret" 1 #[.void]]

/-- `const p = &x; return p.*;` for the parameter `x`. -/
def copy : RawFunc :=
  fn #[2] 2 #[arg 0 2 0, inst 1 "alloc" 3, inst 2 "store" 0 #[.inst 1, .inst 0],
    inst 3 "bitcast" 12 #[.inst 1], inst 4 "load" 2 #[.inst 3], inst 5 "ret" 1 #[.inst 4]]

/-- `var x = 7; const q = &x; const p = &q; return p.*.*;`: `x` is a block before the rewrite, as its
address is stored, and a register local after it. -/
def copyOfAddress : RawFunc :=
  fn #[] 2 #[inst 0 "alloc" 3, inst 1 "store" 0 #[.inst 0, .int 2 7], inst 2 "alloc" 13,
    inst 3 "store" 0 #[.inst 2, .inst 0], inst 4 "bitcast" 14 #[.inst 2], inst 5 "load" 3 #[.inst 4],
    inst 6 "load" 2 #[.inst 5], inst 7 "ret" 1 #[.inst 6]]

/-- The safety check `%i` of the condition `%c`. -/
def check (i c : InstId) : RawInst :=
  { inst i "block" 0 with body := #[{ inst (i + 1) "cond_br" 1 #[.inst c] with
      thenBody := #[{ inst (i + 2) "br" 1 #[.void] with target := some i }],
      elseBody := #[inst (i + 3) "unreach" 1] }] }

/-- `c[0..n]` of `c: [*c]u8` as an item pointer: the pointer and its cast to `*u8` before the null
check. -/
def cPrefix : RawFunc :=
  fn #[15, 5] 3 #[arg 0 15 0, arg 1 5 1, inst 2 "ptr_add" 15 #[.inst 0, .int 4 0], inst 3 "bitcast" 3 #[.inst 2],
    check 4 1, inst 9 "ret" 1 #[.inst 3]]

/-- `0 <= x` and `x == y`, each with its check, and the second repeated. -/
def trueChecks : RawFunc :=
  fn #[2, 2] 2 #[arg 0 2 0, arg 1 2 1, inst 2 "cmp_lte" 5 #[.int 2 0, .inst 0], check 3 2,
    inst 10 "cmp_eq" 5 #[.inst 0, .inst 1], check 11 10, inst 20 "cmp_eq" 5 #[.inst 0, .inst 1], check 21 20,
    inst 9 "ret" 1 #[.inst 0]]

/-- The relation of the decoded `pre` with itself without the instructions `gone`. -/
def without (pre : RawFunc) (gone : List InstId) : Option (Option Sem.Rel) :=
  match normalizeCanonical pre, normalizeCanonical { pre with body := pre.body.filter (!gone.contains ·.id) } with
  | .ok a, .ok b => some (CanonCertificate.boundRel a b)
  | _, _ => none

/-- `0 <= p` of a local's address `p`, with its check: without the two the local is a register one. -/
def checkedAddress : RawFunc :=
  fn #[] 0 #[inst 0 "alloc" 3, inst 2 "cmp_lte" 5 #[.int 2 0, .inst 0], check 3 2, inst 9 "ret" 1 #[.void]]

/-- The rewrites that fired on `raw` (`renumber` aside) and its two report lines. -/
def lines (raw : RawFunc) : Option (List String × List String × List String) :=
  match normalizeTraced raw (track := true) with
  | .ok (_, steps) =>
    let (trusted, ub) := CanonCertificate.reportLines pure steps
    let drop (a : Array String) := a.toList.filter (· != "renumber")
    some (drop (steps.map (·.1)), drop trusted, drop ub)
  | .error _ => none

/-- Every kind of step of the canonicalizer with the generic theorems that bind it
(`CanonCertificate.boundRel`): a new rewrite needs a theorem and a row here. The names are resolved, so a
theorem that is gone fails the build. -/
def stepTheorems : List (String × List Lean.Name) := [
  ("laneElemPtrs", [``Lanes.execFunc_lanes]),
  -- Part of decoding: the function before decodes as the function after (the identity renaming).
  ("versionTags", [``Renumber.execFunc_rename]),
  ("boolOps", [``BoolOps.execFunc_boolOps]),
  ("argRanks", [``Renumber.execFunc_rename]),
  ("errTraces", [``Renumber.execFunc_rename]),
  ("dropDeadAllocPlaceholders", [``Drop.execFunc_drop_ub]),
  ("dropDeadRuntimeLanePtrs", [``Drop.execFunc_drop_ub]),
  ("forwardReadOnlyCopies", [``Copies.execFunc_forward_le]),
  ("itemReads", [``Drop.execFunc_drop_ub]),
  ("dropTrueChecks", [``DupCheck.execFunc_trueChecks, ``DupCheck.execFunc_dupTyped, ``DupCheck.execFunc_dup]),
  ("sinkPastChecks", [``Sink.execFunc_sink]),
  ("renumber", [``Renumber.execFunc_rename])]

def checks : List (String × Bool) := [
  ("steps.theorem", stepTheorems.map (·.1) == (rewrites.toList.map (·.1)) ++ ["renumber"] &&
    stepTheorems.all (!·.2.isEmpty)),
  ("lines.itemReads.ub", lines item == some (["itemReads"], [], ["itemReads"])),
  ("lines.itemReads.spaced.ub", lines spacedItem == some (["itemReads"], [], ["itemReads"])),
  ("lines.itemReads.cptr.ub", lines cItem == some (["itemReads"], [], ["itemReads"])),
  ("lines.noDebug.id.trusted", (CanonCertificate.boundRel sharedId.1 sharedId.2).isNone),
  ("lines.lanePtr.plain.ub",
    lines (lanePtr 11) == some (["dropDeadRuntimeLanePtrs"], [], ["dropDeadRuntimeLanePtrs"])),
  ("lines.lanePtr.bits.ub",
    lines (lanePtr 8) == some (["dropDeadRuntimeLanePtrs"], [], ["dropDeadRuntimeLanePtrs"])),
  ("lines.lanePtr.array.trusted",
    lines (lanePtr 8 10) == some (["dropDeadRuntimeLanePtrs"], ["dropDeadRuntimeLanePtrs"], [])),
  ("lines.laneCast.bound", (lines (laneCast 7)).any fun (fired, trusted, ub) =>
    fired.contains "laneElemPtrs" && trusted.isEmpty && ub.isEmpty),
  ("lines.laneCast.array", (lines (laneCast 10)).any fun (fired, _, _) => !fired.contains "laneElemPtrs"),
  ("lines.sink.cast.ub", lines cPrefix == some (["sinkPastChecks"], [], ["sinkPastChecks"])),
  ("lines.trueChecks.both.bound", lines trueChecks == some (["dropTrueChecks"], [], [])),
  ("lines.trueChecks.both.le", without trueChecks [2, 3, 20, 21] == some (some .le)),
  ("lines.trueChecks.first.trusted", without trueChecks [2, 3, 10, 11, 20, 21] == some none),
  ("lines.trueChecks.class.trusted", without checkedAddress [2, 3] == some none),
  ("lines.copy.bound", lines copy == some (["forwardReadOnlyCopies"], [], [])),
  ("lines.copy.class.trusted",
    lines copyOfAddress == some (["forwardReadOnlyCopies"], ["forwardReadOnlyCopies"], [])),
  ("lines.placeholder.ub",
    lines placeholder == some (["dropDeadAllocPlaceholders"], [], ["dropDeadAllocPlaceholders"])),
  ("lines.placeholder.item.ub",
    lines placeholderItem == some (["dropDeadAllocPlaceholders"], [], ["dropDeadAllocPlaceholders"])),
  ("lines.placeholder.field.ub",
    lines (placeholderField 3) == some (["dropDeadAllocPlaceholders"], [], ["dropDeadAllocPlaceholders"])),
  ("lines.placeholder.field.type.trusted",
    lines (placeholderField 2) == some (["dropDeadAllocPlaceholders"], ["dropDeadAllocPlaceholders"], []))]

end CanonLines

def main : IO Unit := do
  let mut failed := 0
  for (name, ok) in CanonLines.checks do
    if ok then IO.println s!"check ok {name}"
    else
      failed := failed + 1
      IO.println s!"check FAILED {name}"
  IO.println s!"checks: {CanonLines.checks.length}, failed: {failed}"
  if failed != 0 then throw (IO.userError s!"{failed} report line checks failed")
