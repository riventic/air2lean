import Air2Lean.CanonCertificate
import Air2Lean.SemCheck
import Air2Lean.Air.Normalize

/-!
The boundaries of the true-check theorem of `Air2Lean/SemCheck.lean` (V02, Canon
`dropTrueChecks`) and the causal controls of its native binding
(`CanonCertificate.zeroLeBound`).

Kernel-checked, for every program:

* `zero_le`, `zero_not_eq`: dropping `0 <= x` and its check is a refinement in `⊑`
  (an instance of `TrueCheck.execFunc_zeroLe`) and no equality. The rewrite reads the constant's
  type, not `x`'s: for an `x` that is no integer of that width, the function before is stuck at
  the comparison and the function after returns.
* `add_not_ub`: dropping `x <= x + y` and its check is in none of the three relations in `Sem`.
  `Raw.dropTrueChecks` reads the type of the `add`; `Sem`'s comparison takes its sign from the
  value of its first operand. For a signed `x` under an unsigned `add`, the function before
  fails the check (`127 <= -128` is false) and the function after returns.
* `dup_not_ub`: dropping a comparison that an earlier check of the same body made is not `≼`
  for every oracle when the operands are pointers and a call comes between. `Sem` compares the
  addresses of the two blocks in the memory at that point, and an oracle is any memory step:
  after one that moves a block, the second comparison is false where the first was true.

These are statements about `Sem`, not native miscompilations: Sema types the operands of a
comparison and of an `add` alike, and no call moves an allocated block.

`main` (`lean --run`) binds the actual output of `Raw.dropTrueChecks` for `0 <= x` to the
theorem and checks that every other drop stays unbound.
-/

namespace CanonCheck

open Air2Lean Air2Lean.Sem

/-- Type 2 is `u8`, type 3 is `[*]u8`, type 5 is `bool`, type 6 is `i8`. -/
def types : Array Ty := #[
  .void, .noreturn, .int false 8, .ptr "many" false 2, .int false 64, .bool, .int true 8]

def layouts : Array Layout := #[
  { size := some 0, align := some 1 }, {}, { size := some 1, align := some 1 },
  { size := some 8, align := some 8, ptrAlign := some 1 }, { size := some 8, align := some 8 },
  { size := some 1, align := some 1 }, { size := some 1, align := some 1 }]

def fn (params : Array TyId) (ret : TyId) (body : Array Inst) : Func :=
  { dialect := .ofVersion .v0_15_2, name := "canon.f", params, ret, body, types, layouts,
    globals := #[] }

/-- The safety check `%i` of the condition `%c`:
`block { cond_br(%c) { br(%i) } else { unreach } }`. -/
def check (i c : InstId) : Inst :=
  ⟨i, 0, .block #[⟨i + 1, 1, .condBr (.inst c) #[⟨i + 2, 1, .br i .void⟩] #[⟨i + 3, 1, .unreach⟩]⟩]⟩

/-- What `x` does on the memory `m`: stuck (`none`), an error, or a value (`some none`). -/
def outcome {α : Type} (x : Zig.MemM α) (m : Zig.Mem) : Option (Option Zig.Error) :=
  match (x.run m).run with
  | none => none
  | some (.error e) => some (some e)
  | some (.ok _) => some none

theorem outcome_ub {α : Type} {x y : Zig.MemM α} (h : UbM x y) (m : Zig.Mem) :
    outcome x m = none ∨ outcome x m = some (some .illegal) ∨ outcome x m = outcome y m := by
  rcases h m with h | h | h
  · exact .inl (by simp only [outcome, h])
  · exact .inr (.inl (by simp only [outcome, h]))
  · exact .inr (.inr (by simp only [outcome, h]))

/-- A function that fails a check where another returns is not `≼` it (so no refinement and no
equality either). -/
theorem not_ub {α : Type} {x y : Zig.MemM α} (m : Zig.Mem)
    (hx : outcome x m = some (some .unreachable)) (hy : outcome y m = some none) : ¬ UbM x y := by
  intro h
  rcases outcome_ub h m with h | h | h
  · rw [hx] at h; cases h
  · rw [hx] at h; cases h
  · rw [hx, hy] at h; cases h

/-- Two live blocks of one defined byte: the first at `addr`, the second at 8192. -/
def memAt (addr : Nat) : Zig.Mem :=
  { blocks := #[{ bytes := #[.int 7], align := 1, kind := .heap, live := true, addr },
                { bytes := #[.int 7], align := 1, kind := .heap, live := true, addr := 8192 }] }

/-- The first block at the lower address. -/
def mem : Zig.Mem := memAt 4096

/-! ## `0 <= x`: a refinement, no equality -/

/-- `s[0..x]`'s check `0 <= x` as 0.15.2 emits it: the constant is a `u8`, `x` has the type
`t`. -/
def zeroBeforeAt (t : TyId) : Func :=
  fn #[t] t #[⟨0, t, .arg 0⟩, ⟨4, 5, .cmp .le (.int 2 0) (.inst 0)⟩, check 5 4, ⟨9, 1, .ret (.inst 0)⟩]

/-- `zeroBeforeAt t` without the comparison and its check. -/
def zeroAfterAt (t : TyId) : Func := fn #[t] t #[⟨0, t, .arg 0⟩, ⟨9, 1, .ret (.inst 0)⟩]

def dropped : InstId → Bool := fun i => i == 4 || i == 5

theorem zeroAt_drops (t : TyId) :
    TrueCheck.zeroLeFunc dropped (zeroBeforeAt t) = zeroAfterAt t := by
  simp [TrueCheck.zeroLeFunc, TrueCheck.trueFunc, Walk.func, Walk.body, Walk.inst, Func.withBody,
    TrueCheck.trueHead, TrueCheck.between, TrueCheck.zeroLe, TrueCheck.checkOf, Sink.passOp, quiet, formation, checkBody,
    panicHead,
    freeBody, freeInst, freeOp, opVals, clearOf, tyOf, zeroBeforeAt, zeroAfterAt, check, fn, types,
    dropped]

theorem zeroAt_keeps (t : TyId) :
    Walk.keeps (TrueCheck.trueHead (TrueCheck.zeroLe (zeroBeforeAt t)) dropped) (zeroBeforeAt t) =
      true := by
  simp [Walk.keeps, Walk.allocsBody, Walk.allocsInst, zeroBeforeAt, check, fn]

open Lean.Order in
/-- What holds for the drop is `⊑`, whatever the type of `x` is: the function after has every
behaviour of the function before, for every program, oracle, argument list and memory. -/
theorem zero_le (t : TyId) (prog : Prog) (o : Oracle) (args : List Value) :
    execFunc prog o (zeroBeforeAt t) args ⊑ execFunc prog o (zeroAfterAt t) args :=
  zeroAt_drops t ▸ TrueCheck.execFunc_zeroLe dropped prog o (zeroBeforeAt t) (zeroAt_keeps t) args

/-- An `x` of the type `bool`: the comparison with the `u8` constant is stuck. -/
theorem zero_before (prog : Prog) (o : Oracle) :
    outcome (execFunc prog o (zeroBeforeAt 5) [.bool true]) mem = none := by
  cases ht : prog.entryTicked "canon.f" <;>
    simp only [outcome, execFunc, zeroBeforeAt, check, fn, argsOk, ht, air_sem] <;> decide +kernel

theorem zero_after (prog : Prog) (o : Oracle) :
    outcome (execFunc prog o (zeroAfterAt 5) [.bool true]) mem = some none := by
  cases ht : prog.entryTicked "canon.f" <;>
    simp only [outcome, execFunc, zeroAfterAt, fn, argsOk, ht, air_sem] <;> decide +kernel

/-- Dropping `0 <= x` is no equality: the function before is stuck where the function after
returns. -/
theorem zero_not_eq (prog : Prog) (o : Oracle) :
    execFunc prog o (zeroBeforeAt 5) [.bool true] ≠ execFunc prog o (zeroAfterAt 5) [.bool true] := by
  intro h
  have hb := zero_before prog o
  rw [h, zero_after prog o] at hb
  cases hb

/-! ## `x <= x + y`: no relation without value typing -/

/-- `s[x..][0..y]`'s check `x <= x + y` as 0.15.2 emits it: the `add` is at `u8`, `x` and `y`
have the type `t`. -/
def addBeforeAt (t : TyId) : Func :=
  fn #[t, t] 2 #[⟨0, t, .arg 0⟩, ⟨1, t, .arg 1⟩, ⟨2, 2, .arith .add .unchecked (.inst 0) (.inst 1)⟩,
    ⟨4, 5, .cmp .le (.inst 0) (.inst 2)⟩, check 5 4, ⟨9, 1, .ret (.inst 2)⟩]

/-- `addBeforeAt t` without the comparison and its check. -/
def addAfterAt (t : TyId) : Func :=
  fn #[t, t] 2 #[⟨0, t, .arg 0⟩, ⟨1, t, .arg 1⟩, ⟨2, 2, .arith .add .unchecked (.inst 0) (.inst 1)⟩,
    ⟨9, 1, .ret (.inst 2)⟩]

/-- `x = 127` and `y = 1` of the type `i8`: their sum at `u8` is 128, which is `-128` for the
signed comparison that the value of `x` selects. -/
def addArgs : List Value := [.int true 8 127, .int true 8 1]

theorem add_before (prog : Prog) (o : Oracle) :
    outcome (execFunc prog o (addBeforeAt 6) addArgs) mem = some (some .unreachable) := by
  cases ht : prog.entryTicked "canon.f" <;>
    simp only [outcome, execFunc, addBeforeAt, check, addArgs, fn, argsOk, ht, air_sem] <;>
    decide +kernel

theorem add_after (prog : Prog) (o : Oracle) :
    outcome (execFunc prog o (addAfterAt 6) addArgs) mem = some none := by
  cases ht : prog.entryTicked "canon.f" <;>
    simp only [outcome, execFunc, addAfterAt, addArgs, fn, argsOk, ht, air_sem] <;> decide +kernel

/-- Dropping `x <= x + y` is not `≼` in `Sem` (so no refinement and no equality either): the
function before fails the check and the function after returns. -/
theorem add_not_ub (prog : Prog) (o : Oracle) :
    ¬ UbM (execFunc prog o (addBeforeAt 6) addArgs) (execFunc prog o (addAfterAt 6) addArgs) :=
  not_ub mem (add_before prog o) (add_after prog o)

/-! ## A duplicate pointer comparison after a call: not `≼` for every oracle -/

/-- `%4 = cmp_lt(%0, %1)` and its check, a call of `g`, then the same comparison `%10` and its
check: `Raw.dropTrueChecks` drops `%10` and `%11`. -/
def dupBefore : Func :=
  fn #[3, 3] 3 #[⟨0, 3, .arg 0⟩, ⟨1, 3, .arg 1⟩, ⟨4, 5, .cmp .lt (.inst 0) (.inst 1)⟩, check 5 4,
    ⟨2, 0, .call (.func "g" false) #[]⟩, ⟨10, 5, .cmp .lt (.inst 0) (.inst 1)⟩, check 11 10,
    ⟨9, 1, .ret (.inst 0)⟩]

def dupAfter : Func :=
  fn #[3, 3] 3 #[⟨0, 3, .arg 0⟩, ⟨1, 3, .arg 1⟩, ⟨4, 5, .cmp .lt (.inst 0) (.inst 1)⟩, check 5 4,
    ⟨2, 0, .call (.func "g" false) #[]⟩, ⟨9, 1, .ret (.inst 0)⟩]

/-- An oracle whose every call leaves the first block of `mem` above the second. -/
def swap : Oracle := fun _ _ => do
  set (memAt 16384)
  pure .void

/-- The starts of the two blocks. -/
def dupArgs : List Value := [.ptr ⟨some 0, 0⟩, .ptr ⟨some 1, 0⟩]

theorem dup_before (prog : Prog) :
    outcome (execFunc prog swap dupBefore dupArgs) mem = some (some .unreachable) := by
  cases ht : prog.entryTicked "canon.f" <;>
    simp only [outcome, execFunc, dupBefore, check, dupArgs, fn, argsOk, ht, air_sem] <;>
    decide +kernel

theorem dup_after (prog : Prog) :
    outcome (execFunc prog swap dupAfter dupArgs) mem = some none := by
  cases ht : prog.entryTicked "canon.f" <;>
    simp only [outcome, execFunc, dupAfter, check, dupArgs, fn, argsOk, ht, air_sem] <;>
    decide +kernel

/-- Dropping a duplicate pointer comparison after a call is not `≼` for every oracle: the
function before fails the second check, and the function after returns. -/
theorem dup_not_ub (prog : Prog) :
    ¬ UbM (execFunc prog swap dupBefore dupArgs) (execFunc prog swap dupAfter dupArgs) :=
  not_ub mem (dup_before prog) (dup_after prog)

/-! ## The native binding -/

open Air2Lean.Raw

def inst (id : InstId) (tag : String) (ty : TyId) (args : Array Val := #[]) : RawInst :=
  { id, tag, ty := some ty, args, body := #[], thenBody := #[], elseBody := #[], cases := #[],
    target := none, param := none, callee := none, index := none, name := none, line := none,
    order := none, rmwOp := none, successOrder := none, failureOrder := none, op := none,
    mask := #[], asm := none, unsupported := false }

def rawFn (params : Array TyId) (ret : TyId) (body : Array RawInst) : RawFunc :=
  { schema := 12, version? := some .v0_15_2,
    profile := { name := "abi64-le-v1", schema := 12, zigVersion := ZigVersion.v0_15_2.toString },
    name := "canon.f", params, ret, body, types, layouts, globals := #[] }

def rawCheck (i c : InstId) : RawInst :=
  { inst i "block" 0 with body := #[{ inst (i + 1) "cond_br" 1 #[.inst c] with
      thenBody := #[{ inst (i + 2) "br" 1 #[.void] with target := some i }],
      elseBody := #[inst (i + 3) "unreach" 1] }] }

/-- `zeroBeforeAt 2` as raw AIR. -/
def rawZero : RawFunc :=
  rawFn #[2] 2 #[{ inst 0 "arg" 2 with param := some 0 }, inst 4 "cmp_lte" 5 #[.int 2 0, .inst 0],
    rawCheck 5 4, inst 9 "ret" 1 #[.inst 0]]

/-- `addBeforeAt 2` as raw AIR. -/
def rawAdd : RawFunc :=
  rawFn #[2, 2] 2 #[{ inst 0 "arg" 2 with param := some 0 }, { inst 1 "arg" 2 with param := some 1 },
    inst 2 "add" 2 #[.inst 0, .inst 1], inst 4 "cmp_lte" 5 #[.inst 0, .inst 2], rawCheck 5 4,
    inst 9 "ret" 1 #[.inst 2]]

/-- `dupBefore` as raw AIR. -/
def rawDup : RawFunc :=
  rawFn #[3, 3] 3 #[{ inst 0 "arg" 3 with param := some 0 }, { inst 1 "arg" 3 with param := some 1 },
    inst 4 "cmp_lt" 5 #[.inst 0, .inst 1], rawCheck 5 4,
    { inst 2 "call" 0 with callee := some (.func "g" false) }, inst 10 "cmp_lt" 5 #[.inst 0, .inst 1],
    rawCheck 11 10, inst 9 "ret" 1 #[.inst 0]]

def decoded (rewrite : RawFunc → RawFunc) (raw : RawFunc) : Except String (Func × Func) := do
  let pre ← normalizeCanonical raw
  let post ← normalizeCanonical (rewrite raw)
  if CanonCertificate.sameFunction pre post then throw s!"{raw.name}: the rewrite did not fire"
  pure (pre, post)

end CanonCheck

open Air2Lean CanonCheck

def main : IO Unit := do
  let expect (label : String) (want got : Bool) : IO Unit :=
    if want == got then IO.println s!"native-check-binding: {label}"
    else throw (IO.userError s!"native check binding: {label}: expected {want}")
  let same (a b : Func) : Bool := CanonCertificate.sameFunction a b
  let (pre, post) ← IO.ofExcept (decoded Raw.dropTrueChecks rawZero)
  expect "0 <= x and its check bound to ⊑" true (CanonCertificate.zeroLeBound pre post)
  expect "0 <= x is the kernel-checked instance" true
    (same pre (zeroBeforeAt 2) && same post (zeroAfterAt 2))
  expect "no drop bound" true (CanonCertificate.zeroLeBound pre pre)
  expect "changed function metadata rejected" false
    (CanonCertificate.zeroLeBound pre { post with ret := 1 })
  expect "changed operand rejected" false
    (CanonCertificate.zeroLeBound pre
      { post with body := post.body.modify 1 fun i => { i with op := .ret (.int 2 0) } })
  -- The other direction is not the theorem's.
  expect "added check rejected" false (CanonCertificate.zeroLeBound post pre)
  -- `Raw.dropTrueChecks` makes the two drops that the theorem does not cover (`add_not_ub`,
  -- `dup_not_ub`); the binding rejects both.
  let (pre, post) ← IO.ofExcept (decoded Raw.dropTrueChecks rawAdd)
  expect "x <= x + y dropped by the rewrite (the counterexample's function, at u8)" true
    (same pre (addBeforeAt 2) && same post (addAfterAt 2))
  expect "x <= x + y rejected" false (CanonCertificate.zeroLeBound pre post)
  let (pre, post) ← IO.ofExcept (decoded Raw.dropTrueChecks rawDup)
  expect "duplicate pointer comparison after a call dropped by the rewrite (the counterexample's function)" true
    (same pre dupBefore && same post dupAfter)
  expect "duplicate comparison rejected" false (CanonCertificate.zeroLeBound pre post)
  let body (is : Array Inst) : Func := fn #[2] 2 (#[⟨0, 2, .arg 0⟩] ++ is)
  let ret : Inst := ⟨9, 1, .ret (.inst 0)⟩
  let drop (label : String) (want : Bool) (cmp : Inst) (between : Array Inst) (chk : Inst)
      (rest : Array Inst := #[ret]) : IO Unit :=
    expect label want (CanonCertificate.zeroLeBound (body (#[cmp] ++ between ++ #[chk] ++ rest))
      (body (between ++ rest)))
  let zero : Inst := ⟨4, 5, .cmp .le (.int 2 0) (.inst 0)⟩
  drop "0 <= x with debug information before the check bound" true zero #[⟨10, 0, .line 7⟩]
    (check 5 4)
  drop "0 <= x with a comparison before the check bound" true zero
    #[⟨10, 5, .cmp .lt (.inst 0) (.inst 0)⟩] (check 5 4)
  -- Only an unsigned constant 0 on the left.
  drop "0 <= x with a signed constant rejected" false ⟨4, 5, .cmp .le (.int 6 0) (.inst 0)⟩ #[]
    (check 5 4)
  drop "1 <= x rejected" false ⟨4, 5, .cmp .le (.int 2 1) (.inst 0)⟩ #[] (check 5 4)
  drop "0 < x rejected" false ⟨4, 5, .cmp .lt (.int 2 0) (.inst 0)⟩ #[] (check 5 4)
  drop "x <= 0 rejected" false ⟨4, 5, .cmp .le (.inst 0) (.int 2 0)⟩ #[] (check 5 4)
  -- Nothing between the comparison and its check may change the state or read the condition.
  drop "0 <= x with a load before the check rejected" false zero #[⟨10, 2, .load (.inst 0)⟩]
    (check 5 4)
  drop "0 <= x with a call before the check rejected" false zero
    #[⟨10, 0, .call (.func "g" false) #[]⟩] (check 5 4)
  -- The check is of that comparison, and nothing after it reads the comparison or the check.
  drop "check of another condition rejected" false zero #[⟨10, 5, .cmp .lt (.inst 0) (.inst 0)⟩]
    (check 5 10)
  drop "0 <= x with a later reader rejected" false zero #[] (check 5 4)
    #[⟨10, 5, .not (.inst 4)⟩, ret]
  drop "0 <= x with a later reader of the check rejected" false zero #[] (check 5 4)
    #[⟨10, 5, .not (.inst 5)⟩, ret]
  -- A block whose `then` body does not leave it with `void` is no check of the condition.
  let blockThen (th : Inst) : Inst :=
    ⟨5, 0, .block #[⟨6, 1, .condBr (.inst 4) #[th] #[⟨8, 1, .unreach⟩]⟩]⟩
  drop "block whose then body returns rejected" false zero #[] (blockThen ⟨7, 1, .ret (.inst 0)⟩)
  drop "block whose then body leaves another block rejected" false zero #[]
    (blockThen ⟨7, 1, .br 20 .void⟩)
  drop "block whose then body leaves it with a value rejected" false zero #[]
    (blockThen ⟨7, 1, .br 5 (.inst 0)⟩)
  -- Dropping the only other use of an `alloc` would make it a register local.
  expect "drop that changes an alloc's classification rejected" false
    (CanonCertificate.zeroLeBound
      (fn #[2] 2 #[⟨0, 2, .arg 0⟩, ⟨1, 3, .alloc⟩, ⟨4, 5, .cmp .le (.int 2 0) (.inst 1)⟩, check 5 4, ret])
      (fn #[2] 2 #[⟨0, 2, .arg 0⟩, ⟨1, 3, .alloc⟩, ret]))
  -- In a nested body.
  let nest (is : Array Inst) : Func :=
    body #[⟨20, 1, .loop #[⟨21, 1, .condBr (.inst 0) is #[⟨22, 1, .«repeat» 20⟩]⟩]⟩]
  expect "0 <= x in a nested body bound" true
    (CanonCertificate.zeroLeBound (nest #[zero, check 5 4, ret]) (nest #[ret]))
