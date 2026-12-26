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
* `both_le`, `both_not_eq`: dropping a `0 <= x` and a repeated comparison of one function is `⊑`
  (`DupCheck.execFunc_trueChecks`) and no equality.
* `add_not_ub`: dropping `x <= x + y` and its check is in none of the three relations in `Sem`.
  `Raw.dropTrueChecks` reads the type of the `add`; `Sem`'s comparison takes its sign from the
  static type of its first operand (`Sem.cmpTy?`). For an `x` of a signed type under an unsigned
  `add`, the function before fails the check (`127 <= -128` is false) and the function after
  returns.
* `dup_not_ub`, `order_not_ub`: dropping a comparison that an earlier check of the same body made
  is not `≼` for every oracle when the operands are pointers and a call comes between the two
  comparisons (between the checks, or between the first comparison and its check). `Sem`
  compares the addresses of the two blocks in the memory at that point, and an oracle is any
  memory step: after one that moves a block, the second comparison is false where the first was
  true. The rewrite made both drops before; it now keeps both.
* `pass_holds`, `pass_fails`, `int_agree`: what the rewrite still drops. A pointer duplicate
  with only `sinkPassable` instructions (one of each kind these types allow) between the two
  comparisons, and an integer duplicate past a call: for the oracle `swap`, the functions before
  and after agree where the check holds and where it fails.

These are statements about `Sem`, not native miscompilations: Sema types the operands of a
comparison and of an `add` alike, and no call moves an allocated block.

`main` (`lean --run`) binds the actual output of `Raw.dropTrueChecks` for `0 <= x` to the
theorem, and a duplicate with only still instructions between the two comparisons (among them
`slice_len`) to `DupCheck.execFunc_dupTyped` (`CanonCertificate.dupBound`, an equality), and so a
duplicate comparison with an integer constant, or of two instructions whose static types are no
pointers, past each of those instructions and past a call, a load, a store, an `alloc`, a
pointer `bitcast` or a block that is no check, and `x <= x + y` with `x` unsigned at the `add`'s
type (`DupCheck.addLe`, the same theorem). It checks that every other drop stays unbound
(`x <= x + y` with `x` signed, `add_not_ub`'s function, a pointer duplicate past a call, a
duplicate whose operand's ID is also bound at a
pointer type, a duplicate with an instruction between that binds its operand again, a repetition
before the first check, a repetition at a vector type), and that the rewrite keeps a pointer duplicate past every instruction
that is not `sinkPassable` and across bodies.
-/

namespace CanonCheck

open Air2Lean Air2Lean.Sem

/-- Type 2 is `u8`, type 3 is `[*]u8`, type 4 is `u64`, type 5 is `bool`, type 6 is `i8`, type 7
is `*u8`. -/
def types : Array Ty := #[
  .void, .noreturn, .int false 8, .ptr "many" false 2, .int false 64, .bool, .int true 8,
  .ptr "one" false 2]

def layouts : Array Layout := #[
  { size := some 0, align := some 1 }, {}, { size := some 1, align := some 1 },
  { size := some 8, align := some 8, ptrAlign := some 1 }, { size := some 8, align := some 8 },
  { size := some 1, align := some 1 }, { size := some 1, align := some 1 },
  { size := some 8, align := some 8, ptrAlign := some 1 }]

/-- The raw functions' profile (`rawFn`); the decoder records its libm key in every function. -/
def profile : BuildProfile :=
  { name := "abi64-le-v1", schema := 12, zigVersion := ZigVersion.v0_15_2.toString }

def fn (params : Array TyId) (ret : TyId) (body : Array Inst) : Func :=
  { dialect := .ofVersion .v0_15_2, name := "canon.f", params, ret, body, types, layouts,
    globals := #[], libmKey := profile.libmKey }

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
  rcases ubM_memM.mp h m with h | h | h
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
    freeBody, freeInst, freeOp, opVals, clearOf, freeVal, tyOf, zeroBeforeAt, zeroAfterAt, check, fn, types,
    dropped]

theorem zeroAt_keeps (t : TyId) :
    Walk.keeps (TrueCheck.trueHead (TrueCheck.zeroLe (zeroBeforeAt t)) dropped) (zeroBeforeAt t) =
      true := by
  have h : (zeroBeforeAt t).withBody (Walk.body (TrueCheck.trueHead (TrueCheck.zeroLe (zeroBeforeAt t)) dropped)
      (zeroBeforeAt t).body.toList).toArray = zeroAfterAt t := zeroAt_drops t
  rw [Walk.keeps, h]
  simp [slotsOf, allocsBody, allocsInst, Walk.everyBody, Walk.everyInst, Walk.allocAt,
    zeroBeforeAt, zeroAfterAt, check, fn]

open Lean.Order in
/-- What holds for the drop is `⊑`, whatever the type of `x` is: the function after has every
behaviour of the function before, for every program, oracle, argument list and memory. -/
theorem zero_le (t : TyId) (prog : Prog) (o : Oracle) (args : List Value) :
    execFunc prog o (zeroBeforeAt t) args ⊑ execFunc prog o (zeroAfterAt t) args :=
  zeroAt_drops t ▸ TrueCheck.execFunc_zeroLe dropped prog o (zeroBeforeAt t) (zeroAt_keeps t) args

/-- An `x` of the type `bool`: the comparison with the `u8` constant is stuck. -/
theorem zero_before (prog : Prog) (o : Oracle) :
    outcome (execFunc prog o (zeroBeforeAt 5) [.bool true]) mem = none := by
  cases ht : prog.entryTicked "canon.f" <;> cases hf : prog.framed "canon.f" <;>
    simp only [outcome, execFunc, zeroBeforeAt, check, fn, types, layouts, argsOk, ht, hf, air_sem] <;> decide +kernel

theorem zero_after (prog : Prog) (o : Oracle) :
    outcome (execFunc prog o (zeroAfterAt 5) [.bool true]) mem = some none := by
  cases ht : prog.entryTicked "canon.f" <;> cases hf : prog.framed "canon.f" <;>
    simp only [outcome, execFunc, zeroAfterAt, fn, types, layouts, argsOk, ht, hf, air_sem] <;> decide +kernel

/-- Dropping `0 <= x` is no equality: the function before is stuck where the function after
returns. -/
theorem zero_not_eq (prog : Prog) (o : Oracle) :
    execFunc prog o (zeroBeforeAt 5) [.bool true] ≠ execFunc prog o (zeroAfterAt 5) [.bool true] := by
  intro h
  have hb := zero_before prog o
  rw [h, zero_after prog o] at hb
  cases hb

/-! ## `0 <= x` and a repeated comparison in one function: a refinement, no equality -/

/-- What `dropTrueChecks` drops in `heap.PageAllocator.map` (0.14.1, 0.15.2), on two arguments of the
type `t`: with `zero`, `0 <= x` and its check; `x == y` and its check; with `dup`, the two again. -/
def bothAt (t : TyId) (zero dup : Bool) : Func :=
  fn #[t, t] t (#[⟨0, t, .arg 0⟩, ⟨1, t, .arg 1⟩] ++
    (if zero then #[⟨4, 5, .cmp .le (.int 2 0) (.inst 0)⟩, check 5 4] else #[]) ++
    #[⟨10, 5, .cmp .eq (.inst 0) (.inst 1)⟩, check 11 10] ++
    (if dup then #[⟨20, 5, .cmp .eq (.inst 0) (.inst 1)⟩, check 21 20] else #[]) ++
    #[⟨9, 1, .ret (.inst 0)⟩])

def bothDropped : InstId → Bool := fun i => i == 4 || i == 5 || i == 20 || i == 21

theorem both_drops_zero (t : TyId) :
    TrueCheck.zeroLeFunc bothDropped (bothAt t true true) = bothAt t false true := by
  simp [TrueCheck.zeroLeFunc, TrueCheck.trueFunc, Walk.func, Walk.body, Walk.inst, Func.withBody,
    TrueCheck.trueHead, TrueCheck.between, TrueCheck.zeroLe, TrueCheck.checkOf, Sink.passOp, checkBody,
    panicHead, freeBody, freeInst, freeOp, opVals, freeVal, tyOf, bothAt, check, fn, types, bothDropped]

theorem both_drops_dup (t : TyId) :
    DupCheck.dupFunc bothDropped (bothAt t false true) = bothAt t false false := by
  simp [DupCheck.dupFunc, DupCheck.dupHead, DupCheck.dupHeadW, DupCheck.dupTail, DupCheck.checkTail,
    DupCheck.pass, DupCheck.passKind, DupCheck.checkOn, DupCheck.sameCmp, DupCheck.sameCmpOp, DupCheck.sameVal,
    Walk.func, Walk.body, Walk.inst, Func.withBody, TrueCheck.between, TrueCheck.checkOf, checkBody, panicHead,
    freeBody, freeInst, freeOp, opVals, freeVal, bothAt, check, fn, bothDropped]

theorem both_keeps_zero (t : TyId) :
    Walk.keeps (TrueCheck.trueHead (TrueCheck.zeroLe (bothAt t true true)) bothDropped) (bothAt t true true) = true := by
  have h : (bothAt t true true).withBody (Walk.body (TrueCheck.trueHead (TrueCheck.zeroLe (bothAt t true true))
      bothDropped) (bothAt t true true).body.toList).toArray = bothAt t false true := both_drops_zero t
  rw [Walk.keeps, h]
  simp [slotsOf, allocsBody, allocsInst, Walk.everyBody, Walk.everyInst, Walk.allocAt, bothAt, check, fn]

theorem both_keeps_dup (t : TyId) : Walk.keeps (DupCheck.dupHead bothDropped) (bothAt t false true) = true := by
  have h : (bothAt t false true).withBody (Walk.body (DupCheck.dupHead bothDropped)
      (bothAt t false true).body.toList).toArray = bothAt t false false := both_drops_dup t
  rw [Walk.keeps, h]
  simp [slotsOf, allocsBody, allocsInst, Walk.everyBody, Walk.everyInst, Walk.allocAt, bothAt, check, fn]

open Lean.Order in
/-- The drop of both is `⊑`, whatever the type of `x` is (`DupCheck.execFunc_trueChecks`). -/
theorem both_le (t : TyId) (prog : Prog) (o : Oracle) (args : List Value) :
    execFunc prog o (bothAt t true true) args ⊑ execFunc prog o (bothAt t false false) args :=
  DupCheck.execFunc_trueChecks bothDropped prog o _ _ args
    (both_keeps_zero t)
    (by
      rw [both_drops_zero, ← both_drops_dup]
      exact DupCheck.execFunc_dup bothDropped prog o _
        (both_keeps_dup t) args)

theorem both_before (prog : Prog) (o : Oracle) :
    outcome (execFunc prog o (bothAt 5 true true) [.bool true, .bool true]) mem = none := by
  cases ht : prog.entryTicked "canon.f" <;> cases hf : prog.framed "canon.f" <;>
    simp only [outcome, execFunc, bothAt, ↓reduceIte, List.append_toArray, List.cons_append, List.nil_append,
      check, fn, types, layouts, argsOk, ht, hf, air_sem] <;> decide +kernel

theorem both_after (prog : Prog) (o : Oracle) :
    outcome (execFunc prog o (bothAt 5 false false) [.bool true, .bool true]) mem = some none := by
  cases ht : prog.entryTicked "canon.f" <;> cases hf : prog.framed "canon.f" <;>
    simp only [outcome, execFunc, bothAt, Bool.false_eq_true, ↓reduceIte, List.append_toArray, List.cons_append,
      List.nil_append, check, fn, types, layouts, argsOk, ht, hf, air_sem] <;> decide +kernel

/-- ... and no equality, for an `x` that is no integer (`zero_not_eq`'s reason). -/
theorem both_not_eq (prog : Prog) (o : Oracle) :
    execFunc prog o (bothAt 5 true true) [.bool true, .bool true] ≠
      execFunc prog o (bothAt 5 false false) [.bool true, .bool true] := by
  intro h
  have hb := both_before prog o
  rw [h, both_after prog o] at hb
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
signed comparison that the static type of `x` selects (`Sem.cmpTy?`). So a drop of `x <= x + y`
needs `x`'s static type unsigned and the `add` at that type. -/
def addArgs : List Value := [.int true 8 127, .int true 8 1]

theorem add_before (prog : Prog) (o : Oracle) :
    outcome (execFunc prog o (addBeforeAt 6) addArgs) mem = some (some .unreachable) := by
  cases ht : prog.entryTicked "canon.f" <;> cases hf : prog.framed "canon.f" <;>
    simp only [outcome, execFunc, addBeforeAt, check, addArgs, fn, types, layouts, argsOk, ht, hf, air_sem] <;>
    decide +kernel

theorem add_after (prog : Prog) (o : Oracle) :
    outcome (execFunc prog o (addAfterAt 6) addArgs) mem = some none := by
  cases ht : prog.entryTicked "canon.f" <;> cases hf : prog.framed "canon.f" <;>
    simp only [outcome, execFunc, addAfterAt, addArgs, fn, types, layouts, argsOk, ht, hf, air_sem] <;> decide +kernel

/-- Dropping `x <= x + y` is not `≼` in `Sem` (so no refinement and no equality either): the
function before fails the check and the function after returns. -/
theorem add_not_ub (prog : Prog) (o : Oracle) :
    ¬ UbM (execFunc prog o (addBeforeAt 6) addArgs) (execFunc prog o (addAfterAt 6) addArgs) :=
  not_ub mem (add_before prog o) (add_after prog o)

/-! ## A duplicate pointer comparison after a call: not `≼` for every oracle

Before the fix of finding 3 (docs/architecture-audit/canon-true-checks.md) the rewrite dropped
both shapes below; the first fail-closed attempt (keep a
pointer comparison as known only up to the next instruction that may change the memory, counted
from its CHECK) still dropped the second. `Raw.dropTrueChecks` now keeps both (`main`). -/

/-- `%4 = cmp_lt(%0, %1)` and its check, a call of `g`, then the same comparison `%10` and its
check. -/
def dupBefore : Func :=
  fn #[3, 3] 3 #[⟨0, 3, .arg 0⟩, ⟨1, 3, .arg 1⟩, ⟨4, 5, .cmp .lt (.inst 0) (.inst 1)⟩, check 5 4,
    ⟨2, 0, .call (.func "g" false) #[]⟩, ⟨10, 5, .cmp .lt (.inst 0) (.inst 1)⟩, check 11 10,
    ⟨9, 1, .ret (.inst 0)⟩]

def dupAfter : Func :=
  fn #[3, 3] 3 #[⟨0, 3, .arg 0⟩, ⟨1, 3, .arg 1⟩, ⟨4, 5, .cmp .lt (.inst 0) (.inst 1)⟩, check 5 4,
    ⟨2, 0, .call (.func "g" false) #[]⟩, ⟨9, 1, .ret (.inst 0)⟩]

/-- `g` is no bound concurrent call: `callValue_call` rewrites a call of it. `(rfl)`: as `bound_<k>` of a
certificate. -/
theorem g_unbound : threadFn? "g" .std = none := (rfl)

/-- An oracle whose every call leaves the first block of `mem` above the second. -/
def swap : Oracle := fun _ _ => do
  set (memAt 16384)
  pure .void

/-- The starts of the two blocks. -/
def dupArgs : List Value := [.ptr ⟨some 0, 0⟩, .ptr ⟨some 1, 0⟩]

theorem dup_before (prog : Prog) :
    outcome (execFunc prog swap dupBefore dupArgs) mem = some (some .unreachable) := by
  cases ht : prog.entryTicked "canon.f" <;> cases hf : prog.framed "canon.f" <;>
    simp only [outcome, execFunc, dupBefore, check, dupArgs, fn, types, layouts, argsOk, ht, hf, g_unbound,
      air_sem] <;>
    decide +kernel

theorem dup_after (prog : Prog) :
    outcome (execFunc prog swap dupAfter dupArgs) mem = some none := by
  cases ht : prog.entryTicked "canon.f" <;> cases hf : prog.framed "canon.f" <;>
    simp only [outcome, execFunc, dupAfter, check, dupArgs, fn, types, layouts, argsOk, ht, hf, g_unbound,
      air_sem] <;>
    decide +kernel

/-- Dropping a duplicate pointer comparison after a call is not `≼` for every oracle: the
function before fails the second check, and the function after returns. -/
theorem dup_not_ub (prog : Prog) :
    ¬ UbM (execFunc prog swap dupBefore dupArgs) (execFunc prog swap dupAfter dupArgs) :=
  not_ub mem (dup_before prog) (dup_after prog)

/-- The call between the first comparison and its check: `%4` compares before the call, `%10`
after it. -/
def orderBefore : Func :=
  fn #[3, 3] 3 #[⟨0, 3, .arg 0⟩, ⟨1, 3, .arg 1⟩, ⟨4, 5, .cmp .lt (.inst 0) (.inst 1)⟩,
    ⟨2, 0, .call (.func "g" false) #[]⟩, check 5 4, ⟨10, 5, .cmp .lt (.inst 0) (.inst 1)⟩,
    check 11 10, ⟨9, 1, .ret (.inst 0)⟩]

def orderAfter : Func :=
  fn #[3, 3] 3 #[⟨0, 3, .arg 0⟩, ⟨1, 3, .arg 1⟩, ⟨4, 5, .cmp .lt (.inst 0) (.inst 1)⟩,
    ⟨2, 0, .call (.func "g" false) #[]⟩, check 5 4, ⟨9, 1, .ret (.inst 0)⟩]

theorem order_before (prog : Prog) :
    outcome (execFunc prog swap orderBefore dupArgs) mem = some (some .unreachable) := by
  cases ht : prog.entryTicked "canon.f" <;> cases hf : prog.framed "canon.f" <;>
    simp only [outcome, execFunc, orderBefore, check, dupArgs, fn, types, layouts, argsOk, ht, hf, g_unbound,
      air_sem] <;>
    decide +kernel

theorem order_after (prog : Prog) :
    outcome (execFunc prog swap orderAfter dupArgs) mem = some none := by
  cases ht : prog.entryTicked "canon.f" <;> cases hf : prog.framed "canon.f" <;>
    simp only [outcome, execFunc, orderAfter, check, dupArgs, fn, types, layouts, argsOk, ht, hf, g_unbound,
      air_sem] <;>
    decide +kernel

/-- Where the checks are does not matter: dropping a duplicate whose comparison runs after the
call is not `≼` either, although both checks come after the call. -/
theorem order_not_ub (prog : Prog) :
    ¬ UbM (execFunc prog swap orderBefore dupArgs) (execFunc prog swap orderAfter dupArgs) :=
  not_ub mem (order_before prog) (order_after prog)

/-! ## What the rewrite still drops: the same memory, or integers

A pointer comparison reads one component of the state: the memory, for the addresses of its
operands' blocks (`Zig.ptrAddr`; a pointer's provenance is its value, bound once in the
environment). The oracle is asked only at a call. Every `sinkPassable` instruction leaves the
memory unchanged where the run goes on (`Sem.evalMem_still`). So two pointer comparisons with
nothing else between them compare on one memory, whatever the oracle. Below: one instance of each
kind of `sinkPassable` instruction that these types allow, and, for the oracle `swap`, the
functions before and after the drop agree on a memory where the check holds and on one where it
fails. A comparison of integers reads no state, so it is dropped past a call too. -/

/-- Two pointer comparisons with `sinkPassable` instructions between them: debug information,
integer arithmetic, bitwise, `min`, `bool` operations, integer casts, another pointer comparison,
pointer formations, and a safety check of another condition. (Literal bodies: the `simp` set of
the proofs below does not reduce `++`.) -/
def passBefore : Func :=
  fn #[3, 3, 2] 3 #[⟨0, 3, .arg 0⟩, ⟨1, 3, .arg 1⟩, ⟨20, 2, .arg 2⟩,
    ⟨4, 5, .cmp .lt (.inst 0) (.inst 1)⟩, check 5 4, ⟨30, 0, .line 7⟩,
    ⟨31, 2, .arith .add .unchecked (.inst 20) (.inst 20)⟩, ⟨32, 2, .arith .sub .wrap (.inst 31) (.inst 20)⟩,
    ⟨33, 2, .arith .mul .unchecked (.inst 20) (.inst 20)⟩, ⟨34, 2, .div .divTrunc (.inst 31) (.inst 20)⟩,
    ⟨35, 2, .bit .and (.inst 31) (.inst 32)⟩, ⟨36, 2, .bit .xor (.inst 31) (.inst 33)⟩,
    ⟨37, 2, .minMax false (.inst 20) (.inst 31)⟩, ⟨38, 5, .not (.inst 4)⟩,
    ⟨39, 5, .boolAnd (.inst 4) (.inst 38)⟩, ⟨40, 4, .intCast false (.inst 20)⟩,
    ⟨41, 2, .trunc (.inst 40)⟩, ⟨42, 5, .cmp .eq (.inst 0) (.inst 1)⟩,
    ⟨43, 3, .ptrAdd false (.inst 0) (.int 4 0)⟩, ⟨44, 3, .ptrAdd true (.inst 43) (.int 4 0)⟩,
    ⟨45, 7, .elemPtr (.inst 0) (.int 4 0)⟩, ⟨46, 5, .cmp .ne (.inst 20) (.int 2 0)⟩,
    check 47 46, ⟨51, 0, .dbg (some "y") (some (.inst 31))⟩,
    ⟨10, 5, .cmp .lt (.inst 0) (.inst 1)⟩, check 11 10, ⟨9, 1, .ret (.inst 0)⟩]

/-- `passBefore` without the second comparison and its check. -/
def passAfter : Func :=
  fn #[3, 3, 2] 3 #[⟨0, 3, .arg 0⟩, ⟨1, 3, .arg 1⟩, ⟨20, 2, .arg 2⟩,
    ⟨4, 5, .cmp .lt (.inst 0) (.inst 1)⟩, check 5 4, ⟨30, 0, .line 7⟩,
    ⟨31, 2, .arith .add .unchecked (.inst 20) (.inst 20)⟩, ⟨32, 2, .arith .sub .wrap (.inst 31) (.inst 20)⟩,
    ⟨33, 2, .arith .mul .unchecked (.inst 20) (.inst 20)⟩, ⟨34, 2, .div .divTrunc (.inst 31) (.inst 20)⟩,
    ⟨35, 2, .bit .and (.inst 31) (.inst 32)⟩, ⟨36, 2, .bit .xor (.inst 31) (.inst 33)⟩,
    ⟨37, 2, .minMax false (.inst 20) (.inst 31)⟩, ⟨38, 5, .not (.inst 4)⟩,
    ⟨39, 5, .boolAnd (.inst 4) (.inst 38)⟩, ⟨40, 4, .intCast false (.inst 20)⟩,
    ⟨41, 2, .trunc (.inst 40)⟩, ⟨42, 5, .cmp .eq (.inst 0) (.inst 1)⟩,
    ⟨43, 3, .ptrAdd false (.inst 0) (.int 4 0)⟩, ⟨44, 3, .ptrAdd true (.inst 43) (.int 4 0)⟩,
    ⟨45, 7, .elemPtr (.inst 0) (.int 4 0)⟩, ⟨46, 5, .cmp .ne (.inst 20) (.int 2 0)⟩,
    check 47 46, ⟨51, 0, .dbg (some "y") (some (.inst 31))⟩, ⟨9, 1, .ret (.inst 0)⟩]

def passArgs : List Value := [.ptr ⟨some 0, 0⟩, .ptr ⟨some 1, 0⟩, .int false 8 1]

/-- The first block above the second: `%0 < %1` is false. -/
def memHigh : Zig.Mem := memAt 16384

/-! The four runs below unfold `Sem` over 25 instructions with `air_sem` (`execBody` and
`execInst` are well-founded recursion, so the kernel cannot evaluate them by `decide`, and the
program `prog` is universal). That takes more than `simp`'s default 100000 steps since the float
family of `Sem` (batch AE, PR #1087: under 100000 before it, at most 140000 after it and after
#1089 and #1101): each family that adds a case to an arm these instructions reach adds steps.
The bound is 400000, about three times the measured need. Every run of this file unfolds the
fixture's `types` and `layouts`: since the vector family (PR #1094) a straight-line step tests
its type (`evalLanes`: `vecTy?`, `vecLane`), and with the table folded that test stays a `match`
that `simp` cannot reduce and `decide` cannot take (the program and oracle are free). -/

set_option maxHeartbeats 3200000 in
theorem pass_before_holds (prog : Prog) :
    outcome (execFunc prog swap passBefore passArgs) mem = some none := by
  cases ht : prog.entryTicked "canon.f" <;> cases hf : prog.framed "canon.f" <;>
    simp (config := { maxSteps := 400000 }) only [outcome, execFunc, passBefore, check, passArgs, fn, types, layouts, argsOk, ht, hf, air_sem] <;>
    decide +kernel

set_option maxHeartbeats 3200000 in
theorem pass_after_holds (prog : Prog) :
    outcome (execFunc prog swap passAfter passArgs) mem = some none := by
  cases ht : prog.entryTicked "canon.f" <;> cases hf : prog.framed "canon.f" <;>
    simp (config := { maxSteps := 400000 }) only [outcome, execFunc, passAfter, check, passArgs, fn, types, layouts, argsOk, ht, hf, air_sem] <;>
    decide +kernel

set_option maxHeartbeats 3200000 in
theorem pass_before_fails (prog : Prog) :
    outcome (execFunc prog swap passBefore passArgs) memHigh = some (some .unreachable) := by
  cases ht : prog.entryTicked "canon.f" <;> cases hf : prog.framed "canon.f" <;>
    simp (config := { maxSteps := 400000 }) only [outcome, execFunc, passBefore, check, passArgs, fn, types, layouts, argsOk, memHigh, ht, hf, air_sem] <;>
    decide +kernel

set_option maxHeartbeats 3200000 in
theorem pass_after_fails (prog : Prog) :
    outcome (execFunc prog swap passAfter passArgs) memHigh = some (some .unreachable) := by
  cases ht : prog.entryTicked "canon.f" <;> cases hf : prog.framed "canon.f" <;>
    simp (config := { maxSteps := 400000 }) only [outcome, execFunc, passAfter, check, passArgs, fn, types, layouts, argsOk, memHigh, ht, hf, air_sem] <;>
    decide +kernel

/-- Where `%0 < %1` holds, both return. -/
theorem pass_holds (prog : Prog) :
    outcome (execFunc prog swap passBefore passArgs) mem = some none ∧
      outcome (execFunc prog swap passAfter passArgs) mem = some none :=
  ⟨pass_before_holds prog, pass_after_holds prog⟩

/-- Where it fails, both fail the first check. -/
theorem pass_fails (prog : Prog) :
    outcome (execFunc prog swap passBefore passArgs) memHigh = some (some .unreachable) ∧
      outcome (execFunc prog swap passAfter passArgs) memHigh = some (some .unreachable) :=
  ⟨pass_before_fails prog, pass_after_fails prog⟩

/-- `x < y` of two `u8`s, a call of `g`, the same comparison and its check again. -/
def intBefore : Func :=
  fn #[2, 2] 2 #[⟨0, 2, .arg 0⟩, ⟨1, 2, .arg 1⟩, ⟨4, 5, .cmp .lt (.inst 0) (.inst 1)⟩, check 5 4,
    ⟨2, 0, .call (.func "g" false) #[]⟩, ⟨10, 5, .cmp .lt (.inst 0) (.inst 1)⟩, check 11 10,
    ⟨9, 1, .ret (.inst 0)⟩]

def intAfter : Func :=
  fn #[2, 2] 2 #[⟨0, 2, .arg 0⟩, ⟨1, 2, .arg 1⟩, ⟨4, 5, .cmp .lt (.inst 0) (.inst 1)⟩, check 5 4,
    ⟨2, 0, .call (.func "g" false) #[]⟩, ⟨9, 1, .ret (.inst 0)⟩]

-- Sixteen runs in one tactic: four claims, each under both tick and both frame policies.
set_option maxHeartbeats 400000 in
/-- `1 < 2` and `2 < 1`. -/
theorem int_agree (prog : Prog) :
    outcome (execFunc prog swap intBefore [.int false 8 1, .int false 8 2]) mem = some none ∧
      outcome (execFunc prog swap intAfter [.int false 8 1, .int false 8 2]) mem = some none ∧
      outcome (execFunc prog swap intBefore [.int false 8 2, .int false 8 1]) mem =
        some (some .unreachable) ∧
      outcome (execFunc prog swap intAfter [.int false 8 2, .int false 8 1]) mem =
        some (some .unreachable) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> cases ht : prog.entryTicked "canon.f" <;> cases hf : prog.framed "canon.f" <;>
    simp only [outcome, execFunc, intBefore, intAfter, check, fn, types, layouts, argsOk, ht, hf, g_unbound,
      air_sem] <;>
    decide +kernel

/-! ## The native binding -/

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

/-- `zeroBeforeAt 2` as raw AIR. -/
def rawZero : RawFunc :=
  rawFn #[2] 2 #[{ inst 0 "arg" 2 with param := some 0 }, inst 4 "cmp_lte" 5 #[.int 2 0, .inst 0],
    rawCheck 5 4, inst 9 "ret" 1 #[.inst 0]]

/-- `bothAt 2 true true` as raw AIR. -/
def rawBoth : RawFunc :=
  rawFn #[2, 2] 2 #[{ inst 0 "arg" 2 with param := some 0 }, { inst 1 "arg" 2 with param := some 1 },
    inst 4 "cmp_lte" 5 #[.int 2 0, .inst 0], rawCheck 5 4, inst 10 "cmp_eq" 5 #[.inst 0, .inst 1],
    rawCheck 11 10, inst 20 "cmp_eq" 5 #[.inst 0, .inst 1], rawCheck 21 20, inst 9 "ret" 1 #[.inst 0]]

/-- `addBeforeAt t` as raw AIR. -/
def rawAddAt (t : TyId) : RawFunc :=
  rawFn #[t, t] 2 #[{ inst 0 "arg" t with param := some 0 }, { inst 1 "arg" t with param := some 1 },
    inst 2 "add" 2 #[.inst 0, .inst 1], inst 4 "cmp_lte" 5 #[.inst 0, .inst 2], rawCheck 5 4,
    inst 9 "ret" 1 #[.inst 2]]

def rawCall (id : InstId) : RawInst := { inst id "call" 0 with callee := some (.func "g" false) }

/-- Two arguments of the type `t`, `%4 = cmp_lt(%0, %1)`, `early` then `%4`'s check, `between`,
the same comparison `%10` and its check. -/
def rawDupWith (t : TyId) (between : Array RawInst) (early : Array RawInst := #[]) : RawFunc :=
  rawFn #[t, t] t (#[{ inst 0 "arg" t with param := some 0 }, { inst 1 "arg" t with param := some 1 },
    inst 4 "cmp_lt" 5 #[.inst 0, .inst 1]] ++ early ++ #[rawCheck 5 4] ++ between ++
    #[inst 10 "cmp_lt" 5 #[.inst 0, .inst 1], rawCheck 11 10, inst 9 "ret" 1 #[.inst 0]])

/-- A `u8` argument, `%4 = cmp_lt(%0, 3)`, `early` then `%4`'s check, `between`, the same
comparison `%10` and its check: a duplicate comparison with an integer constant. -/
def rawConstWith (between : Array RawInst) (early : Array RawInst := #[]) : RawFunc :=
  rawFn #[2] 2 (#[{ inst 0 "arg" 2 with param := some 0 }, inst 4 "cmp_lt" 5 #[.inst 0, .int 2 3]] ++
    early ++ #[rawCheck 5 4] ++ between ++
    #[inst 10 "cmp_lt" 5 #[.inst 0, .int 2 3], rawCheck 11 10, inst 9 "ret" 1 #[.inst 0]])

/-- `dupBefore` as raw AIR. -/
def rawDup : RawFunc := rawDupWith 3 #[rawCall 2]

/-- `orderBefore` as raw AIR. -/
def rawOrder : RawFunc := rawDupWith 3 #[] #[rawCall 2]

/-- `intBefore` as raw AIR. -/
def rawInt : RawFunc := rawDupWith 2 #[rawCall 2]

/-- `passBefore` as raw AIR. -/
def rawPass : RawFunc :=
  rawFn #[3, 3, 2] 3 (#[{ inst 0 "arg" 3 with param := some 0 }, { inst 1 "arg" 3 with param := some 1 },
    { inst 20 "arg" 2 with param := some 2 }, inst 4 "cmp_lt" 5 #[.inst 0, .inst 1], rawCheck 5 4,
    { inst 30 "dbg_stmt" 0 with line := some 7 },
    inst 31 "add" 2 #[.inst 20, .inst 20], inst 32 "sub_wrap" 2 #[.inst 31, .inst 20],
    inst 33 "mul" 2 #[.inst 20, .inst 20], inst 34 "div_trunc" 2 #[.inst 31, .inst 20],
    inst 35 "bit_and" 2 #[.inst 31, .inst 32], inst 36 "xor" 2 #[.inst 31, .inst 33],
    inst 37 "min" 2 #[.inst 20, .inst 31], inst 38 "not" 5 #[.inst 4],
    inst 39 "bool_and" 5 #[.inst 4, .inst 38], inst 40 "intcast" 4 #[.inst 20],
    inst 41 "trunc" 2 #[.inst 40], inst 42 "cmp_eq" 5 #[.inst 0, .inst 1],
    inst 43 "ptr_add" 3 #[.inst 0, .int 4 0], inst 44 "ptr_sub" 3 #[.inst 43, .int 4 0],
    inst 45 "ptr_elem_ptr" 7 #[.inst 0, .int 4 0], inst 46 "cmp_neq" 5 #[.inst 20, .int 2 0],
    rawCheck 47 46, { inst 51 "dbg_var_val" 0 #[.inst 31] with name := some "y" },
    inst 10 "cmp_lt" 5 #[.inst 0, .inst 1], rawCheck 11 10, inst 9 "ret" 1 #[.inst 0]])

/-- A block with `body` that its last instruction leaves. -/
def rawBlock (id : InstId) (body : Array RawInst) (tag := "block") : RawInst :=
  { inst id tag 0 with body := body.push { inst (id + 1) "br" 1 #[.void] with target := some id } }

/-- A loop with `body`, repeated. -/
def rawLoop (id : InstId) (body : Array RawInst) : RawInst :=
  { inst id "loop" 1 with body := body.push { inst (id + 1) "repeat" 1 with target := some id } }

/-- Instructions that are not `sinkPassable` between the two pointer comparisons: each may change
the memory, holds a body that may (a block), or (`slice_len`) is a value-only tag outside the
allow-list `Raw.sinkPassTags`. Loops are in `otherBodies`. -/
def notPassable : List (String × RawInst) := [
  ("a call", rawCall 30), ("a load", inst 30 "load" 2 #[.inst 0]),
  ("a store", inst 30 "store" 0 #[.inst 0, .int 2 7]), ("an alloc", inst 30 "alloc" 7),
  ("a pointer bitcast", inst 30 "bitcast" 3 #[.inst 0]), ("an empty block", rawBlock 30 #[]),
  ("an inline block with a call", rawBlock 30 #[rawCall 32] "dbg_inline_block"),
  ("a slice_len", inst 30 "slice_len" 4 #[.inst 0])]

/-- Pointer duplicates whose comparisons are not in one body: the first outside a block or loop
that holds the second, and a loop whose first check (`%11`) compares at the start of an iteration
and whose second (`%5`) after a call in the same iteration, which the next iteration's `%11`
follows. -/
def otherBodies : List (String × RawFunc) :=
  let args := #[{ inst 0 "arg" 3 with param := some 0 }, { inst 1 "arg" 3 with param := some 1 }]
  let first := #[inst 4 "cmp_lt" 5 #[.inst 0, .inst 1], rawCheck 5 4]
  let second := #[inst 10 "cmp_lt" 5 #[.inst 0, .inst 1], rawCheck 11 10]
  let ret := #[inst 9 "ret" 1 #[.inst 0]]
  [("in a nested block", rawFn #[3, 3] 3 (args ++ first ++ #[rawBlock 30 second] ++ ret)),
   ("in a loop body", rawFn #[3, 3] 3 (args ++ first ++ #[rawLoop 30 second] ++ ret)),
   ("across a loop iteration", rawFn #[3, 3] 3 (args ++ #[rawLoop 30 (second ++ #[rawCall 2] ++ first)])),
   ("in one loop iteration past a call",
     rawFn #[3, 3] 3 (args ++ #[rawLoop 30 (first ++ #[rawCall 2] ++ second)]))]

/-- Still instructions (`DupCheck.stillOp`, debug information, a safety check) between two
integer comparisons, among them `slice_len`, which 0.15.2 puts between the two checks of
`s[a..b]`. -/
def stillBetween : List (String × Array RawInst) := [
  ("a slice_len", #[inst 30 "slice_len" 4 #[.inst 0]]),
  ("a slice_ptr", #[inst 30 "slice_ptr" 3 #[.inst 0]]),
  ("an array_elem_val", #[inst 30 "array_elem_val" 2 #[.inst 0, .int 4 0]]),
  ("a shift", #[inst 30 "shl" 2 #[.inst 0, .int 2 1]]),
  ("debug information", #[{ inst 30 "dbg_stmt" 0 with line := some 7 }]),
  ("a check of another condition", #[inst 30 "cmp_eq" 5 #[.inst 0, .inst 1], rawCheck 31 30])]

/-- The repetition `%10` before the first comparison's check. -/
def rawUnchecked : RawFunc :=
  rawFn #[2, 2] 2 #[{ inst 0 "arg" 2 with param := some 0 }, { inst 1 "arg" 2 with param := some 1 },
    inst 4 "cmp_lt" 5 #[.inst 0, .inst 1], inst 10 "cmp_lt" 5 #[.inst 0, .inst 1], rawCheck 5 4,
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
  -- Checks of both kinds in one function (`both_le`): neither theorem's binding alone, their
  -- composition in `⊑`.
  let (pre, post) ← IO.ofExcept (decoded Raw.dropTrueChecks rawBoth)
  expect "0 <= x and a duplicate are the kernel-checked instance" true
    (same pre (bothAt 2 true true) && same post (bothAt 2 false false))
  expect "0 <= x and a duplicate not bound to 0 <= x alone" false (CanonCertificate.zeroLeBound pre post)
  expect "0 <= x and a duplicate not bound to = (both_not_eq)" false (CanonCertificate.dupBound pre post)
  expect "0 <= x and a duplicate bound to ⊑" true (CanonCertificate.trueChecksBound pre post)
  expect "the certificate's relation of the two is ⊑" true
    (CanonCertificate.boundRel pre post matches some .le)
  expect "0 <= x and a duplicate in the other direction rejected" false
    (CanonCertificate.trueChecksBound post pre)
  expect "0 <= x and a duplicate with a changed operand rejected" false
    (CanonCertificate.trueChecksBound pre
      { post with body := post.body.modify 4 fun i => { i with op := .ret (.inst 1) } })
  expect "0 <= x and the only check of a comparison rejected" false
    (CanonCertificate.trueChecksBound (bothAt 2 true false)
      (fn #[2, 2] 2 #[⟨0, 2, .arg 0⟩, ⟨1, 2, .arg 1⟩, ⟨9, 1, .ret (.inst 0)⟩]))
  -- `x == y` on pointers, repeated past a call (`dup_not_ub`), beside a `0 <= z`.
  let bothPtr (keep : Bool) : Func :=
    let drop (is : Array Inst) := if keep then is else #[]
    fn #[3, 3, 2] 3 (#[⟨0, 3, .arg 0⟩, ⟨1, 3, .arg 1⟩, ⟨2, 2, .arg 2⟩] ++
      drop #[⟨4, 5, .cmp .le (.int 2 0) (.inst 2)⟩, check 5 4] ++
      #[⟨10, 5, .cmp .eq (.inst 0) (.inst 1)⟩, check 11 10, ⟨30, 0, .call (.func "g" false) #[]⟩] ++
      drop #[⟨20, 5, .cmp .eq (.inst 0) (.inst 1)⟩, check 21 20] ++ #[⟨9, 1, .ret (.inst 0)⟩])
  expect "0 <= x and a pointer duplicate past a call not bound" false
    (CanonCertificate.bound (bothPtr true) (bothPtr false))
  -- `Raw.dropTrueChecks` makes drops that the theorem does not cover (`add_not_ub`, a
  -- duplicate); the binding rejects them.
  let (pre, post) ← IO.ofExcept (decoded Raw.dropTrueChecks (rawAddAt 2))
  expect "x <= x + y dropped by the rewrite (the counterexample's function, at u8)" true
    (same pre (addBeforeAt 2) && same post (addAfterAt 2))
  expect "x <= x + y not bound to 0 <= x" false (CanonCertificate.zeroLeBound pre post)
  -- `x` unsigned at the `add`'s type: `x <= x + y` is `true` after the `add`
  -- (`DupCheck.evalMem_addLe`), bound to `=` (`DupCheck.execFunc_dupTyped`).
  expect "x <= x + y at u8 bound" true (CanonCertificate.dupBound pre post)
  expect "x <= x + y in the other direction rejected" false (CanonCertificate.dupBound post pre)
  expect "x <= x + y with a changed operand rejected" false (CanonCertificate.dupBound pre
    { post with body := post.body.modify 3 fun i => { i with op := .ret (.inst 0) } })
  -- `x` signed (`add_not_ub`'s function: the rewrite reads only the `add`'s type and drops it):
  -- the comparison is signed at `x`'s static type, so the binding rejects the drop.
  let (pre, post) ← IO.ofExcept (decoded Raw.dropTrueChecks (rawAddAt 6))
  expect "x <= x + y with x signed dropped by the rewrite (add_not_ub's function)" true
    (same pre (addBeforeAt 6) && same post (addAfterAt 6))
  expect "x <= x + y with x signed rejected" false (CanonCertificate.bound pre post)
  -- A pointer duplicate stays unless both comparisons ran on one memory (`dup_not_ub`,
  -- `order_not_ub`).
  let kept (label : String) (raw : Raw.RawFunc) : IO Unit :=
    expect s!"duplicate pointer comparison {label} kept" true (Raw.dropTrueChecks raw == raw)
  kept "after a call (dup_not_ub's function)" rawDup
  kept "compared before a call and checked after it (order_not_ub's function)" rawOrder
  for (label, i) in notPassable do
    kept s!"past {label}" (rawDupWith 3 #[i])
    kept s!"compared before {label} and checked after it" (rawDupWith 3 #[] #[i])
  for (label, f) in otherBodies do
    kept label f
  let (pre, post) ← IO.ofExcept (decoded Raw.dropTrueChecks rawPass)
  expect "duplicate pointer comparison past sinkPassable instructions dropped (pass_holds, pass_fails)"
    true (same pre passBefore && same post passAfter)
  expect "duplicate pointer comparison rejected" false (CanonCertificate.zeroLeBound pre post)
  let (pre, post) ← IO.ofExcept (decoded Raw.dropTrueChecks rawInt)
  expect "duplicate integer comparison past a call dropped (int_agree)" true
    (same pre intBefore && same post intAfter)
  expect "duplicate integer comparison rejected" false (CanonCertificate.zeroLeBound pre post)
  -- A duplicate of two instructions' values whose static types are no pointers reads no memory
  -- (`DupCheck.ptrOperand_noPtr`): it is bound to `=` past any instruction that binds neither it
  -- nor an operand (`DupCheck.execFunc_dupTyped`), here past a call.
  expect "duplicate integer comparison past a call bound to =" true
    (CanonCertificate.dupBound pre post)
  let (pre, post) ← IO.ofExcept (decoded Raw.dropTrueChecks rawPass)
  expect "duplicate pointer comparison past sinkPassable instructions bound to =" true
    (CanonCertificate.dupBound pre post)
  expect "the certificate's bound takes the duplicate off the trusted line" true
    (CanonCertificate.bound pre post)
  expect "duplicate bound in the other direction rejected" false (CanonCertificate.dupBound post pre)
  expect "duplicate with changed function metadata rejected" false
    (CanonCertificate.dupBound pre { post with ret := 2 })
  for (label, is) in stillBetween do
    let (pre, post) ← IO.ofExcept (decoded Raw.dropTrueChecks (rawDupWith 2 is))
    expect s!"duplicate integer comparison past {label} bound to =" true
      (CanonCertificate.dupBound pre post)
  -- Past an instruction that may change the memory: bound where the operands' static types are
  -- no pointers (`DupCheck.noPtr`).
  for (label, i) in notPassable do
    let (pre, post) ← IO.ofExcept (decoded Raw.dropTrueChecks (rawDupWith 2 #[i]))
    expect s!"duplicate integer comparison past {label} bound to =" true
      (CanonCertificate.dupBound pre post)
    let (pre, post) ← IO.ofExcept (decoded Raw.dropTrueChecks (rawDupWith 2 #[] #[i]))
    expect s!"duplicate integer comparison, compared before {label} and checked after it, bound to ="
      true (CanonCertificate.dupBound pre post)
  -- A pointer duplicate past a call (`dup_not_ub`, `order_not_ub`) stays unbound, as does an
  -- integer duplicate where an operand's ID is bound again at a pointer type (the type table's
  -- check, `execFunc_dupTyped`'s first obligation, fails).
  let twoDup (t : TyId) (between : Array Inst) (dup : Bool) (extra : Array Inst := #[]) : Func :=
    fn #[t, t] t (#[⟨0, t, .arg 0⟩, ⟨1, t, .arg 1⟩, ⟨4, 5, .cmp .lt (.inst 0) (.inst 1)⟩,
      check 5 4] ++ between ++
      (if dup then #[⟨10, 5, .cmp .lt (.inst 0) (.inst 1)⟩, check 11 10] else #[]) ++ extra ++
      #[⟨9, 1, .ret (.inst 0)⟩])
  let callAt2 : Inst := ⟨30, 2, .call (.func "g" false) #[]⟩
  expect "duplicate integer comparison past a call bound to = (by hand)" true
    (CanonCertificate.dupBound (twoDup 2 #[callAt2] true) (twoDup 2 #[callAt2] false))
  expect "duplicate pointer comparison past a call not bound" false
    (CanonCertificate.dupBound (twoDup 3 #[callAt2] true) (twoDup 3 #[callAt2] false))
  expect "duplicate pointer comparison compared before a call and checked after it not bound" false
    (CanonCertificate.dupBound
      (fn #[3, 3] 3 #[⟨0, 3, .arg 0⟩, ⟨1, 3, .arg 1⟩, ⟨4, 5, .cmp .lt (.inst 0) (.inst 1)⟩,
        callAt2, check 5 4, ⟨10, 5, .cmp .lt (.inst 0) (.inst 1)⟩, check 11 10,
        ⟨9, 1, .ret (.inst 0)⟩])
      (fn #[3, 3] 3 #[⟨0, 3, .arg 0⟩, ⟨1, 3, .arg 1⟩, ⟨4, 5, .cmp .lt (.inst 0) (.inst 1)⟩,
        callAt2, check 5 4, ⟨9, 1, .ret (.inst 0)⟩]))
  let rebind : Array Inst := #[⟨40, 0, .block #[⟨0, 3, .arg 0⟩, ⟨41, 1, .br 40 .void⟩]⟩]
  expect "duplicate integer comparison past a call with an operand's ID also at a pointer type not bound"
    false (CanonCertificate.dupBound (twoDup 2 #[callAt2] true rebind)
      (twoDup 2 #[callAt2] false rebind))
  expect "duplicate single-item pointer comparison past a call not bound" false
    (CanonCertificate.dupBound (twoDup 7 #[callAt2] true) (twoDup 7 #[callAt2] false))
  -- One operand that is no pointer suffices: the pointer arm reads both with `ptrOperand`.
  let mixed (dup : Bool) : Func :=
    fn #[3, 2] 3 (#[⟨0, 3, .arg 0⟩, ⟨1, 2, .arg 1⟩, ⟨4, 5, .cmp .lt (.inst 0) (.inst 1)⟩,
      check 5 4, callAt2] ++
      (if dup then #[⟨10, 5, .cmp .lt (.inst 0) (.inst 1)⟩, check 11 10] else #[]) ++
      #[⟨9, 1, .ret (.inst 0)⟩])
  expect "duplicate comparison of a pointer with an integer past a call bound to =" true
    (CanonCertificate.dupBound (mixed true) (mixed false))
  -- Where the type table's check fails, a duplicate with an integer constant is still bound
  -- (`DupCheck.execFunc_dup`, no typing obligation).
  let constRebind (dup : Bool) : Func :=
    fn #[2] 2 (#[⟨0, 2, .arg 0⟩, ⟨4, 5, .cmp .lt (.inst 0) (.int 2 3)⟩, check 5 4, callAt2] ++
      (if dup then #[⟨10, 5, .cmp .lt (.inst 0) (.int 2 3)⟩, check 11 10] else #[]) ++
      rebind ++ #[⟨9, 1, .ret (.inst 0)⟩])
  expect "duplicate comparison with a constant past a call bound where an ID has two types" true
    (CanonCertificate.dupBound (constRebind true) (constRebind false))
  -- A repetition at another type is no repetition: at a vector type a comparison is lane-wise
  -- (`evalLanes`), so `cmp_lt a b : @Vector(2,bool)` (type 8) is stuck in `Sem` where the same
  -- comparison at `bool` has a value. Dropping it past a call would turn stuck into a value, on
  -- the typed path (two instructions, `execFunc_dupTyped`) and on the constant one (`execFunc_dup`).
  let atTy (b : Val) (rt : TyId) (dup : Bool) : Func :=
    let f := fn #[2, 2] 2 (#[⟨0, 2, .arg 0⟩, ⟨1, 2, .arg 1⟩, ⟨4, 5, .cmp .lt (.inst 0) b⟩,
      check 5 4, callAt2] ++ (if dup then #[⟨10, rt, .cmp .lt (.inst 0) b⟩, check 11 10] else #[]) ++
      #[⟨9, 1, .ret (.inst 0)⟩])
    { f with types := types.push (.vector 2 5),
             layouts := layouts.push { size := some 1, align := some 1 } }
  for (label, b) in [("of two integers", Val.inst 1), ("with a constant", .int 2 3)] do
    expect s!"comparison {label} repeated at a vector type past a call not bound" false
      (CanonCertificate.dupBound (atTy b 8 true) (atTy b 8 false))
    expect s!"comparison {label} repeated at its own type past a call bound (control)" true
      (CanonCertificate.dupBound (atTy b 5 true) (atTy b 5 false))
  -- A comparison with an integer constant reads no memory (`DupCheck.evalMem_cmp_lifted`): its
  -- duplicate is bound to `=` past every instruction that binds neither it nor an operand
  -- (`layout.writeTable`'s `i < 3` past a store, `slices.sentinelArr`'s `i <= 3` past a load).
  for (label, i) in notPassable do
    let (pre, post) ← IO.ofExcept (decoded Raw.dropTrueChecks (rawConstWith #[i]))
    expect s!"duplicate comparison with a constant past {label} bound to =" true
      (CanonCertificate.dupBound pre post)
    let (pre, post) ← IO.ofExcept (decoded Raw.dropTrueChecks (rawConstWith #[] #[i]))
    expect s!"duplicate comparison with a constant, compared before {label} and checked after it, bound to ="
      true (CanonCertificate.dupBound pre post)
  -- An instruction between that changes the compared value (it binds the operand again) keeps
  -- the duplicate unbound.
  let cmpC (id : InstId) : Inst := ⟨id, 5, .cmp .lt (.inst 0) (.int 2 3)⟩
  let callAt (id : InstId) : Inst := ⟨id, 2, .call (.func "g" false) #[]⟩
  let constDup (between : Array Inst) (dup : Bool) : Func :=
    fn #[2] 2 (#[⟨0, 2, .arg 0⟩, cmpC 4, check 5 4] ++ between ++
      (if dup then #[cmpC 10, check 11 10] else #[]) ++ #[⟨9, 1, .ret (.inst 0)⟩])
  expect "duplicate comparison with a constant past a call bound to =" true
    (CanonCertificate.dupBound (constDup #[callAt 30] true) (constDup #[callAt 30] false))
  expect "duplicate comparison with a constant past a call that binds its operand again not bound"
    false (CanonCertificate.dupBound (constDup #[callAt 0] true) (constDup #[callAt 0] false))
  expect "duplicate comparison with a constant past a call that binds the comparison again not bound"
    false (CanonCertificate.dupBound (constDup #[callAt 4] true) (constDup #[callAt 4] false))
  -- The first comparison's check must come before the repetition.
  let (pre, post) ← IO.ofExcept (decoded Raw.dropTrueChecks rawUnchecked)
  expect "duplicate before the first check not bound to =" false (CanonCertificate.dupBound pre post)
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
