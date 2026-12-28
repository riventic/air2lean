import ZigLean.Sep.Fsym.Auto
import ZigLean.Mem.Width

/-!
# `fsym`: planning order and terms equal up to arithmetic (`docs/proof-automation.md` §Planner)

The cases come from the generated `std.mem.Allocator` wrappers (`tests/roadmap/alloc-fba`,
`realloc` and `allocSentinel`) and the error-union tests (`tests/roadmap/try-pointers`):

* **planning order**: a grant whose bytes were written after the allocation (`@memset` of the
  fresh bytes, the moved prefix) still has the allocation's token `I.tok p bs.size …`. The
  postcondition's grant `I.granted p 0 φ ?bs'` with a size fact takes its bytes from the region
  (the region planner, `carve`); the token matches after that, its size up to arithmetic;
* **atoms equal up to arithmetic**: a region's bytes `replicate x.toNat …` against
  `replicate (n + 1) …` with the fact `x.toNat = n + 1` (argument by argument, `proveEq`);
* **hypotheses equal up to arithmetic** (`assumptionEq`): a rule's side condition
  `I.fits x.toNat 0` by `I.fits (n + 1) 0`;
* **hypotheses equal up to unfolding**: a side condition about a structure value's field
  (`{ names := … }.names.contains e = true`) by a hypothesis that unfolds to it;
* **a rule's binder** (`ptrProject p (·.elem size ?i)`) unifies only by well-typed assignments:
  a 64-bit index is not matched to a 32-bit one (ledger unify-binder-ill-typed).
-/

namespace SepAuto.Unify

open Zig Zig.FAssn

/-- A grant after its bytes were written: the token still has the allocation's size. -/
theorem granted_after_write (I : FAllocInv) (p : Ptr) (A S : Nat) (K : BlockKind) (q φ : Frac)
    (bs : Array Byte) (n : Nat) (x : BitVec 64) (b : BlockId) (hb : p.block = some b)
    (hbs : bs.size = n) (hx : x.toNat = n) :
    EUpd (up (regionIn p A S K (2 ^ 0) (Array.replicate x.toNat .undef)) ⋆ (I.tok p bs.size 0 A S K q φ ⋆
        (bshare b q (p.off.toNat + bs.size) I.tag ⋆ bclaim b p.off.toNat (p.off.toNat + bs.size) I.tag)))
      (FAssn.ex fun bs' => ⟪bs'.size = n⟫ ⋆ I.granted p 0 φ bs') := by
  fsym_entail

set_option linter.unusedVariables false in
/-- Rejected: the written bytes are longer than the grant. -/
example (I : FAllocInv) (p : Ptr) (A S : Nat) (K : BlockKind) (q φ : Frac) (bs : Array Byte) (n : Nat)
    (x : BitVec 64) (b : BlockId) (hb : p.block = some b) (hbs : bs.size = n)
    (hx : x.toNat = n + 1) : True := by
  fail_if_success
    have : EUpd (up (regionIn p A S K (2 ^ 0) (Array.replicate x.toNat .undef)) ⋆ (I.tok p bs.size 0 A S K q φ ⋆
        (bshare b q (p.off.toNat + bs.size) I.tag ⋆ bclaim b p.off.toNat (p.off.toNat + bs.size) I.tag)))
      (FAssn.ex fun bs' => ⟪bs'.size = n⟫ ⋆ I.granted p 0 φ bs') := by
      fsym_entail
  trivial

set_option linter.unusedVariables false in
/-- A sentinel stored after `n` undefined bytes of a grant of `x = n + 1` bytes. -/
theorem region_upto_arith (p : Ptr) (A S : Nat) (K : BlockKind) (n x : BitVec 64) (b : BlockId)
    (hb : p.block = some b) (hx : x.toNat = n.toNat + 1) :
    EUpd (up (regionIn p A S K 1 (writeBytes (Array.replicate x.toNat .undef) (1 * (n.toNat : Int)).toNat
        (Enc.encode 7#8))))
      (up (regionIn p A S K 1 (writeBytes (Array.replicate (n.toNat + 1) .undef) n.toNat
        (Enc.encode (7 : BitVec 8))))) := by
  fsym_entail

set_option linter.unusedVariables false in
/-- Rejected: one byte more. -/
example (p : Ptr) (A S : Nat) (K : BlockKind) (n x : BitVec 64) (b : BlockId) (hb : p.block = some b)
    (hx : x.toNat = n.toNat + 2) : True := by
  fail_if_success
    have : EUpd (up (regionIn p A S K 1 (writeBytes (Array.replicate x.toNat .undef) n.toNat (Enc.encode 7#8))))
        (up (regionIn p A S K 1 (writeBytes (Array.replicate (n.toNat + 1) .undef) n.toNat
          (Enc.encode (7 : BitVec 8))))) := by
      fsym_entail
  trivial

/-- A rule's side condition by a hypothesis whose arguments are equal by arithmetic. -/
theorem side_upto_arith (I : FAllocInv) (op : BitVec 64 → MemM Unit) (n x : BitVec 64)
    (hA : ∀ len : BitVec 64, I.fits len.toNat 0 → FTotalTriple emp (op len) (fun _ => emp))
    (hfit : I.fits (n.toNat + 1) 0) (hx : x.toNat = n.toNat + 1) :
    FTotalTriple emp (op x) (fun _ => emp) := by
  fsym [hA]

set_option linter.unusedVariables false in
/-- Rejected: the hypothesis is about another size. -/
example (I : FAllocInv) (op : BitVec 64 → MemM Unit) (n x : BitVec 64)
    (hA : ∀ len : BitVec 64, I.fits len.toNat 0 → FTotalTriple emp (op len) (fun _ => emp))
    (hfit : I.fits (n.toNat + 2) 0) (hx : x.toNat = n.toNat + 1) : True := by
  fail_if_success
    have : FTotalTriple emp (op x) (fun _ => emp) := by fsym [hA]
  trivial

/-- A declared error domain (as the translator's `ErrorDomain`). -/
structure Dom where
  names : Array String

abbrev dom : Dom := ⟨#["Bad", "Other"]⟩

/-- A side condition about a field of a structure value by a hypothesis that unfolds to it. -/
theorem side_upto_unfold (g : String → MemM Unit) (e : String)
    (hR : ∀ e, ({ names := #["Bad", "Other"] } : Dom).names.contains e = true →
      FTotalTriple emp (g e) (fun _ => emp))
    (hd : Option.all dom.names.contains (some e) = true) :
    FTotalTriple emp (g e) (fun _ => emp) := by
  fsym [hR]

set_option linter.unusedVariables false in
/-- Rejected: the hypothesis is about another name. -/
example (g : String → MemM Unit) (e e' : String)
    (hR : ∀ e, ({ names := #["Bad", "Other"] } : Dom).names.contains e = true →
      FTotalTriple emp (g e) (fun _ => emp))
    (hd : Option.all dom.names.contains (some e') = true) : True := by
  fail_if_success
    have : FTotalTriple emp (g e) (fun _ => emp) := by fsym [hR]
  trivial

/-- A caller's test of a record that reads one part of it. -/
def three (r : BitVec 64 × String) : Bool := r.1 == 3

/-- The test `three` after `k` calls. -/
def after : Nat → BitVec 64 × String → Bool
  | 0, r => three r
  | k + 1, r => after k r

/-- One test of the caller's at two records that agree only by unfolding it: the normal form unfolds it in the goal
and in the hypothesis (`assumptionEq` does not compare two such applications). -/
theorem side_same_test (Q : Bool → Prop) (g : BitVec 64 × String → MemM Unit) (n : BitVec 64) (a b : String)
    (hR : ∀ r, Q (three r) → FTotalTriple emp (g r) (fun _ => emp)) (h : Q (three (n, a))) :
    FTotalTriple emp (g (n, b)) (fun _ => emp) := by
  fsym [hR]

/-- A hypothesis that is the side condition after 400 unfoldings (the limit of `assumptionEq` on its unification does
not count them). -/
theorem side_long_unfold (Q : Bool → Prop) (g : BitVec 64 × String → MemM Unit) (r : BitVec 64 × String)
    (hR : ∀ r, Q (three r) → FTotalTriple emp (g r) (fun _ => emp)) (h : Q (after 400 r)) :
    FTotalTriple emp (g r) (fun _ => emp) := by
  fsym [hR]

set_option linter.unusedVariables false in
/-- Rejected: the test reads the part that differs. -/
example (Q : Bool → Prop) (g : BitVec 64 × String → MemM Unit) (n m : BitVec 64) (a : String)
    (hR : ∀ r, Q (three r) → FTotalTriple emp (g r) (fun _ => emp)) (h : Q (three (m, a))) : True := by
  fail_if_success
    have : FTotalTriple emp (g (n, a)) (fun _ => emp) := by fsym [hR]
  trivial

/-- A generated non-exhaustive enum (as the translator's `mem_Alignment`): its bits and a named
literal per tag, a plain (not reducible) definition. -/
structure Align where
  bits : BitVec 6

def Align.«1» : Align := ⟨(0 : BitVec 6)⟩

/-- A value of the type through a definition that is not a literal. -/
def Align.ofLog2 (k : BitVec 6) : Align := ⟨k⟩

/-- A command of a constant head whose body does not give the rules' postcondition. -/
def allocAt (_ : Align) : MemM Unit := pure ()

/-- **A rule at a named literal for a call at the same value in constructor form** (Zig 0.14.1
computes `Alignment.fromByteUnits(1)` at run time, `{ bits := 0#6 }`; ledger
`enum-literal-unify`). -/
theorem literal_rule_ctor_call (R : Prop) (hA : FTotalTriple emp (allocAt Align.«1») (fun _ => ⟪R⟫)) :
    FTotalTriple emp (allocAt { bits := 0#6 }) (fun _ => ⟪R⟫) := by
  fsym [hA]

/-- And back: a rule in constructor form for a call at the literal. -/
theorem ctor_rule_literal_call (R : Prop) (hA : FTotalTriple emp (allocAt ⟨0#6⟩) (fun _ => ⟪R⟫)) :
    FTotalTriple emp (allocAt Align.«1») (fun _ => ⟪R⟫) := by
  fsym [hA]

/-- A value through another definition: compared by its type, not by its name. -/
theorem literal_rule_defined_call (R : Prop) (hA : FTotalTriple emp (allocAt Align.«1») (fun _ => ⟪R⟫)) :
    FTotalTriple emp (allocAt (Align.ofLog2 0#6)) (fun _ => ⟪R⟫) := by
  fsym [hA]

set_option linter.unusedVariables false in
/-- Rejected: another value. -/
example (R : Prop) (hA : FTotalTriple emp (allocAt Align.«1») (fun _ => ⟪R⟫)) : True := by
  fail_if_success
    have : FTotalTriple emp (allocAt ⟨1#6⟩) (fun _ => ⟪R⟫) := by fsym [hA]
  trivial

-- Local equations can form a cycle even when neither right side contains its own left side.
open Lean Zig.Auto in
run_meta do
  let x := mkConst `x
  let y := mkConst `y
  let z := mkConst `z
  let f := mkApp (mkConst `f)
  unless cyclicRewrite #[(x, f x)] &&
      cyclicRewrite #[(x, f y), (y, f z), (z, f x)] &&
      cyclicRewrite #[(x, f y), (y, z), (f z, x)] &&
      cyclicRewrite #[(x, f y), (f z, x), (y, z)] &&
      cyclicRewrite #[(f y, mkNatLit 2), (x, f y), (f z, x), (y, z)] &&
      !cyclicRewrite #[(x, f y), (y, z), (f z, mkNatLit 2)] &&
      !cyclicRewrite #[(x, f y), (y, f z), (z, mkNatLit 2)] do
    throwError "incorrect local rewrite cycle detection"

-- The value types: words, numbers, enumerations, structures of values and proofs; not a
-- command, a function or a container.
open Lean Meta in
run_meta do
  for (ty, want) in [(mkConst ``Align, true), (mkConst ``Bool, true), (mkConst ``Nat, true),
      (mkApp (mkConst ``Fin) (mkNatLit 3), true), (mkConst ``Ordering, true),
      (← mkAppM ``MemM #[mkConst ``Unit], false), (mkConst ``Zig.Ptr, false),
      (mkConst ``String, false), (← mkArrow (mkConst ``Nat) (mkConst ``Nat), false)] do
    unless (← Zig.Auto.isValueType ty) == want do
      throwError "isValueType {ty}: expected {want}"

/-- A buffer: nothing when empty, else a region (a list's `buf`, `Proofs/Lists/Append.lean`). -/
def Buf (p : Ptr) (A S : Nat) (K : BlockKind) (bs : Array Byte) : FAssn :=
  if bs.size = 0 then emp else up (regionIn p A S K 1 bs)

/-- **A postcondition `if` on an existential**: `bs` is known only once the planner has matched
the region, so `fsym` tries each branch with its condition as a fact. -/
theorem post_if_exists (p : Ptr) (A S : Nat) (K : BlockKind) (cs : Array Byte) (hc : cs.size = 4) :
    FTotalTriple (up (regionIn p A S K 1 cs)) (pure ())
      (fun _ => FAssn.ex fun bs => ⟪bs.size = 4⟫ ⋆ Buf p A S K bs) := by
  fsym

/-! ### A rule's binder unifies only by well-typed assignments (ledger unify-binder-ill-typed) -/

section UnifyBinder
open Lean Meta Zig.Auto

/-- `unifyKeyed` on the 64-bit item-pointer pattern of `ptrProject_elem_of`,
`fun x => x.elem 1 ?i` (`?i : BitVec 64`), and the 32-bit item pointer of a wasm32 translation,
`fun x => x.elemOf 1 (4 : BitVec 32)`: whether it unifies them, and `?i`'s value. -/
def unifyBinderWidths : MetaM (Bool × Expr) := do
  let bv (n : Nat) := mkApp (mkConst ``BitVec) (mkNatLit n)
  let item (f : Expr → MetaM Expr) : MetaM Expr :=
    withLocalDeclD `x (mkConst ``Zig.Ptr) fun x => do mkLambdaFVars #[x] (← f x)
  let i ← mkFreshExprMVar (bv 64)
  let pat ← item fun x => pure (mkApp3 (mkConst ``Zig.Ptr.elem) x (mkNatLit 1) i)
  let four ← mkAppOptM ``OfNat.ofNat #[bv 32, mkRawNatLit 4, none]
  let tgt ← item fun x => mkAppM ``Zig.Ptr.elemOf #[x, mkNatLit 1, four]
  return (← unifyKeyed pat tgt, ← instantiateMVars i)

/-- **Rejected where it is made**: `isDefEq` alone sets `?i := { toFin := ⟨4 % 2 ^ 32, _⟩ }` (a
`Fin (2 ^ 32)` in a `BitVec 64`, by structure eta), which only the kernel rejected, at the end
of the walk; `unifyKeyed` fails and leaves `?i` unassigned. -/
def unifyBinderRejected : MetaM Unit := do
  let (ok, v) ← unifyBinderWidths
  if ok then throwError "unify-binder-ill-typed: unified, with ?i := {v}"
  unless v.isMVar do throwError "unify-binder-ill-typed: rejected, but ?i := {v} was kept"

run_meta unifyBinderRejected

/-- The walk: a 64-bit item-pointer rule (`ptrProject_elem_of`) does not take the step on a
32-bit item pointer; a rule that fits it does (`ptrProject_of` here: the item pointer as
`p.add k`, by unfolding). -/
theorem project_elemOf_32 (p : Ptr) (n : BitVec 32) (A S : Nat) (K : BlockKind) (bs : Array Byte)
    (hn : n.toNat = bs.size) (hpos : 0 < bs.size) :
    FTotalTriple (up (regionIn p A S K 1 bs)) (do let _ ← Zig.ptrProject p (·.elemOf 1 n); pure ())
      (fun _ => up (regionIn p A S K 1 bs)) := by
  fsym

end UnifyBinder

end SepAuto.Unify
