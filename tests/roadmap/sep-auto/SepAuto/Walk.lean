import ZigLean.Sep.Full.Auto
import ZigLean.Sep.Full.AutoPrim
import ZigLean.Sep.Full.MapIface

/-!
# `fsym` on small programs (`docs/proof-automation.md`)

A walk through loads, checked arithmetic and stores; an assertion-level `if` decided by the
facts; returns that carve a region and raise a share's bound; generated functions of
constructors evaluated (a union's tag, a loop's test), a callee's result by its components, a
caller's rule about a generated loop. The programs are written by hand in the shape the
translator generates.
-/

namespace SepAuto.Walk

open Zig Zig.Full Zig.Full.FAssn Zig.Full.Auto

/-! ## A rule or a goal in a generic logic `L.T` -/

/-- The goal is in a generic logic. -/
example (L : FLogic) (c : MemM Nat) (P : FAssn) (h : L.T P c (fun r => ⟪r = 0⟫ ⋆ P)) :
    L.T P (do let r ← c; pure (r + 1)) (fun r => ⟪r = 1⟫ ⋆ P) := by
  fsym [h]

/-- The rule is for every logic, the goal is total (the fields of `FAllocSpec L`). -/
example (c : MemM Nat) (P : FAssn) (h : ∀ L : FLogic, L.T P c (fun r => ⟪r = 0⟫ ⋆ P)) :
    FTotalTriple P (do let r ← c; pure (r + 1)) (fun r => ⟪r = 1⟫ ⋆ P) := by
  fsym [h]

/-- … and partial. -/
example (c : MemM Nat) (P : FAssn) (h : ∀ L : FLogic, L.T P c (fun r => ⟪r = 0⟫ ⋆ P)) :
    FTriple P (do let r ← c; pure (r + 1)) (fun r => ⟪r = 1⟫ ⋆ P) := by
  fsym [h]

/-- … and with the logic given: the rule's conclusion is `FLogic.total.T …`, not unfolded. -/
example (c : MemM Nat) (P : FAssn) (h : ∀ L : FLogic, L.T P c (fun r => ⟪r = 0⟫ ⋆ P)) :
    FTotalTriple P (do let r ← c; pure (r + 1)) (fun r => ⟪r = 1⟫ ⋆ P) := by
  fsym [h FLogic.total]

/-- A fixed partial contract does not prove termination. -/
example (c : MemM Nat) (P : FAssn) (h : FLogic.partial.T P c (fun r => ⟪r = 0⟫ ⋆ P)) : True := by
  fail_if_success
    have : FTotalTriple P (do let r ← c; pure (r + 1)) (fun r => ⟪r = 1⟫ ⋆ P) := by
      fsym [h]
      done
  trivial

/-- Add `n` to the word at `ctx`, checked; return the new value. -/
def bump (ctx : Ptr) (n : BitVec 64) : MemM (BitVec 64) := do
  let e ← Zig.load (BitVec 64) 8 ctx
  let e' ← StateT.lift (Zig.add false e n)
  Zig.store (α := BitVec 64) 8 ctx e'
  pure e'

theorem bump_spec (ctx : Ptr) (e : Nat) (n : BitVec 64) (h : e + n.toNat < 2 ^ 64) :
    FTotalTriple (up (pts ctx 8 (BitVec.ofNat 64 e))) (bump ctx n)
      (fun r => ⟪r.toNat = e + n.toNat⟫ ⋆ up (pts ctx 8 (BitVec.ofNat 64 (e + n.toNat)))) := by
  fsym

/-- An `if` of the precondition that the facts decide. -/
theorem ite_pre (ctx : Ptr) (e : Nat) (n : BitVec 64) (X : FAssn) (h : e + n.toNat < 2 ^ 64) (he : 0 < e) :
    FTotalTriple (up (pts ctx 8 (BitVec.ofNat 64 e)) ⋆ (if e = 0 then X else emp)) (bump ctx n)
      (fun _ => up (pts ctx 8 (BitVec.ofNat 64 (e + n.toNat)))) := by
  fsym

/-- A return that carves a region: a prefix of `k` bytes, and the rest at `p + k` with any bytes
of the right size. -/
theorem carve (p : Ptr) (A S : Nat) (K : BlockKind) (bs : Array Byte) (k : Nat) (hk : k ≤ bs.size)
    (b : BlockId) (hb : p.block = some b) :
    FTotalTriple (up (regionIn p A S K 1 bs)) (pure () : MemM Unit)
      (fun _ => up (regionIn p A S K 1 (bs.extract 0 k)) ⋆
        FAssn.ex fun t : Array Byte => ⟪t.size = bs.size - k⟫ ⋆ up (regionIn (p.add k) A S K 1 t)) := by
  fsym

/-- A return that raises a share's bound with another share of the block (fractions kept). -/
theorem raise (b : BlockId) (q₁ q₂ : Frac) (k₁ k₂ k : Nat) (h : k ≤ k₂) :
    FTotalTriple (bshare b q₁ k₁ ⋆ bshare b q₂ k₂) (pure () : MemM Unit)
      (fun _ => bshare b q₁ k ⋆ FAssn.ex fun q => bshare b q k₂) := by
  fsym

/-- Shares of one block with different tags (an allocator's own share and a grant's) are kept
apart: each wanted share of unknown fraction gets the state's share of its tag whole, none is
halved. -/
theorem tags_apart (b : BlockId) (q₁ q₂ : Frac) (k₁ k₂ γ e : Nat) :
    FTotalTriple (bshare b q₁ k₁ ⋆ bshare b q₂ k₂ (some (γ, e))) (pure () : MemM Unit)
      (fun _ => FAssn.ex fun q => bshare b q k₁ ⋆ ⟪q = q₁⟫ ⋆
        FAssn.ex fun q' => bshare b q' k₂ (some (γ, e)) ⋆ ⟪q' = q₂⟫) := by
  fsym

/-- A precondition that holds of `some` only. -/
def onlySome (p : Ptr) : Option (BitVec 32) → FAssn
  | none => ⟪False⟫
  | some v => up (pts p 4 v)

/-- The `none` case is unreachable (its precondition is `⟪False⟫` after the split): closed,
although its command has no rule. -/
theorem false_pre (p : Ptr) (o : Option (BitVec 32)) :
    FTotalTriple (onlySome p o)
      (match o with
        | none => Zig.load (BitVec 64) 8 p
        | some _ => pure 0)
      (fun _ => FAssn.ex fun v : BitVec 32 => up (pts p 4 v)) := by
  fsym

/-- An item of a vector value (`Zig.vindex`, `AutoPrim.vindex_step`). -/
theorem vindex_item (a : Vector (BitVec 64) 2) :
    FTotalTriple emp (StateT.lift (Zig.vindex a (1 : BitVec 64)) : MemM (BitVec 64))
      (fun r => ⟪r = a[1]⟫) := by
  fsym

/-- A union and its tag, as the translator writes them (`ResetMode.tag`): functions by `match`. -/
inductive Mode where
  | free_all
  | retain (n : Nat)

inductive ModeTag where
  | free_all
  | retain

def Mode.tag : Mode → ModeTag
  | .free_all => .free_all
  | .retain _ => .retain

/-- A loop's exits and its test (`again19`). -/
inductive Exit where
  | rep
  | brk

def again : Exit → Bool
  | .rep => true
  | .brk => false

/-- **A `match` on a generated function of a constructor** (ledger #40), in a body over its
locals (`(match … : StateT σ MemM α).run s`): the function's value, so the `match` reduces. -/
theorem match_tag (p : Ptr) (n : Nat) (v : BitVec 64) (s : Nat) :
    FTotalTriple (up (pts p 8 v))
      (StateT.run (match Mode.tag (.retain n) with
        | .free_all => throw .panic
        | .retain => StateT.lift (Zig.load (BitVec 64) 8 p) : StateT Nat MemM (BitVec 64)) s)
      (fun r => ⟪r.1 = v⟫ ⋆ up (pts p 8 v)) := by
  fsym

/-- **A post's `if` on a generated function of a constructor** (ledger #37: a loop step's post
`if again r.1 then inv r.2 else post r.2`): decided at the return. -/
theorem post_again (p : Ptr) (v : BitVec 64) (X : FAssn) :
    FTotalTriple (up (pts p 8 v)) (pure (Exit.rep, v) : MemM (Exit × BitVec 64))
      (fun r => if again r.1 then up (pts p 8 r.2) else X) := by
  fsym

/-- A callee that returns an exit and a value. -/
def callee : MemM (Exit × Nat) := pure (.brk, 4)

/-- Its rule fixes the exit by a projection of the result. -/
theorem callee_spec {P : FAssn} : FTotalTriple P callee (fun r => ⟪r.1 = .brk ∧ r.2 = 4⟫ ⋆ P) := by
  unfold callee; fsym

/-- **A `match` on a projection of a callee's result** (ledger #39) that the callee's post fixes
(`r.1 = .brk`): the result by its fields, so the `match` reduces (no unreachable branch left). -/
theorem match_proj (p : Ptr) (v : BitVec 64) :
    FTotalTriple (up (pts p 8 v))
      (do
        let r ← callee
        match r.1 with
        | .brk => pure r.2
        | .rep => throw .panic)
      (fun x => ⟪x = 4⟫ ⋆ up (pts p 8 v)) := by
  fsym [callee_spec]

/-- A generated loop over its locals: its `MonoBind` instance is the definition's own proof
(`cnt._proof_1`). -/
def cnt.loop6 : MM Nat Bool := do
  let s ← get
  if s == 0 then pure false else
    set (s - 1)
    pure true

def cnt (n : Nat) : MemM Nat := do
  let r ← (Zig.loop cnt.loop6 (fun b : Bool => b)).run n
  pure r.2

/-- **A caller's rule about a generated loop** (ledger #54): its statement elaborates the loop's
instance anew, a different proof than the definition's; proofs are equal for matching. The rule
is a local of the proof (`have`). -/
theorem loop_rule (n : Nat)
    (hl : ∀ k, FTotalTriple emp ((Zig.loop cnt.loop6 (fun b : Bool => b)).run k) (fun r => ⟪r.2 = 0⟫)) :
    FTotalTriple emp (cnt n) (fun r => ⟪r = 0⟫) := by
  have hl' := hl
  clear hl
  unfold cnt
  fsym [hl']

/-- **A loop rule stated at `StateT σ MemM`** (ledger #4), not at the generated monad `MM σ`: the
monads agree up to the reducible `MM`. -/
theorem loop_rule_statet (n : Nat)
    (hl : ∀ k, FTotalTriple emp ((Zig.loop (m := StateT Nat MemM) cnt.loop6 (fun b : Bool => b)).run k)
      (fun r => ⟪r.2 = 0⟫)) :
    FTotalTriple emp (cnt n) (fun r => ⟪r = 0⟫) := by
  unfold cnt
  fsym [hl]

/-- A body that matches on a local. -/
def sel (f : Nat → MemM Nat) (x : Option Nat) : MM Nat Nat :=
  match x with
  | some k => StateT.lift (f k)
  | none => pure 0

/-- **A caller's rule about a body's `match`** (`StateT.run (match x with …) s`): taken before
the `match` is split (its arms' command `f k` has no rule). -/
theorem match_rule (f : Nat → MemM Nat) (x : Option Nat) (s : Nat)
    (hm : ∀ s, FTotalTriple emp ((sel f x).run s) (fun r => ⟪r.2 = s⟫)) :
    FTotalTriple emp (do let r ← (sel f x).run s; pure r.2) (fun v => ⟪v = s⟫) := by
  unfold sel at hm ⊢
  fsym [hm]

/-- A result predicate: one of the error codes, or the computed value. -/
def Ret (v : BitVec 8) (r : BitVec 32) : Prop :=
  r = 1 ∨ r = 2 ∨ r = BitVec.ofNat 32 (v.toNat + 1)

/-- **A result predicate that is a disjunction** behind a definition: the solver proves its
unfolding (here the second disjunct, and the computed value). -/
theorem result_disjunction (v : BitVec 8) (b : Bool) :
    FTotalTriple emp (if b then pure 2 else pure (BitVec.ofNat 32 (v.toNat + 1)))
      (fun r => ⟪Ret v r⟫) := by
  fsym

/-! ## Pure facts of a rule's precondition

A fact `⟪φ⟫` of a caller's rule is a side goal of the plan: a hypothesis of the context, the
arithmetic solver on the context's facts, or a fact of the state. -/

/-- **A rule's fact that is a hypothesis of the context** (ledger #7). -/
theorem rule_fact_ctx (c : MemM Nat) (P : FAssn) (n : Nat) (hn : 0 < n)
    (h : FTotalTriple (⟪0 < n⟫ ⋆ P) c (fun r => ⟪r = n⟫ ⋆ P)) :
    FTotalTriple P (do let r ← c; pure r) (fun r => ⟪r = n⟫ ⋆ P) := by
  fsym [h]

/-- … that follows from the context by arithmetic. -/
theorem rule_fact_arith (c : MemM Nat) (P : FAssn) (n : Nat) (hn : 3 < n)
    (h : FTotalTriple (⟪0 < n⟫ ⋆ P) c (fun r => ⟪r = n⟫ ⋆ P)) :
    FTotalTriple P (do let r ← c; pure r) (fun r => ⟪r = n⟫ ⋆ P) := by
  fsym [h]

set_option linter.unusedVariables false in
/-- Rejected: the context does not give the rule's fact. -/
example (c : MemM Nat) (P : FAssn) (n : Nat)
    (h : FTotalTriple (⟪0 < n⟫ ⋆ P) c (fun r => ⟪r = n⟫ ⋆ P)) : True := by
  fail_if_success
    have : FTotalTriple P (do let r ← c; pure r) (fun r => ⟪r = n⟫ ⋆ P) := by
      fsym [h]
      done
  trivial

/-- **A rule's fact that is an implication** (ledger #59: a loop invariant's
`⟪s.it = none → x0 = none⟫`), from a hypothesis of the context. -/
theorem rule_fact_implication (c : MemM Nat) (P : FAssn) (it x0 : Option Ptr)
    (hx : it = none → x0 = none)
    (h : FTotalTriple (⟪it = none → x0 = none⟫ ⋆ P) c (fun r => ⟪r = 0⟫ ⋆ P)) :
    FTotalTriple P (do let r ← c; pure r) (fun r => ⟪r = 0⟫ ⋆ P) := by
  fsym [h]

/-- The locals of a list walk. -/
structure Cursor where
  it : Option Ptr

/-- … from the state's fact about a field of the locals, for a rule over every locals. -/
theorem rule_fact_implication_state (c : Cursor → MemM Nat) (P : FAssn) (s : Cursor)
    (x0 : Option Ptr)
    (h : ∀ s : Cursor, FTotalTriple (⟪s.it = none → x0 = none⟫ ⋆ P) (c s) (fun r => ⟪r = 0⟫ ⋆ P)) :
    FTotalTriple (⟪s.it = none → x0 = none⟫ ⋆ P) (do let r ← c s; pure r)
      (fun r => ⟪r = 0⟫ ⋆ P) := by
  fsym [h]

/-! ## Unreachable branches (ledger #branch-end-hyp-contradiction) -/

/-- A call's outcome by cases that exclude each other (the shape of `QueueImpl.Pushed`). -/
def Pushed (Rep : List Nat → FAssn) (C : Nat) (xs : List Nat) (v : Nat) :
    Except ErrName Unit → FAssn
  | .ok _ => ⟪xs.length < C⟫ ⋆ Rep (xs ++ [v])
  | .error _ => ⟪xs.length = C⟫ ⋆ Rep xs

/-- **A branch whose fact contradicts a hypothesis is unreachable**: the `.ok` outcome's fact
`xs.length < C` against `hc`, so that branch's return, which the state does not pay, is not
left. -/
theorem branch_hyp_refuted (Rep : List Nat → FAssn) (push : MemM (Except ErrName Unit)) (C : Nat)
    (xs : List Nat) (v : Nat) (h : FTotalTriple (Rep xs) push (Pushed Rep C xs v))
    (hc : ¬ xs.length < C) :
    FTotalTriple (Rep xs)
      (do let r ← push; match r with | .ok _ => pure true | .error _ => pure false)
      (fun b => ⟪b = false⟫ ⋆ Rep xs) := by
  fsym [h]

/-- … refuted by arithmetic. -/
theorem branch_arith_refuted (Rep : List Nat → FAssn) (push : MemM (Except ErrName Unit))
    (C : Nat) (xs : List Nat) (v : Nat) (h : FTotalTriple (Rep xs) push (Pushed Rep C xs v))
    (hc : C + 1 ≤ xs.length + 1) :
    FTotalTriple (Rep xs)
      (do let r ← push; match r with | .ok _ => pure true | .error _ => pure false)
      (fun b => ⟪b = false⟫ ⋆ Rep xs) := by
  fsym [h]

/-- … and a branch that stops at a command without a rule (`c`, of which nothing is known). -/
theorem branch_no_rule_refuted (Rep : List Nat → FAssn) (push : MemM (Except ErrName Unit))
    (c : MemM Bool) (C : Nat) (xs : List Nat) (v : Nat)
    (h : FTotalTriple (Rep xs) push (Pushed Rep C xs v)) (hc : ¬ xs.length < C) :
    FTotalTriple (Rep xs)
      (do let r ← push; match r with | .ok _ => c | .error _ => pure false)
      (fun b => ⟪b = false⟫ ⋆ Rep xs) := by
  fsym [h]

set_option linter.unusedVariables false in
/-- Rejected: without the hypothesis, the `.ok` branch is reachable and its return is left. -/
example (Rep : List Nat → FAssn) (push : MemM (Except ErrName Unit)) (C : Nat) (xs : List Nat)
    (v : Nat) (h : FTotalTriple (Rep xs) push (Pushed Rep C xs v)) : True := by
  fail_if_success
    have : FTotalTriple (Rep xs)
        (do let r ← push; match r with | .ok _ => pure true | .error _ => pure false)
        (fun b => ⟪b = false⟫ ⋆ Rep xs) := by
      fsym [h]
      done
  trivial

/-! ## The names of a residual goal -/

/-- **A command's result has the program's name in a residual goal** (ledger #18): the loaded
word is `e`, as the continuation binds it, so the proof of the side goal that `fsym` leaves (the
addition does not overflow) can name it. -/
theorem result_name (p : Ptr) (v n : BitVec 64)
    (h : ∀ x : BitVec 64, x.toNat + n.toNat < 2 ^ 64) :
    FTotalTriple (up (pts p 8 v))
      (do let e ← Zig.load (BitVec 64) 8 p
          let e' ← StateT.lift (Zig.add false e n)
          pure e')
      (fun _ => up (pts p 8 v)) := by
  fsym
  exact h e

/-! ## A callee's value against a hypothesis's (ledger #ctor-eq-injection) -/

/-- A map's `get` step: the value of `k` in `m`. -/
def getOf (m : Nat → Option (BitVec 32)) (k : Nat) : MemM (Option (BitVec 32)) := pure (m k)

theorem getOf_spec (R : (Nat → Option (BitVec 32)) → FAssn) (m : Nat → Option (BitVec 32))
    (k : Nat) : FTotalTriple (R m) (getOf m k) (fun r => ⟪r = m k⟫ ⋆ R m) := by
  unfold getOf; fsym

/-- **The value of a present key is the hypothesis's**: the step gives `r = m k`, the match's
case `r = some v`, the hypothesis `m k = some w`; together `some w = some v`, which the walk
splits into `w = v` (one constructor on both sides), so the post's `v + 1 = w + 1` closes. -/
theorem present_value (R : (Nat → Option (BitVec 32)) → FAssn) (m : Nat → Option (BitVec 32))
    (k : Nat) (w : BitVec 32) (hk : m k = some w) :
    FTotalTriple (R m)
      (do match ← getOf m k with
          | some v => pure (v + 1)
          | none => pure 0)
      (fun r => ⟪r = w + 1⟫ ⋆ R m) := by
  fsym [getOf_spec]

/-- The same in a list (not arithmetic: `[v] = [w]` needs `v = w` itself); the absent case is
refuted by the hypothesis. -/
theorem present_list (R : (Nat → Option (BitVec 32)) → FAssn) (m : Nat → Option (BitVec 32))
    (k : Nat) (w : BitVec 32) (hk : m k = some w) :
    FTotalTriple (R m)
      (do match ← getOf m k with
          | some v => pure [v]
          | none => throw .unreachable)
      (fun l => ⟪l = [w]⟫ ⋆ R m) := by
  fsym [getOf_spec]

/-- A put's step: the map with `v` at `k`. -/
def putOf (m : Nat → Option (BitVec 32)) (k : Nat) (v : BitVec 32) :
    MemM (Nat → Option (BitVec 32)) := pure (FMap.put m k v)

theorem putOf_spec (R : (Nat → Option (BitVec 32)) → FAssn) (m : Nat → Option (BitVec 32))
    (k : Nat) (v : BitVec 32) :
    FTotalTriple (R m) (putOf m k v) (fun r => ⟪r = FMap.put m k v⟫ ⋆ R m) := by
  unfold putOf; fsym

/-- **A term at two constructors refutes its branch** (ledger #ctor-term-two-ctors): after a put
at `a`, the key `j` is read absent only if `FMap.put m a v j = none`, which in normal form is
`j ≠ a ∧ m j = none` (`FMap.put_eq_none_iff`); with the hypothesis `m j = some w` the branch is
unreachable. -/
theorem present_after_put (R : (Nat → Option (BitVec 32)) → FAssn) (m : Nat → Option (BitVec 32))
    (a j : Nat) (v w : BitVec 32) (hj : m j = some w) :
    FTotalTriple (R m)
      (do let m' ← putOf m a v
          match m' j with
          | some x => pure x
          | none => throw .unreachable)
      (fun _ => R m) := by
  fsym [putOf_spec]

set_option linter.unusedVariables false in
/-- Rejected: the value is the hypothesis's, not another one. -/
example (R : (Nat → Option (BitVec 32)) → FAssn) (m : Nat → Option (BitVec 32)) (k : Nat)
    (w : BitVec 32) (hk : m k = some w) : True := by
  fail_if_success
    have : FTotalTriple (R m)
        (do match ← getOf m k with
            | some v => pure (v + 1)
            | none => pure 0)
        (fun r => ⟪r = w + 2⟫ ⋆ R m) := by
      fsym [getOf_spec]
      done
  trivial

end SepAuto.Walk
