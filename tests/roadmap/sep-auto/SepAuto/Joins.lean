import ZigLean.Sep.Fsym.Auto

/-!
# `fsym` where branches end: the paths join (`docs/proof-automation.md` §Joins of paths)

The rest of a program after a conditional is walked once, from one state, where the paths agree up to
the values in it (ledger #join-state-from-paths). What a path knows is still there: the last examples
need it, or have paths that cannot join, or are wrong programs.
-/

namespace SepAuto.Joins

open Zig Zig.FAssn Zig.Auto

/-! ## The cost: linear in the number of conditionals -/

/-- `n` conditionals in sequence, each branch ending in the same state. -/
def writes (p : Ptr) (b : Nat → Bool) : Nat → MemM Unit
  | 0 => pure ()
  | n + 1 => do
    if b n then
      let v ← Zig.load (BitVec 64) 8 p
      Zig.store (α := BitVec 64) 8 p v
    writes p b n

theorem writes_2 (p : Ptr) (v : BitVec 64) (b : Nat → Bool) :
    FTotalTriple (up (pts p 8 v)) (writes p b 2) (fun _ => up (pts p 8 v)) := by
  repeat unfold writes
  fsym

theorem writes_4 (p : Ptr) (v : BitVec 64) (b : Nat → Bool) :
    FTotalTriple (up (pts p 8 v)) (writes p b 4) (fun _ => up (pts p 8 v)) := by
  repeat unfold writes
  fsym

theorem writes_8 (p : Ptr) (v : BitVec 64) (b : Nat → Bool) :
    FTotalTriple (up (pts p 8 v)) (writes p b 8) (fun _ => up (pts p 8 v)) := by
  repeat unfold writes
  fsym

/-- A walk per path would need `2 ^ 16` walks of the last conditional. -/
theorem writes_16 (p : Ptr) (v : BitVec 64) (b : Nat → Bool) :
    FTotalTriple (up (pts p 8 v)) (writes p b 16) (fun _ => up (pts p 8 v)) := by
  repeat unfold writes
  fsym

/-- In the partial logic. -/
theorem writes_partial (p : Ptr) (v : BitVec 64) (b : Nat → Bool) :
    FTriple (up (pts p 8 v)) (writes p b 16) (fun _ => up (pts p 8 v)) := by
  repeat unfold writes
  fsym

/-- In a concurrent function. -/
theorem writes_conc {Tgt : Type} (p : Ptr) (v : BitVec 64) (b : Nat → Bool) :
    CTriple (Tgt := Tgt) (up (pts p 8 v)) (ConcM.liftMem (writes p b 16)) (fun _ => up (pts p 8 v)) := by
  repeat unfold writes
  fsym

/-- In a thread. -/
theorem writes_thread (p : Ptr) (v : BitVec 64) (b : Nat → Bool) :
    FTTotalTriple (up (pts p 8 v)) (writes p b 16) (fun _ => up (pts p 8 v)) := by
  repeat unfold writes
  fsym

/-- As the translation writes labelled blocks: each conditional sets a local and leaves with a label, which
a `match` reads. -/
def labels {Tgt : Type} (p : Ptr) (b : Nat → Bool) : Nat → CM Tgt (BitVec 64) Unit
  | 0 => pure ()
  | n + 1 => do
    match ← ((do
      if b n then (do
        let v ← callMC (Zig.load (BitVec 64) 8 p)
        let _ ← modify fun _ => v
        pure (some ()))
      else (do
        let _ ← callMC (Zig.store (α := BitVec 64) 8 p 1)
        pure (some ()))) : CM Tgt (BitVec 64) (Option Unit)) with
    | some _ => labels p b n
    | none => throw .illegal

theorem labels_12 {Tgt : Type} (p : Ptr) (b : Nat → Bool) (s : BitVec 64) (hs : s.toNat ≤ 1) :
    CTriple (Tgt := Tgt) (up (pts p 8 (1 : BitVec 64))) ((labels p b 12).run s)
      (fun r => ⟪r.2.toNat ≤ 1⟫ ⋆ up (pts p 8 (1 : BitVec 64))) := by
  repeat unfold labels
  fsym

/-- A block in a block: a path of the inner conditional leaves both, and waits at the outer end. -/
theorem nested (A B C : FAssn) (x y z w : MemM Unit) (b c d : Bool)
    (hx : FTotalTriple A x (fun _ => A)) (hy : FTotalTriple A y (fun _ => B)) (hz : FTotalTriple B z (fun _ => A))
    (hw : FTotalTriple A w (fun _ => C)) :
    FTotalTriple A (do
        match ← ((do
          match ← ((if b then (do x; pure (some false)) else if c then (do y; pure none) else pure (some true)) :
              MemM (Option Bool)) with
          | some e => (do (if e then x else pure ()); pure (some ()))
          | none => (do z; pure (some ()))) : MemM (Option Unit)) with
        | some _ => (do (if d then x else pure ()); w)
        | none => throw .illegal)
      (fun _ => C) := by
  fsym [hx, hy, hz, hw]

/-! ## Values that differ -/

/-- Each conditional writes a value of its own in each branch. -/
def picks (p : Ptr) (b : Nat → Bool) : Nat → MemM Unit
  | 0 => pure ()
  | n + 1 => do
    if b n then Zig.store (α := BitVec 64) 8 p 1 else Zig.store (α := BitVec 64) 8 p 2
    picks p b n

theorem picks_12 (p : Ptr) (v : BitVec 64) (b : Nat → Bool) :
    FTotalTriple (up (pts p 8 v)) (picks p b 12)
      (fun _ => FAssn.ex fun w : BitVec 64 => ⟪0 < w.toNat ∧ w.toNat ≤ 2⟫ ⋆ up (pts p 8 w)) := by
  repeat unfold picks
  fsym

/-- Two of the three paths of each step split after a call, whose result they share. -/
def shared (t : MemM Unit) (q : Ptr) (b c : Nat → Bool) : Nat → MemM Unit
  | 0 => pure ()
  | n + 1 => do
    if b n then (do t; if c n then Zig.store (α := BitVec 64) 8 q 1 else Zig.store (α := BitVec 64) 8 q 2)
    shared t q b c n

theorem shared_8 (t : MemM Unit) (p q : Ptr) (v u : BitVec 64) (b c : Nat → Bool) (hv : v.toNat ≤ 2)
    (ht : ∀ v : BitVec 64, FTotalTriple (up (pts p 8 v)) t
      (fun _ => FAssn.ex fun w : BitVec 64 => ⟪w.toNat ≤ 2⟫ ⋆ up (pts p 8 w))) :
    FTotalTriple (up (pts p 8 v) ⋆ up (pts q 8 u)) (shared t q b c 8)
      (fun _ => FAssn.ex fun w : BitVec 64 => FAssn.ex fun u : BitVec 64 =>
        ⟪w.toNat ≤ 2⟫ ⋆ (up (pts p 8 w) ⋆ up (pts q 8 u))) := by
  repeat unfold shared
  fsym [ht]

/-- A bound that each branch gives in its own way decides the test after the join. -/
def bounded (p : Ptr) (b c : Bool) : MemM (BitVec 64) := do
  if b then Zig.store (α := BitVec 64) 8 p 1 else Zig.store (α := BitVec 64) 8 p 2
  if c then Zig.store (α := BitVec 64) 8 (p.add 8) 0
  let v ← Zig.load (BitVec 64) 8 p
  if v.toNat < 3 then pure v else throw .illegal

theorem bounded_spec (p : Ptr) (v w : BitVec 64) (b c : Bool) :
    FTotalTriple (up (pts p 8 v) ⋆ up (pts (p.add 8) 8 w)) (bounded p b c)
      (fun r => FAssn.ex fun w' : BitVec 64 => up (pts p 8 r) ⋆ up (pts (p.add 8) 8 w')) := by
  unfold bounded
  fsym

/-- Each conditional reads the item at an index and moves the index: the item in a path's state is named by a
proof that the index is in range, from what the context knows of the index before this conditional. The
joined statement takes that fact as an argument, for each path at its own index. -/
def items (p : Ptr) (n : BitVec 64) : Nat → BitVec 64 → BitVec 8 → MemM (BitVec 8)
  | 0, _, a => pure a
  | k + 1, i, a => do
    let (i, a) ← (if i < n then (do
        let v ← Zig.load (BitVec 8) 1 (p.elem 1 i)
        pure (i + 1, a ^^^ v)) else pure (i, a) : MemM (BitVec 64 × BitVec 8))
    items p n k i a

theorem items_3 (p : Ptr) (n i : BitVec 64) (a : BitVec 8) (bs : List (BitVec 8)) (h : n.toNat = bs.length)
    (hi : i.toNat ≤ n.toNat) :
    FTotalTriple (up (arr p bs)) (items p n 3 i a) (fun _ => up (arr p bs)) := by
  repeat unfold items
  fsym

/-! ## Paths that hold the state in another form -/

/-- `n` conditionals in sequence, each of which may grow one region by a call `t`: the path of the call has the
region in two pieces, and `W`, which says the size, at another size. -/
def grows (t : MemM Unit) (b : Nat → Bool) : Nat → MemM Unit
  | 0 => pure ()
  | n + 1 => do
    if b n then t
    grows t b n

/-- The path of the call takes the form of the state where the paths begin (`refold?`). The joined state has
`W a.size`, not a size of its own (`joinDerived`): the next call needs that. -/
theorem grows_8 (W : Nat → FAssn) (p : Ptr) (A S : Nat) (K : BlockKind) (t : MemM Unit) (b : Nat → Bool)
    (a : Array Byte)
    (ht : ∀ a, FTotalTriple (W a.size ⋆ up (regionIn p A S K 1 a)) t (fun _ => FAssn.ex fun x : Array Byte =>
      ⟪x.size = 8⟫ ⋆ (W (a.size + 8) ⋆ (up (regionIn p A S K 1 a) ⋆ up (regionIn (p.add a.size) A S K 1 x))))) :
    FTotalTriple (W a.size ⋆ up (regionIn p A S K 1 a)) (grows t b 8)
      (fun _ => FAssn.ex fun n : Nat => FAssn.ex fun a : Array Byte =>
        ⟪a.size = n⟫ ⋆ (W n ⋆ up (regionIn p A S K 1 a))) := by
  repeat unfold grows
  fsym [ht]

/-- A block in a block, `n` times: one path leaves both at once, the other works in the outer one first. The
two end the inner block apart and the outer one alike. -/
def leaves (p : Ptr) (b : Nat → Bool) : Nat → MemM Unit
  | 0 => pure ()
  | n + 1 => do
    match ← ((do
      match ← ((if b n then pure none else (do Zig.store (α := BitVec 64) 8 p 1; pure (some true))) :
          MemM (Option Bool)) with
      | some _ => (do Zig.store (α := BitVec 64) 8 p 2; pure (some ()))
      | none => pure (some ())) : MemM (Option Unit)) with
    | some _ => leaves p b n
    | none => throw .illegal

theorem leaves_8 (p : Ptr) (b : Nat → Bool) (v : BitVec 64) :
    FTotalTriple (up (pts p 8 v)) (leaves p b 8) (fun _ => FAssn.ex fun w : BitVec 64 => up (pts p 8 w)) := by
  repeat unfold leaves
  fsym

/-! ## What only one path knows -/

/-- The value says which branch ran. -/
def tell (p : Ptr) (b c : Bool) : MemM (BitVec 64) := do
  if b then Zig.store (α := BitVec 64) 8 p 1 else Zig.store (α := BitVec 64) 8 p 0
  if c then Zig.store (α := BitVec 64) 8 (p.add 8) 0
  let v ← Zig.load (BitVec 64) 8 p
  if v = 1 then (if b then pure v else throw .illegal) else pure 7

theorem tell_spec (p : Ptr) (v w : BitVec 64) (b c : Bool) :
    FTotalTriple (up (pts p 8 v) ⋆ up (pts (p.add 8) 8 w)) (tell p b c)
      (fun r => FAssn.ex fun w' : BitVec 64 => FAssn.ex fun x : BitVec 64 =>
        ⟪(b = true → r = 1) ∧ (b = false → r = 7)⟫ ⋆ (up (pts p 8 x) ⋆ up (pts (p.add 8) 8 w'))) := by
  unfold tell
  fsym

/-- A flag that a branch sets: the test of it leaves one path, whose facts hold from there. -/
def flagged (p : Ptr) (n : BitVec 64) (c : Bool) : MemM (BitVec 64) := do
  let big ← if 5 < n.toNat then pure true else do Zig.store (α := BitVec 64) 8 p n; pure false
  if c then Zig.store (α := BitVec 64) 8 (p.add 8) 0
  if big then pure 0 else Zig.load (BitVec 64) 8 p

theorem flagged_spec (p : Ptr) (n w : BitVec 64) (c : Bool) :
    FTotalTriple (up (pts p 8 (0 : BitVec 64)) ⋆ up (pts (p.add 8) 8 w)) (flagged p n c)
      (fun r => FAssn.ex fun w' : BitVec 64 => FAssn.ex fun x : BitVec 64 =>
        ⟪r.toNat ≤ 5⟫ ⋆ (up (pts p 8 x) ⋆ up (pts (p.add 8) 8 w'))) := by
  unfold flagged
  fsym

/-- The state after the join is not the rule's for any one value: the step takes each path's. -/
theorem step_per_path (A : Nat → FAssn) (x y z : MemM Unit) (b c : Bool)
    (hx : FTotalTriple (A 0) x (fun _ => A 1)) (hy : FTotalTriple (A 0) y (fun _ => A 2))
    (h1 : FTotalTriple (A 1) z (fun _ => A 3)) (h2 : FTotalTriple (A 2) z (fun _ => A 3)) :
    FTotalTriple (A 0) (do (if b then x else y); z; if c then pure () else pure ()) (fun _ => A 3) := by
  fsym [hx, hy, h1, h2]

/-! ## Paths that do not join -/

/-- The branches own different things: the rest is walked for each. -/
theorem owns (A B C : FAssn) (x y z : MemM Unit) (b c : Bool)
    (hx : FTotalTriple C x (fun _ => A)) (hy : FTotalTriple C y (fun _ => B))
    (hA : FTotalTriple A z (fun _ => C)) (hB : FTotalTriple B z (fun _ => C)) :
    FTotalTriple C (do (if b then x else y); z; if c then pure () else pure ()) (fun _ => C) := by
  fsym [hx, hy, hA, hB]

/-- The branches own the same word at different addresses. -/
theorem elsewhere (p q : Ptr) (b c : Bool) (x y : MemM Unit) (C : FAssn)
    (hx : FTotalTriple C x (fun _ => up (pts p 8 (1 : BitVec 64))))
    (hy : FTotalTriple C y (fun _ => up (pts q 8 (1 : BitVec 64)))) :
    FTotalTriple C (do (if b then x else y); if c then pure () else pure ())
      (fun _ => if b then up (pts p 8 (1 : BitVec 64)) else up (pts q 8 (1 : BitVec 64))) := by
  fsym [hx, hy]

/-- Two regions, each of which a call may grow (`grows_8`); the calls are the last commands, so the paths of the
second are not joined. -/
theorem pieces (W : Nat → Nat → FAssn) (p q : Ptr) (A S A' S' : Nat) (K : BlockKind) (t u : MemM Unit) (b c : Bool)
    (a d : Array Byte)
    (ht : ∀ a, FTotalTriple (W 0 a.size ⋆ up (regionIn p A S K 1 a)) t (fun _ => FAssn.ex fun x : Array Byte =>
      ⟪x.size = 8⟫ ⋆ (W 0 (a.size + 8) ⋆ (up (regionIn p A S K 1 a) ⋆ up (regionIn (p.add a.size) A S K 1 x)))))
    (hu : ∀ a, FTotalTriple (W 1 a.size ⋆ up (regionIn q A' S' K 1 a)) u (fun _ => FAssn.ex fun x : Array Byte =>
      ⟪x.size = 8⟫ ⋆ (W 1 (a.size + 8) ⋆ (up (regionIn q A' S' K 1 a) ⋆ up (regionIn (q.add a.size) A' S' K 1 x))))) :
    FTotalTriple ((W 0 a.size ⋆ up (regionIn p A S K 1 a)) ⋆ (W 1 d.size ⋆ up (regionIn q A' S' K 1 d)))
      (do if b then t
          if c then u)
      (fun _ => FAssn.ex fun n : Nat => FAssn.ex fun a : Array Byte => FAssn.ex fun m : Nat =>
        FAssn.ex fun d : Array Byte => ⟪a.size = n ∧ d.size = m⟫ ⋆
          ((W 0 n ⋆ up (regionIn p A S K 1 a)) ⋆ (W 1 m ⋆ up (regionIn q A' S' K 1 d)))) := by
  fsym [ht, hu]

/-! ## Wrong programs -/

set_option linter.unusedVariables false in
/-- Rejected: the call grows the region by 8 bytes, and `W` says 16. -/
example (W : Nat → FAssn) (p : Ptr) (A S : Nat) (K : BlockKind) (t : MemM Unit) (b : Nat → Bool) (a : Array Byte)
    (ht : ∀ a, FTotalTriple (W a.size ⋆ up (regionIn p A S K 1 a)) t (fun _ => FAssn.ex fun x : Array Byte =>
      ⟪x.size = 8⟫ ⋆ (W (a.size + 16) ⋆ (up (regionIn p A S K 1 a) ⋆ up (regionIn (p.add a.size) A S K 1 x))))) :
    True := by
  fail_if_success
    have : FTotalTriple (W a.size ⋆ up (regionIn p A S K 1 a)) (grows t b 2)
        (fun _ => FAssn.ex fun n : Nat => FAssn.ex fun a : Array Byte =>
          ⟪a.size = n⟫ ⋆ (W n ⋆ up (regionIn p A S K 1 a))) := by
      repeat unfold grows
      fsym [ht]
      done
  trivial

set_option linter.unusedVariables false in
/-- Rejected: one branch of the first conditional leaves another value. -/
example (p : Ptr) (v : BitVec 64) (b c : Bool) : True := by
  fail_if_success
    have : FTotalTriple (up (pts p 8 v))
        (do if b then Zig.store (α := BitVec 64) 8 p 1
            if c then (do let u ← Zig.load (BitVec 64) 8 p; Zig.store (α := BitVec 64) 8 p u))
        (fun _ => up (pts p 8 v)) := by
      fsym
      done
  trivial

set_option linter.unusedVariables false in
/-- Rejected: the joined value does not pass the test. -/
example (p : Ptr) (v w : BitVec 64) (b c : Bool) : True := by
  fail_if_success
    have : FTotalTriple (up (pts p 8 v) ⋆ up (pts (p.add 8) 8 w))
        (do if b then Zig.store (α := BitVec 64) 8 p 1 else Zig.store (α := BitVec 64) 8 p 3
            if c then Zig.store (α := BitVec 64) 8 (p.add 8) 0
            let v ← Zig.load (BitVec 64) 8 p
            if v.toNat < 3 then pure v else throw .illegal)
        (fun r => FAssn.ex fun w' : BitVec 64 => up (pts p 8 r) ⋆ up (pts (p.add 8) 8 w')) := by
      fsym
      done
  trivial

/-- What the walk leaves after a join is a goal at the program's own step, with no mark of the join in
it: the rule that was missing closes it. -/
theorem left (p : Ptr) (v : BitVec 64) (b c : Bool) (z : MemM Unit)
    (hz : FTotalTriple (up (pts p 8 (3 : BitVec 64))) z (fun _ => up (pts p 8 (3 : BitVec 64)))) :
    FTotalTriple (up (pts p 8 v))
      (do if b then Zig.store (α := BitVec 64) 8 p 1 else Zig.store (α := BitVec 64) 8 p 2
          Zig.store (α := BitVec 64) 8 p 3
          z
          if c then pure () else pure ())
      (fun _ => up (pts p 8 (3 : BitVec 64))) := by
  fsym
  guard_target =~ FTotalTriple _ (z >>= _) _
  refine FTotalTriple.bind hz fun _ => ?_
  fsym

/-! ## A read whose bound the paths prove -/

/-- The index of the least of three items, `j` and `k` only below `n`. -/
def least (p : Ptr) (n i j k : BitVec 64) : MemM (BitVec 64) := do
  let m ← if lt false j n then do
      let x ← Zig.load (BitVec 32) 4 (p.elem 4 j)
      let y ← Zig.load (BitVec 32) 4 (p.elem 4 i)
      if lt false x y then pure j else pure i
    else pure i
  if lt false k n then do
    let x ← Zig.load (BitVec 32) 4 (p.elem 4 k)
    let y ← Zig.load (BitVec 32) 4 (p.elem 4 m)
    if lt false x y then pure k else pure m
  else pure m

/-- The value of the item `k`. -/
def item (xs : List (BitVec 32)) (k : Nat) : Nat := xs[k]!.toNat

@[fsym_arith] theorem item_eq {xs : List (BitVec 32)} {k : Nat} (h : k < xs.length) : item xs k = xs[k].toNat := by
  rw [item, getElem!_pos xs k h]

/-- The item `r` is not after the item `k`, if there is one. -/
inductive NotAfter (xs : List (BitVec 32)) (n r k : Nat) : Prop
  | same (h : r = k) : NotAfter xs n r k
  | none (h : n ≤ k) : NotAfter xs n r k
  | read (h : item xs r ≤ item xs k) : NotAfter xs n r k

attribute [fsym] NotAfter.same NotAfter.none NotAfter.read

/-- Where `m` is read, its bound holds by the cases of the first join; what the paths know next names the read with
that proof, and so does the statement of the rest. The proof is closed: it does not contain that statement. -/
theorem least_spec (p : Ptr) (n i j k : BitVec 64) (xs : List (BitVec 32)) (hn : n.toNat ≤ xs.length)
    (hi : i.toNat < n.toNat) :
    FTotalTriple (up (arr p xs)) (least p n i j k)
      (fun r => ⟪r.toNat < n.toNat ∧ NotAfter xs n.toNat r.toNat k.toNat⟫ ⋆ up (arr p xs)) := by
  unfold least
  fsym

/-! ## A value of the paths against one code after another -/

/-- `x` against the codes `n`, …, `1`, as a `switch` on an error code; then `z`. -/
def codes (z : MemM Unit) (x : BitVec 64) : Nat → MemM Unit
  | 0 => z
  | n + 1 => if x = BitVec.ofNat 64 (n + 1) then throw .illegal else codes z x n

set_option linter.unusedVariables false in
/-- The cases of the paths decide each test (no bound of `x` does), and no `¬x = c` is kept: `omega` would split on it in every later search, so the
tests of a long `switch` would cost more with each case. What is left is the false side goal of `z`'s rule. -/
example (z : MemM Unit) (b : Bool) (A : FAssn) (u v : BitVec 64) (hu : u.toNat = 0) (hv : v.toNat = 100)
    (hz : 16 ∣ 2 ^ 3 → FTotalTriple A z (fun _ => A))
    (h : FTotalTriple A (do let x ← (if b then pure u else pure v); codes z x 8) (fun _ => A) → False) : True := by
  run_tac do
    let claim := (← Lean.Meta.inferType (← Lean.Meta.getLocalDeclFromUserName `h).toExpr).bindingDomain!
    let g ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar claim
    let gs ← Lean.Elab.Tactic.evalTacticAt (← `(tactic| (repeat unfold codes); fsym [$(Lean.mkIdent `hz)])) g.mvarId!
    let [m] := gs | Lean.throwError m!"expected the false side goal alone: {gs}"
    unless (← m.getType).isAppOfArity ``Dvd.dvd 4 do Lean.throwError m!"expected the false side goal: {m}"
    let kept := (← m.getDecl).lctx.foldl (init := #[]) fun kept d =>
      if Zig.Auto.isDisequality d.type then kept.push d.type else kept
    unless kept.isEmpty do Lean.throwError m!"disequalities kept: {kept}"
  trivial

/-! ## A step that no case gets past (ledger #stuck-step-tried-per-case) -/

/-- `n` conditionals whose branches leave different values, then `z`. -/
def differ (p : Ptr) (b : Nat → Bool) (z : MemM Unit) : Nat → MemM Unit
  | 0 => z
  | n + 1 => do
    if b n then Zig.store (α := BitVec 64) 8 (p.add (8 * n)) 1 else Zig.store (α := BitVec 64) 8 (p.add (8 * n)) 2
    differ p b z n

set_option linter.unusedVariables false in
/-- Rejected: the side goal of the only rule of `z` is false (`h` holds the claim). No case of the joined paths
takes that rule, so the false goal is left once, for the joined state, not once per case. -/
example (p : Ptr) (u v w : BitVec 64) (b : Nat → Bool) (z : MemM Unit) (A : FAssn)
    (hz : 16 ∣ 2 ^ 3 → FTotalTriple A z (fun _ => A))
    (h : FTotalTriple (up (pts p 8 u) ⋆ up (pts (p.add 8) 8 v) ⋆ up (pts (p.add 16) 8 w) ⋆ A)
      (do differ p b z 3; if b 7 then pure () else pure ())
      (fun _ => FAssn.ex fun u : BitVec 64 => FAssn.ex fun v : BitVec 64 => FAssn.ex fun w : BitVec 64 =>
        up (pts p 8 u) ⋆ up (pts (p.add 8) 8 v) ⋆ up (pts (p.add 16) 8 w) ⋆ A) → False) : True := by
  run_tac do
    let claim := (← Lean.Meta.inferType (← Lean.Meta.getLocalDeclFromUserName `h).toExpr).bindingDomain!
    let g ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar claim
    let gs ← Lean.Elab.Tactic.evalTacticAt (← `(tactic| (repeat unfold differ); fsym [$(Lean.mkIdent `hz)])) g.mvarId!
    let left ← gs.mapM (·.getType)
    unless left.length == 1 && left.all (·.isAppOfArity ``Dvd.dvd 4) do
      Lean.throwError "expected the false side goal alone: {left}"
  trivial

end SepAuto.Joins
