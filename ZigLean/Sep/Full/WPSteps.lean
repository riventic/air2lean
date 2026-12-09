import ZigLean.Sep.Full.AutoWP

/-!
# `WP` rules of memory steps that use no fact of the protocol

A step whose run depends only on the memory (an item of a vector value, the free of a block that
no access races with) has one rule for every protocol: it is stated once here, as the rules of
`AutoWP.lean` are, on the step's normal form `ConcM.liftMem x` (`docs/proof-automation.md`, a
thread's run in a protocol), and registered for `fsym` (`AutoAll` imports this module).

- `WP.liftMem_vindexOf`: `vindexOf` of a vector value at an index (a `usize` of any width)
  below its length (as `vindexOf_step` of a thread's walk); its value as a fact.
  `WP.liftMem_vindex` is its 64-bit instance. An item of a literal vector
  (`#v[a, b, c][2]`) is normalized to the item (`fsym_norm`, `fsym_arith`).
- `WP.liftMem_free`: the free of a block that may be freed (`Mem.Freeable`: live, no `const`
  global, its end races with no access). A client proves `Mem.Freeable` by a lemma passed to
  `fsym` (`Mem.Freeable.of_clocksLe` at `main`'s end after its joins; `Mem.Freeable.intro` with
  a fact of `Mem.freeRaces`, `freeRaces_of_joined`; a protocol's own from its invariant): a
  proposition of its own, as an equation (`m.blocks[b]? = some blk`) is a rewrite for `fsym`,
  not a lemma's conclusion. The continuation gets the run, so the run facts
  (`free_runFacts`, `free_clocks`) give what the free keeps.
-/

namespace Zig
namespace Conc
namespace Proto

open Full

variable {Tgt γ α : Type} {P : Proto Tgt γ} {t : ThreadId} {G : ThreadId → γ} {m : Mem}
  {n : Nat}

/-- **An item of a vector value** (`vindex`, as `vindex_step` of a thread's walk) at an index
below its length: no stop, its value as a fact. The vector is read through `ha`: a fact of the
context that gives its value (`nextOf st = #v[…]` of a loaded struct, which the walk does not
substitute: its left side is no local), else the vector itself (`rfl`). The index is a `usize`
of any width (`vindexOf`); `WP.liftMem_vindex` is the 64-bit instance. -/
theorem WP.liftMem_vindexOf {k w : Nat} {a b : Vector α k} {i : BitVec w}
    {Q : α → (ThreadId → γ) → Mem → Nat → Prop} (ha : a = b) (hlt : i.toNat < k)
    (h : ∀ r, r = b[i.toNat] → Q r G m n) :
    P.WP t (ConcM.liftMem (StateT.lift (vindexOf a i) : MemM α) : ConcM Tgt α) Q G m n :=
  WP.liftMem_pure (v := b[i.toNat]) (m' := m) (by subst ha; unfold vindexOf; rw [dif_pos hlt]; rfl)
    rfl (h _ rfl)

theorem WP.liftMem_vindex {k : Nat} {a b : Vector α k} {i : BitVec 64}
    {Q : α → (ThreadId → γ) → Mem → Nat → Prop} (ha : a = b) (hlt : i.toNat < k)
    (h : ∀ r, r = b[i.toNat] → Q r G m n) :
    P.WP t (ConcM.liftMem (StateT.lift (vindex a i) : MemM α) : ConcM Tgt α) Q G m n :=
  WP.liftMem_vindexOf ha hlt h

-- an item of a literal vector is that item (`#v[a, b, c][2]` is `c`)
attribute [fsym_norm, fsym_arith] Vector.getElem_mk List.getElem_toArray List.getElem_cons_zero
  List.getElem_cons_succ

/-- Block `b` of `m` may be freed (`free ⟨some b, 0⟩` gives no error): it is live, it is no
`const` global, and its end races with no access (`Mem.freeRaces`). -/
def _root_.Zig.Mem.Freeable (m : Mem) (b : Nat) : Prop :=
  ∃ blk, m.blocks[b]? = some blk ∧ blk.live = true ∧ blk.kind ≠ .constGlobal ∧
    m.freeRaces b blk.bytes.size = false

theorem _root_.Zig.Mem.Freeable.intro {m : Mem} {b : Nat} {blk : Block}
    (hb : m.blocks[b]? = some blk) (hl : blk.live = true) (hk : blk.kind ≠ .constGlobal)
    (hnr : m.freeRaces b blk.bytes.size = false) : m.Freeable b :=
  ⟨blk, hb, hl, hk, hnr⟩

/-- After the joins (`Mem.ClocksLe`: every clock below the current thread's) the end of a block
races with no access. -/
theorem _root_.Zig.Mem.Freeable.of_clocksLe {m : Mem} {b : Nat} {blk : Block}
    (hb : m.blocks[b]? = some blk) (hl : blk.live = true) (hk : blk.kind ≠ .constGlobal)
    (hc : m.ClocksLe) : m.Freeable b :=
  ⟨blk, hb, hl, hk, hc.freeRaces _ _⟩

/-- What a free keeps: everything but the freed block's `live` flag. -/
@[fsym_run] theorem free_runFacts {m m' : Mem} {q : Ptr} {x : Unit}
    (h : ((free q).run m).run = some (.ok (x, m'))) :
    m'.threads = m.threads ∧ m'.current = m.current ∧ m'.footprint = m.footprint ∧
      m'.atomics = m.atomics ∧ m'.waiters = m.waiters ∧ m'.woken = m.woken ∧
      m'.groups = m.groups ∧ m'.blocks.size = m.blocks.size := by
  obtain ⟨_, _, _, _, rfl⟩ := free_ok h
  simp

/-- **A free of a block that may be freed** (`Mem.Freeable`): no stop, no error. -/
theorem WP.liftMem_free {b : Nat} {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (hf : m.Freeable b)
    (h : ∀ m', ((free ⟨some b, 0⟩).run m).run = some (.ok ((), m')) → Q () G m' n) :
    P.WP t (ConcM.liftMem (free ⟨some b, 0⟩) : ConcM Tgt Unit) Q G m n := by
  obtain ⟨blk, hb, hl, hk, hnr⟩ := hf
  have hr' : (free ⟨some b, 0⟩).run m =
      pure ((), { m with blocks := m.blocks.set! b { blk with live := false } }) := by
    simp [free, hb, hl, hk, hnr, zig_unfold, set, StateT.set, MonadStateOf.set]
  have hr : ((free ⟨some b, 0⟩).run m).run =
      some (.ok ((), { m with blocks := m.blocks.set! b { blk with live := false } })) := by
    rw [hr']; rfl
  refine WP.liftMem (fun e he => by rw [hr] at he; cases he) (fun a m' he => ?_)
    fun hn => by rw [hr] at hn; cases hn
  rw [hr] at he
  cases he
  exact ⟨rfl, h _ hr⟩

attribute [fsym] WP.liftMem_vindexOf WP.liftMem_vindex WP.liftMem_free

end Proto
end Conc
end Zig
