import ZigLean.Sep.Full.AutoWP

/-!
# `WP` rules of memory steps that use no fact of the protocol

A step whose run depends only on the memory (an item of a vector value, the free of a block that
no access races with) has one rule for every protocol: it is stated once here, as the rules of
`AutoWP.lean` are, on the step's normal form `ConcM.liftMem x` (`docs/proof-automation.md`, a
thread's run in a protocol), and registered for `fsym` (`AutoAll` imports this module).

- `WP.liftMem_vindex`: `vindex` of a vector value at an index below its length (as
  `vindex_step` of a thread's walk); its value as a fact.
- `WP.liftMem_free`: the free of a live block that is no `const` global and whose end races with
  no access (`Mem.freeRaces`); the continuation gets the run, so the run facts (`free_runFacts`)
  give what the free keeps.
-/

namespace Zig
namespace Conc
namespace Proto

open Full

variable {Tgt γ α : Type} {P : Proto Tgt γ} {t : ThreadId} {G : ThreadId → γ} {m : Mem}
  {n : Nat}

/-- **An item of a vector value** (`vindex`, as `vindex_step` of a thread's walk) at an index
below its length: no stop, its value as a fact. -/
theorem WP.liftMem_vindex {k : Nat} {a : Vector α k} {i : BitVec 64}
    {Q : α → (ThreadId → γ) → Mem → Nat → Prop} (hlt : i.toNat < k)
    (h : ∀ r, r = a[i.toNat] → Q r G m n) :
    P.WP t (ConcM.liftMem (StateT.lift (vindex a i) : MemM α) : ConcM Tgt α) Q G m n :=
  WP.liftMem_pure (v := a[i.toNat]) (m' := m) (by simp only [vindex, dif_pos hlt]; rfl) rfl
    (h _ rfl)

/-- What a free keeps: everything but the freed block's `live` flag. -/
@[fsym_run] theorem free_runFacts {m m' : Mem} {q : Ptr} {x : Unit}
    (h : ((free q).run m).run = some (.ok (x, m'))) :
    m'.threads = m.threads ∧ m'.current = m.current ∧ m'.footprint = m.footprint ∧
      m'.atomics = m.atomics ∧ m'.waiters = m.waiters ∧ m'.woken = m.woken ∧
      m'.groups = m.groups ∧ m'.blocks.size = m.blocks.size := by
  obtain ⟨_, _, _, _, rfl⟩ := free_ok h
  simp

/-- **A free of a live block** that is no `const` global and whose end races with no access
(`hnr`; `Mem.ClocksLe.freeRaces` at `main`'s end after its joins, `freeRaces_of_joined`): no
stop, no error. -/
theorem WP.liftMem_free {b : Nat} {blk : Block} {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (hb : m.blocks[b]? = some blk) (hl : blk.live = true) (hk : blk.kind ≠ .constGlobal)
    (hnr : m.freeRaces b blk.bytes.size = false)
    (h : ∀ m', ((free ⟨some b, 0⟩).run m).run = some (.ok ((), m')) → Q () G m' n) :
    P.WP t (ConcM.liftMem (free ⟨some b, 0⟩) : ConcM Tgt Unit) Q G m n := by
  have hr : ((free ⟨some b, 0⟩).run m).run =
      some (.ok ((), { m with blocks := m.blocks.set! b { blk with live := false } })) := by
    simp [free, hb, hl, hk, hnr, StateT.run, get, getThe, MonadStateOf.get, StateT.get, set,
      StateT.set, bind, StateT.bind, ExceptT.bind, ExceptT.mk, ExceptT.run, pure, ExceptT.pure,
      StateT.pure, ExceptT.bindCont]
  refine WP.liftMem (fun e he => by rw [hr] at he; cases he) (fun a m' he => ?_)
    fun hn => by rw [hr] at hn; cases hn
  rw [hr] at he
  cases he
  exact ⟨rfl, h _ hr⟩

attribute [fsym] WP.liftMem_vindex WP.liftMem_free

end Proto
end Conc
end Zig
