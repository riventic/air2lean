import ZigLean.Sep.Thread.ThreadTls

/-!
# The smallest goals of the open engine-ledger rows (docs/engine-ledger.md)

* `tls-instance-resource`: **no call contract covers a read of a `threadlocal`**. A `CTriple` speaks
  about every memory in which the thread holds the precondition. Which block is a thread's instance of
  a `threadlocal` is a fact of the memory's thread records, and no resource holds it: the same
  resources fit a memory whose record names no instance, and there `tlsPtr` is `.illegal`. So the slot
  contracts of `Io.Threaded` (`FnSpec`, a `CTriple`) are false of a function that begins with
  `Thread.current`. A row that closes deletes its theorem here.
-/

namespace SepAuto.LedgerOpen

open Zig Zig.FAssn Zig.Conc

/-- The thread records are no part of the resources: `m` with an empty record for its current thread
holds what `m` holds. -/
theorem noInstance {m : Mem} {r rF : Res} (hh : Holds m r rF) (hc : m.FConc)
    (ho : m.OwnsRes m.current r) :
    Holds (m.setTls m.current #[]) r rF ∧ (m.setTls m.current #[]).FConc ∧
      (m.setTls m.current #[]).OwnsRes (m.setTls m.current #[]).current r ∧
      ∀ key, (m.setTls m.current #[]).tlsInstance (m.setTls m.current #[]).current key = none := by
  refine ⟨Holds.congrMem (m := m) rfl rfl hh, hc, ho, fun key => ?_⟩
  have e : (m.setTls m.current #[]).tlsOf m.current = #[] := by
    simp only [Mem.tlsOf, Mem.setTls, Array.getElem?_modify, ↓reduceIte]
    cases m.threads[m.current]? <;> rfl
  show ((((m.setTls m.current #[]).tlsOf m.current).find? (·.1 == key)).map (·.2)) = none
  rw [e]; rfl

/-- **A call that begins with a read of a `threadlocal` meets no contract** whose precondition any
memory satisfies. -/
theorem tlsPtr_no_contract {Tgt α : Type} {P : FAssn} {Q : α → FAssn} {key : BlockId}
    {f : Ptr → ConcM Tgt α} {m : Mem} {r rF : Res} (hh : Holds m r rF) (hp : P r) (hc : m.FConc)
    (ho : m.OwnsRes m.current r) : ¬ CTriple P (ConcM.liftMem (tlsPtr key) >>= f) Q := by
  intro h
  obtain ⟨hh', hc', ho', hn⟩ := noInstance hh hc ho
  have hr := h 0 _ r rF hh' hp hc' ho'
  have e : (tlsPtr key).run (m.setTls m.current #[]) = throw .illegal := by
    simp only [tlsPtr, StateT.run_bind, StateT.run_get, pure_bind, hn key]; rfl
  have e' : (ConcM.liftMem (tlsPtr key) >>= f : ConcM Tgt α) 0 (m.setTls m.current #[]) =
      .leaf (some (.error .illegal)) := by
    show CoN.bind (.leaf ((tlsPtr key).run (m.setTls m.current #[]))) _ = _
    rw [e]; rfl
  rw [e'] at hr
  cases CTriple.Run.error_iff.mp hr

end SepAuto.LedgerOpen
