import ZigLean.Sep.Mem.Ops
import ZigLean.Sep.Core.Tame
import ZigLean.Sep.Thread.ThreadStep
import ZigLean.Os.Errno

/-!
# A libc call that may have changed `errno` (`ZigLean/Os/Errno.lean`)

`Os.errnoReturn f` ends such a call: the calling thread's `errno` cell gets an arbitrary value. The
cell is not in the heap (`BlockKind.mappedLo`), so every resource and every frame stays:
`FTotalTriple.errnoReturn` holds for every precondition, and `FTotalTriple.bind_errnoReturn` puts
the step behind a rule for the rest of the call. The step reads no recorded access and is a step
of the thread alone (`ThreadLocal.bind_errnoReturn`).
-/

namespace Zig

open FAssn Conc

/-- `errno` cell `b` with another value: its block, with 4 other bytes. -/
theorem Mem.setErrno_cases (m : Mem) (b : BlockId) (v : BitVec 32) :
    m.setErrno b v = m ∨ ∃ blk : Block, m.blocks[b]? = some blk ∧ blk.kind = .errno m.current ∧
      blk.bytes.size = 4 ∧
      m.setErrno b v = { m with blocks := m.blocks.set! b { blk with bytes := Enc.encode v } } := by
  unfold Mem.setErrno
  split
  · rename_i blk hb
    split
    · rename_i h; exact .inr ⟨blk, hb, h.1, h.2, rfl⟩
    · exact .inl rfl
  · exact .inl rfl

/-- A property of the memory after a change of `errno`: it holds for another position of the
oracle, and for other bytes of the thread's cell. -/
theorem Mem.changeErrno_ind {P : Mem → Prop} {m : Mem} (h0 : P m)
    (hn : ∀ n, P { m with arbitraryNext := n })
    (hb : ∀ n (b : BlockId) (blk : Block) (v : BitVec 32), m.blocks[b]? = some blk →
      blk.kind = .errno m.current → blk.bytes.size = 4 → (Enc.encode v).size = 4 →
      P { m with arbitraryNext := n, blocks := m.blocks.set! b { blk with bytes := Enc.encode v } }) :
    P m.changeErrno := by
  unfold Mem.changeErrno
  split
  · exact h0
  · rename_i b _
    rcases Mem.setErrno_cases ({ m with arbitraryNext := m.arbitraryNext + 1 } : Mem) b
        ((m.arbitrary.getD m.arbitraryNext 0).setWidth 32) with e | ⟨blk, h1, h2, h3, e⟩
    · rw [e]; exact hn _
    · rw [e]; exact hb _ b blk _ h1 h2 h3 (LawfulEnc.size_encode _)

/-- The heap has no byte of an `errno` cell, so other bytes there leave it as it is. -/
theorem Mem.heap_errno {m m' : Mem} {b : BlockId} {blk nb : Block} {t : ThreadId}
    (hb : m.blocks[b]? = some blk) (hbs : m'.blocks = m.blocks.set! b nb)
    (hk : blk.kind = .errno t) (hs : blk.bytes.size = 4)
    (hk' : nb.kind = .errno t) (hs' : nb.bytes.size = 4) : m'.heap = m.heap := by
  funext ⟨x, o⟩
  have hlt : b < m.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
  have hget : m'.blocks[x]? = if b = x then some nb else m.blocks[x]? := by
    rw [hbs, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
    by_cases e : b = x
    · subst e; simp [hlt]
    · simp [e]
  by_cases e : b = x
  · subst e
    rw [Mem.heap_of (by rw [hget, if_pos rfl]), Mem.heap_of hb, dif_neg, dif_neg]
    · rw [hk, hs]; rintro ⟨-, h1, h2⟩; simp only [BlockKind.mappedLo] at h2; omega
    · rw [hk', hs']; rintro ⟨-, h1, h2⟩; simp only [BlockKind.mappedLo] at h2; omega
  · unfold Mem.heap; dsimp only; rw [hget, if_neg e]

/-- **No resource owns `errno`**: what a memory holds, it holds after a change of the cell. -/
theorem Holds.changeErrno {m : Mem} {r rF : Res} (hh : Holds m r rF) :
    Holds m.changeErrno r rF := by
  refine Mem.changeErrno_ind (P := fun m' => Holds m' r rF) hh
    (fun n => Holds.congrMem (m := m) rfl rfl hh) fun n b blk v hb hk hs hv => ?_
  have hheap := Mem.heap_errno (m' := { m with arbitraryNext := n, blocks := m.blocks.set! b { blk with bytes := Enc.encode v } })
    (nb := { blk with bytes := Enc.encode v }) hb rfl hk hs hk hv
  have hkm : KMono m { m with arbitraryNext := n, blocks := m.blocks.set! b { blk with bytes := Enc.encode v } } :=
    KMono.set (blk' := { blk with bytes := Enc.encode v }) hb rfl (by rw [hk]; nofun) rfl
  refine ⟨hh.disj, hh.heap.of_whole (by unfold FMatch; rw [hheap]; exact hh.heap.whole) fun _ => id,
    hh.know.trans hkm, hh.knowF.trans hkm, hh.ghost.keep
      (KeepsExt.set (nb := { blk with bytes := Enc.encode v }) hb rfl (hv.trans hs.symm) rfl rfl)
      (by simp)
      (MemAuth.Keep.set (nb := { blk with bytes := Enc.encode v }) hb rfl rfl rfl
        (hv.trans hs.symm) rfl rfl rfl rfl)⟩

/-- A change of `errno` keeps the invariant of a sequential memory. -/
theorem _root_.Zig.Mem.FSeq.changeErrno {m : Mem} (hs : m.FSeq) : m.changeErrno.FSeq := by
  refine Mem.changeErrno_ind (P := Mem.FSeq) hs
    (fun n => ⟨⟨hs.1.single⟩, hs.2.1, hs.2.2⟩) fun n b blk v hb _ hsz hv => ?_
  exact ⟨⟨hs.1.single⟩, hs.2.1, LDMono.set (m := m) (nb := { blk with bytes := Enc.encode v }) hb id rfl
    (Nat.le_of_eq (hv.trans hsz.symm)) rfl (Nat.le_refl _) hs.2.2⟩

theorem _root_.Zig.Mem.changeErrno_size (m : Mem) : m.changeErrno.blocks.size = m.blocks.size :=
  Mem.changeErrno_ind (P := fun m' => m'.blocks.size = m.blocks.size) rfl (fun _ => rfl)
    fun _ _ _ _ _ _ _ _ => by simp

theorem Os.errnoReturn_run {α : Type} (f : Mem → α) (m : Mem) :
    (Os.errnoReturn f).run m = pure (f m.changeErrno, m.changeErrno) := rfl

/-- **The end of a libc call that may have changed `errno`** keeps every assertion. -/
theorem FTotalTriple.errnoReturn {α : Type} {f : Mem → α} {P : FAssn} {Q : α → FAssn}
    (hq : ∀ m r, P r → Q (f m) r) : FTotalTriple P (Os.errnoReturn f) Q :=
  FTotalTriple.of_run fun m r _ hh hp hs =>
    ⟨_, _, r, Os.errnoReturn_run f m, hh.changeErrno, hq _ r hp, hs.changeErrno⟩

/-- **A libc call that may have changed `errno`**, from the rule of the rest of the call. -/
theorem FTotalTriple.bind_errnoReturn {α β : Type} {c : MemM α} {f : α → Mem → β} {P : FAssn}
    {Q : α → FAssn} {Q' : β → FAssn} (hc : FTotalTriple P c Q)
    (hq : ∀ v m r, Q v r → Q' (f v m) r) :
    FTotalTriple P (c >>= fun v => Os.errnoReturn (f v)) Q' :=
  FTotalTriple.bind hc fun v => FTotalTriple.errnoReturn (hq v)

/-- A step of the thread for every frame that brings no byte to life. -/
theorem _root_.Zig.Mem.changeErrno_step (m : Mem) {hF hR : Heap} :
    FStepIn hF m m.changeErrno hR ∧ m.NoRevive m.changeErrno := by
  refine Mem.changeErrno_ind (P := fun m' => FStepIn hF m m' hR ∧ m.NoRevive m') ?_ (fun n => ?_)
    fun n b blk v hb hk hs hv => ?_
  · exact ⟨FStepIn.refl _ _, Mem.NoRevive.refl m⟩
  · exact ⟨.of_same fun _ h => h, fun _ _ _ h => h⟩
  · have h1 : FStepIn hF m { m with arbitraryNext := n } hR := .of_same fun _ h => h
    have h2 : FStepIn hF { m with arbitraryNext := n }
        { m with arbitraryNext := n, blocks := m.blocks.set! b { blk with bytes := Enc.encode v } } hR :=
      FStepIn.setBlock_of (m := { m with arbitraryNext := n })
        (nb := { blk with bytes := Enc.encode v }) hb rfl id fun l _ e _ ⟨blk', h1, h2⟩ => by
          rw [e] at h1; cases hb.symm.trans h1; exact Nat.le_trans h2 (Nat.le_of_eq (hs.trans hv.symm))
    refine ⟨h1.trans h2, fun b' x _ h => ?_⟩
    rwa [Mem.heap_errno (nb := { blk with bytes := Enc.encode v }) hb rfl hk hs hk hv] at h

theorem _root_.Zig.Mem.changeErrno_withFp (m : Mem) (F : Array FootprintEntry) :
    (m.withFp F).changeErrno = m.changeErrno.withFp F := by
  have he : (m.withFp F).errnoBlock = m.errnoBlock := rfl
  unfold Mem.changeErrno
  rw [he]
  cases m.errnoBlock with
  | none => rfl
  | some b =>
    have hg : (m.withFp F).blocks[b]? = m.blocks[b]? := rfl
    have hc : (m.withFp F).current = m.current := rfl
    simp only [Mem.setErrno, hg, hc]
    cases m.blocks[b]? with
    | none => rfl
    | some blk => dsimp only; split <;> rfl

namespace ThreadLocal

variable {α β : Type} {P : FAssn}

/-- **The end of a libc call that may have changed `errno`** is local after a local step. `f` may
not read the record of accesses. -/
theorem bind_errnoReturn {c : MemM α} {f : α → Mem → β} (hc : ThreadLocal P c)
    (hf : ∀ v m F, f v (m.withFp F) = f v m) :
    ThreadLocal P (c >>= fun v => Os.errnoReturn (f v)) := by
  intro m r rF hh hp hcm ho
  obtain ⟨hrun, hloc⟩ := hc m r rF hh hp hcm ho
  have hfn : ∀ v (m : Mem), f v m.changeErrno = f v m.noFp.changeErrno := fun v m => by
    conv => lhs; rw [show m = m.noFp.withFp m.footprint by simp [Mem.noFp, Mem.withFp]]
    rw [Mem.changeErrno_withFp, hf]
  have hen : ∀ m : Mem, m.changeErrno.noFp = m.noFp.changeErrno.noFp := fun m => by
    conv => lhs; rw [show m = m.noFp.withFp m.footprint by simp [Mem.noFp, Mem.withFp]]
    rw [Mem.changeErrno_withFp]; rfl
  refine ⟨?_, fun w m₂ e => ?_⟩
  · have key : ∀ m₀ : Mem, ((c >>= fun v => Os.errnoReturn (f v)).run m₀).run.map
        (Except.map fun p => (p.1, p.2.noFp)) =
        ((c.run m₀).run.map (Except.map fun p => (p.1, p.2.noFp))).map
          (Except.map fun p => (f p.1 p.2.changeErrno, p.2.changeErrno.noFp)) := fun m₀ => by
      rw [StateT.run_bind, ExceptT.run_bind]
      cases (c.run m₀).run with
      | none => rfl
      | some x =>
        cases x with
        | error => rfl
        | ok p =>
          show some (Except.ok (f p.1 p.2.changeErrno, p.2.changeErrno.noFp)) = _
          rw [hfn, hen]; rfl
    rw [key, key, hrun]
  · obtain ⟨v, m₁, e1, e2⟩ := Proto.MemM.bind_ok e
    obtain ⟨hst, hrev⟩ := hloc v m₁ e1
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.pure_inj (e2 : (Os.errnoReturn (f v)).run m₁ = _))
    obtain ⟨hst2, hrev2⟩ := m₁.changeErrno_step (hF := rF.owned) (hR := rF.shared.inter r.shared)
    exact ⟨hst.trans hst2, hrev.trans hst hrev2.revivesOwned hst2⟩

end ThreadLocal

end Zig
