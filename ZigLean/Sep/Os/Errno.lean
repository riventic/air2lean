import ZigLean.Sep.Mem.Ops
import ZigLean.Sep.Core.Const
import ZigLean.Sep.Core.Tame
import ZigLean.Sep.Thread.ThreadStep
import ZigLean.Sep.Fsym.AutoAttr
import ZigLean.Conc.Errno

/-!
# A libc call that may have changed `errno` (`ZigLean/Os/Errno.lean`)

`Os.errnoReturn f` ends such a call: the calling thread's `errno` cell gets an arbitrary value. The
cell is not in the heap (`BlockKind.mappedLo`), so every resource and every frame stays:
`FTotalTriple.errnoReturn` holds for every precondition, and `FTotalTriple.bind_errnoReturn` puts
the step behind a rule for the rest of the call. The step reads no recorded access and is a step
of the thread alone (`ThreadLocal.bind_errnoReturn`).

**The program's own accesses.** `Os.errnoPtr` gives the persistent fact `errnoAt p t`: `p` is thread
`t`'s cell. With it and the running thread's token `cur t`,

* a store through `p` keeps every assertion (`FTotalTriple.errno_store`): no assertion names the
  value, so none can become false;
* a load through `p` returns some value (`FTotalTriple.errno_load`), and says nothing of it: a libc
  call since the last store may have changed it.

`t` is the running thread's in every rule. An access by another thread is `.illegal`
(`BlockKind.accessLo`), so it has no rule. A store of `undefined` has none either: the fact says that
the cell holds a value. The three steps are the thread's own (`ThreadLocal`), so `fsym` uses the
same rules in concurrent code.
-/

namespace Zig

open FAssn Conc

/-- **An `errno` cell with another value is one.** -/
theorem Block.ErrnoCell.set {blk : Block} {t : ThreadId} (h : blk.isErrnoOf t = true) (v : BitVec 32) :
    ({ blk with bytes := Enc.encode v } : Block).ErrnoCell t := by
  obtain ⟨hk, hl, -, ha⟩ := Block.isErrnoOf_iff.mp h
  exact ⟨Block.isErrnoOf_iff.mpr ⟨hk, hl, LawfulEnc.size_encode v, ha⟩, v, LawfulEnc.decode_encode v⟩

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

/-- Other bytes in an `errno` cell keep every resource and every frame. -/
theorem Holds.setErrnoCell {m : Mem} {r rF : Res} {b : BlockId} {blk : Block} {t : ThreadId}
    (hh : Holds m r rF) (hb : m.blocks[b]? = some blk) (hk : blk.kind = .errno t)
    (hs : blk.bytes.size = 4) (v : BitVec 32) :
    Holds { m with blocks := m.blocks.set! b { blk with bytes := Enc.encode v } } r rF := by
  have hv : (Enc.encode v).size = 4 := LawfulEnc.size_encode v
  have hheap := Mem.heap_errno (m' := { m with blocks := m.blocks.set! b { blk with bytes := Enc.encode v } })
    (nb := { blk with bytes := Enc.encode v }) hb rfl hk hs hk hv
  have hkm : KMono m { m with blocks := m.blocks.set! b { blk with bytes := Enc.encode v } } :=
    KMono.set (blk' := { blk with bytes := Enc.encode v }) hb rfl (by rw [hk]; nofun) rfl
      fun _ h => .set h.1 v
  exact ⟨hh.disj, hh.heap.of_whole (by unfold FMatch; rw [hheap]; exact hh.heap.whole) fun _ => id,
    hh.know.trans hkm, hh.knowF.trans hkm, hh.ghost.keep
      (KeepsExt.set (nb := { blk with bytes := Enc.encode v }) hb rfl (hv.trans hs.symm) rfl rfl)
      (by simp)
      (MemAuth.Keep.set (nb := { blk with bytes := Enc.encode v }) hb rfl rfl rfl
        (hv.trans hs.symm) rfl rfl rfl rfl)⟩

/-! ## The change of any thread's cell

The rules of a libc call change the running thread's cell. A stop of another thread `t` that goes on
after its call changes `t`'s: every fact below holds of any thread's cell, since each uses only
that the cell is one. -/

/-- `m` after a libc call of thread `t` may have changed `t`'s `errno` (`Mem.changeErrno`), with the
running thread as it was. -/
def _root_.Zig.Mem.changeErrnoOf (t : ThreadId) (m : Mem) : Mem :=
  { ({ m with current := t } : Mem).changeErrno with current := m.current }

theorem _root_.Zig.Mem.changeErrnoOf_self (m : Mem) : m.changeErrnoOf m.current = m.changeErrno := by
  obtain ⟨_, _, e⟩ := m.changeErrno_eq
  show { m.changeErrno with current := m.current } = m.changeErrno
  rw [e]

theorem _root_.Zig.Mem.changeErrnoOf_ind {t : ThreadId} {P : Mem → Prop} {m : Mem} (h0 : P m)
    (hn : ∀ n, P { m with arbitraryNext := n })
    (hb : ∀ n (b : BlockId) (blk : Block) (v : BitVec 32), m.blocks[b]? = some blk →
      blk.kind = .errno t → blk.bytes.size = 4 → (Enc.encode v).size = 4 →
      P { m with arbitraryNext := n, blocks := m.blocks.set! b { blk with bytes := Enc.encode v } }) :
    P (m.changeErrnoOf t) :=
  Mem.changeErrno_ind (m := { m with current := t })
    (P := fun m' => P { m' with current := m.current }) h0 hn hb

theorem _root_.Zig.Mem.changeErrnoOf_eq (m : Mem) (t : ThreadId) :
    ∃ bs n, m.changeErrnoOf t = { m with blocks := bs, arbitraryNext := n } := by
  obtain ⟨bs, n, e⟩ := ({ m with current := t } : Mem).changeErrno_eq
  exact ⟨bs, n, by unfold Mem.changeErrnoOf; rw [e]⟩

/-- The heap has no byte of an `errno` cell. -/
theorem _root_.Zig.Mem.heap_changeErrnoOf (m : Mem) (t : ThreadId) :
    (m.changeErrnoOf t).heap = m.heap :=
  Mem.changeErrnoOf_ind (P := fun m' => m'.heap = m.heap) rfl (fun _ => rfl)
    fun _ _ blk v hb hk hs hv =>
      Mem.heap_errno (nb := { blk with bytes := Enc.encode v }) hb rfl hk hs hk hv

/-- **No resource owns `errno`**: what a memory holds, it holds after a change of a cell. -/
theorem Holds.changeErrnoOf {m : Mem} {r rF : Res} (hh : Holds m r rF) (t : ThreadId) :
    Holds (m.changeErrnoOf t) r rF := by
  refine Mem.changeErrnoOf_ind (P := fun m' => Holds m' r rF) hh
    (fun n => Holds.congrMem (m := m) rfl rfl hh) fun n b blk v hb hk hs hv => ?_
  exact (Holds.congrMem (m := m) (m' := { m with arbitraryNext := n }) rfl rfl hh).setErrnoCell hb hk hs v

theorem Holds.changeErrno {m : Mem} {r rF : Res} (hh : Holds m r rF) :
    Holds m.changeErrno r rF := m.changeErrnoOf_self ▸ hh.changeErrnoOf m.current

/-- A change of `errno` keeps the layout of the live blocks. -/
theorem _root_.Zig.Mem.LiveLayout.changeErrnoOf {m : Mem} (h : m.LiveLayout) (t : ThreadId) :
    (m.changeErrnoOf t).LiveLayout :=
  Mem.changeErrnoOf_ind (P := Mem.LiveLayout) h (fun _ => h) fun n b blk v hb _ hsz hv =>
    LDMono.set (m := m) (m' := { m with arbitraryNext := n, blocks := m.blocks.set! b _ })
      (nb := { blk with bytes := Enc.encode v }) hb id rfl (Nat.le_of_eq (hv.trans hsz.symm)) rfl
      (Nat.le_refl _) id h

/-- A change of `errno` keeps the invariant of a sequential memory. -/
theorem _root_.Zig.Mem.FSeq.changeErrnoOf {m : Mem} (hs : m.FSeq) (t : ThreadId) :
    (m.changeErrnoOf t).FSeq := by
  obtain ⟨_, _, e⟩ := m.changeErrnoOf_eq t
  have hl := hs.2.2.changeErrnoOf t
  rw [e] at hl ⊢
  exact ⟨⟨hs.1.single⟩, hs.2.1, hl⟩

theorem _root_.Zig.Mem.FSeq.changeErrno {m : Mem} (hs : m.FSeq) : m.changeErrno.FSeq :=
  m.changeErrnoOf_self ▸ hs.changeErrnoOf m.current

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

/-- A step of the running thread, for every frame, that brings no byte to life. -/
theorem _root_.Zig.Mem.changeErrnoOf_step (t : ThreadId) (m : Mem) {hF hR : Heap} :
    FStepIn hF m (m.changeErrnoOf t) hR ∧ m.NoRevive (m.changeErrnoOf t) := by
  refine Mem.changeErrnoOf_ind (P := fun m' => FStepIn hF m m' hR ∧ m.NoRevive m') ?_ (fun n => ?_)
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

theorem _root_.Zig.Mem.changeErrno_step (m : Mem) {hF hR : Heap} :
    FStepIn hF m m.changeErrno hR ∧ m.NoRevive m.changeErrno :=
  m.changeErrnoOf_self ▸ m.changeErrnoOf_step m.current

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

/-- **The change of thread `t`'s `errno` as a step of the running thread** keeps every part: a
protocol that keeps a thread's steps on its own part keeps the change (`FLock.Fits.errnoStable`). -/
theorem FTTotalTriple.changeErrnoOf {P : FAssn} (t : ThreadId) :
    FTTotalTriple P (modify (Mem.changeErrnoOf t) : MemM PUnit) (fun _ => P) := by
  refine .ofSeq (FTotalTriple.of_run fun m r _ hh hp hs =>
      ⟨⟨⟩, m.changeErrnoOf t, r, rfl, hh.changeErrnoOf t, hp, hs.changeErrnoOf t⟩)
    (.intro fun m r rF _ _ _ _ => ⟨RunFp.modify' ?_, fun v m₀ e => ?_⟩)
  · exact congrArg (fun m' : Mem => { m' with current := m.current })
      (Mem.changeErrno_withFp { m.noFp with current := t } m.footprint)
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.pure_inj
      (e : (modify (Mem.changeErrnoOf t) : MemM PUnit).run m.noFp = _))
    exact m.noFp.changeErrnoOf_step t

/-- **The return of a libc call that may have changed `errno`**, as the last step of a model whose
value `v` is known: the thread's part stays as it is. -/
@[fsym] theorem FTTotalTriple.errnoReturn {α : Type} {v : α} :
    FTTotalTriple emp (Os.errnoReturn fun _ => v) (fun a => ⟪a = v⟫) :=
  .ofSeq (FTotalTriple.errnoReturn fun _ _ h => sep_emp.mp (sep_lift.mpr ⟨rfl, h⟩))
    (.bind_errnoReturn (c := pure ()) (f := fun _ _ => v) (.pure ()) fun _ _ _ => rfl)

/-! ## The cell's address -/

/-- The cell that `errnoBlock` finds is one of the running thread. -/
theorem _root_.Zig.Mem.errnoBlock_some {m : Mem} {b : BlockId} (h : m.errnoBlock = some b) :
    ∃ blk, m.blocks[b]? = some blk ∧ blk.isErrnoOf m.current = true := by
  unfold Mem.errnoBlock at h
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
  have := Array.find?_some he
  simp only [Bool.and_eq_true, Option.any_eq_true] at this
  exact this.2

/-- A libc call that may have changed `errno` leaves a value in the cell. -/
theorem _root_.Zig.Mem.changeErrno_kn {m : Mem} {b : BlockId} (h : m.errnoBlock = some b) :
    m.changeErrno.kn (.errno b m.current) := by
  obtain ⟨blk, hb, hc⟩ := Mem.errnoBlock_some h
  obtain ⟨hk, -, hs, -⟩ := Block.isErrnoOf_iff.mp hc
  have hlt : b < m.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
  refine ⟨{ blk with bytes := Enc.encode ((m.arbitrary.getD m.arbitraryNext 0).setWidth 32) }, ?_, .set hc _⟩
  simp only [Mem.changeErrno, h, Mem.setErrno, hb, hk, hs, and_self, ite_true]
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt hlt]

/-- The block of the running thread's new cell. -/
def _root_.Zig.Mem.errnoNew (m : Mem) : Block :=
  { bytes := Array.replicate 4 .undef, align := 4, kind := .errno m.current, live := true,
    addr := m.allocAddr (.errno m.current) 4 4 }

/-- The memory in which `errnoPtr` makes the running thread's cell: a new block, registered. -/
def _root_.Zig.Mem.newErrno (m : Mem) : Mem :=
  let m' := m.afterAlloc (.errno m.current) 4 4
  { m' with os := { m'.os with errno := m'.os.errno.push (m.current, m.blocks.size) } }

/-- The four cases of `errnoPtr`: the cell as it is, the cell with a new value, no room for a new cell,
a new cell. -/
theorem Os.errnoPtr_run (m : Mem) :
    (∃ b, m.errnoBlock = some b ∧ m.kn (.errno b m.current) ∧
      Os.errnoPtr.run m = pure (⟨some b, 0⟩, m)) ∨
    (∃ b, m.errnoBlock = some b ∧ Os.errnoPtr.run m = pure (⟨some b, 0⟩, m.changeErrno)) ∨
    (m.errnoBlock = none ∧ m.allocOk (.errno m.current) 4 4 = false ∧
      (Os.errnoPtr.run m).run = some (.error .stackOverflow)) ∨
    (m.errnoBlock = none ∧ m.allocOk (.errno m.current) 4 4 = true ∧
      Os.errnoPtr.run m = pure (⟨some m.blocks.size, 0⟩, m.newErrno.changeErrno)) := by
  cases h : m.errnoBlock with
  | some b =>
    obtain ⟨blk, hb, hc⟩ := Mem.errnoBlock_some h
    cases hw : blk.holdsWord with
    | true =>
      refine .inl ⟨b, rfl, ⟨blk, hb, hc, ?_⟩, ?_⟩
      · unfold Block.holdsWord at hw
        split at hw
        · rename_i v e; exact ⟨v, e⟩
        · cases hw
      · unfold Os.errnoPtr
        simp [StateT.run_bind, h, hb, hw]
    | false =>
      refine .inr (.inl ⟨b, rfl, ?_⟩)
      unfold Os.errnoPtr
      simp [StateT.run_bind, h, hb, hw, Os.errnoReturn_run]
  | none =>
    refine .inr (.inr ?_)
    cases hroom : m.allocOk (.errno m.current) 4 4 with
    | false =>
      refine .inl ⟨rfl, rfl, ?_⟩
      unfold Os.errnoPtr
      simp only [StateT.run_bind, StateT.run_get, pure_bind, h, ExceptT.run_bind, alloc_run_noRoom m hroom]
      rfl
    | true =>
      refine .inr ⟨rfl, rfl, ?_⟩
      unfold Os.errnoPtr
      simp only [StateT.run_bind, StateT.run_get, pure_bind, h, alloc_run_eq m hroom]
      rfl

/-- The new cell is the one that `errnoBlock` finds: before it there was none. -/
theorem _root_.Zig.Mem.newErrno_block {m : Mem} (h : m.errnoBlock = none) :
    m.newErrno.errnoBlock = some m.blocks.size := by
  have hnew : m.newErrno.blocks[m.blocks.size]?.any (·.isErrnoOf m.current) = true := by
    have e : m.newErrno.blocks[m.blocks.size]? = some m.errnoNew := Array.getElem?_push_size
    rw [e]
    exact Block.isErrnoOf_iff.mpr ⟨rfl, rfl, by simp [Mem.errnoNew], m.allocAddr_mod (.errno m.current) 4 4 (by decide)⟩
  have hold : ∀ e ∈ m.os.errno, (e.1 == m.current && m.blocks[e.2]?.any (·.isErrnoOf m.current)) = false := by
    unfold Mem.errnoBlock at h
    simp only [Option.map_eq_none_iff, Array.find?_eq_none] at h
    exact fun e he => by simpa using h e he
  have hpush : ∀ e : ThreadId × BlockId, e.2 ≠ m.blocks.size → m.newErrno.blocks[e.2]? = m.blocks[e.2]? := fun e he => by
    show (m.blocks.push _)[e.2]? = _
    rw [Array.getElem?_push, if_neg he]
  unfold Mem.errnoBlock
  rw [Option.map_eq_some_iff]
  show ∃ e, (m.os.errno.push (m.current, m.blocks.size)).find? (fun e => e.1 == m.current &&
    m.newErrno.blocks[e.2]?.any (·.isErrnoOf m.current)) = some e ∧ _
  cases hf : (m.os.errno.push (m.current, m.blocks.size)).find? (fun e => e.1 == m.current &&
    m.newErrno.blocks[e.2]?.any (·.isErrnoOf m.current)) with
  | none =>
    rw [Array.find?_eq_none] at hf
    exact absurd (by simpa using hnew) (hf (m.current, m.blocks.size) (Array.mem_push_self))
  | some e =>
    refine ⟨e, rfl, Classical.byContradiction fun hne => ?_⟩
    have hp := Array.find?_some hf
    rcases Array.mem_push.mp (Array.mem_of_find?_eq_some hf) with he | he
    · have := hold e he
      simp only [hpush e hne] at hp
      rw [this] at hp; cases hp
    · exact hne (by rw [he])

/-- A new cell gives no resource a byte: what the memory held, it holds. -/
theorem Holds.newErrno {m : Mem} {r rF : Res} (hh : Holds m r rF) : Holds m.newErrno r rF := by
  have hbs : m.newErrno.blocks = m.blocks.push m.errnoNew := rfl
  have hheap : m.newErrno.heap = m.heap := by
    funext l
    have e := Mem.heap_push m m.errnoNew l
    have e' : m.newErrno.heap l = ({ m with blocks := m.newErrno.blocks } : Mem).heap l := rfl
    rw [e', hbs, e]
    split
    · rename_i hl
      rw [dif_neg (by simp only [Mem.errnoNew, Array.size_replicate, BlockKind.mappedLo]; omega)]
      symm
      cases hc : m.heap l with
      | none => rfl
      | some c =>
        obtain ⟨blk, hb, -⟩ := Mem.heap_some hc
        exact absurd (Array.getElem?_eq_some_iff.mp hb).1 (by rw [hl]; exact Nat.lt_irrefl _)
    · rfl
  have hkm : KMono m m.newErrno := KMono.push hbs
  have hka : MemAuth.Keep m m.newErrno :=
    (MemAuth.Keep.allocOther (kind := .errno m.current) (size := 4) (align := 4) rfl).trans (.of_blocks rfl rfl rfl rfl)
  exact ⟨hh.disj, hh.heap.of_whole (by unfold FMatch; rw [hheap]; exact hh.heap.whole) fun _ => id,
    hh.know.trans hkm, hh.knowF.trans hkm, hh.ghost.keep (KeepsExt.push hbs) (by rw [hbs]; simp) hka⟩

theorem _root_.Zig.Mem.FSeq.newErrno {m : Mem} (hs : m.FSeq)
    (hroom : m.allocOk (.errno m.current) 4 4 = true) : m.newErrno.FSeq :=
  ⟨⟨hs.1.single⟩, hs.2.1, LDMono.alloc hroom rfl (by simp) rfl hs.2.2⟩

/-- A true fact joins a resource. -/
theorem errnoAt_intro {m : Mem} {r rF : Res} {b : BlockId} {t : ThreadId} {P : FAssn}
    (hh : Holds m r rF) (hp : P r) (hk : m.kn (.errno b t)) :
    ∃ r', Holds m r' rF ∧ (P ⋆ errnoAt ⟨some b, 0⟩ t) r' :=
  ⟨_, hh.addKnow (Know.sub_single hk), sep_comm ⟨⟨FHeap.empty, Know.single (.errno b t), Ghost.unit⟩, r,
    (FHeap.disjoint_empty _).symm, by rw [Know.union_comm]; simp [FHeap.empty_union, Ghost.unit_add], ⟨b, rfl, rfl, rfl, rfl⟩, hp⟩⟩

/-- **The address of `errno`** (`__error()`, `__errno_location()`; `ZigLean/Sep/Os/EnvClock.lean`): the
persistent fact that it is the running thread's cell. Partial: the model's cell is a block that the
first call makes, and with no room in the address space that is `.stackOverflow`, as for every block
of the runtime (STK-01). -/
@[fsym] theorem FTriple.errnoPtr {t : ThreadId} :
    FTriple (cur t) Os.errnoPtr (fun p => cur t ⋆ errnoAt p t) := by
  intro m r rF hh hp hs
  obtain rfl := hh.current (sep_emp.mpr hp)
  rcases Os.errnoPtr_run m with ⟨b, -, hk, e⟩ | ⟨b, hb, e⟩ | ⟨-, -, e⟩ | ⟨hb, hroom, e⟩
  · rw [e]
    obtain ⟨r', hh', hq⟩ := errnoAt_intro hh hp hk
    exact ⟨r', hh', hq, hs⟩
  · rw [e]
    obtain ⟨r', hh', hq⟩ := errnoAt_intro hh.changeErrno hp (Mem.changeErrno_kn hb)
    exact ⟨r', hh', hq, hs.changeErrno⟩
  · rw [e]
  · rw [e]
    obtain ⟨r', hh', hq⟩ := errnoAt_intro hh.newErrno.changeErrno hp
      (Mem.changeErrno_kn (Mem.newErrno_block hb))
    exact ⟨r', hh', hq, (hs.newErrno hroom).changeErrno⟩

/-! ## The program's loads and stores -/

/-- The block of a known cell. -/
theorem Holds.errnoAt {m : Mem} {r rF : Res} {p : Ptr} {t : ThreadId} {R : FAssn} (hh : Holds m r rF)
    (hp : (errnoAt p t ⋆ R) r) : ∃ b blk, p = ⟨some b, 0⟩ ∧ m.blocks[b]? = some blk ∧ blk.ErrnoCell t := by
  obtain ⟨r₁, r₂, -, rfl, ⟨b, rfl, -, hk, -⟩, -⟩ := hp
  obtain ⟨blk, hb, hc⟩ := hh.know (.errno b t) (.inl (by rw [hk]; rfl))
  exact ⟨b, blk, rfl, hb, hc⟩

/-- The access check of the running thread's `errno`. -/
theorem _root_.Zig.Block.ErrnoCell.access {m : Mem} {b : BlockId} {blk : Block} {a : Nat}
    (hb : m.blocks[b]? = some blk) (hc : blk.ErrnoCell m.current) (ha : a ∣ 4) :
    m.access ⟨some b, 0⟩ 4 a = pure (b, blk, 0) := by
  obtain ⟨hk, hl, hs, hA⟩ := Block.isErrnoOf_iff.mp hc.1
  exact access_of_live rfl hb hl (Int.le_refl _) (by simp [hs])
    (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans ha (by simpa using Nat.dvd_of_mod_eq_zero hA)))
    (by rw [hk]; simp)

/-- `T` with this encoding is `errno`'s type, a `c_int`. The rules below take it as a premise and are
stated for every `T`, as the other rules of a load and a store are: to match a rule about
`BitVec 32` with a command about another type, Lean unfolds both commands. -/
class IsCInt (T : Type) [i : Enc T] : Prop where
  eq : ∃ h : BitVec 32 = T, h ▸ (inferInstance : Enc (BitVec 32)) = i

instance : IsCInt (BitVec 32) := ⟨rfl, rfl⟩

/-- **A load of `errno` returns some value** (module doc). -/
@[fsym] theorem FTotalTriple.errno_load {T : Type} [Enc T] [IsCInt T] {p : Ptr} {t : ThreadId}
    {a : Nat} (ha : a ∣ 4) :
    FTotalTriple (cur t ⋆ errnoAt p t) (Zig.load T a p) (fun _ => cur t ⋆ errnoAt p t) :=
  .of_run fun m r rF hh hp hs => by
    obtain ⟨rfl, rfl⟩ := IsCInt.eq (T := T)
    obtain rfl := hh.current hp
    obtain ⟨b, blk, rfl, hb, hc⟩ := hh.errnoAt (sep_comm hp)
    obtain ⟨hk, -, hsz, -⟩ := Block.isErrnoOf_iff.mp hc.1
    obtain ⟨v, hv⟩ := hc.2
    refine ⟨v, _, r, load_run (α := BitVec 32) (hc.access hb ha) ?_ (by rw [hk]; nofun)
      (noRace_of_singleThread hs.1.single _ _ _ _), hh.recordAt _ _ _ _, hp,
      ⟨singleThread_recordAt hs.1.single _ _ _ _⟩, hs.2.1, LDMono.of_blocks rfl hs.2.2⟩
    show Enc.decode (blk.bytes.extract 0 (0 + 4)) = _
    rw [Nat.zero_add, ← hsz, Array.extract_size]; exact hv

/-- The memory after a store to an `errno` cell. -/
theorem _root_.Zig.Mem.write_errno (m : Mem) {b : BlockId} {blk : Block} (hs : blk.bytes.size = 4)
    (w : BitVec 32) : m.write b blk 0 (Enc.encode w) =
      { m with blocks := m.blocks.set! b { blk with bytes := Enc.encode w } } := by
  have hw : (Enc.encode w).size = 4 := LawfulEnc.size_encode w
  have e : writeBytes blk.bytes 0 (Enc.encode w) = Enc.encode w := by
    rw [writeBytes_eq, hw, hs]; simp [← hs]
  simp only [Mem.write, e]

/-- **A store to `errno` keeps every assertion** (module doc). -/
@[fsym] theorem FTotalTriple.errno_store {T : Type} [Enc T] [IsCInt T] {p : Ptr} {t : ThreadId}
    {a : Nat} (w : T) (ha : a ∣ 4) :
    FTotalTriple (cur t ⋆ errnoAt p t) (Zig.store a p w) (fun _ => cur t ⋆ errnoAt p t) :=
  .of_run fun m r rF hh hp hs => by
    obtain ⟨rfl, rfl⟩ := IsCInt.eq (T := T)
    obtain rfl := hh.current hp
    obtain ⟨b, blk, rfl, hb, hc⟩ := hh.errnoAt (sep_comm hp)
    obtain ⟨hk, -, hsz, -⟩ := Block.isErrnoOf_iff.mp hc.1
    have hw : (Enc.encode w).size = 4 := LawfulEnc.size_encode w
    refine ⟨(), _, r, store_run w (hc.access hb ha) (by rw [hk]; nofun)
      (noRace_of_singleThread hs.1.single _ _ _ _), ?_, hp, ?_⟩
    · rw [Mem.write_errno _ hsz]
      exact (hh.recordAt _ _ _ _).setErrnoCell hb hk hsz w
    · rw [Mem.write_errno _ hsz]
      exact ⟨⟨singleThread_recordAt hs.1.single b 0 _ .write⟩, hs.2.1,
        LDMono.set (m := m) (nb := { blk with bytes := Enc.encode w }) hb id rfl
          (Nat.le_of_eq (hw.trans hsz.symm)) rfl (Nat.le_refl _) id hs.2.2⟩

/-! ## Local to the thread -/

/-- An access to a thread's `errno` never races (`raceCheck`). -/
theorem noRace_errno {m : Mem} {b o n : Nat} {blk : Block} {t : ThreadId} {k : AccessKind}
    (hb : m.blocks[b]? = some blk) (hk : blk.kind = .errno t) : NoRace m b o n k := by
  have h : m.isErrno b = true := by
    obtain ⟨_, _, K, _, _⟩ := blk
    obtain rfl : K = .errno t := hk
    simp [Mem.isErrno, hb]
  unfold NoRace raceCheck
  rw [h, Bool.or_true, if_pos rfl]

/-- No resource owns a byte of an `errno` cell. -/
theorem Holds.errno_none {m : Mem} {r rF : Res} {b x : Nat} {blk : Block} {t : ThreadId}
    (hh : Holds m r rF) (hb : m.blocks[b]? = some blk) (hc : blk.ErrnoCell t) :
    rF.owned (b, x) = none := Classical.byContradiction fun h => by
  obtain ⟨⟨c, hc'⟩, -⟩ := hh.swap.live_of_owned h
  obtain ⟨hk, -, hs, -⟩ := Block.isErrnoOf_iff.mp hc.1
  obtain ⟨blk', hb', -, hx, -⟩ := Mem.heap_some hc'
  obtain ⟨blk'', hb'', hlo⟩ := Mem.heap_some_lo hc'
  rw [hb] at hb' hb''; cases hb'; cases hb''
  rw [hk] at hlo; simp only [BlockKind.mappedLo] at hlo; omega

namespace ThreadLocal

variable {P : FAssn} {p : Ptr} {t : ThreadId} {a : Nat}

/-- What a resource of `P` knows of the memory, for the providers below. -/
theorem errno_of (hw : Within (errnoAt p t) P) (ht : Within (cur t) P) {m : Mem} {r rF : Res}
    (hh : Holds m r rF) (hp : P r) :
    ∃ b blk, p = ⟨some b, 0⟩ ∧ m.blocks[b]? = some blk ∧ blk.ErrnoCell m.current := by
  obtain ⟨_, h1⟩ := ht r hp
  obtain ⟨_, h2⟩ := hw r hp
  obtain rfl := hh.current h1
  exact hh.errnoAt h2

/-- **A load of the thread's own `errno`** is local. -/
@[fsym_provider] theorem errno_load {T : Type} [Enc T] [IsCInt T] (hw : Within (errnoAt p t) P)
    (ht : Within (cur t) P) : ThreadLocal P (Zig.load T a p) := by
  obtain ⟨rfl, rfl⟩ := IsCInt.eq (T := T)
  refine intro fun m r rF hh hp hc ho => ?_
  obtain ⟨b, blk, rfl, hb, hce⟩ := errno_of hw ht hh hp
  have hk := (Block.isErrnoOf_iff.mp hce.1).1
  refine ⟨RunFp.load (T := BitVec 32) fun b' blk' o h => ?_, fun v m₀ e => ?_⟩
  · obtain ⟨hpb, -, -⟩ := access_at h
    cases hpb
    exact ⟨noRace_errno (m := m.noFp) hb hk, noRace_errno (m := m.noFp.withFp m.footprint) hb hk⟩
  · obtain ⟨b', blk', o, h, -, -, rfl⟩ := Proto.load_ok (m := m.noFp) e
    obtain ⟨hpb, -, -, hlt⟩ := access_at h
    cases hpb
    exact ⟨FStepIn.readAt_of hc.1 (fun x _ _ => hh.errno_none hb hce) hlt nofun,
      fun _ _ _ h => by rwa [Mem.heap_readAt] at h⟩

/-- **A store to the thread's own `errno`** is local. -/
@[fsym_provider] theorem errno_store {T : Type} [Enc T] [IsCInt T] {w : T} (hw : Within (errnoAt p t) P)
    (ht : Within (cur t) P) : ThreadLocal P (Zig.store a p w) := by
  obtain ⟨rfl, rfl⟩ := IsCInt.eq (T := T)
  refine intro fun m r rF hh hp hc ho => ?_
  obtain ⟨b, blk, rfl, hb, hce⟩ := errno_of hw ht hh hp
  obtain ⟨hk, -, hs, -⟩ := Block.isErrnoOf_iff.mp hce.1
  refine ⟨RunFp.storeBytes fun b' blk' o h => ?_, fun v m₀ e => ?_⟩
  · obtain ⟨hpb, -, -⟩ := access_at h
    cases hpb
    exact ⟨noRace_errno (m := m.noFp) hb hk, noRace_errno (m := m.noFp.withFp m.footprint) hb hk⟩
  · obtain ⟨b', blk', o, h, hK, -, rfl⟩ := Proto.storeBytes_ok (m := m.noFp) e
    obtain ⟨hpb, rfl, hblk, hlt⟩ := access_at h
    cases hpb
    obtain rfl : blk = blk' := Option.some.inj (hb.symm.trans hblk)
    refine ⟨(FStepIn.recordAt_of (m := m.noFp) hc.1 (fun x _ _ => hh.errno_none hb hce) hlt
      fun _ ⟨blk'', h1, h2⟩ => ?_).trans (FStepIn.write (m := m.noFp.recordAt b 0 _ .write) hb _ _),
      fun b'' x _ h => ?_⟩
    · cases hb.symm.trans h1; exact hK h2
    · show m.heap (b'', x) ≠ none
      rw [show ((0 : Int).toNat) = 0 from rfl, Mem.write_errno _ hs] at h
      rwa [Mem.heap_errno (m := m) (nb := { blk with bytes := Enc.encode w }) hb rfl hk hs hk
        (LawfulEnc.size_encode w)] at h

/-- **The address of the thread's own `errno`** is local. -/
theorem errnoPtr : ThreadLocal P Os.errnoPtr := by
  refine intro fun m r rF hh hp hc ho => ⟨?_, fun v m₀ e => ?_⟩
  · unfold Os.errnoPtr
    refine RunFp.get_bind rfl ?_
    split
    · split
      · exact RunFp.pure _
      · exact RunFp.bind (RunFp.modify' (Mem.changeErrno_withFp _ _)) fun _ _ _ =>
          RunFp.get_bind rfl (RunFp.pure _)
    · refine RunFp.bind (RunFp.alloc _ _ _) fun _ _ _ => RunFp.bind (RunFp.modify' rfl) fun _ _ _ =>
        RunFp.bind (RunFp.modify' (Mem.changeErrno_withFp _ _)) fun _ _ _ =>
          RunFp.get_bind rfl (RunFp.pure _)
  · rcases Os.errnoPtr_run m.noFp with ⟨b, -, -, e'⟩ | ⟨b, -, e'⟩ | ⟨-, -, e'⟩ | ⟨-, -, e'⟩
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.pure_inj (e'.symm.trans e))
      exact ⟨FStepIn.refl _ _, Mem.NoRevive.refl _⟩
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.pure_inj (e'.symm.trans e))
      exact m.noFp.changeErrno_step
    · rw [e] at e'; cases e'
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.pure_inj (e'.symm.trans e))
      obtain ⟨h1, h2⟩ := m.noFp.newErrno.changeErrno_step (hF := rF.owned) (hR := rF.shared.inter r.shared)
      have h0 : FStepIn rF.owned m.noFp m.noFp.newErrno (rF.shared.inter r.shared) :=
        (FStepIn.afterAlloc m.noFp rF.owned (.errno m.noFp.current) 4 4).reads.trans
          (.of_same fun _ h => h)
      exact ⟨h0.trans h1, (Mem.NoRevive.push rfl).trans (by simp [Mem.newErrno, Mem.afterAlloc, Mem.noFp]) h2⟩

end ThreadLocal

attribute [fsym_provider] ThreadLocal.errnoPtr
attribute [fsym_atom] errnoAt

/-- The fact owns nothing: it can be used any number of times (`Persistent.dup`). -/
theorem Persistent.errnoAt {p : Ptr} {t : ThreadId} : Persistent (Zig.errnoAt p t) :=
  fun _ ⟨_, _, h, _, hg⟩ => ⟨h, hg⟩

/-- The fact can be forgotten. -/
@[fsym_drop] theorem EUpd.errnoAt_drop {p : Ptr} {t : ThreadId} {R : FAssn} :
    EUpd (errnoAt p t ⋆ R) R := Persistent.errnoAt.drop

end Zig
