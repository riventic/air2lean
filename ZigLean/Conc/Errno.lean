import ZigLean.Conc.Logic
import ZigLean.Mem.Lemmas

/-!
# A thread's start, await or cancel may change the caller's `errno`

std's code that starts a thread may store the caller's `errno` (`ConcM.syncErrno`,
`ZigLean/Conc/Call.lean`; premise OSK-02), whether the spawn succeeds or fails. This file has the
memory after that change (`Mem.changeErrno`) and the one rule for the step, `WP.syncErrno`. An
`await` or `cancel` of a group or a future ends with the same change, a memory step of the caller's
own turn: its rule is `WP.errnoReturn`, and `ErrnoStable.changeErrno` keeps the invariant.

**The protocol.** The thread goes on from a memory that satisfies the invariant, with other bytes in
its `errno` cell. `Proto.ErrnoStable` says that the invariant does not depend on the cell; then the
rule is `WP.sync`, word for word, and a proof sees the change only if it reads the cell. No
resource owns the cell's bytes (`BlockKind.mappedLo`), so the property follows from what a protocol
already has:

- a protocol with a lock keeps every step of a thread on its own part (`FLock.Fits.pstep`), and the
  change is one: `FLock.Fits.errnoStable`;
- a protocol over the threads' parts, with or without shared words: `ErrnoStable.of_fowned` (from
  `FOwned.changeErrno`), `ScWords.Of.errnoStable`;
- one that states its blocks itself names their kinds: `Mem.changeErrno_block`.

A protocol whose invariant fixes the value of an `errno` cell has no instance, and no rule for a
spawn applies to it.
-/

namespace Zig

/-! ## The memory after the change -/

namespace Mem

/-- `errno` cell `b` with another value: its block, with 4 other bytes. -/
theorem setErrno_cases (m : Mem) (b : BlockId) (v : BitVec 32) :
    m.setErrno b v = m ∨ ∃ blk : Block, m.blocks[b]? = some blk ∧ blk.kind = .errno m.current ∧
      blk.bytes.size = 4 ∧
      m.setErrno b v = { m with blocks := m.blocks.set! b { blk with bytes := Enc.encode v } } := by
  unfold setErrno
  split
  · rename_i blk hb
    split
    · rename_i h; exact .inr ⟨blk, hb, h.1, h.2, rfl⟩
    · exact .inl rfl
  · exact .inl rfl

/-- A property of the memory after a change of `errno`: it holds for another position of the
oracle, and for other bytes of the thread's cell. -/
theorem changeErrno_ind {P : Mem → Prop} {m : Mem} (h0 : P m)
    (hn : ∀ n, P { m with arbitraryNext := n })
    (hb : ∀ n (b : BlockId) (blk : Block) (v : BitVec 32), m.blocks[b]? = some blk →
      blk.kind = .errno m.current → blk.bytes.size = 4 → (Enc.encode v).size = 4 →
      P { m with arbitraryNext := n, blocks := m.blocks.set! b { blk with bytes := Enc.encode v } }) :
    P m.changeErrno := by
  unfold changeErrno
  split
  · exact h0
  · rename_i b _
    rcases setErrno_cases ({ m with arbitraryNext := m.arbitraryNext + 1 } : Mem) b
        ((m.arbitrary.getD m.arbitraryNext 0).setWidth 32) with e | ⟨blk, h1, h2, h3, e⟩
    · rw [e]; exact hn _
    · rw [e]; exact hb _ b blk _ h1 h2 h3 (LawfulEnc.size_encode _)

/-- A change of `errno` changes blocks and the oracle's position, nothing else. -/
theorem changeErrno_eq (m : Mem) :
    ∃ bs n, m.changeErrno = { m with blocks := bs, arbitraryNext := n } :=
  changeErrno_ind (P := fun m' => ∃ bs n, m' = { m with blocks := bs, arbitraryNext := n })
    ⟨_, _, rfl⟩ (fun _ => ⟨_, _, rfl⟩) fun _ _ _ _ _ _ _ _ => ⟨_, _, rfl⟩

theorem changeErrno_current (m : Mem) : m.changeErrno.current = m.current := by
  obtain ⟨_, _, e⟩ := m.changeErrno_eq; rw [e]

theorem changeErrno_threads (m : Mem) : m.changeErrno.threads = m.threads := by
  obtain ⟨_, _, e⟩ := m.changeErrno_eq; rw [e]

theorem changeErrno_size (m : Mem) : m.changeErrno.blocks.size = m.blocks.size :=
  changeErrno_ind (P := fun m' => m'.blocks.size = m.blocks.size) rfl (fun _ => rfl)
    fun _ _ _ _ _ _ _ _ => by simp

/-- Only the caller's `errno` cell changes: a block of another kind or size stays as it is. -/
theorem changeErrno_block {m : Mem} {b : BlockId} {blk : Block} (hb : m.blocks[b]? = some blk)
    (hk : blk.kind = .errno m.current → blk.bytes.size ≠ 4) :
    m.changeErrno.blocks[b]? = some blk := by
  refine changeErrno_ind (P := fun m' => m'.blocks[b]? = some blk) hb (fun _ => hb)
    fun _ b' blk' _ hb' hk' hs _ => ?_
  have hne : b' ≠ b := fun e => by
    subst e; cases hb.symm.trans hb'; exact hk hk' hs
  dsimp only
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne hne]
  exact hb

/-- A block after the change is an `errno` cell, or it was there before. -/
theorem of_changeErrno_block {m : Mem} {b : BlockId} {blk : Block}
    (hb : m.changeErrno.blocks[b]? = some blk) :
    m.blocks[b]? = some blk ∨ blk.kind = .errno m.current ∧ blk.bytes.size = 4 := by
  revert hb
  refine changeErrno_ind (P := fun m' => m'.blocks[b]? = some blk → m.blocks[b]? = some blk ∨
    blk.kind = .errno m.current ∧ blk.bytes.size = 4) .inl (fun _ => .inl)
    fun _ b' blk' _ _ hk' _ hv h => ?_
  dsimp only at h
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at h
  split at h
  · split at h
    · cases h; exact .inr ⟨hk', hv⟩
    · cases h
  · exact .inl h

/-- The change reads neither the clocks nor the threads. -/
theorem changeErrno_with (m : Mem) (cs : Array VClock) (ts : Array ThreadRec) (bn : Array VClock)
    (so : Array ThreadId) :
    ({ m with clocks := cs, threads := ts, born := bn, scOff := so } : Mem).changeErrno =
      { m.changeErrno with clocks := cs, threads := ts, born := bn, scOff := so } := by
  have he : ({ m with clocks := cs, threads := ts, born := bn, scOff := so } : Mem).errnoBlock =
      m.errnoBlock := rfl
  unfold changeErrno
  rw [he]
  cases m.errnoBlock with
  | none => rfl
  | some b =>
    simp only [setErrno]
    cases m.blocks[b]? with
    | none => rfl
    | some blk => dsimp only; split <;> rfl

end Mem

/-- **A fork and a change of the spawner's `errno` commute.** -/
theorem Thread.forkWith_changeErrno {gt : Bool} {m m' : Mem} {c : ThreadId}
    (h : ((Thread.forkWith gt).run m).run = some (.ok (c, m'))) :
    ((Thread.forkWith gt).run m.changeErrno).run = some (.ok (c, m'.changeErrno)) := by
  have run : ∀ m : Mem, ((Thread.forkWith gt).run m).run = some (.ok (m.threads.size, { m with
      clocks := (m.clocks.set! m.current (VClock.bump (m.clocks[m.current]!) m.current)).push
        (VClock.bump (m.clocks[m.current]!) m.current),
      threads := m.threads.push { spawner := m.current, joined := false, gated := gt },
      born := m.born.push (VClock.bump (m.clocks[m.current]!) m.current),
      scOff := if !gt && m.onSc m.current then m.scOff else m.scOff.push m.threads.size })) :=
    fun _ => rfl
  rw [run] at h
  cases h
  obtain ⟨_, _, e⟩ := m.changeErrno_eq
  refine (run _).trans (.trans ?_ (congrArg (fun x => some (Except.ok (m.threads.size, x)))
    (Mem.changeErrno_with m _ _ _ _).symm))
  rw [e]
  rfl

/-- The ops of `ConcM.syncErrno`: a thread's start, and the choice of how to run a task. -/
def SyncOp.Assigns {Tgt : Type} : SyncOp Tgt → Prop
  | .spawn _ | .spawnGated _ | .asyncChoice => True
  | _ => False

namespace Conc.Proto

variable {Tgt γ : Type}

/-- **The invariant does not depend on a thread's `errno`** (module doc): it holds after thread `t`
goes on and a libc call of `t` changed the cell. -/
class ErrnoStable (P : Proto Tgt γ) : Prop where
  keeps : ∀ (t : ThreadId) (G : ThreadId → γ) (m : Mem), t < m.threads.size → P.inv G m →
    P.inv G ({ m with current := t } : Mem).changeErrno

variable {P : Proto Tgt γ} {α : Type} {t : ThreadId} {G : ThreadId → γ} {m : Mem} {n : Nat}

/-- `ErrnoStable.keeps` for the current thread. -/
theorem ErrnoStable.changeErrno [P.ErrnoStable] (hi : P.inv G m) (ht : m.current < m.threads.size) :
    P.inv G m.changeErrno :=
  keeps m.current G m ht hi

/-- What holds of an op from the changed memory holds after the change if the op comes first. -/
theorem Step.changeErrno {op : SyncOp Tgt} (hop : op.Assigns)
    {K : op.Resp → (ThreadId → γ) → Mem → Prop}
    (h : P.Step t op G ({ m with current := t } : Mem).changeErrno K) :
    P.Step t op G m fun r G₁ m₁ => K r G₁ m₁.changeErrno := by
  have e : ({ ({ m with current := t } : Mem).changeErrno with current := t } : Mem) =
      ({ m with current := t } : Mem).changeErrno := by
    obtain ⟨_, _, e⟩ := ({ m with current := t } : Mem).changeErrno_eq
    rw [e]
  cases op with
  | spawn tgt =>
    simp only [Step] at h ⊢
    rw [e] at h
    obtain ⟨hf, g, hg, hk⟩ := h
    exact ⟨hf, g, hg, fun c m' hr => hk c _ (Thread.forkWith_changeErrno hr)⟩
  | spawnGated tgt =>
    simp only [Step] at h ⊢
    rw [e] at h
    obtain ⟨g, hg, hj, hk⟩ := h
    exact ⟨g, hg, hj, fun c m' hr => hk c _ (Thread.forkWith_changeErrno hr)⟩
  | asyncChoice =>
    simp only [Step] at h ⊢
    rw [e] at h
    exact h
  | _ => exact hop.elim

/-- The return of a libc call that may have changed the caller's `errno`. -/
theorem WP.errnoReturn {f : Mem → α} {Q : α → (ThreadId → γ) → Mem → Nat → Prop}
    (h : Q (f m.changeErrno) G m.changeErrno n) :
    P.WP t (ConcM.liftMem (Os.errnoReturn f) : ConcM Tgt α) Q G m n := by
  have hr : ((Os.errnoReturn f).run m).run = some (.ok (f m.changeErrno, m.changeErrno)) := rfl
  refine WP.liftMem (fun e he => ?_) (fun a m' he => ?_) fun he => ?_
  · rw [hr] at he; cases he
  · rw [hr] at he; cases he
    exact ⟨by rw [Mem.changeErrno_threads], h⟩
  · rw [hr] at he; cases he

/-- **The start of a thread that may change its spawner's `errno`** (`ConcM.syncErrno`): the rule
`WP.syncC`, for a protocol whose invariant does not depend on the cell. -/
theorem WP.syncErrno_charged [P.ErrnoStable] {op : SyncOp Tgt}
    {Q : op.Resp → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∃ g, P.inv (upd G t g) m ∧ P.Charged t op m.threads.size G g ∧
      ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ → t < m₁.threads.size →
        P.Step t op G₁ m₁ fun r G₂ m₂ => Q r G₂ m₂ k)
    (hop : op.Assigns := by exact True.intro) :
    P.WP t (ConcM.syncErrno op) Q G m n := by
  unfold ConcM.syncErrno
  refine WP.bind (WP.syncC fun k hk => ?_)
  obtain ⟨g, hi, hch, hs⟩ := h k hk
  exact ⟨g, hi, hch, fun G₁ m₁ hg hi₁ ht => Step.mono P (fun _ _ _ hq => WP.errnoReturn hq)
    (Step.changeErrno hop (hs G₁ _ hg (ErrnoStable.keeps t G₁ m₁ ht hi₁)
      (by rw [Mem.changeErrno_threads]; exact ht)))⟩

/-- `WP.syncErrno_charged` without a turn cost: the rule `WP.sync`. -/
theorem WP.syncErrno [P.ErrnoStable] {op : SyncOp Tgt}
    {Q : op.Resp → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∃ g, P.inv (upd G t g) m ∧ ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ →
      t < m₁.threads.size → P.Step t op G₁ m₁ fun r G₂ m₂ => Q r G₂ m₂ k)
    (hcost : P.cost = none := by first | rfl | assumption)
    (hop : op.Assigns := by exact True.intro) :
    P.WP t (ConcM.syncErrno op) Q G m n :=
  WP.syncErrno_charged (Charged.free hcost h) hop

end Conc.Proto
end Zig
