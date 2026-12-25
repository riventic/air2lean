import ZigLean.Conc.Clock
import ZigLean.Conc.Base.Lock

/-!
# Proof rules for `Io.Group`

The operations of an `Io.Group` access its two words `token` and `state` (`ZigLean/Mem/Thread.lean`
§`Io.Group`): the thread that uses the group, atomically and plainly, and its tasks, atomically.

- **`GroupBlk g m`**: the 16 bytes at `g` are a group that can be accessed (live, aligned, writable).
- **`GroupCell g t ts m`**: thread `t` may use the group at `g`, whose tasks are `ts`. It is the
  clock fact of an invariant that has the group's bytes: every access to them happened before `t`,
  except the atomic accesses to the token by the tasks. Without tasks it is the ownership of the
  bytes (`GroupCell.of_owns`, `GroupCell.owns`), so a thread lends its bytes for the time that the
  group has tasks. Any step off the bytes keeps it (`GroupCell.step`), and so does a spawn, whose
  child may join the tasks (`GroupCell.fork`).
- **`Mem.Records W m m'`**: from `m` to `m'` only accesses to the bytes `W` were recorded.

With both facts each operation runs, records its accesses and keeps the cell
(`Thread.groupAdd_run`, `Thread.groupTake_run`); its end gives the bytes back
(`Thread.groupDone_run`). `WP.groupAsyncC`, `WP.groupAsyncCFail` and `WP.groupDeferC` are the
rules of `Io.Group.async`.
-/

namespace Zig

open Conc Proto

/-- From `m` to `m'` only accesses to the bytes `W` were recorded, by any thread, and clocks grew. -/
structure Mem.Records (W : Loc → Prop) (m m' : Mem) : Prop where
  eq : m' = { m with clocks := m'.clocks, footprint := m'.footprint, scOff := m'.scOff }
  size : m'.clocks.size = m.clocks.size
  clock : ∀ u : Nat, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true
  old : ∀ e ∈ m.footprint, e ∈ m'.footprint
  new : ∀ e ∈ m'.footprint, e ∈ m.footprint ∨
    ((∀ x, e.off ≤ x → x < e.off + e.len → W (e.block, x)) ∧ e.block < m.blocks.size)

namespace Mem.Records

variable {W : Loc → Prop} {m m₁ m' : Mem}

theorem refl (m : Mem) : m.Records W m :=
  ⟨rfl, rfl, fun _ => VClock.le_refl _, fun _ h => h, fun _ h => .inl h⟩

theorem blocks (h : m.Records W m') : m'.blocks = m.blocks := by rw [h.eq]
theorem atomics (h : m.Records W m') : m'.atomics = m.atomics := by rw [h.eq]
theorem threads (h : m.Records W m') : m'.threads = m.threads := by rw [h.eq]
theorem groups (h : m.Records W m') : m'.groups = m.groups := by rw [h.eq]
theorem current (h : m.Records W m') : m'.current = m.current := by rw [h.eq]
theorem waiters (h : m.Records W m') : m'.waiters = m.waiters := by rw [h.eq]
theorem woken (h : m.Records W m') : m'.woken = m.woken := by rw [h.eq]

theorem trans (h₁ : m.Records W m₁) (h₂ : m₁.Records W m') : m.Records W m' := by
  refine ⟨?_, h₂.size.trans h₁.size, fun u => VClock.le_trans (h₁.clock u) (h₂.clock u),
    fun e he => h₂.old e (h₁.old e he), fun e he => ?_⟩
  · have := h₂.eq; rw [h₁.eq] at this; exact this
  · rcases h₂.new e he with h | ⟨h, hb⟩
    · exact h₁.new e h
    · exact .inr ⟨h, h₁.blocks ▸ hb⟩

/-- The same records beside a new group table. -/
theorem withGroups (h : m.Records W m') (gs : Array (Ptr × GroupEntry)) (so so' : Array ThreadId) :
    Mem.Records W { m with scOff := so, groups := gs } { m' with scOff := so', groups := gs } :=
  ⟨by rw [h.eq], h.size, h.clock, h.old, h.new⟩

/-- The current thread's clock grew by a merge (`acquireClock`). -/
theorem acquire (m : Mem) (c : VClock) :
    m.Records W { m with clocks := m.clocks.set! m.current (VClock.merge (m.clocks[m.current]!) c) } := by
  refine ⟨rfl, by simp, fun u => ?_, fun _ h => h, fun _ h => .inl h⟩
  rw [getElem!_set!_ite]
  split
  · rename_i h; rw [h.1]; exact VClock.le_merge_left _ _
  · exact VClock.le_refl _

end Mem.Records

/-- The memory after a recorded access of thread `t`, which need not be the current one. -/
def Mem.recordAs (m : Mem) (t : ThreadId) (b : BlockId) (o n : Nat) (k : AccessKind) : Mem :=
  { ({ m with current := t } : Mem).recordAt b o n k with current := m.current }

theorem Mem.recordAs_clocks (m : Mem) (t : ThreadId) (b : BlockId) (o n : Nat) (k : AccessKind)
    (u : Nat) : (m.recordAs t b o n k).clocks[u]! =
      if u = t ∧ t < m.clocks.size then VClock.bump (m.clocks[t]!) t else m.clocks[u]! :=
  getElem!_set!_ite _ _ _ _

theorem Mem.recordAs_footprint {m : Mem} {t : ThreadId} {b : BlockId} {o n : Nat} {k : AccessKind}
    {e : FootprintEntry} : e ∈ (m.recordAs t b o n k).footprint ↔ e ∈ m.footprint ∨
      e = ⟨t, VClock.bump (m.clocks[t]!) t, b, o, n, k⟩ := by
  simp only [Mem.recordAs, Mem.recordAt, Array.mem_push]

theorem Mem.Records.recordAs {W : Loc → Prop} (m : Mem) {t : ThreadId} {b : BlockId} {o n : Nat}
    {k : AccessKind} (hb : b < m.blocks.size) (hW : ∀ x, o ≤ x → x < o + n → W (b, x)) :
    m.Records W (m.recordAs t b o n k) := by
  refine ⟨rfl, by simp [Mem.recordAs, Mem.recordAt], fun u => ?_,
    fun e he => Mem.recordAs_footprint.mpr (.inl he), fun e he => ?_⟩
  · rw [Mem.recordAs_clocks]
    split
    · rename_i h; rw [h.1]; exact VClock.le_bump _ _
    · exact VClock.le_refl _
  · rcases Mem.recordAs_footprint.mp he with he | rfl
    · exact .inl he
    · exact .inr ⟨hW, hb⟩

/-- `Thread.accessAs` at bytes that can be accessed, without a race. -/
theorem Thread.accessAs_run {m : Mem} {t : ThreadId} {p : Ptr} {n a : Nat} {k : AccessKind}
    {b : BlockId} {blk : Block} {o : Nat} (ha : m.access p n a = pure (b, blk, o))
    (hk : blk.kind ≠ .constGlobal) (hnr : NoRace { m with current := t } b o n k) :
    (Thread.accessAs t p n a k).run m = pure ((), m.recordAs t b o n k) := by
  have hw : m.accessW p n a = pure (b, blk, o) := by simp [Mem.accessW, ha, hk]
  have hr := recordAccess_run hnr
  unfold Thread.accessAs
  simp only [StateT.run_bind, StateT.run_get, pure_bind, ha, hw, ite_self]
  simp only [StateT.run_monadLift, monadLift_self, pure_bind, StateT.run_set, StateT.run_modify, bind_pure_comp, map_pure, hr]
  rfl

/-! ## The group's bytes -/

/-- The bytes of the group at `g`. -/
def GroupAt (g : Ptr) (l : Loc) : Prop :=
  g.block = some l.1 ∧ g.off.toNat ≤ l.2 ∧ l.2 < g.off.toNat + 16

/-- The access `e` touches the group at `g`. -/
def GroupHit (g : Ptr) (e : FootprintEntry) : Prop :=
  g.block = some e.block ∧ 0 < e.len ∧ g.off.toNat < e.off + e.len ∧ e.off < g.off.toNat + 16

/-- An access that touches the group touches one of its bytes. -/
theorem GroupHit.byte {g : Ptr} {e : FootprintEntry} (h : GroupHit g e) :
    ∃ x, e.off ≤ x ∧ x < e.off + e.len ∧ GroupAt g (e.block, x) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  by_cases hx : e.off ≤ g.off.toNat
  · exact ⟨g.off.toNat, hx, h3, h1, Nat.le_refl _, by simp only; omega⟩
  · exact ⟨e.off, Nat.le_refl _, by omega, h1, by simp only; omega, h4⟩

/-- The 16 bytes at `g` can be read and written, at a multiple of 8. -/
def GroupBlk (g : Ptr) (m : Mem) : Prop :=
  ∃ b blk, g.block = some b ∧ m.blocks[b]? = some blk ∧ blk.live = true ∧ 0 ≤ g.off ∧
    g.off.toNat + 16 ≤ blk.bytes.size ∧ (blk.addr + g.off.toNat) % 8 = 0 ∧
    blk.kind.mappedLo ≤ g.off.toNat ∧ blk.kind ≠ .constGlobal

theorem GroupBlk.of_blocks {g : Ptr} {m m' : Mem} (h : GroupBlk g m) (hb : m'.blocks = m.blocks) :
    GroupBlk g m' := by
  unfold GroupBlk; rw [hb]; exact h

/-- The access `e` to the group at `g` with the user `t` and the tasks `ts`: it happened before
`t` (and a plain one to the token before every task), or it is an atomic one of a task to the token. -/
def GroupAcc (g : Ptr) (t : ThreadId) (ts : List ThreadId) (m : Mem) (e : FootprintEntry) : Prop :=
  (VClock.le e.clock (m.clocks[t]!) = true ∧ (e.off < g.off.toNat + 8 → e.kind.isAtomic = true ∨
      ∀ u ∈ ts, VClock.le e.clock (m.clocks[u]!) = true)) ∨
    (e.kind.isAtomic = true ∧ e.off + e.len ≤ g.off.toNat + 8 ∧
      ∃ u ∈ ts, VClock.le e.clock (m.clocks[u]!) = true)

/-- **Thread `t` may use the group at `g`, whose tasks are `ts`** (module doc). -/
structure GroupCell (g : Ptr) (t : ThreadId) (ts : List ThreadId) (m : Mem) : Prop where
  user : t < m.clocks.size
  tasks : ∀ u ∈ ts, u < m.clocks.size
  acc : ∀ e ∈ m.footprint, GroupHit g e → GroupAcc g t ts m e

namespace GroupCell

variable {g : Ptr} {t : ThreadId} {ts : List ThreadId} {m m' : Mem}

/-- The clocks grow and each access to the group narrows an old one or is one that the cell allows. -/
theorem mono (h : GroupCell g t ts m) (hsz : m.clocks.size ≤ m'.clocks.size)
    (hcl : ∀ u < m.clocks.size, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true)
    (hfp : ∀ e ∈ m'.footprint, GroupHit g e →
      (∃ e₀ ∈ m.footprint, e.Narrows e₀) ∨ GroupAcc g t ts m' e) : GroupCell g t ts m' := by
  refine ⟨Nat.lt_of_lt_of_le h.user hsz, fun u hu => Nat.lt_of_lt_of_le (h.tasks u hu) hsz,
    fun e he hg => ?_⟩
  rcases hfp e he hg with ⟨e₀, he₀, -, hb, hk, ho, hl, hc⟩ | h'
  · obtain ⟨h1, h2, h3, h4⟩ := hg
    rcases h.acc e₀ he₀ ⟨hb ▸ h1, by omega, by omega, by omega⟩ with ⟨hle, htk⟩ | ⟨ha, hle, u, hu, hc'⟩
    · refine .inl ⟨VClock.le_trans hc (VClock.le_trans hle (hcl t h.user)), fun h8 => ?_⟩
      rcases htk (by omega) with ha | hall
      · exact .inl (hk ▸ ha)
      · exact .inr fun u hu => VClock.le_trans hc (VClock.le_trans (hall u hu) (hcl u (h.tasks u hu)))
    · exact .inr ⟨hk ▸ ha, by omega, u, hu,
        VClock.le_trans hc (VClock.le_trans hc' (hcl u (h.tasks u hu)))⟩
  · exact h'

/-- The same clocks and accesses. -/
theorem congr (h : GroupCell g t ts m) (hc : m'.clocks = m.clocks)
    (hf : m'.footprint = m.footprint) : GroupCell g t ts m' :=
  h.mono (by rw [hc]; exact Nat.le_refl _) (fun u _ => by rw [hc]; exact VClock.le_refl _)
    fun e he _ => .inl ⟨e, hf ▸ he, .refl e⟩

/-- The same tasks in another list. -/
theorem ofTasks {ts' : List ThreadId} (h : GroupCell g t ts m) (hts : ∀ u, u ∈ ts' ↔ u ∈ ts) :
    GroupCell g t ts' m :=
  ⟨h.user, fun u hu => h.tasks u ((hts u).mp hu), fun e he hg => (h.acc e he hg).imp
    (fun ⟨h1, h2⟩ => ⟨h1, fun h8 => (h2 h8).imp_right fun h u hu => h u ((hts u).mp hu)⟩)
    fun ⟨h1, h2, u, hu, h3⟩ => ⟨h1, h2, u, (hts u).mpr hu, h3⟩⟩

/-- **A step that has the group's bytes in its frame keeps the cell.** -/
theorem step {hF : Heap} (h : GroupCell g t ts m) (hs : FStepIn hF m m')
    (hb : ∀ l, GroupAt g l → hF l ≠ none) : GroupCell g t ts m' := by
  refine h.mono (Nat.le_of_eq hs.size.symm) (fun u _ => hs.clock u) fun e he hg => ?_
  rcases hs.fp e he with h' | ⟨-, hnt, -⟩
  · exact .inl h'
  · obtain ⟨x, h1, h2, hx⟩ := hg.byte
    exact absurd ⟨x, h1, h2, hb _ hx⟩ hnt.empty

/-- Accesses off the group's bytes keep the cell. -/
theorem records {W : Loc → Prop} (h : GroupCell g t ts m) (hs : m.Records W m')
    (hoff : ∀ l, W l → ¬ GroupAt g l) : GroupCell g t ts m' := by
  refine h.mono (Nat.le_of_eq hs.size.symm) (fun u _ => hs.clock u) fun e he hg => ?_
  rcases hs.new e he with h' | ⟨hw, -⟩
  · exact .inl ⟨e, h', .refl e⟩
  · obtain ⟨x, h1, h2, hx⟩ := hg.byte
    exact absurd hx (hoff _ (hw x h1 h2))

/-- The bytes' owner may use the group, which has no task. -/
theorem of_owns {h : Heap} (ho : m.Owns t h) (ht : t < m.clocks.size)
    (hb : ∀ l, GroupAt g l → h l ≠ none) : GroupCell g t [] m := by
  refine ⟨ht, nofun, fun e he hg => ?_⟩
  obtain ⟨x, h1, h2, hx⟩ := hg.byte
  exact .inl ⟨ho e he (.inl ⟨x, h1, h2, hb _ hx⟩), fun _ => .inr nofun⟩

/-- Every task has happened before the user: the group has no task, and its user owns the bytes. -/
theorem drain (h : GroupCell g t ts m)
    (hall : ∀ u ∈ ts, VClock.le (m.clocks[u]!) (m.clocks[t]!) = true) : GroupCell g t [] m :=
  ⟨h.user, nofun, fun e he hg => .inl ⟨by
    rcases h.acc e he hg with ⟨hle, -⟩ | ⟨-, -, u, hu, hle⟩
    · exact hle
    · exact VClock.le_trans hle (hall u hu), fun _ => .inr nofun⟩⟩

/-- The user of a group without tasks owns its bytes: every access to them happened before it. -/
theorem owns (h : GroupCell g t [] m) {hp : Heap} (hh : ∀ l, hp l ≠ none → GroupAt g l) :
    ∀ e ∈ m.footprint, e.Touches hp → VClock.le e.clock (m.clocks[t]!) = true := by
  intro e he ⟨x, h1, h2, h3⟩
  obtain ⟨hb, hx1, hx2⟩ := hh _ h3
  simp only at hx1 hx2
  rcases h.acc e he ⟨hb, by omega, by omega, by omega⟩ with ⟨hle, -⟩ | ⟨-, -, u, hu, -⟩
  · exact hle
  · cases hu

/-- **A spawn keeps the cell**, also with the child as one more task. -/
theorem fork {gt : Bool} {c : ThreadId} {ts' : List ThreadId} (h : GroupCell g t ts m)
    (hf : ((Thread.forkWith gt).run { m with current := t }).run = some (.ok (c, m')))
    (hsz : m.clocks.size = m.threads.size) (hts : ∀ u, u ∈ ts' ↔ u = c ∨ u ∈ ts) :
    GroupCell g t ts' m' := by
  rw [forkWith_run] at hf
  cases hf
  obtain ⟨hcl, hnew, -⟩ := Conc.fork_clocks (cs := m.clocks) h.user
  simp only [← hsz] at hts
  refine ⟨?_, fun u hu => ?_, fun e he hg => ?_⟩
  · simpa using Nat.lt_succ_of_lt h.user
  · simp only [Array.size_push, Array.size_set!]
    rcases (hts u).mp hu with rfl | hu
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (h.tasks u hu)
  · rcases h.acc e he hg with ⟨hle, htk⟩ | ⟨ha, hle, u, hu, hc⟩
    · refine .inl ⟨VClock.le_trans hle (hcl t h.user), fun h8 => (htk h8).imp_right fun hall u hu => ?_⟩
      rcases (hts u).mp hu with rfl | hu
      · exact VClock.le_trans hle hnew
      · exact VClock.le_trans (hall u hu) (hcl u (h.tasks u hu))
    · exact .inr ⟨ha, hle, u, (hts u).mpr (.inr hu), VClock.le_trans hc (hcl u (h.tasks u hu))⟩

/-- A join of any thread by any thread keeps the cell. -/
theorem join {u v : ThreadId} (h : GroupCell g t ts m)
    (hj : ((Thread.join u).run { m with current := v }).run = some (.ok ((), m'))) :
    GroupCell g t ts m' := by
  obtain ⟨-, -, -, rfl⟩ := join_eq hj
  refine h.mono (by simp) (fun w _ => ?_) fun e he _ => .inl ⟨e, he, .refl e⟩
  rw [getElem!_set!_ite]
  split
  · rename_i h; rw [h.1]; exact VClock.le_trans (VClock.le_bump _ _) (VClock.le_merge_left _ _)
  · exact VClock.le_refl _

/-- A recorded access that the cell allows keeps it. -/
theorem recordAs {v : ThreadId} {b : BlockId} {o n : Nat} {k : AccessKind} (h : GroupCell g t ts m)
    (hnew : GroupAcc g t ts (m.recordAs v b o n k) ⟨v, VClock.bump (m.clocks[v]!) v, b, o, n, k⟩) :
    GroupCell g t ts (m.recordAs v b o n k) := by
  refine h.mono (by simp [Mem.recordAs, Mem.recordAt]) (fun u _ => ?_) fun e he _ => ?_
  · rw [Mem.recordAs_clocks]
    split
    · rename_i h; rw [h.1]; exact VClock.le_bump _ _
    · exact VClock.le_refl _
  · rcases Mem.recordAs_footprint.mp he with he | rfl
    · exact .inl ⟨e, he, .refl e⟩
    · exact .inr hnew

/-- An atomic access to the token by the user or a task does not race, and keeps the cell. -/
theorem token {v : ThreadId} {b : BlockId} {k : AccessKind} (h : GroupCell g t ts m)
    (hv : v = t ∨ v ∈ ts) (hb : g.block = some b) (hk : k.isAtomic = true) :
    NoRace { m with current := v } b g.off.toNat 8 k ∧
      GroupCell g t ts (m.recordAs v b g.off.toNat 8 k) := by
  have hvs : v < m.clocks.size := hv.elim (fun e => e ▸ h.user) (h.tasks v)
  refine ⟨noRace_of_pos fun e he hbe hl h1 h2 => ?_, h.recordAs ?_⟩
  · subst hbe
    rcases h.acc e he ⟨hb, hl, h1, by omega⟩ with ⟨hle, htk⟩ | ⟨ha, -⟩
    · rcases htk h2 with ha | hall
      · exact .inr (by simp [racePair, ha, hk])
      · rcases hv with rfl | hv
        · exact .inl hle
        · exact .inl (hall v hv)
    · exact .inr (by simp [racePair, ha, hk])
  · have hle : VClock.le (VClock.bump (m.clocks[v]!) v)
        ((m.recordAs v b g.off.toNat 8 k).clocks[v]!) = true := by
      rw [Mem.recordAs_clocks, ite_eq_left ⟨rfl, hvs⟩]; exact VClock.le_refl _
    rcases hv with rfl | hv
    · exact .inl ⟨hle, fun _ => .inl hk⟩
    · exact .inr ⟨hk, Nat.le_refl _, v, hv, hle⟩

/-- The user's access to the `state`, or to any byte when the group has no task, does not race, and
keeps the cell. -/
theorem plain {b : BlockId} {o n : Nat} (k : AccessKind) (h : GroupCell g t ts m)
    (hb : g.block = some b) (hlo : g.off.toNat ≤ o) (hhi : o + n ≤ g.off.toNat + 16)
    (hts : g.off.toNat + 8 ≤ o ∨ ts = []) :
    NoRace { m with current := t } b o n k ∧ GroupCell g t ts (m.recordAs t b o n k) := by
  refine ⟨noRace_of_pos fun e he hbe hl h1 h2 => ?_, h.recordAs (.inl ⟨?_, fun h8 => ?_⟩)⟩
  · subst hbe
    rcases h.acc e he ⟨hb, hl, by omega, by omega⟩ with ⟨hle, -⟩ | ⟨-, hle, u, hu, -⟩
    · exact .inl hle
    · rcases hts with hts | rfl
      · omega
      · cases hu
  · rw [Mem.recordAs_clocks, ite_eq_left ⟨rfl, h.user⟩]; exact VClock.le_refl _
  · rcases hts with hts | rfl
    · simp only at h8; omega
    · exact .inr nofun

end GroupCell

/-! ## The accesses of the operations -/

namespace Conc
namespace Proto

theorem _root_.Zig.GroupBlk.access {g : Ptr} {m : Mem} (h : GroupBlk g m) :
    ∃ b blk, g.block = some b ∧ b < m.blocks.size ∧ blk.kind ≠ .constGlobal ∧
      m.access g 8 8 = pure (b, blk, g.off.toNat) ∧
      m.access (g.add 8) 8 8 = pure (b, blk, g.off.toNat + 8) := by
  obtain ⟨b, blk, hb, hblk, hl, h0, hsz, ha, hlo, hk⟩ := h
  have e : (g.add 8).off.toNat = g.off.toNat + 8 := by simp only [Ptr.add]; omega
  refine ⟨b, blk, hb, (Array.getElem?_eq_some_iff.mp hblk).1, hk,
    access_of hb hblk hl h0 (by omega) ha hlo, ?_⟩
  rw [← e]
  exact access_of (by simpa [Ptr.add] using hb) hblk hl (by simp only [Ptr.add]; omega)
    (by simp only [Ptr.add]; omega) (by rw [e]; omega) (by rw [e]; omega)

/-- An atomic access to the token, by the user or a task. -/
theorem Thread.groupToken_run {g : Ptr} {t v : ThreadId} {ts : List ThreadId} {m : Mem}
    {k : AccessKind} (hb : GroupBlk g m) (hc : GroupCell g t ts m) (hv : v = t ∨ v ∈ ts)
    (hk : k.isAtomic = true) :
    ∃ b, g.block = some b ∧
      (Thread.groupToken v g k).run m = pure ((), m.recordAs v b g.off.toNat 8 k) ∧
      m.Records (GroupAt g) (m.recordAs v b g.off.toNat 8 k) ∧
      GroupCell g t ts (m.recordAs v b g.off.toNat 8 k) := by
  obtain ⟨b, blk, hgb, hlt, hkc, ha, -⟩ := hb.access
  obtain ⟨hnr, hc'⟩ := hc.token hv hgb hk
  exact ⟨b, hgb, Thread.accessAs_run ha hkc hnr,
    .recordAs m hlt fun x h1 h2 => ⟨hgb, h1, by simp only; omega⟩, hc'⟩

theorem Thread.groupAddAccess_run {g : Ptr} {ts : List ThreadId} {m : Mem} {c : ThreadId}
    (hb : GroupBlk g m) (hc : GroupCell g m.current ts m) (hts : c ∈ ts) :
    ∃ m', (Thread.groupAddAccess g c).run m = pure ((), m') ∧ m.Records (GroupAt g) m' ∧
      GroupCell g m.current ts m' := by
  obtain ⟨b, -, h1, r1, c1⟩ := Thread.groupToken_run (k := .atomicWrite) hb hc (.inl rfl) rfl
  obtain ⟨b', -, h2, r2, c2⟩ := Thread.groupToken_run (k := .atomicRead) (hb.of_blocks r1.blocks) c1
    (.inr hts) rfl
  refine ⟨_, ?_, r1.trans r2, c2⟩
  unfold Thread.groupAddAccess
  simp only [StateT.run_bind, StateT.run_get, pure_bind, h1, h2]

theorem Thread.groupTakeAccess_run {g : Ptr} {ts : List ThreadId} {m : Mem} (empty : Bool)
    (hb : GroupBlk g m) (hc : GroupCell g m.current ts m) :
    ∃ m', (Thread.groupTakeAccess g empty).run m = pure ((), m') ∧ m.Records (GroupAt g) m' ∧
      GroupCell g m.current ts m' := by
  unfold Thread.groupTakeAccess
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases empty with
  | true =>
    obtain ⟨b, -, h1, r1, c1⟩ := Thread.groupToken_run (k := .atomicRead) hb hc (.inl rfl) rfl
    exact ⟨_, h1, r1, c1⟩
  | false =>
    obtain ⟨b, -, h1, r1, c1⟩ := Thread.groupToken_run (k := .atomicWrite) hb hc (.inl rfl) rfl
    obtain ⟨b', blk, hgb, hlt, hkc, -, ha⟩ := (hb.of_blocks r1.blocks).access
    obtain ⟨hnr, c2⟩ := c1.plain (o := g.off.toNat + 8) (n := 8) .write hgb (by omega) (by omega)
      (.inl (Nat.le_refl _))
    refine ⟨_, ?_, r1.trans (.recordAs _ hlt fun x h1 h2 => ⟨hgb, by simp only; omega, by
      simp only; omega⟩), c2⟩
    simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, h1, pure_bind]
    exact Thread.accessAs_run ha hkc hnr

/-- The tasks leave the group: afterwards each happened before the user. -/
theorem Thread.groupLeave_run {g : Ptr} {ts : List ThreadId} : ∀ (tids : List ThreadId) {m : Mem},
    (∀ u ∈ tids, u ∈ ts) → GroupBlk g m → GroupCell g m.current ts m →
    ∃ m', (Thread.groupLeave g tids).run m = pure ((), m') ∧ m.Records (GroupAt g) m' ∧
      GroupCell g m.current ts m' ∧
      (∀ u ∈ tids, VClock.le (m'.clocks[u]!) (m'.clocks[m.current]!) = true) ∧
      ∀ u : Nat, VClock.le (m.clocks[u]!) (m.clocks[m.current]!) = true →
        VClock.le (m'.clocks[u]!) (m'.clocks[m.current]!) = true
  | [], m, _, _, hc => ⟨m, rfl, .refl m, hc, nofun, fun _ h => h⟩
  | tid :: rest, m, hsub, hb, hc => by
    obtain ⟨b, -, h1, r1, c1⟩ := Thread.groupToken_run (k := .atomicWrite) hb hc
      (.inr (hsub tid (.head _))) rfl
    have htid := hc.tasks tid (hsub tid (.head _))
    have hcl := Mem.recordAs_clocks m tid b g.off.toNat 8 .atomicWrite
    generalize m.recordAs tid b g.off.toNat 8 .atomicWrite = m₁ at h1 r1 c1 hcl
    have hcur : m₁.current = m.current := r1.current
    let m₂ : Mem := { m₁ with
      clocks := m₁.clocks.set! m₁.current (VClock.merge (m₁.clocks[m₁.current]!) (m₁.clocks[tid]!)) }
    have r2 : m₁.Records (GroupAt g) m₂ := .acquire m₁ _
    have c2 : GroupCell g m₂.current ts m₂ := by
      rw [r2.current, hcur]; exact c1.records (W := fun _ => False)
        ⟨rfl, r2.size, r2.clock, fun _ h => h, fun _ h => .inl h⟩ nofun
    have hm₂ : ∀ u : Nat, m₂.clocks[u]! = if u = m.current then
        VClock.merge (m₁.clocks[m.current]!) (m₁.clocks[tid]!) else m₁.clocks[u]! := fun u => by
      have h : m.current < m₁.clocks.size := by rw [r1.size]; exact hc.user
      show (m₁.clocks.set! _ _)[u]! = _
      rw [getElem!_set!_ite, hcur]; simp [h]
    have hhead : VClock.le (m₂.clocks[tid]!) (m₂.clocks[m.current]!) = true := by
      rw [hm₂ tid, hm₂ m.current, ite_eq_left rfl]
      split
      · exact VClock.le_refl _
      · exact VClock.le_merge_right _ _
    obtain ⟨m', h3, r3, c3, hall, hkeep⟩ := groupLeave_run rest (m := m₂)
      (fun u hu => hsub u (.tail _ hu)) (hb.of_blocks (r2.blocks.trans r1.blocks)) c2
    have hc₂ : m₂.current = m.current := r2.current.trans hcur
    rw [hc₂] at c3 hall hkeep
    refine ⟨m', ?_, (r1.trans r2).trans r3, c3, fun u hu => ?_, fun u hu => ?_⟩
    · unfold Thread.groupLeave
      simp only [StateT.run_bind, h1, pure_bind, StateT.run_get]
      exact h3
    · rcases List.mem_cons.mp hu with rfl | hu
      · exact hkeep _ hhead
      · exact hall u hu
    · refine hkeep u ?_
      by_cases hut : u = tid
      · rw [hut]; exact hhead
      · by_cases huc : u = m.current
        · rw [huc]; exact VClock.le_refl _
        · rw [hm₂ u, ite_eq_right huc, hcl u, ite_eq_right (fun h => hut h.1)]
          exact VClock.le_trans hu ((r1.trans r2).clock _)

/-! ## The operations -/

/-- A fork keeps the groups' awaiters. -/
theorem Thread.fork_awaited {gated : Bool} {m m' : Mem} {c t : ThreadId} {g : Ptr}
    (h : ((Thread.forkWith gated).run { m with current := t }).run = some (.ok (c, m'))) :
    m'.groupAwaited g = m.groupAwaited g := by
  rw [Proto.forkWith_run] at h
  cases h
  rfl

/-- A group without an awaiter takes a new task of its user. -/
theorem Thread.groupAdd_run {m : Mem} {g : Ptr} {ts : List ThreadId} {c : ThreadId}
    (hna : m.groupAwaited g = false) (hb : GroupBlk g m) (hc : GroupCell g m.current ts m)
    (hts : c ∈ ts) :
    ∃ m', ((Thread.groupAdd g c).run m).run = some (.ok ((),
        { m' with scOff := m'.scOffIf true, groups := m'.groups.push (g, .task c) })) ∧
      m.Records (GroupAt g) m' ∧ GroupCell g m.current ts m' := by
  obtain ⟨m', h, r, c'⟩ := Thread.groupAddAccess_run hb hc hts
  refine ⟨m', ?_, r, c'⟩
  unfold Thread.groupAdd
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hna, Bool.false_eq_true, ↓reduceIte, h]
  rfl

/-- The take of a group without an awaiter by its user: the current thread is its awaiter now, if it
had a task. -/
theorem Thread.groupTake_run {m : Mem} {g : Ptr} {ts : List ThreadId}
    (hna : m.groupAwaited g = false) (hb : GroupBlk g m) (hc : GroupCell g m.current ts m) :
    ∃ m', ((Thread.groupTake g).run m).run = some (.ok (m.groupTasks g, { m' with
        scOff := m'.scOffIf true
        groups := (m.groups.filter fun e => e.1 != g) ++
          if (m.groupTasks g).isEmpty then #[] else #[(g, .awaiter m.current)] })) ∧
      m.Records (GroupAt g) m' ∧ GroupCell g m.current ts m' := by
  obtain ⟨m', h, r, c'⟩ := Thread.groupTakeAccess_run (m.groupTasks g).isEmpty hb hc
  refine ⟨m', ?_, r, c'⟩
  unfold Thread.groupTake
  have hg : m'.groupTasks g = m.groupTasks g := by unfold Mem.groupTasks; rw [r.groups]
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hna, Bool.false_eq_true, ↓reduceIte, h,
    hg, r.groups, r.current]
  rfl

/-- **The end of an await or a cancel** of the tasks `tids`, all that the group had: its user has
the group's bytes back. A thread that happened before the user still did. -/
theorem Thread.groupDone_run {m : Mem} {g : Ptr} {tids : Array ThreadId} (hb : GroupBlk g m)
    (hc : GroupCell g m.current tids.toList m) :
    ∃ m', ((Thread.groupDone g tids).run m).run = some (.ok ((),
        { m' with groups := m'.groups.filter (· != (g, .awaiter m'.current)) })) ∧
      m.Records (GroupAt g) m' ∧ GroupCell g m.current [] m' ∧
      ∀ u : Nat, VClock.le (m.clocks[u]!) (m.clocks[m.current]!) = true →
        VClock.le (m'.clocks[u]!) (m'.clocks[m.current]!) = true := by
  obtain ⟨m₁, h1, r1, c1, hall, hkeep⟩ := Thread.groupLeave_run tids.toList (fun _ h => h) hb hc
  have c1 := c1.drain hall
  unfold Thread.groupDone Thread.groupDoneAccess
  by_cases he : tids.isEmpty = true
  · refine ⟨m₁, ?_, r1, c1, hkeep⟩
    simp only [StateT.run_bind, h1, pure_bind, he, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rfl
  · obtain ⟨b, blk, hgb, hlt, hkc, ha, -⟩ := (hb.of_blocks r1.blocks).access
    obtain ⟨hnr, c2⟩ := c1.plain (o := g.off.toNat) (n := 8) .write hgb (Nat.le_refl _) (by omega)
      (.inr rfl)
    have h2 := Thread.accessAs_run ha hkc hnr
    refine ⟨_, ?_, r1.trans (.recordAs _ hlt fun x h1 h2 => ⟨hgb, h1, by simp only; omega⟩), c2,
      fun u hu => ?_⟩
    · simp only [StateT.run_bind, h1, pure_bind, he, Bool.not_false, ↓reduceIte, StateT.run_get,
        Thread.groupToken, r1.current, h2]
      rfl
    · rw [Mem.recordAs_clocks _ _ _ _ _ _ m.current, ite_eq_left ⟨rfl, c1.user⟩, Mem.recordAs_clocks]
      split
      · exact VClock.le_refl _
      · exact VClock.le_trans (hkeep u hu) (VClock.le_bump _ _)

/-! ## `Io.Group.async` -/

section

variable {Tgt γ σ : Type} {P : Proto Tgt γ} {t : ThreadId} {G : ThreadId → γ} {m : Mem} {n : Nat}

/-- The fork of a new task of the group at `g`, and its entry in the group. -/
theorem WP.groupAdd_forked {g : Ptr} {ts : List ThreadId} {gt : Bool} {child : ThreadId} {m' : Mem}
    {s : σ} {Q : Unit × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (hf : ((Thread.forkWith gt).run { m with current := t }).run = some (.ok (child, m')))
    (hsz : m.clocks.size = m.threads.size) (hna : m.groupAwaited g = false) (hb : GroupBlk g m)
    (hc : GroupCell g t ts m)
    (h : ∀ m₂, m'.Records (GroupAt g) m₂ → GroupCell g t (child :: ts) m₂ →
      Q ((), s) G { m₂ with
        scOff := m₂.scOffIf true, groups := m₂.groups.push (g, .task child) } n) :
    P.WP t ((Zig.callMC (Thread.groupAdd g child) : CM Tgt σ Unit).run s) Q G m' n := by
  have hc' := hc.fork (ts' := child :: ts) hf hsz fun u => List.mem_cons
  have hna' := (Thread.fork_awaited hf).trans hna
  rw [Proto.forkWith_run] at hf
  cases hf
  obtain ⟨m₂, hr, r, c₂⟩ := Thread.groupAdd_run hna' (hb.of_blocks rfl) hc' (.head _)
  exact WP.callMC_ok hr (by show m₂.threads.size = _; rw [r.threads]) (h m₂ r c₂)

/-- The thread outcome of `Io.Group.async(g, io, f, args)`: a spawn of `tgt`, which the group at
`g` records, or, when the environment's assignment fails (a proof with `Proto.spawnFails`), the
task in the caller (`fallback`). The caller uses the group (`GroupCell`), which no thread awaits
(`Mem.groupAwaited`); the new task is one of the group's tasks then. -/
theorem WP.groupAsyncCFail {g : Ptr} {io : Io} {tgt : Tgt} {fallback : ConcM Tgt Unit} {s : σ}
    {Q : Unit × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∃ gh, P.inv (upd G t gh) m ∧ ∀ G₁ m₁, G₁ t = gh → P.inv G₁ m₁ →
      (P.spawnFails = true →
        P.WP t ((Zig.callC fallback : CM Tgt σ Unit).run s) Q G₁ { m₁ with current := t } k) ∧
      ∃ g₀ ts, P.init tgt g₀ ∧ m₁.clocks.size = m₁.threads.size ∧ m₁.groupAwaited g = false ∧
        GroupBlk g m₁ ∧ GroupCell g t ts m₁ ∧ ∀ child m' m₂,
        (Thread.fork.run { m₁ with current := t }).run = some (.ok (child, m')) →
        m'.Records (GroupAt g) m₂ → GroupCell g t (child :: ts) m₂ →
        Q ((), s) (upd G₁ child g₀) { m₂ with
          scOff := m₂.scOffIf true, groups := m₂.groups.push (g, .task child) } k)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((Zig.groupAsyncC g io tgt fallback : CM Tgt σ Unit).run s) Q G m n := by
  unfold Zig.groupAsyncC
  simp only [StateT.run_bind]
  refine WP.bind (WP.bind (WP.sync (fun k hk => ?_) hcost))
  obtain ⟨gh, hi, hc⟩ := h k hk
  refine ⟨gh, hi, fun G₁ m₁ hg hi₁ _ => ?_⟩
  obtain ⟨hfail, g₀, ts, hg₀, hsz, hna, hb, hcl, hk'⟩ := hc G₁ m₁ hg hi₁
  refine ⟨fun hp e => WP.pure' (hfail hp), g₀, hg₀, fun child m' hf => WP.pure' ?_⟩
  dsimp only
  exact WP.groupAdd_forked hf hsz hna hb hcl fun m₂ => hk' child m' m₂ hf

/-- `WP.groupAsyncCFail` in a proof for `available` environments only. -/
theorem WP.groupAsyncC {g : Ptr} {io : Io} {tgt : Tgt} {fallback : ConcM Tgt Unit} {s : σ}
    {Q : Unit × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∃ gh, P.inv (upd G t gh) m ∧ ∀ G₁ m₁, G₁ t = gh → P.inv G₁ m₁ →
      ∃ g₀ ts, P.init tgt g₀ ∧ m₁.clocks.size = m₁.threads.size ∧ m₁.groupAwaited g = false ∧
        GroupBlk g m₁ ∧ GroupCell g t ts m₁ ∧ ∀ child m' m₂,
        (Thread.fork.run { m₁ with current := t }).run = some (.ok (child, m')) →
        m'.Records (GroupAt g) m₂ → GroupCell g t (child :: ts) m₂ →
        Q ((), s) (upd G₁ child g₀) { m₂ with
          scOff := m₂.scOffIf true, groups := m₂.groups.push (g, .task child) } k)
    (hsf : P.spawnFails = false := by rfl)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((Zig.groupAsyncC g io tgt fallback : CM Tgt σ Unit).run s) Q G m n :=
  WP.groupAsyncCFail (fun k hk => by
    obtain ⟨gh, hi, hc⟩ := h k hk
    exact ⟨gh, hi, fun G₁ m₁ hg hi₁ => ⟨(fun hp => by rw [hsf] at hp; cases hp), hc G₁ m₁ hg hi₁⟩⟩)
    hcost

/-- A deferred `Io.Group.async` task (`groupDeferC`): a gated spawn of `tgt`, which the group at
`g` records; the caller uses the group (`GroupCell`), which no thread awaits
(`Mem.groupAwaited`). In strict mode the task's ghost value satisfies `joins` (it waits at its
`gate`). -/
theorem WP.groupDeferC {g : Ptr} {io : Io} {tgt : Tgt} {s : σ}
    {Q : Unit × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∃ gh, P.inv (upd G t gh) m ∧ ∀ G₁ m₁, G₁ t = gh → P.inv G₁ m₁ →
      ∃ g₀ ts, P.init tgt g₀ ∧ (P.strict = true → P.joins g₀) ∧
        m₁.clocks.size = m₁.threads.size ∧ m₁.groupAwaited g = false ∧
        GroupBlk g m₁ ∧ GroupCell g t ts m₁ ∧ ∀ child m' m₂,
        (Thread.forkGated.run { m₁ with current := t }).run = some (.ok (child, m')) →
        m'.Records (GroupAt g) m₂ → GroupCell g t (child :: ts) m₂ →
        Q ((), s) (upd G₁ child g₀) { m₂ with
          scOff := m₂.scOffIf true, groups := m₂.groups.push (g, .task child) } k)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((Zig.groupDeferC g io tgt : CM Tgt σ Unit).run s) Q G m n := by
  unfold Zig.groupDeferC
  simp only [StateT.run_bind]
  refine WP.bind (WP.bind (WP.sync (fun k hk => ?_) hcost))
  obtain ⟨gh, hi, hc⟩ := h k hk
  refine ⟨gh, hi, fun G₁ m₁ hg hi₁ _ => ?_⟩
  obtain ⟨g₀, ts, hg₀, hj₀, hsz, hna, hb, hcl, hk'⟩ := hc G₁ m₁ hg hi₁
  refine ⟨g₀, hg₀, hj₀, fun child m' hf => WP.pure' ?_⟩
  exact WP.groupAdd_forked hf hsz hna hb hcl fun m₂ => hk' child m' m₂ hf

end

end Proto
end Conc

end Zig
