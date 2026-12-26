import ZigLean.Conc.Clock
import ZigLean.Conc.Base.Lock

/-!
# Proof rules for `Io.Group`

The operations of an `Io.Group` access its two words `token` and `state` (`ZigLean/Mem/Thread.lean`
§`Io.Group`): the thread that uses the group, atomically and plainly, and its tasks, atomically. The
token says whether the group has tasks.

- **`GroupBlk g v m`**: the 16 bytes at `g` are a group that can be accessed (live, aligned,
  writable) and holds the token `v` (`groupBytes`): `none`, or the last task.
- **`GroupCell g t ts m`**: thread `t` may use the group at `g`, whose tasks are `ts`. It is the
  clock fact of an invariant that has the group's bytes: every access to them happened before `t`,
  except the atomic accesses to the token by the tasks. Without tasks it is the ownership of the
  bytes (`GroupCell.of_owns`, `GroupCell.owns`), so a thread lends its bytes for the time that the
  group has tasks. Any step off the bytes keeps it (`GroupCell.step`), and so does a spawn, whose
  child may join the tasks (`GroupCell.fork`).
- **`Mem.Records W m m'`**: from `m` to `m'` only accesses of the current thread to the bytes `W` were
  recorded.
- **`Mem.setGroup m g v`**: `m` with the token `v` in the group at `g`; `m` itself if the group has it.

With the facts each operation runs, records its accesses and keeps the cell
(`Thread.groupAdd_run`, `Thread.groupTake_run`, `Thread.groupDone_run`). Only a new task of a group and the end
of its await change the token. `WP.groupAsyncC`, `WP.groupAsyncCFail` and `WP.groupDeferC` are the
rules of `Io.Group.async`, `WP.groupTask` the one of a task.
-/

namespace Zig

open Conc Proto

/-- From `m` to `m'` only accesses of the current thread to the bytes `W` were recorded, and its
clock grew. -/
structure Mem.Records (W : Loc → Prop) (m m' : Mem) : Prop where
  eq : m' = { m with clocks := m'.clocks, footprint := m'.footprint, scOff := m'.scOff }
  size : m'.clocks.size = m.clocks.size
  clock : ∀ u : Nat, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true
  others : ∀ u : Nat, u ≠ m.current → m'.clocks[u]! = m.clocks[u]!
  old : ∀ e ∈ m.footprint, e ∈ m'.footprint
  new : ∀ e ∈ m'.footprint, e ∈ m.footprint ∨
    ((∀ x, e.off ≤ x → x < e.off + e.len → W (e.block, x)) ∧ e.block < m.blocks.size)

namespace Mem.Records

variable {W : Loc → Prop} {m m₁ m' : Mem}

theorem refl (m : Mem) : m.Records W m :=
  ⟨rfl, rfl, fun _ => VClock.le_refl _, fun _ _ => rfl, fun _ h => h, fun _ h => .inl h⟩

theorem blocks (h : m.Records W m') : m'.blocks = m.blocks := by rw [h.eq]
theorem atomics (h : m.Records W m') : m'.atomics = m.atomics := by rw [h.eq]
theorem threads (h : m.Records W m') : m'.threads = m.threads := by rw [h.eq]
theorem groups (h : m.Records W m') : m'.groups = m.groups := by rw [h.eq]
theorem current (h : m.Records W m') : m'.current = m.current := by rw [h.eq]
theorem waiters (h : m.Records W m') : m'.waiters = m.waiters := by rw [h.eq]
theorem woken (h : m.Records W m') : m'.woken = m.woken := by rw [h.eq]

theorem trans (h₁ : m.Records W m₁) (h₂ : m₁.Records W m') : m.Records W m' := by
  refine ⟨?_, h₂.size.trans h₁.size, fun u => VClock.le_trans (h₁.clock u) (h₂.clock u),
    fun u hu => (h₂.others u (by rw [h₁.current]; exact hu)).trans (h₁.others u hu),
    fun e he => h₂.old e (h₁.old e he), fun e he => ?_⟩
  · have := h₂.eq; rw [h₁.eq] at this; exact this
  · rcases h₂.new e he with h | ⟨h, hb⟩
    · exact h₁.new e h
    · exact .inr ⟨h, h₁.blocks ▸ hb⟩

/-- The same records beside a new group table. -/
theorem withGroups (h : m.Records W m') (gs : Array (Ptr × GroupEntry)) (so so' : Array ThreadId) :
    Mem.Records W { m with scOff := so, groups := gs } { m' with scOff := so', groups := gs } :=
  ⟨by rw [h.eq], h.size, h.clock, h.others, h.old, h.new⟩

/-- One recorded access to bytes of `W`. -/
theorem recordAt (m : Mem) {b : BlockId} {o n : Nat} {k : AccessKind} (hb : b < m.blocks.size)
    (hW : ∀ x, o ≤ x → x < o + n → W (b, x)) : m.Records W (m.recordAt b o n k) := by
  have hcl : ∀ u : Nat, (m.recordAt b o n k).clocks[u]! =
      if u = m.current ∧ m.current < m.clocks.size then VClock.bump (m.clocks[m.current]!) m.current
      else m.clocks[u]! := fun u => getElem!_set!_ite _ _ u _
  refine ⟨rfl, by simp [Mem.recordAt], fun u => ?_, fun u hu => ?_, fun e he => ?_, fun e he => ?_⟩
  · rw [hcl]
    split
    · rename_i h; rw [h.1]; exact VClock.le_bump _ _
    · exact VClock.le_refl _
  · rw [hcl, ite_eq_right fun h => hu h.1]
  · exact Array.mem_push_of_mem _ he
  · rcases Array.mem_push.mp he with he | rfl
    · exact .inl he
    · exact .inr ⟨hW, hb⟩

end Mem.Records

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

/-- The 16 bytes of a group with the token `v`. -/
def groupBytes (v : Option ThreadId) : Array Byte := groupTokenBytes v ++ groupStateBytes

theorem groupTokenBytes_size (v : Option ThreadId) : (groupTokenBytes v).size = 8 := by
  cases v <;> exact handleBytes_size _ (by decide)

theorem groupStateBytes_size : groupStateBytes.size = 8 := by
  simp [groupStateBytes, handleBytes_size]

theorem groupBytes_size (v : Option ThreadId) : (groupBytes v).size = 16 := by
  simp [groupBytes, groupTokenBytes_size, groupStateBytes_size]

/-- `Io.Group.init` is a group without tasks. -/
theorem encode_group : Enc.encode IoGroup.init = groupBytes none := by decide +kernel

/-- The 16 bytes at `g` can be read and written, at a multiple of 8, and are a group with the
token `v`. -/
def GroupBlk (g : Ptr) (v : Option ThreadId) (m : Mem) : Prop :=
  ∃ b blk, g.block = some b ∧ m.blocks[b]? = some blk ∧ blk.live = true ∧ 0 ≤ g.off ∧
    g.off.toNat + 16 ≤ blk.bytes.size ∧ (blk.addr + g.off.toNat) % 8 = 0 ∧
    blk.kind.mappedLo ≤ g.off.toNat ∧ blk.kind ≠ .constGlobal ∧
    blk.bytes.extract g.off.toNat (g.off.toNat + 16) = groupBytes v

theorem GroupBlk.of_blocks {g : Ptr} {v : Option ThreadId} {m m' : Mem} (h : GroupBlk g v m)
    (hb : m'.blocks = m.blocks) : GroupBlk g v m' := by
  unfold GroupBlk; rw [hb]; exact h

/-- `m` with the token `v` in the group at `g`. -/
def Mem.setGroup (m : Mem) (g : Ptr) (v : Option ThreadId) : Mem :=
  match g.block with
  | none => m
  | some b => match m.blocks[b]? with
    | none => m
    | some blk => m.write b blk g.off.toNat (groupTokenBytes v)

section setGroup

variable {g : Ptr} {v v' : Option ThreadId} {m : Mem} {b : BlockId} {blk : Block}

theorem Mem.setGroup_of (hg : g.block = some b) (hb : m.blocks[b]? = some blk) :
    m.setGroup g v = m.write b blk g.off.toNat (groupTokenBytes v) := by
  simp only [Mem.setGroup, hg, hb]

/-- Only the bytes of the blocks change. -/
theorem Mem.setGroup_eq (m : Mem) (g : Ptr) (v : Option ThreadId) :
    m.setGroup g v = { m with blocks := (m.setGroup g v).blocks } := by
  unfold Mem.setGroup; split
  · rfl
  · split <;> rfl

/-- The group table and the SC order do not matter. -/
theorem Mem.setGroup_with (m : Mem) (g : Ptr) (v : Option ThreadId) (so : Array ThreadId)
    (gs : Array (Ptr × GroupEntry)) : Mem.setGroup { m with scOff := so, groups := gs } g v =
      { m.setGroup g v with scOff := so, groups := gs } := by
  simp only [Mem.setGroup]; split
  · rfl
  · split <;> rfl

/-- A write of the bytes that are there already changes nothing. -/
theorem writeBytes_same {a bs : Array Byte} {o n : Nat} (h : a.extract o (o + n) = bs)
    (hn : o + n ≤ a.size) : writeBytes a o bs = a := by
  have hs : bs.size = n := by rw [← h]; simp; omega
  apply Array.ext_getElem?
  intro i
  rw [writeBytes_getElem? a o bs (by omega)]
  split
  · rw [← h, Array.getElem?_extract]
    split
    · congr 1; omega
    · omega
  · rfl

theorem Mem.write_same {bs : Array Byte} {o n : Nat} (hb : m.blocks[b]? = some blk)
    (h : blk.bytes.extract o (o + n) = bs) (hn : o + n ≤ blk.bytes.size) :
    m.write b blk o bs = m := by
  rw [Mem.write, writeBytes_same h hn]
  have : m.blocks.set! b blk = m.blocks := by
    apply Array.ext_getElem?
    intro i
    simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
    split
    · rename_i h; subst h; rw [hb]; simp [(Array.getElem?_eq_some_iff.mp hb).1]
    · rfl
  simp only [this]

end setGroup

namespace GroupBlk

variable {g : Ptr} {v : Option ThreadId} {m : Mem}

/-- Both words can be accessed, and hold the token and an opaque state. -/
theorem access (h : GroupBlk g v m) :
    ∃ b blk, g.block = some b ∧ m.blocks[b]? = some blk ∧ blk.kind ≠ .constGlobal ∧
      m.access g 8 8 = pure (b, blk, g.off.toNat) ∧
      m.access (g.add 8) 8 8 = pure (b, blk, g.off.toNat + 8) ∧
      g.off.toNat + 16 ≤ blk.bytes.size ∧
      blk.bytes.extract g.off.toNat (g.off.toNat + 8) = groupTokenBytes v ∧
      blk.bytes.extract (g.off.toNat + 8) (g.off.toNat + 8 + 8) = groupStateBytes := by
  obtain ⟨b, blk, hb, hblk, hl, h0, hsz, ha, hlo, hk, hx⟩ := h
  have e : (g.add 8).off.toNat = g.off.toNat + 8 := by simp only [Ptr.add]; omega
  have hv := groupTokenBytes_size v
  refine ⟨b, blk, hb, hblk, hk, access_of hb hblk hl h0 (by omega) ha hlo, ?_, hsz, ?_, ?_⟩
  · rw [← e]
    exact access_of (by simpa [Ptr.add] using hb) hblk hl (by simp only [Ptr.add]; omega)
      (by simp only [Ptr.add]; omega) (by rw [e]; omega) (by rw [e]; omega)
  · have := congrArg (·.extract 0 8) hx
    simp only [Array.extract_extract, groupBytes, Array.extract_append] at this
    have h1 : (groupTokenBytes v).extract 0 8 = groupTokenBytes v :=
      Array.extract_eq_self_of_le (by omega)
    simpa [hv, h1] using this
  · have := congrArg (·.extract 8 16) hx
    simp only [Array.extract_extract, groupBytes, Array.extract_append] at this
    have h1 : (groupTokenBytes v).extract 8 8 = #[] := Array.eq_empty_of_size_eq_zero (by simp [hv])
    simpa [hv, h1, groupStateBytes_size, Array.extract_eq_self_of_le, Nat.add_assoc] using this

/-- The group has the token already. -/
theorem setGroup_self (h : GroupBlk g v m) : m.setGroup g v = m := by
  obtain ⟨b, blk, hg, hb, -, -, -, hsz, hx, -⟩ := h.access
  rw [Mem.setGroup_of hg hb, Mem.write_same hb hx (by omega)]

end GroupBlk

/-! ## Who may use the group -/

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

/-- **Every task has happened before the user** (it joined them): the group has no task, and its user
owns the bytes. -/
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

/-- **The user's join of the only task**: the group has no task, and the user owns its bytes. -/
theorem joinLast {u : ThreadId} (h : GroupCell g t [u] m)
    (hj : ((Thread.join u).run { m with current := t }).run = some (.ok ((), m'))) :
    GroupCell g t [] m' := by
  refine (h.join hj).drain fun w hw => ?_
  obtain rfl := List.mem_singleton.mp hw
  obtain ⟨-, -, -, rfl⟩ := join_eq hj
  have hu := h.user
  show VClock.le ((m.clocks.set! t _)[w]!) ((m.clocks.set! t _)[t]!) = true
  rw [getElem!_set!_ite _ t t, ite_eq_left ⟨rfl, hu⟩, getElem!_set!_ite]
  split
  · exact VClock.le_refl _
  · exact VClock.le_merge_right _ _

/-- A recorded access that the cell allows keeps it. -/
theorem recordAt {b : BlockId} {o n : Nat} {k : AccessKind} (h : GroupCell g t ts m)
    (hnew : VClock.le (VClock.bump (m.clocks[m.current]!) m.current)
        ((m.recordAt b o n k).clocks[m.current]!) = true →
      GroupAcc g t ts (m.recordAt b o n k)
        ⟨m.current, VClock.bump (m.clocks[m.current]!) m.current, b, o, n, k⟩)
    (hv : m.current < m.clocks.size) : GroupCell g t ts (m.recordAt b o n k) := by
  refine h.mono (by simp [Mem.recordAt]) (fun u _ => Conc.recordAt_le m b o n k u) fun e he _ => ?_
  rcases Array.mem_push.mp he with he | rfl
  · exact .inl ⟨e, he, .refl e⟩
  · refine .inr (hnew ?_)
    show VClock.le _ ((m.clocks.set! m.current _)[m.current]!) = true
    rw [getElem!_set!_ite, ite_eq_left ⟨rfl, hv⟩]; exact VClock.le_refl _

/-- An atomic access to the token by the user or a task does not race, and keeps the cell. -/
theorem token {b : BlockId} {k : AccessKind} (h : GroupCell g t ts m)
    (hv : m.current = t ∨ m.current ∈ ts) (hb : g.block = some b) (hk : k.isAtomic = true) :
    NoRace m b g.off.toNat 8 k ∧ GroupCell g t ts (m.recordAt b g.off.toNat 8 k) := by
  have hvs : m.current < m.clocks.size := hv.elim (fun e => e ▸ h.user) (h.tasks _)
  refine ⟨noRace_of_pos fun e he hbe hl h1 h2 => ?_, h.recordAt (fun hle => ?_) hvs⟩
  · subst hbe
    rcases h.acc e he ⟨hb, hl, h1, by omega⟩ with ⟨hle, htk⟩ | ⟨ha, -⟩
    · rcases htk h2 with ha | hall
      · exact .inr (racePair_atomic ha hk)
      · rcases hv with hv | hv
        · exact .inl (hv ▸ hle)
        · exact .inl (hall _ hv)
    · exact .inr (racePair_atomic ha hk)
  · rcases hv with hv | hv
    · exact .inl ⟨by rw [← hv]; exact hle, fun _ => .inl hk⟩
    · exact .inr ⟨hk, Nat.le_refl _, _, hv, hle⟩

/-- The user's access to the `state`, or to any byte when the group has no task, does not race, and
keeps the cell. -/
theorem plain {b : BlockId} {o n : Nat} (k : AccessKind) (h : GroupCell g m.current ts m)
    (hb : g.block = some b) (hlo : g.off.toNat ≤ o) (hhi : o + n ≤ g.off.toNat + 16)
    (hts : g.off.toNat + 8 ≤ o ∨ ts = []) :
    NoRace m b o n k ∧ GroupCell g m.current ts (m.recordAt b o n k) := by
  refine ⟨noRace_of_pos fun e he hbe hl h1 h2 => ?_, h.recordAt (fun hle => .inl ⟨hle, fun h8 => ?_⟩)
    h.user⟩
  · subst hbe
    rcases h.acc e he ⟨hb, hl, by omega, by omega⟩ with ⟨hle, -⟩ | ⟨-, hle, u, hu, -⟩
    · exact .inl hle
    · rcases hts with hts | rfl
      · omega
      · cases hu
  · rcases hts with hts | rfl
    · simp only at h8; omega
    · exact .inr nofun

end GroupCell

/-! ## The operations -/

namespace Conc
namespace Proto

/-- The records of an access to the first word. -/
theorem _root_.Zig.Mem.Records.groupToken {g : Ptr} {b : BlockId} {blk : Block} {k : AccessKind}
    (m : Mem) (hg : g.block = some b) (hb : m.blocks[b]? = some blk) :
    m.Records (GroupAt g) (m.recordAt b g.off.toNat 8 k) :=
  .recordAt m (Array.getElem?_eq_some_iff.mp hb).1 fun x h1 h2 => ⟨hg, h1, by simp only; omega⟩

/-- The load of the token, by the user or a task. -/
theorem Thread.groupToken_run {g : Ptr} {t : ThreadId} {ts : List ThreadId} {v : Option ThreadId}
    {m : Mem} (hb : GroupBlk g v m) (hc : GroupCell g t ts m) (hv : m.current = t ∨ m.current ∈ ts) :
    ∃ m', (Thread.groupToken g).run m = pure (v, m') ∧ m.Records (GroupAt g) m' ∧
      GroupCell g t ts m' := by
  obtain ⟨b, blk, hg, hblk, hk, ha, -, -, hx, -⟩ := hb.access
  obtain ⟨hnr, hc'⟩ := hc.token (k := .atomicRead) hv hg rfl
  refine ⟨_, ?_, .groupToken m hg hblk, hc'⟩
  unfold Thread.groupToken
  simp only [StateT.run_bind, loadBytes_run ha hk hnr, pure_bind, hx]
  cases v <;> simp [groupTokenBytes, handleOfBytes_handleBytes]

/-- An atomic store of the token `v'`, by the user or a task. -/
theorem Thread.groupStore_run {g : Ptr} {t : ThreadId} {ts : List ThreadId} {v : Option ThreadId}
    (v' : Option ThreadId) {m : Mem} (hb : GroupBlk g v m) (hc : GroupCell g t ts m)
    (hv : m.current = t ∨ m.current ∈ ts) :
    ∃ m', (storeBytes g 8 (groupTokenBytes v') .atomicWrite).run m = pure ((), m'.setGroup g v') ∧
      m.Records (GroupAt g) m' ∧ GroupCell g t ts m' := by
  obtain ⟨b, blk, hg, hblk, hk, ha, -⟩ := hb.access
  have hs := groupTokenBytes_size v'
  obtain ⟨hnr, hc'⟩ := hc.token (k := .atomicWrite) hv hg rfl
  refine ⟨_, ?_, .groupToken m hg hblk, hc'⟩
  rw [storeBytes_run (by rw [hs]; exact ha) hk (by rw [hs]; exact hnr), hs,
    Mem.setGroup_of (m := m.recordAt ..) hg hblk]

/-- The token fits the tasks that the group records. -/
theorem Thread.groupTokenOk_run {g : Ptr} {ts : List ThreadId} {v : Option ThreadId} {m : Mem}
    (hb : GroupBlk g v m) (hc : GroupCell g m.current ts m) (hv : v = (m.groupTasks g).back?) :
    ∃ m', (Thread.groupTokenOk g).run m = pure (v, m') ∧ m.Records (GroupAt g) m' ∧
      GroupCell g m.current ts m' := by
  obtain ⟨m', h, r, c⟩ := Thread.groupToken_run hb hc (.inl rfl)
  refine ⟨m', ?_, r, c⟩
  have hg : m'.groupTasks g = m.groupTasks g := by unfold Mem.groupTasks; rw [r.groups]
  unfold Thread.groupTokenOk
  simp only [StateT.run_bind, h, pure_bind, StateT.run_get, hg, ← hv, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte, StateT.run_pure]

/-- A fork keeps the groups. -/
theorem Thread.fork_groups {gated : Bool} {m m' : Mem} {c t : ThreadId}
    (h : ((Thread.forkWith gated).run { m with current := t }).run = some (.ok (c, m'))) :
    m'.groups = m.groups := by
  rw [Proto.forkWith_run] at h
  cases h
  rfl

/-- A group without an awaiter takes a new task of its user. -/
theorem Thread.groupAdd_run {m : Mem} {g : Ptr} {ts : List ThreadId} {v : Option ThreadId}
    (c : ThreadId) (hna : m.groupAwaited g = false) (hb : GroupBlk g v m)
    (hc : GroupCell g m.current ts m) (hv : v = (m.groupTasks g).back?) :
    ∃ m', ((Thread.groupAdd g c).run m).run = some (.ok ((),
        Mem.setGroup { m' with scOff := m'.scOffIf true, groups := m'.groups.push (g, .task c) }
          g (some c))) ∧
      m.Records (GroupAt g) m' ∧ GroupCell g m.current ts m' := by
  obtain ⟨m₁, h1, r1, c1⟩ := Thread.groupTokenOk_run hb hc hv
  obtain ⟨m₂, h2, r2, c2⟩ := Thread.groupStore_run (some c) (hb.of_blocks r1.blocks) c1
    (.inl r1.current)
  refine ⟨m₂, ?_, r1.trans r2, c2⟩
  unfold Thread.groupAdd
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hna, Bool.false_eq_true, ↓reduceIte, h1, h2,
    StateT.run_modify]
  rw [Mem.setGroup_with m₂ g _ (m₂.scOffIf true) (m₂.groups.push (g, .task c)), Mem.setGroup_eq m₂]
  rfl

/-- The start of a task: it reads the token. -/
theorem Thread.groupEnter_run {m : Mem} {g : Ptr} {t : ThreadId} {ts : List ThreadId}
    {v : Option ThreadId} (hb : GroupBlk g v m) (hc : GroupCell g t ts m) (hv : m.current ∈ ts) :
    ∃ m', ((Thread.groupEnter g).run m).run = some (.ok ((), m')) ∧ m.Records (GroupAt g) m' ∧
      GroupCell g t ts m' := by
  obtain ⟨m', h, r, c⟩ := Thread.groupToken_run hb hc (.inr hv)
  refine ⟨m', ?_, r, c⟩
  show ExceptT.run (do let p ← (Thread.groupToken g).run m; pure ((), p.2)) = _
  rw [h]
  rfl

/-- The end of a task: it leaves a group that has tasks, whose token stays. -/
theorem Thread.groupLeave_run {m : Mem} {g : Ptr} {t u : ThreadId} {ts : List ThreadId}
    (hb : GroupBlk g (some u) m) (hc : GroupCell g t ts m) (hv : m.current ∈ ts) :
    ∃ m', ((Thread.groupLeave g).run m).run = some (.ok ((), m')) ∧ m.Records (GroupAt g) m' ∧
      GroupCell g t ts m' := by
  obtain ⟨m₁, h1, r1, c1⟩ := Thread.groupToken_run hb hc (.inr hv)
  obtain ⟨m₂, h2, r2, c2⟩ := Thread.groupStore_run (some u) (hb.of_blocks r1.blocks) c1
    (.inr (by rw [r1.current]; exact hv))
  refine ⟨m₂, ?_, r1.trans r2, c2⟩
  rw [(hb.of_blocks ((r1.trans r2).blocks)).setGroup_self] at h2
  unfold Thread.groupLeave
  simp only [StateT.run_bind, h1, pure_bind, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, h2]
  rfl

/-- The take of a group without an awaiter by its user: the current thread is its awaiter now, if it
had a task. The token stays. -/
theorem Thread.groupTake_run {m : Mem} {g : Ptr} {ts : List ThreadId} {v : Option ThreadId}
    (hna : m.groupAwaited g = false) (hb : GroupBlk g v m) (hc : GroupCell g m.current ts m)
    (hv : v = (m.groupTasks g).back?) :
    ∃ m', ((Thread.groupTake g).run m).run = some (.ok (m.groupTasks g, { m' with
        scOff := m'.scOffIf true
        groups := (m.groups.filter fun e => e.1 != g) ++
          if (m.groupTasks g).isEmpty then #[] else #[(g, .awaiter m.current)] })) ∧
      m.Records (GroupAt g) m' ∧ GroupCell g m.current ts m' := by
  obtain ⟨m₁, h1, r1, c1⟩ := Thread.groupTokenOk_run hb hc hv
  have fin : ∀ {m' : Mem}, m.Records (GroupAt g) m' → m'.groupTasks g = m.groupTasks g := fun r => by
    unfold Mem.groupTasks; rw [r.groups]
  unfold Thread.groupTake
  cases v with
  | none =>
    refine ⟨m₁, ?_, r1, c1⟩
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hna, Bool.false_eq_true, ↓reduceIte, h1,
      Option.isSome_none, fin r1, r1.groups, r1.current]
    rfl
  | some u =>
    obtain ⟨m₂, h2, r2, c2⟩ := Thread.groupStore_run (some u) (hb.of_blocks r1.blocks) c1
      (.inl r1.current)
    have hb2 := hb.of_blocks (r1.trans r2).blocks
    rw [hb2.setGroup_self] at h2
    obtain ⟨b, blk, hg, hblk, hk, -, ha, hsz, -, hx⟩ := hb2.access
    have hcur : m₂.current = m.current := (r1.trans r2).current
    rw [← hcur] at c2
    obtain ⟨hnr, c3⟩ := c2.plain (o := g.off.toNat + 8) (n := 8) .write hg (by omega) (by omega)
      (.inl (Nat.le_refl _))
    have hs := groupStateBytes_size
    have h3 : (storeBytes (g.add 8) 8 groupStateBytes .write).run m₂ =
        pure ((), m₂.recordAt b (g.off.toNat + 8) 8 .write) := by
      rw [storeBytes_run (by rw [hs]; exact ha) hk (by rw [hs]; exact hnr), hs,
        Mem.write_same (m := m₂.recordAt ..) hblk hx (by omega)]
    have r3 := (r1.trans r2).trans (.recordAt (W := GroupAt g) (o := g.off.toNat + 8) (n := 8)
      (k := .write) m₂ (Array.getElem?_eq_some_iff.mp hblk).1 fun x h1 h2 =>
        ⟨hg, by simp only; omega, by simp only; omega⟩)
    refine ⟨_, ?_, r3, hcur ▸ c3⟩
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hna, Bool.false_eq_true, ↓reduceIte, h1,
      Option.isSome_some, h2, h3, fin r3, r3.groups, r3.current]
    rfl

/-- **The end of an await or a cancel** of the tasks `tids`, all of which its user has joined: the
group has no task, and the user has the group's bytes. A thread that happened before the user still
did. -/
theorem Thread.groupDone_run {m : Mem} {g : Ptr} {tids : Array ThreadId} {v : Option ThreadId}
    (hb : GroupBlk g v m) (hc : GroupCell g m.current [] m) (hv : tids.isEmpty = true → v = none) :
    ∃ m', ((Thread.groupDone g tids).run m).run = some (.ok ((),
        Mem.setGroup { m' with groups := m'.groups.filter (· != (g, .awaiter m'.current)) } g none)) ∧
      m.Records (GroupAt g) m' ∧ GroupCell g m.current [] m' ∧
      ∀ u : Nat, VClock.le (m.clocks[u]!) (m.clocks[m.current]!) = true →
        VClock.le (m'.clocks[u]!) (m'.clocks[m.current]!) = true := by
  unfold Thread.groupDone
  by_cases he : tids.isEmpty = true
  · refine ⟨m, ?_, .refl m, hc, fun _ h => h⟩
    obtain rfl := hv he
    have e : Mem.setGroup { m with groups := m.groups.filter (· != (g, .awaiter m.current)) } g none =
        _ := GroupBlk.setGroup_self (hb.of_blocks rfl)
    rw [e]
    simp only [he, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rfl
  · obtain ⟨b, blk, hg, hblk, hk, ha, -⟩ := hb.access
    obtain ⟨hnr, c2⟩ := hc.plain (o := g.off.toNat) (n := 8) .write hg (Nat.le_refl _) (by omega)
      (.inr rfl)
    have hs := groupTokenBytes_size none
    have h2 := storeBytes_run (bs := groupTokenBytes none) (by rw [hs]; exact ha) hk
      (by rw [hs]; exact hnr)
    rw [hs] at h2
    have r := Mem.Records.groupToken (k := .write) m hg hblk
    refine ⟨_, ?_, r, c2, fun u hu => ?_⟩
    · simp only [StateT.run_bind, he, Bool.not_false, ↓reduceIte, h2, pure_bind,
        Mem.setGroup, hg, Mem.recordAt, hblk]
      rfl
    · by_cases h : u = m.current
      · rw [h]; exact VClock.le_refl _
      · rw [r.others u h]; exact VClock.le_trans hu (r.clock _)

/-! ## `Io.Group.async` -/

section

variable {Tgt γ σ : Type} {P : Proto Tgt γ} {t : ThreadId} {G : ThreadId → γ} {m : Mem} {n : Nat}

/-- The fork of a new task of the group at `g`, and its entry in the group. -/
theorem WP.groupAdd_forked {g : Ptr} {ts : List ThreadId} {v : Option ThreadId} {gt : Bool}
    {child : ThreadId} {m' : Mem} {s : σ} {Q : Unit × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (hf : ((Thread.forkWith gt).run { m with current := t }).run = some (.ok (child, m')))
    (hsz : m.clocks.size = m.threads.size) (hna : m.groupAwaited g = false)
    (hv : v = (m.groupTasks g).back?) (hb : GroupBlk g v m) (hc : GroupCell g t ts m)
    (h : ∀ m₂, m'.Records (GroupAt g) m₂ → GroupCell g t (child :: ts) m₂ →
      Q ((), s) G (Mem.setGroup { m₂ with
        scOff := m₂.scOffIf true, groups := m₂.groups.push (g, .task child) } g
          (some child)) n) :
    P.WP t ((Zig.callMC (Thread.groupAdd g child) : CM Tgt σ Unit).run s) Q G m' n := by
  have hc' := hc.fork (ts' := child :: ts) hf hsz fun u => List.mem_cons
  have hg := Thread.fork_groups hf
  have hna' : m'.groupAwaited g = false := by unfold Mem.groupAwaited at hna ⊢; rw [hg]; exact hna
  have hv' : v = (m'.groupTasks g).back? := by unfold Mem.groupTasks at hv ⊢; rw [hg]; exact hv
  rw [Proto.forkWith_run] at hf
  cases hf
  obtain ⟨m₂, hr, r, c₂⟩ := Thread.groupAdd_run _ hna' (hb.of_blocks rfl) hc' hv'
  exact WP.callMC_ok hr (by rw [Mem.setGroup_eq]; show m₂.threads.size = _; rw [r.threads]) (h m₂ r c₂)

/-- The thread outcome of `Io.Group.async(g, io, f, args)`: a spawn of `tgt`, which the group at
`g` records, or, when the environment's assignment fails (a proof with `Proto.spawnFails`), the
task in the caller (`fallback`). The caller uses the group (`GroupCell`), which no thread awaits
(`Mem.groupAwaited`), and whose token `v` fits its tasks; the new task is one of the group's tasks
then. -/
theorem WP.groupAsyncCFail_charged {g : Ptr} {io : Io} {tgt : Tgt}
    {fallback : ConcM Tgt Unit} {s : σ} {Q : Unit × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∃ gh, P.inv (upd G t gh) m ∧
      P.Charged t (.spawn tgt) m.threads.size G gh ∧ ∀ G₁ m₁, G₁ t = gh → P.inv G₁ m₁ →
      (P.spawnFails = true →
        P.WP t ((Zig.callC fallback : CM Tgt σ Unit).run s) Q G₁ { m₁ with current := t } k) ∧
      ∃ g₀ ts v, P.init tgt g₀ ∧ m₁.clocks.size = m₁.threads.size ∧ m₁.groupAwaited g = false ∧
        v = (m₁.groupTasks g).back? ∧ GroupBlk g v m₁ ∧ GroupCell g t ts m₁ ∧ ∀ child m' m₂,
        (Thread.fork.run { m₁ with current := t }).run = some (.ok (child, m')) →
        m'.Records (GroupAt g) m₂ → GroupCell g t (child :: ts) m₂ →
        Q ((), s) (upd G₁ child g₀) (Mem.setGroup { m₂ with
          scOff := m₂.scOffIf true, groups := m₂.groups.push (g, .task child) } g
            (some child)) k) :
    P.WP t ((Zig.groupAsyncC g io tgt fallback : CM Tgt σ Unit).run s) Q G m n := by
  unfold Zig.groupAsyncC
  simp only [StateT.run_bind]
  refine WP.bind (WP.bind (WP.syncC fun k hk => ?_))
  obtain ⟨gh, hi, hch, hc⟩ := h k hk
  refine ⟨gh, hi, hch, fun G₁ m₁ hg hi₁ _ => ?_⟩
  obtain ⟨hfail, g₀, ts, v, hg₀, hsz, hna, hv, hb, hcl, hk'⟩ := hc G₁ m₁ hg hi₁
  refine ⟨fun hp e => WP.pure' (hfail hp), g₀, hg₀, fun child m' hf => WP.pure' ?_⟩
  dsimp only
  exact WP.groupAdd_forked hf hsz hna hv hb hcl fun m₂ => hk' child m' m₂ hf

/-- `WP.groupAsyncCFail_charged` without a turn cost. -/
theorem WP.groupAsyncCFail {g : Ptr} {io : Io} {tgt : Tgt} {fallback : ConcM Tgt Unit} {s : σ}
    {Q : Unit × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∃ gh, P.inv (upd G t gh) m ∧ ∀ G₁ m₁, G₁ t = gh → P.inv G₁ m₁ →
      (P.spawnFails = true →
        P.WP t ((Zig.callC fallback : CM Tgt σ Unit).run s) Q G₁ { m₁ with current := t } k) ∧
      ∃ g₀ ts v, P.init tgt g₀ ∧ m₁.clocks.size = m₁.threads.size ∧ m₁.groupAwaited g = false ∧
        v = (m₁.groupTasks g).back? ∧ GroupBlk g v m₁ ∧ GroupCell g t ts m₁ ∧ ∀ child m' m₂,
        (Thread.fork.run { m₁ with current := t }).run = some (.ok (child, m')) →
        m'.Records (GroupAt g) m₂ → GroupCell g t (child :: ts) m₂ →
        Q ((), s) (upd G₁ child g₀) (Mem.setGroup { m₂ with
          scOff := m₂.scOffIf true, groups := m₂.groups.push (g, .task child) } g
            (some child)) k)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((Zig.groupAsyncC g io tgt fallback : CM Tgt σ Unit).run s) Q G m n :=
  WP.groupAsyncCFail_charged (Charged.free hcost h)

/-- `WP.groupAsyncCFail_charged` in a proof for `available` environments only. -/
theorem WP.groupAsyncC_charged {g : Ptr} {io : Io} {tgt : Tgt} {fallback : ConcM Tgt Unit} {s : σ}
    {Q : Unit × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∃ gh, P.inv (upd G t gh) m ∧
      P.Charged t (.spawn tgt) m.threads.size G gh ∧ ∀ G₁ m₁, G₁ t = gh → P.inv G₁ m₁ →
      ∃ g₀ ts v, P.init tgt g₀ ∧ m₁.clocks.size = m₁.threads.size ∧ m₁.groupAwaited g = false ∧
        v = (m₁.groupTasks g).back? ∧ GroupBlk g v m₁ ∧ GroupCell g t ts m₁ ∧ ∀ child m' m₂,
        (Thread.fork.run { m₁ with current := t }).run = some (.ok (child, m')) →
        m'.Records (GroupAt g) m₂ → GroupCell g t (child :: ts) m₂ →
        Q ((), s) (upd G₁ child g₀) (Mem.setGroup { m₂ with
          scOff := m₂.scOffIf true, groups := m₂.groups.push (g, .task child) } g
            (some child)) k)
    (hsf : P.spawnFails = false := by rfl) :
    P.WP t ((Zig.groupAsyncC g io tgt fallback : CM Tgt σ Unit).run s) Q G m n :=
  WP.groupAsyncCFail_charged (fun k hk => by
    obtain ⟨gh, hi, hch, hc⟩ := h k hk
    exact ⟨gh, hi, hch, fun G₁ m₁ hg hi₁ =>
      ⟨(fun hp => by rw [hsf] at hp; cases hp), hc G₁ m₁ hg hi₁⟩⟩)

/-- `WP.groupAsyncC_charged` without a turn cost. -/
theorem WP.groupAsyncC {g : Ptr} {io : Io} {tgt : Tgt} {fallback : ConcM Tgt Unit} {s : σ}
    {Q : Unit × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∃ gh, P.inv (upd G t gh) m ∧ ∀ G₁ m₁, G₁ t = gh → P.inv G₁ m₁ →
      ∃ g₀ ts v, P.init tgt g₀ ∧ m₁.clocks.size = m₁.threads.size ∧ m₁.groupAwaited g = false ∧
        v = (m₁.groupTasks g).back? ∧ GroupBlk g v m₁ ∧ GroupCell g t ts m₁ ∧ ∀ child m' m₂,
        (Thread.fork.run { m₁ with current := t }).run = some (.ok (child, m')) →
        m'.Records (GroupAt g) m₂ → GroupCell g t (child :: ts) m₂ →
        Q ((), s) (upd G₁ child g₀) (Mem.setGroup { m₂ with
          scOff := m₂.scOffIf true, groups := m₂.groups.push (g, .task child) } g
            (some child)) k)
    (hsf : P.spawnFails = false := by rfl)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((Zig.groupAsyncC g io tgt fallback : CM Tgt σ Unit).run s) Q G m n :=
  WP.groupAsyncC_charged (Charged.free hcost h) hsf

/-- A deferred `Io.Group.async` task (`groupDeferC`): a gated spawn of `tgt`, which the group at
`g` records; the caller uses the group (`GroupCell`), which no thread awaits
(`Mem.groupAwaited`), and whose token `v` fits its tasks. In strict mode the task's ghost value
satisfies `joins` (it waits at its `gate`). -/
theorem WP.groupDeferC_charged {g : Ptr} {io : Io} {tgt : Tgt} {s : σ}
    {Q : Unit × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∃ gh, P.inv (upd G t gh) m ∧
      P.Charged t (.spawnGated tgt) m.threads.size G gh ∧ ∀ G₁ m₁, G₁ t = gh → P.inv G₁ m₁ →
      ∃ g₀ ts v, P.init tgt g₀ ∧ (P.strict = true → P.joins g₀) ∧
        m₁.clocks.size = m₁.threads.size ∧ m₁.groupAwaited g = false ∧
        v = (m₁.groupTasks g).back? ∧ GroupBlk g v m₁ ∧ GroupCell g t ts m₁ ∧ ∀ child m' m₂,
        (Thread.forkGated.run { m₁ with current := t }).run = some (.ok (child, m')) →
        m'.Records (GroupAt g) m₂ → GroupCell g t (child :: ts) m₂ →
        Q ((), s) (upd G₁ child g₀) (Mem.setGroup { m₂ with
          scOff := m₂.scOffIf true, groups := m₂.groups.push (g, .task child) } g
            (some child)) k) :
    P.WP t ((Zig.groupDeferC g io tgt : CM Tgt σ Unit).run s) Q G m n := by
  unfold Zig.groupDeferC
  simp only [StateT.run_bind]
  refine WP.bind (WP.bind (WP.syncC fun k hk => ?_))
  obtain ⟨gh, hi, hch, hc⟩ := h k hk
  refine ⟨gh, hi, hch, fun G₁ m₁ hg hi₁ _ => ?_⟩
  obtain ⟨g₀, ts, v, hg₀, hj₀, hsz, hna, hv, hb, hcl, hk'⟩ := hc G₁ m₁ hg hi₁
  refine ⟨g₀, hg₀, hj₀, fun child m' hf => WP.pure' ?_⟩
  exact WP.groupAdd_forked hf hsz hna hv hb hcl fun m₂ => hk' child m' m₂ hf

/-- `WP.groupDeferC_charged` without a turn cost. -/
theorem WP.groupDeferC {g : Ptr} {io : Io} {tgt : Tgt} {s : σ}
    {Q : Unit × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∃ gh, P.inv (upd G t gh) m ∧ ∀ G₁ m₁, G₁ t = gh → P.inv G₁ m₁ →
      ∃ g₀ ts v, P.init tgt g₀ ∧ (P.strict = true → P.joins g₀) ∧
        m₁.clocks.size = m₁.threads.size ∧ m₁.groupAwaited g = false ∧
        v = (m₁.groupTasks g).back? ∧ GroupBlk g v m₁ ∧ GroupCell g t ts m₁ ∧ ∀ child m' m₂,
        (Thread.forkGated.run { m₁ with current := t }).run = some (.ok (child, m')) →
        m'.Records (GroupAt g) m₂ → GroupCell g t (child :: ts) m₂ →
        Q ((), s) (upd G₁ child g₀) (Mem.setGroup { m₂ with
          scOff := m₂.scOffIf true, groups := m₂.groups.push (g, .task child) } g
            (some child)) k)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((Zig.groupDeferC g io tgt : CM Tgt σ Unit).run s) Q G m n :=
  WP.groupDeferC_charged (Charged.free hcost h)

/-- **A task of the group at `g`**, one of the tasks `ts` that its user `u` counted: it runs `body`
between its two accesses to the token, which only record (`Mem.Records`). -/
theorem WP.groupTask {g : Ptr} {body : ConcM Tgt Unit} {u : ThreadId} {ts : List ThreadId}
    {v : Option ThreadId} {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop} (hct : m.current ∈ ts)
    (hb : GroupBlk g v m) (hc : GroupCell g u ts m)
    (h : ∀ m₁, m.Records (GroupAt g) m₁ → GroupCell g u ts m₁ →
      P.WP t body (fun _ G₂ m₂ n₂ => ∃ u' ts' w, m₂.current ∈ ts' ∧ GroupBlk g (some w) m₂ ∧
        GroupCell g u' ts' m₂ ∧ ∀ m₃, m₂.Records (GroupAt g) m₃ → GroupCell g u' ts' m₃ →
          Q () G₂ m₃ n₂) G m₁ n) :
    P.WP t (ConcM.groupTask g body) Q G m n := by
  have ok : ∀ {x : MemM Unit} {m m' : Mem} {n : Nat} {G : ThreadId → γ}
      {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}, (x.run m).run = some (.ok ((), m')) →
      m.Records (GroupAt g) m' → Q () G m' n → P.WP t (ConcM.liftMem x) Q G m n := by
    intro x m m' n G Q hx r hq
    refine WP.liftMem (fun e he => by rw [hx] at he; cases he) (fun a m'' hr => ?_)
      fun hn => by rw [hx] at hn; cases hn
    rw [hx] at hr; cases hr
    exact ⟨by rw [r.threads], hq⟩
  obtain ⟨m₁, h1, r1, c1⟩ := Thread.groupEnter_run hb hc hct
  unfold ConcM.groupTask
  refine WP.bind (ok h1 r1 (WP.bind (WP.mono ?_ (h m₁ r1 c1))))
  rintro ⟨⟩ G₂ m₂ n₂ ⟨u', ts', w, hct', hb', hc', hq⟩
  obtain ⟨m₃, h3, r3, c3⟩ := Thread.groupLeave_run hb' hc' hct'
  exact ok h3 r3 (hq m₃ r3 c3)

end

end Proto
end Conc

end Zig
