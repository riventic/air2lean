import ZigLean.Sep.Core.Init
import ZigLean.Sep.Sync.Mutex
import ZigLean.Sep.Sync.Word
import ZigLean.Sep.Thread.ThreadFacts
import ZigLean.Conc.Share
import ZigLean.Sep.Thread.WPSteps
import ZigLean.Sep.Sync.LockRest
import ZigLean.Sep.Sync.LockSteps

/-!
# A client's struct on the stack, with sync words in the protocol's rest

A client program of the sync objects (`handoff`, `gatePair`, …) keeps its shared struct in
`main`'s first stack block, which follows the program's globals: an `io` prefix (0.16.0 and 0.17.1
`std.Io`; length 0 when there is none), the sync objects' words and the data their mutex owns. The
protocol's rest holds the bytes of `io` (read-shared) and the struct's full extent, which pins the
block for every thread's step, and the cells of the futex words that no thread owns (a condition's
state and epoch, an event's word), as the memory's cells (`cellsAt`).

`StructLo` is that layout: the size and alignment, the length of `io` and what its bytes hold, the
block, and the bytes `W` of the words in the rest. This module states once, for every such layout
and every lock `L` in that block, the facts each client protocol needs about its rest: `Rest.split`
(one word's cells and the others), `Rest.step` (after a step at one word), `Rest.congr`, `blk_of`
(the extent in the rest pins the block), `cells_same` (a step that keeps the rest keeps the words'
cells) and `BlkOk.lstep` (a step of the lock's code keeps the block), `Rest.word_cells` (after a
step at one word, the block and the other words' cells), `BlkOk.of_fowned` (the block before the
protocol starts, from the extent `main` owns), and `BlkOk.freeable` / `BlkOk.freeable_races`
(`main` may free the struct after its joins). A client's family of futex
words in the rest is `Words` (`.box`, `.apart`, `.word`, `.fp`); an aligned address is aligned for
a divisor (`mod_of_dvd`). The read of `io` is one rule, `FLock.Fits.wp_readIoV` (`wp_readIo` at the
handle `Io`): the protocol shows that its rest holds `io`'s part (`Rest.ioPart`, or the rest itself
when it is `io`'s part, `IoRest`), and `IoRest.io_rest` and `io_cov` discharge
`FLock.Fits.wp_readRest`'s obligations.

**The memory of the program's globals** is in the rest too, with what the program knows of its
`const` globals: `Backdrop E`, for a persistent assertion `E`. `StructLo.env` is the one for the
sync objects the client calls: their environments (`MutexImpl.env`, `CondImpl.env`, …). It is in
`io`'s part of the rest (`IoRest`), so **every protocol with a struct in its rest gives the
environments** (`Proto.Gives`, from `IoRest.knows` or `Rest.knows`), and a program starts with it
when its globals hold them (`FOwned.start_globals`, `IoRest.start`, `Rest.start`). Objects that
ask for nothing (`emp`) run from no globals (`Mem.Knows.emp`).

A struct with no `io` prefix has the extent alone next to the globals (`IoExt.of_bext`); a
client's padding is `main`'s part, not the rest's.

Its clients are the protocols of `gatePair` (`Proofs/Sync/Gate/Protocol.lean`), `handoff`
(`Proofs/Shared/Handoff/Protocol.lean`), `mutexCounter`
(`Proofs/Shared/MutexCounter/Protocol.lean`), `semaphoreCounter`
(`Proofs/Sync/SemCounter/Protocol.lean`), the mailbox (`Proofs/Sync/Mailbox/Protocol.lean`), the
snapshot cache (`Proofs/Sync/SnapshotCache.lean`) and the wait group
(`Proofs/Threadsync/WaitGroup/Protocol.lean`, whose group state in the rest is a 64-bit word:
`Rest.split` and `Rest.step` hold for a word of every width).
-/

namespace Zig

open Conc FAssn

/-- Two resources with the same heap, knowledge and ghost part are equal. -/
theorem Res.eq_of {a b : Res} (hh : a.heap = b.heap) (hk : a.know = b.know) (hg : a.gh = b.gh) :
    a = b := by
  cases a; cases b; simp only at hh hk hg; subst hh hk hg; rfl

/-! ## The program's globals in the rest -/

/-- The memory of the program's globals in a protocol's rest (module doc): any cells, no ghost
state, and knowledge that has the persistent assertion `E`. -/
def Backdrop (E : FAssn) : FAssn := fun r => r.gh = Ghost.unit ∧ r.know.Has E

/-- A program with no globals, whose sync objects ask for nothing. -/
theorem Backdrop.nil : Backdrop emp rnil := ⟨rfl, .emp⟩

/-- What the globals' memory knows can be handed out, as often as it is asked for. -/
theorem Backdrop.copy {E : FAssn} (hE : Persistent E) {r : Res} (h : Backdrop E r) :
    (E ⋆ Backdrop E) r := by
  obtain ⟨hg, rE, he, hk⟩ := h
  obtain ⟨h1, h2⟩ := hE rE he
  refine Persistent.absorb (k := rE.know) ?_ hk ⟨hg, rE, he, hk⟩
  rwa [← Res.eq_of (a := rE) (b := ⟨FHeap.empty, rE.know, Ghost.unit⟩) h1 rfl h2]

/-- **A lock's invariant whose rest has the backdrop of `E` knows `E`** (so a protocol with it gives
the environment `E`, `Proto.Gives`). -/
theorem Backdrop.knows {γ : Type} {L : FLock γ} {G : ThreadId → γ} {rX : Res} {m : Mem}
    {A E : FAssn} (hi : L.Inv G rX m) (h : (A ⋆ Backdrop E) rX) : m.Knows E := by
  obtain ⟨r₁, r₂, -, rfl, -, -, hk⟩ := h
  exact hk.mono hi.rest_know.right

/-- A part `r` of `main` at the start is apart from the globals in the rest `rB`. -/
theorem FOwned.disj_rest {own : ThreadId → Res} {rB : Res} {m : Mem} {t : ThreadId}
    (ho : FOwned own rB m) (ht : t < m.threads.size) :
    FHeap.Disjoint (own t).heap rB.heap := by
  obtain ⟨rR, -, -, hh⟩ := ho.part ht
  exact FHeap.disjoint_union_right.mp hh.disj |>.2

/-- **The memory has the resource `K`** next to a frame with no ghost state: what `main` can take at the
program's start (`FOwned.start_globals_own`). It is cells of the program's globals, what the memory knows
(`sep_known`), environment components (`sep_env`: the count of clock reads) and the plain mode
(`sep_plain`); not the token of the running thread and not a step budget. -/
def Mem.Has (m : Mem) (K : FAssn) : Prop := ∃ r rF, K r ∧ rF.gh = Ghost.unit ∧ r.NoCur ∧
  (∀ L, r.gh.ac.auth .cred L = 0) ∧ Holds m r rF

theorem Mem.Has.mono {m : Mem} {K K' : FAssn} (h : m.Has K) (hK : ∀ r, K r → K' r) : m.Has K' :=
  h.imp fun _ => .imp fun _ h => ⟨hK _ h.1, h.2⟩

/-- **A resource with no ghost state that the memory holds** next to some frame. The frame can have a
ghost state, which nobody gets. -/
theorem Mem.Has.of_holds {m : Mem} {K : FAssn} {r rF : Res} (hns : m.NoStack) (hK : K r)
    (hg : r.gh = Ghost.unit) (hh : Holds m r rF) : m.Has K := by
  -- the frame: the memory's other cells
  refine ⟨r, ⟨fun l => if r.heap l = none then m.fheap l else none, Know.none, Ghost.unit⟩, hK, rfl,
    fun _ => by rw [hg]; rfl, fun _ => by rw [hg]; rfl, fun l => ?_,
    SMatch.of_fmatch ⟨fun l => ?_, fun l fc hl => ?_⟩ fun _ => ?_, hh.know, Know.sub_none _, ?_⟩
  · by_cases h : r.heap l = none
    · exact .inl h
    · exact .inr (by simp [h])
  · cases h : r.heap l with
    | none => simpa [FHeap.union_apply, h] using (FMatch.fheap m).1 l
    | some fc =>
      obtain ⟨c, hc, hn⟩ := hh.heap.cell (l := l) (fc := fc) (by simp [FHeap.union_apply, h])
      simp [FHeap.union_apply, h, hc, hn]
  · cases h : r.heap l with
    | none =>
      simp only [FHeap.union_apply, h, Option.none_or, ↓reduceIte] at hl
      exact (FMatch.fheap m).2 l fc hl
    | some fc' =>
      simp only [FHeap.union_apply, h, Option.some_or, Option.some.injEq] at hl
      subst hl
      exact hh.heap.tag (l := l) (by simp [FHeap.union_apply, h])
  · rw [hg, Ghost.add_unit]; exact SCell.empty_zero
  · rw [hg]; exact GOk.unit hns

theorem Mem.Has.emp {m : Mem} (hns : m.NoStack) : m.Has FAssn.emp :=
  .of_holds hns (r := rnil) (rF := ⟨m.fheap, Know.none, Ghost.unit⟩) ⟨rfl, rfl, rfl⟩ rfl
    ⟨fun _ => .inl rfl,
      SMatch.of_fmatch (by simpa using FMatch.fheap m) fun _ => by
        rw [Ghost.add_unit]; exact SCell.empty_zero,
      Know.sub_none _, Know.sub_none _, by simpa [Ghost.add_unit] using GOk.unit hns⟩

/-- What the memory knows, next to a resource that it has. -/
theorem Mem.Has.sep_known {m : Mem} {E K : FAssn} (hE : Persistent E) (hk : m.Knows E)
    (h : m.Has K) : m.Has (E ⋆ K) := by
  obtain ⟨rE, h₁, hk⟩ := hk
  obtain ⟨r, rF, h₂, hF, hc, ha, hh⟩ := h
  obtain ⟨he, hge⟩ := hE rE h₁
  have e : rsum rE r = ⟨r.heap, r.know.union rE.know, r.gh⟩ :=
    Res.eq_of (by simp [he, FHeap.empty_union]) (Know.union_comm ..) (by simp [hge, Ghost.unit_add])
  exact ⟨rsum rE r, rF, ⟨rE, r, fun _ => .inl (by rw [he]; rfl), rfl, h₁, h₂⟩, hF,
    by rw [e]; exact hc, by rw [e]; exact ha, by rw [e]; exact hh.addKnow hk⟩

/-- **An environment component of the memory** (`envOwn`; the count of clock reads), next to a resource
that has none of it. -/
theorem Mem.Has.sep_env {m : Mem} {K : FAssn} (k : EnvKey) (h : m.Has K)
    (hK : ∀ r, K r → ∀ v, r.gh.env ⟨k, v⟩ = 0) (hk : k.Exclusive := by trivial) :
    m.Has (envOwn k (m.env k) ⋆ K) := by
  obtain ⟨r, rF, h, hF, hc, ha, hh⟩ := h
  exact ⟨_, rF, envOwn_sep_intro h, hF, fun v => by simpa using hc v, fun L => by simpa using ha L,
    hh.addEnv k (fun v => by simp [hK r h v, hF]) hk⟩

/-- **The plain mode**, next to a resource that the memory has. -/
theorem Mem.Has.sep_plain {m : Mem} {K : FAssn} (hns : m.NoStack) (h : m.Has K) :
    m.Has (plain ⋆ K) := by
  obtain ⟨r, rF, h, hF, hc, ha, hh⟩ := h
  refine ⟨⟨r.heap, r.know, r.gh.add Ghost.plain⟩, rF, ?_, hF, fun v => ?_, fun L => ?_,
    hh.addPlain hns fun L => by simp [ha L, hF]⟩
  · exact ⟨⟨FHeap.empty, Know.none, Ghost.plain⟩, r, (FHeap.disjoint_empty _).symm,
      by simp [FHeap.empty_union, Know.none_union, Ghost.add_comm r.gh], plain_intro, h⟩
  · simpa [Ghost.plain] using hc v
  · simpa [Ghost.plain] using ha L

/-- **The state of a clock over the OS** (OSK-01), next to a resource that has no count of clock reads: the
count, what the memory knows (the clock's userdata) and the plain mode. -/
theorem Mem.Has.sep_clock {m : Mem} {E K : FAssn} (hns : m.NoStack) (hE : Persistent E)
    (hk : m.Knows E) (h : m.Has K) (hK : ∀ r, K r → ∀ v, r.gh.env ⟨.clock, v⟩ = 0) :
    m.Has (K ⋆ (clockOwn m.os.clockReads ⋆ (E ⋆ plain))) := by
  have h := ((h.sep_env .clock hK).sep_plain hns).sep_known hE hk
  rwa [show (E ⋆ plain ⋆ envOwn .clock (m.env .clock) ⋆ K) =
    (K ⋆ (clockOwn m.os.clockReads ⋆ (E ⋆ plain))) from by ac_rfl] at h

/-- **A global `var`'s typed value at program start** (`globals_pts`). -/
theorem Mem.Has.of_global {T : Type} [Enc T] {σ : Placement}
    {gs : List (Array Byte × Nat × BlockKind)} (hK0 : ∀ g ∈ gs, g.2.2.mappedLo = 0) {j : Nat}
    {bs : Array Byte} {a : Nat} {K : BlockKind} {v : T} (hj : gs[j]? = some (bs, a, K))
    (hs : bs.size = Enc.size T) (hv : Enc.decode bs = pure v) (hK : K ≠ .constGlobal) (ha : 0 < a) :
    (Mem.ofGlobals σ gs).Has (up (pts ⟨some j, 0⟩ a v)) := by
  obtain ⟨hh, hg⟩ := initRes_holds σ gs hK0
  obtain ⟨r₁, r₂, hd, he, h₁, -⟩ := globals_pts hj hs hv hK ha hg
  rw [he] at hh
  exact .of_holds (Mem.noStack_of_stacks (Mem.ofGlobals_stacks σ gs).1) h₁ h₁.2.2 (hh.split hd)

/-- **The start of `main` with a part of the globals** of a program with the globals `gs` that know
`E` and have `K` (`Mem.Has`), as the facts a `WP` walk of `main` needs: `main` holds the part `rK` with `K`
and the plain mode, the rest has the other globals and the knowledge (`Backdrop E`), one thread, no
atomic location, no waiter, and the next block follows the globals. -/
theorem FOwned.start_globals_own {σ : Placement} {gs : List (Array Byte × Nat × BlockKind)}
    (hfit : Mem.GlobalsFit gs) {E K : FAssn} (hE : (Mem.ofGlobals σ gs).Knows E)
    (hK : (Mem.ofGlobals σ gs).Has K) {m : Mem} (hm : m = Mem.ofGlobals σ gs) :
    ∃ rK rX, K rK ∧ Backdrop E rX ∧
      FOwned (Conc.upd (fun _ => rnil) 0 ⟨rK.heap, rK.know, rK.gh.add Ghost.plain⟩) rX
        { m with current := 0 } ∧
      m.threads = #[{ spawner := 0, joined := true }] ∧ m.atomics = #[] ∧ m.waiters = #[] ∧
      m.blocks.size = gs.length := by
  subst hm
  obtain ⟨rE, hE, hk⟩ := hE
  obtain ⟨rK, rF, hK, hF, hc, ha, hh⟩ := hK
  have hs := Mem.init_fseq σ gs hfit
  have hns := Mem.noStack_of_stacks (Mem.ofGlobals_stacks σ gs).1
  have h1 : (Mem.ofGlobals σ gs).threads.size = 1 := by rw [Mem.ofGlobals_threads]; rfl
  have hf : (Mem.ofGlobals σ gs).footprint = #[] := Mem.ofGlobals_footprint σ gs
  have ho := FOwned.start_plain (m := Mem.ofGlobals σ gs) hf
    (by rw [Mem.ofGlobals_clocks, Mem.ofGlobals_threads]; rfl) hs.2.1 hs.2.2
    (Mem.MsgCov.of_atomics (Mem.ofGlobals_atomics σ gs)) (by rw [h1]; decide) hns
  -- the rest: the frame, with what the memory knows
  have hP := (hh.swap.addKnow hk).swap.addPlain hns fun L => by simp [ha L, hF]
  suffices FOwned (Conc.upd (fun _ => rnil) 0 ⟨rK.heap, rK.know, rK.gh.add Ghost.plain⟩)
      ⟨rF.heap, rF.know.union rE.know, rF.gh⟩ (Mem.ofGlobals σ gs) from
    ⟨rK, ⟨rF.heap, rF.know.union rE.know, rF.gh⟩, hK, ⟨hF, rE, hE, fun _ h => .inr h⟩,
      this.current 0, Mem.ofGlobals_threads σ gs, Mem.ofGlobals_atomics σ gs,
      Mem.ofGlobals_waiters σ gs, Mem.ofGlobals_size σ gs⟩
  refine ⟨⟨_, ?_, hP⟩, fun u hu => ?_, fun u hu => ?_, ho.csize, ho.conc, fun u => ?_,
    fun v => by rw [show Res.gh _ = _ from hF]; rfl⟩
  · rw [h1]
    exact ⟨_, rnil, FHeap.disjoint_empty _, (rsum_rnil _).symm, by rw [partOf, Conc.upd_self],
      rfl, rfl, rfl⟩
  · exact ⟨fun e he => by simp [hf] at he, fun e he => by simp [hf] at he⟩
  · rw [Conc.upd_ne _ _ (by unfold ThreadId at *; omega)]; exact ⟨rfl, rfl, rfl⟩
  · by_cases e : u = 0
    · subst e; rw [Conc.upd_self]; intro v; simpa [Ghost.plain] using hc v
    · rw [Conc.upd_ne _ _ e]; exact fun _ => rfl

/-- **The start of `main`** of a program with the globals `gs` that hold `E`
(`FOwned.start_globals_own` with nothing of the globals in `main`'s part; as `FOwned.start0_facts`
with no globals): `main` holds the plain mode alone. -/
theorem FOwned.start_globals {σ : Placement} {gs : List (Array Byte × Nat × BlockKind)}
    (hfit : Mem.GlobalsFit gs) {E : FAssn} (hE : (Mem.ofGlobals σ gs).Knows E) {m : Mem}
    (hm : m = Mem.ofGlobals σ gs) : ∃ rX, Backdrop E rX ∧
      FOwned (Conc.upd (fun _ => rnil) 0 ⟨FHeap.empty, Know.none, Ghost.plain⟩) rX
        { m with current := 0 } ∧
      plain (Conc.upd (fun _ => rnil) 0 ⟨FHeap.empty, Know.none, Ghost.plain⟩ 0) ∧
      m.threads = #[{ spawner := 0, joined := true }] ∧ m.atomics = #[] ∧ m.waiters = #[] ∧
      m.blocks.size = gs.length := by
  obtain ⟨rK, rX, hK, hX, ho, h⟩ := FOwned.start_globals_own hfit hE (K := emp)
    (.emp (Mem.noStack_of_stacks (Mem.ofGlobals_stacks σ gs).1)) hm
  obtain rfl : rK = rnil := Res.eq_of hK.1 hK.2.1 hK.2.2
  exact ⟨rX, hX, by simpa [Ghost.unit_add] using ho, by rw [Conc.upd_self]; exact plain_intro, h⟩

/-- **The start of `main` with every global in its part**, for a protocol whose rest is empty
(`ForkJoin`): `FOwned.start_globals` with the rest moved to `main`. -/
theorem FOwned.start_globals_main {σ : Placement} {gs : List (Array Byte × Nat × BlockKind)}
    (hfit : Mem.GlobalsFit gs) {E : FAssn} (hE : (Mem.ofGlobals σ gs).Knows E) {m : Mem}
    (hm : m = Mem.ofGlobals σ gs) : ∃ r, (Backdrop E ⋆ plain) r ∧ r.gh = Ghost.plain ∧
      FOwned (Conc.upd (fun _ => rnil) 0 r) rnil { m with current := 0 } ∧
      m.threads = #[{ spawner := 0, joined := true }] ∧ m.atomics = #[] ∧ m.waiters = #[] ∧
      m.blocks.size = gs.length := by
  obtain ⟨rX, hX, ho, hpl, hth, ha, hw, hb⟩ := FOwned.start_globals hfit hE hm
  have h1 : m.threads.size = 1 := by rw [hth]; rfl
  have hf : m.footprint = #[] := by rw [hm]; exact Mem.ofGlobals_footprint σ gs
  rw [Conc.upd_self] at hpl
  generalize hp : (⟨FHeap.empty, Know.none, Ghost.plain⟩ : Res) = p at ho hpl
  have hd : FHeap.Disjoint p.heap rX.heap := by
    have := ho.disj_rest (t := 0) (by show 0 < m.threads.size; rw [h1]; exact Nat.one_pos)
    rwa [Conc.upd_self] at this
  refine ⟨rsum p rX, sep_comm ⟨p, rX, hd, rfl, hpl, hX⟩, by simp [← hp, hX.1], ⟨⟨rsum p rX, ?_, ?_⟩,
    fun u _ => ?_, fun u hu => ?_, ho.csize, ho.conc, fun u => ?_, fun v => rfl⟩, hth, ha, hw, hb⟩
  · show sepN m.threads.size _ _
    rw [h1]
    exact ⟨_, rnil, FHeap.disjoint_empty _, (rsum_rnil _).symm, by rw [partOf, Conc.upd_self],
      rfl, rfl, rfl⟩
  · obtain ⟨rT, hs, hh⟩ := ho.holds
    replace hs : sepN m.threads.size _ rT := hs
    rw [h1] at hs
    obtain ⟨r₁, r₂, -, rfl, h₁, h₂⟩ := hs
    obtain rfl : r₂ = rnil := Res.eq_of h₂.1 h₂.2.1 h₂.2.2
    obtain rfl : r₁ = p := by rw [h₁, Conc.upd_self]
    rw [show (⟨r₁.heap ∪ rnil.heap, _, _⟩ : Res) = r₁ from rsum_rnil _] at hh
    exact Holds.join hd (FHeap.disjoint_empty _)
      (by rw [show (⟨rX.heap ∪ rnil.heap, _, _⟩ : Res) = rX from rsum_rnil _]; exact hh)
  · exact ⟨fun e he => by simp [hf] at he, fun e he => by simp [hf] at he⟩
  · have hu : m.threads.size ≤ u := hu
    rw [Conc.upd_ne _ _ (by rw [h1] at hu; unfold ThreadId at *; omega)]; exact ⟨rfl, rfl, rfl⟩
  · have h0 := ho.noCur.1 0
    rw [Conc.upd_self] at h0
    by_cases e : u = 0
    · subst e; rw [Conc.upd_self]; exact Res.noCur_rsum h0 ho.noCur.2
    · rw [Conc.upd_ne _ _ e]; exact fun _ => rfl

/-! ## The struct -/

/-- A client's struct on the stack (module doc): its size and alignment, the length of the `io`
prefix, the block `b` it is in (0 for a program with no globals: `main`'s first block follows
them), what the bytes of `io` hold (`ioB`; the handle `Io` for a program with no `Io` of its own),
the bytes `W` of the futex words in the protocol's rest, which lie in the struct, and the
environment `env` of the sync objects the program calls (`MutexImpl.env`, …; several: their `⋆`),
which the program's globals hold. -/
structure StructLo where
  size : Nat
  align : Nat
  io : Nat
  b : BlockId := 0
  ioB : Array Byte → Prop := fun bs => bs.size = Enc.size Io → Enc.decode bs = pure (⟨⟩ : Io)
  W : Zig.Loc → Prop
  [dec : DecidablePred W]
  w_in : ∀ l, W l → l.1 = b ∧ l.2 < size
  env : FAssn := emp

attribute [instance] StructLo.dec

/-- **Where a client's struct is**: its block `b` (the one after the program's globals) and the
environment `env` of its sync objects. A client whose layout has no other parameter takes it as an
instance, so its protocol's definitions are stated once for every program that runs it; its
results give it (`gs.length`, and the environments of the objects the program calls). -/
class StructSite where
  b : BlockId
  env : FAssn

/-- The struct of a client at its `StructSite`. -/
abbrev sPtr [StructSite] : Ptr := ⟨some StructSite.b, 0⟩

namespace StructLo

variable (S : StructLo)

/-- The struct. -/
abbrev ptr : Ptr := ⟨some S.b, 0⟩

/-- The accesses to the bytes of `io` (`0 .. io` of the struct; a zero-length access touches
none). -/
def IoR (e : FootprintEntry) : Prop := e.block = S.b ∧ 0 < e.len ∧ e.off < S.io

/-- The bytes of `io` and the struct's full extent: what `main` gives to the protocol's rest. The
extent pins the block (its size and kind) for every thread's step, so the cells of the words in the
rest are the memory's at every stop (`Rest`, `cells_same`). -/
def IoExt (r : Res) : Prop :=
  ∃ A bs, A % S.align = 0 ∧ bs.size = S.io ∧ S.ioB bs ∧
    (up (bytesAt S.ptr A S.size .stack bs) ⋆ bext S.b S.size .stack) r

/-- `io`'s part of the protocol's rest: the bytes of `io` and the extent (`IoExt`), and the
program's globals with the environment of its sync objects (`Backdrop`). So every protocol with a
struct in its rest gives the environment (`IoRest.knows`, `Rest.knows`). -/
def IoRest : FAssn := S.IoExt ⋆ Backdrop S.env

/-- The protocol's rest `rX`: the cells of the words `W`, and `io`. -/
def Rest (rX : Res) (m : Mem) : Prop :=
  ∃ rIO, S.IoRest rIO ∧ (∀ l, S.W l → rIO.heap l = none) ∧ rX = rsum (cellsAt S.W m) rIO

/-- The struct's block is live, `size` bytes on the stack. -/
def BlkOk (m : Mem) : Prop :=
  ∃ blk, m.blocks[S.b]? = some blk ∧ blk.live = true ∧ blk.bytes.size = S.size ∧ blk.kind = .stack

variable {S}

/-- **`io`'s part of the rest gives the environment** (`Proto.Gives`). -/
theorem IoRest.knows {γ : Type} {L : FLock γ} {G : ThreadId → γ} {rX : Res} {m : Mem}
    (h : S.IoRest rX) (hi : L.Inv G rX m) : m.Knows S.env :=
  Backdrop.knows hi h

/-- **The rest gives the environment** (`Proto.Gives`). -/
theorem Rest.knows {γ : Type} {L : FLock γ} {G : ThreadId → γ} {rX : Res} {m m₀ : Mem}
    (h : S.Rest rX m₀) (hi : L.Inv G rX m) : m.Knows S.env := by
  obtain ⟨_, ⟨r₁, r₂, hd, rfl, -, hB⟩, hW, rfl⟩ := h
  refine Backdrop.knows (A := fun _ => True) hi ⟨rsum (cellsAt S.W m₀) r₁, r₂,
    FHeap.disjoint_union_left.mpr ⟨fun l => ?_, hd⟩, rsum_assoc.symm, trivial, hB⟩
  by_cases hl : S.W l
  · exact .inr (Option.or_eq_none_iff.mp (hW l hl)).2
  · exact .inl (cellsAt_none hl)

/-- **`io`'s part of the rest at the start**: what `main` gives (`IoExt`) and the globals the
program starts with (`FOwned.start_globals`), apart from each other since `main` owned the first
(`FOwned.disj_rest`). -/
theorem IoRest.make {rS rB : Res} (hS : S.IoExt rS) (hB : Backdrop S.env rB)
    (hd : FHeap.Disjoint rS.heap rB.heap) : S.IoRest (rsum rS rB) :=
  ⟨rS, rB, hd, rfl, hS, hB⟩

/-- **A word of those in the rest**, of every width: its cells and the others. -/
theorem Rest.split {n nb : Nat} {rX : Res} {m : Mem} {V : Word n nb} (hV : ∀ l, V.In l → S.W l)
    (h : S.Rest rX m) : ∃ rY, rX = rsum (V.cellsR m) rY ∧ ∀ l, V.In l → rY.heap l = none := by
  obtain ⟨rIO, -, hIO, rfl⟩ := h
  refine ⟨rsum (cellsAt (fun l => S.W l ∧ ¬ V.In l) m) rIO, Res.eq_of ?_ ?_ ?_, fun l hl => ?_⟩
  · funext l
    simp only [FHeap.union_apply, Word.cellsR]
    by_cases hw : V.In l
    · rw [cellsAt_of hw, cellsAt_of (hV l hw), cellsAt_none (fun h => h.2 hw), hIO l (hV l hw)]
      simp
    · rw [cellsAt_none hw]
      by_cases hb : S.W l
      · rw [cellsAt_of hb, cellsAt_of (W := fun l => S.W l ∧ ¬ V.In l) ⟨hb, hw⟩]; simp
      · rw [cellsAt_none hb, cellsAt_none (W := fun l => S.W l ∧ ¬ V.In l) (fun h => hb h.1)]
        simp
  · simp [cellsAt, Word.cellsR, Know.none_union]
  · simp [cellsAt, Word.cellsR]
  · simp only [FHeap.union_apply]
    rw [cellsAt_none (W := fun l => S.W l ∧ ¬ V.In l) (fun h => h.2 hl), hIO l (hV l hl)]; rfl

/-- After a step that changes only the bytes of the word `V` among those in the rest (the others'
cells stay), the rest has `V`'s new cells. -/
theorem Rest.step {n nb : Nat} {rX rY : Res} {m m' : Mem} {V : Word n nb}
    (hV : ∀ l, V.In l → S.W l)
    (h : S.Rest rX m) (hX : rX = rsum (V.cellsR m) rY) (hY : ∀ l, V.In l → rY.heap l = none)
    (hm : ∀ l, S.W l → ¬ V.In l → m'.heap l = m.heap l) :
    S.Rest (rsum (V.cellsR m') rY) m' := by
  obtain ⟨rIO, hR, hIO, rfl⟩ := h
  have hk : rY.know = rIO.know := by
    have := congrArg Res.know hX; simpa [cellsAt, Word.cellsR, Know.none_union] using this.symm
  have hg : rY.gh = rIO.gh := by
    have := congrArg Res.gh hX; simpa [cellsAt, Word.cellsR] using this.symm
  refine ⟨rIO, hR, hIO, Res.eq_of ?_ ?_ ?_⟩
  · funext l
    have hl := congrFun (congrArg Res.heap hX) l
    simp only [FHeap.union_apply, Word.cellsR] at hl ⊢
    by_cases hw : V.In l
    · rw [cellsAt_of hw, cellsAt_of (hV l hw), hY l hw, hIO l (hV l hw)]
    · rw [cellsAt_none hw, Option.none_or] at hl ⊢
      rw [← hl]
      by_cases hb : S.W l
      · rw [cellsAt_of hb, cellsAt_of hb, hm l hb hw]
      · rw [cellsAt_none hb, cellsAt_none hb]
  · simp [cellsAt, Word.cellsR, Know.none_union, hk]
  · simp [cellsAt, Word.cellsR, hg]

/-- A step that keeps the cells of the words in the rest keeps the rest. -/
theorem Rest.congr {rX : Res} {m m' : Mem} (h : S.Rest rX m)
    (hm : ∀ l, S.W l → m'.heap l = m.heap l) : S.Rest rX m' := by
  obtain ⟨rIO, hR, hIO, rfl⟩ := h
  refine ⟨rIO, hR, hIO, Res.eq_of ?_ rfl rfl⟩
  funext l
  simp only [FHeap.union_apply]
  by_cases hb : S.W l
  · rw [cellsAt_of hb, cellsAt_of hb, hm l hb]
  · rw [cellsAt_none hb, cellsAt_none hb]

/-- **The struct's block**: live, `size` bytes on the stack (the extent in the rest), for every
lock whose invariant has a rest with the ghost state of `io`'s part. -/
theorem blk_ofG {γ : Type} {L : FLock γ} {G : ThreadId → γ} {rX rIO : Res} {m : Mem}
    (hi : L.Inv G rX m) (hIO : S.IoRest rIO) (hg : rX.gh = rIO.gh) : S.BlkOk m := by
  obtain ⟨rL, ho, -⟩ := hi.rest
  obtain ⟨rT, -, hh⟩ := ho.holds
  have he := hh.swap.extTrue
  obtain ⟨_, rB, -, rfl, ⟨A, bs, -, -, -, r₁, r₂, -, rfl, -, h2⟩, hB⟩ := hIO
  simp only at he
  rw [Ghost.add_comm] at he; replace he := ExtTrue.of_add he
  rw [Ghost.add_comm] at he; replace he := ExtTrue.of_add he
  rw [hg] at he
  simp only [hB.1, Ghost.add_unit] at he
  rw [Ghost.add_comm] at he; replace he := ExtTrue.of_add he
  rw [bauth_eq h2] at he
  obtain ⟨blk, h1, h2, h3, h4, -⟩ := (he S.b).1 S.size .stack (by simp [Ghost.atExt, ECell.auth1])
  exact ⟨blk, h1, h2, h3, h4⟩

/-- `blk_ofG` for a rest with words. -/
theorem blk_of {γ : Type} {L : FLock γ} {G : ThreadId → γ} {rX : Res} {m m₀ : Mem}
    (hi : L.Inv G rX m) (hr : S.Rest rX m₀) : S.BlkOk m := by
  obtain ⟨rIO, hIO, -, rfl⟩ := hr
  exact blk_ofG hi hIO (by simp [cellsAt])

theorem heap_blk {m : Mem} {b : BlockId} {blk : Block} (hb : m.blocks[b]? = some blk)
    (hl : blk.live = true) (hk : blk.kind = .stack) {x : Nat} (hx : x < blk.bytes.size) :
    m.heap (b, x) = some ⟨blk.bytes[x], blk.addr, blk.bytes.size, blk.kind⟩ := by
  simp [Mem.heap, hb, hl, hx, hk, BlockKind.mappedLo]

/-- **A step that keeps the rest keeps the words' cells**: the lock's invariant after it has them
up to `Cell.norm`, and the extent in the rest pins the block. -/
theorem cells_same {γ : Type} {L : FLock γ} {G' : ThreadId → γ} {rX : Res} {m m' : Mem}
    (hbk : S.BlkOk m) (hi' : L.Inv G' rX m') (hr : S.Rest rX m) :
    ∀ l, S.W l → m'.heap l = m.heap l := by
  rintro ⟨b, x⟩ hl
  obtain ⟨h0, hx⟩ := S.w_in _ hl
  simp only at h0 hx; subst h0
  obtain ⟨blk, hb, hlv, hs, hk⟩ := hbk
  obtain ⟨blk', hb', hlv', hs', hk'⟩ := blk_of hi' hr
  have e := heap_blk hb hlv hk (by omega : x < blk.bytes.size)
  have e' := heap_blk hb' hlv' hk' (by omega : x < blk'.bytes.size)
  have hrc := hi'.restCell (l := (S.b, x))
    (fc := ⟨⟨blk.bytes[x], blk.addr, blk.bytes.size, blk.kind⟩, none⟩) (by
    obtain ⟨rIO, -, hIO, rfl⟩ := hr
    simp only [FHeap.union_apply, cellsAt_of hl, e, hIO (S.b, x) hl]
    rfl)
  rw [e', e]
  rw [e'] at hrc
  simp only [Option.map_some, Option.some.injEq, Cell.norm, Cell.mk.injEq] at hrc
  obtain ⟨hby, had, -⟩ := hrc
  simp only [Option.some.injEq, Cell.mk.injEq]
  exact ⟨hby, had, by omega, by rw [hk, hk']⟩

/-- `io`'s part of the rest has the bytes of `io` (a struct whose rest is `io`'s part alone, as
`mutexCounter`'s, uses it directly). -/
theorem IoRest.rest_io {r : Res} (h : S.IoRest r) {x : Nat} (hx : x < S.io) :
    r.heap (S.b, x) ≠ none := by
  obtain ⟨_, _, -, rfl, ⟨A, bs, -, hbs, -, r₁, r₂, -, rfl, h1, -⟩, -⟩ := h
  exact rsum_heap_ne_l (rsum_heap_ne_l
    ((up_bytesAt_some h1 rfl (S.b, x)).mpr ⟨rfl, by simp, by simp [hbs]; omega⟩))

/-- **A struct with no `io` prefix**: `main` gives the struct's extent alone. -/
theorem IoExt.of_bext {r : Res} {A : Nat} (h0 : S.io = 0) (hA : A % S.align = 0)
    (h : bext S.b S.size .stack r)
    (hio : S.ioB #[] := by exact fun h => absurd h (by decide)) : S.IoExt r :=
  ⟨A, #[], hA, by rw [h0]; rfl, hio, rnil, r,
    (FHeap.disjoint_empty _).symm, (rnil_rsum r).symm,
    ⟨⟨S.b, rfl, Int.le_refl _, fun l => by simp [FHeap.erase, FHeap.empty]⟩, rfl, rfl⟩, h⟩

/-- The rest has the bytes of `io`. -/
theorem rest_io {rX : Res} {m : Mem} (hr : S.Rest rX m) {x : Nat} (hx : x < S.io) :
    rX.heap (S.b, x) ≠ none := by
  obtain ⟨rIO, hIO, -, rfl⟩ := hr
  exact rsum_heap_ne_r (hIO.rest_io hx)

/-- The rest has the cells of the words, where the memory has them. -/
theorem rest_W {rX : Res} {m : Mem} (hr : S.Rest rX m) (hw : ∀ l, S.W l → m.heap l ≠ none)
    {l : Zig.Loc} (hl : S.W l) : rX.heap.erase l ≠ none := by
  obtain ⟨rIO, -, -, rfl⟩ := hr
  have := cellsAt_some hl (hw l hl) (m := m)
  simp only [FHeap.erase, FHeap.union_apply, ne_eq, Option.map_eq_none_iff, Option.or_eq_none_iff,
    not_and]
  intro h; exact absurd h this

/-- A byte of the struct that the rest after a step holds with its cell before it: the same cell
(the block is pinned). -/
theorem cell_eq {γ : Type} {L : FLock γ} {G' : ThreadId → γ} {rX' : Res} {m m' : Mem}
    (hbk : S.BlkOk m) (hbk' : S.BlkOk m') (hi' : L.Inv G' rX' m') {x : Nat} (hx : x < S.size)
    (hr : rX'.heap (S.b, x) = (m.heap (S.b, x)).map fun c => ⟨c, none⟩) :
    m'.heap (S.b, x) = m.heap (S.b, x) := by
  obtain ⟨blk, hb, hlv, hs, hk⟩ := hbk
  obtain ⟨blk', hb', hlv', hs', hk'⟩ := hbk'
  have e := heap_blk hb hlv hk (by omega : x < blk.bytes.size)
  have e' := heap_blk hb' hlv' hk' (by omega : x < blk'.bytes.size)
  rw [e] at hr
  have hrc := hi'.restCell (l := (S.b, x)) hr
  rw [e', e]
  rw [e'] at hrc
  simp only [Option.map_some, Option.some.injEq, Cell.norm, Cell.mk.injEq] at hrc
  obtain ⟨hby, had, -⟩ := hrc
  simp only [Option.some.injEq, Cell.mk.injEq]
  exact ⟨hby, had, by omega, by rw [hk, hk']⟩

/-- **After a step at a word `V` of the rest** (of every width), whose lock invariant has the
rest with `V`'s new cells: the struct's block stays, and the cells of the other words in the rest
stay (the block is pinned, `cell_eq`). -/
theorem Rest.word_cells {γ : Type} {L : FLock γ} {G' : ThreadId → γ} {n nb : Nat} {V : Word n nb}
    {rY : Res} {m m' : Mem} (hr : S.Rest (rsum (V.cellsR m) rY) m) (hbk : S.BlkOk m)
    (hi' : L.Inv G' (rsum (V.cellsR m') rY) m') :
    S.BlkOk m' ∧ ∀ l, S.W l → ¬ V.In l → m'.heap l = m.heap l := by
  obtain ⟨rIO, hIO, hIOoff, hrX⟩ := hr
  have hg : rY.gh = rIO.gh := by
    have := congrArg Res.gh hrX; simpa [cellsAt, Word.cellsR] using this
  have hbk' := blk_ofG hi' hIO (by simp [cellsAt, Word.cellsR, hg])
  refine ⟨hbk', ?_⟩
  rintro ⟨b, x⟩ hl hw
  obtain ⟨h0, hx⟩ := S.w_in _ hl
  simp only at h0 hx; subst h0
  refine cell_eq hbk hbk' hi' hx ?_
  have := congrFun (congrArg Res.heap hrX) (S.b, x)
  simp only [FHeap.union_apply] at this ⊢
  rw [cellsAt_none hw, Option.none_or] at this ⊢
  rw [this, cellsAt_of hl, hIOoff (S.b, x) hl, Option.or_none]

/-- The frame of a step on a part with a lock's word and the rest `rX` (`FLock.Inv.wp_liftM`):
it has the rest's bytes, and the lock's. -/
theorem frame_rest {γ : Type} {L : FLock γ} {rX : Res} {m : Mem} {l : Zig.Loc}
    (h : rX.heap.erase l ≠ none) : (rsum (L.wordR m) rX).heap.erase l ≠ none := by
  simp only [rsum, FHeap.erase, FHeap.union_apply, ne_eq, Option.map_eq_none_iff,
    Option.or_eq_none_iff, not_and] at h ⊢
  intro _; exact h

/-- `frame_rest` at a byte of `io`. -/
theorem frame_io {γ : Type} {L : FLock γ} {rX : Res} {m : Mem} (hr : S.Rest rX m) {b : BlockId}
    {x : Nat} (hx : x < S.io) (hb : S.b = b := by rfl) :
    (rsum (L.wordR m) rX).heap.erase (b, x) ≠ none := by
  subst hb
  exact frame_rest (by simpa [FHeap.erase] using rest_io hr hx)

theorem frame_word {γ : Type} {L : FLock γ} [L.HasWord] {G : ThreadId → γ} {rX : Res} {m : Mem}
    (hi : L.Inv G rX m) {x : Nat} (h1 : L.o ≤ x) (h2 : x < L.o + 4) :
    (rsum (L.wordR m) rX).heap.erase (L.b, x) ≠ none := by
  have := LockWord.wordR_some hi.w.blk (l := (L.b, x)) ⟨rfl, h1, h2, ‹_›⟩
  simp only [rsum, FHeap.erase, FHeap.union_apply, ne_eq, Option.map_eq_none_iff,
    Option.or_eq_none_iff, not_and]
  intro h; exact absurd h this

/-- A step of the code of a lock in the struct keeps the struct: it writes at most the lock's
bytes. -/
theorem BlkOk.lstep {γ : Type} {L : FLock γ} (hLb : L.b = S.b) {t : ThreadId} {m m' : Mem}
    (hb : S.BlkOk m) (hs : L.Step t m m') : S.BlkOk m' := by
  obtain ⟨blk, hb, hl, hsz, hk⟩ := hb
  rcases hs.blocks with e | ⟨blk', bs, h1, -, h3, h4, h5⟩
  · exact ⟨blk, by rw [e]; exact hb, hl, hsz, hk⟩
  · rw [hLb] at h1
    rw [hb] at h1; cases h1
    refine ⟨{ blk with bytes := writeBytes blk.bytes L.o bs }, ?_, hl, ?_, hk⟩
    · rw [h5, hLb]; show (m.blocks.set! S.b _)[S.b]? = _
      rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt
        (Array.getElem?_eq_some_iff.mp hb).1]
    · show (writeBytes blk.bytes L.o bs).size = S.size
      rw [writeBytes_size _ _ _ (by rw [h3]; exact h4), hsz]

/-- The struct after a step that keeps each block as live, as large and of the same kind
(`FCond.MStep.block`, `FEvent.MStep.block`). -/
theorem BlkOk.of_block {m m' : Mem} (h : S.BlkOk m)
    (hb : ∀ (b : BlockId) (blk : Block), m.blocks[b]? = some blk → ∃ blk', m'.blocks[b]? = some blk' ∧
      blk'.live = blk.live ∧ blk'.bytes.size = blk.bytes.size ∧ blk'.kind = blk.kind) :
    S.BlkOk m' := by
  obtain ⟨blk, h1, h2, h3, h4⟩ := h
  obtain ⟨blk', e1, e2, e3, e4⟩ := hb _ _ h1
  exact ⟨blk', e1, by rw [e2]; exact h2, by rw [e3]; exact h3, by rw [e4]; exact h4⟩

/-- **The struct's block before the protocol starts**: the running thread `t` (`main` after its
allocation and its stores) owns the struct's full extent, which pins the block. The extent is
anywhere in the thread's part `P`: `fsym`'s planner finds it (`hu`, as the child's part at a
spawn), next to the struct's bytes in any split. -/
theorem BlkOk.of_fowned {own : ThreadId → Res} {r rO : Res} {m : Mem} {t : ThreadId}
    {P R : FAssn} (ho : FOwned (upd own t r) rO m) (hp : P r)
    (hu : EUpd P (R ⋆ bext S.b S.size .stack)) (hc : m.current = t) (ht : t < m.threads.size) :
    S.BlkOk m := by
  obtain ⟨rR, -, -, hh⟩ := ho.part ht
  rw [upd_self] at hh
  obtain ⟨_, hh', hq⟩ := hu _ _ _ hh.toNoFp hp
    (Mem.FConc.noFp ⟨by rw [hc, ho.csize]; exact ht, ho.conc.1, ho.conc.2.1⟩)
  obtain ⟨blk, hb, hl, hs, hk, -⟩ := hh'.ofNoFp.bauth (sep_comm hq)
  exact ⟨blk, hb, hl, hs, hk⟩

/-- The struct after a step that keeps the blocks (a load). -/
theorem BlkOk.of_blocks {m m' : Mem} (h : S.BlkOk m) (e : m'.blocks = m.blocks) : S.BlkOk m' := by
  unfold BlkOk at h ⊢; rw [e]; exact h

/-- **The struct may be freed** once every clock is below the current thread's (`main` after its
joins): the premise of the library's free (`WP.liftMem_free`). -/
theorem BlkOk.freeable {m : Mem} {b : BlockId} (h : S.BlkOk m) (hb : S.b = b)
    (hc : m.ClocksLe) : m.Freeable b := by
  subst hb
  obtain ⟨blk, h1, h2, -, h4⟩ := h
  exact Mem.Freeable.of_clocksLe h1 h2 (by rw [h4]; nofun) hc

/-- **The struct may be freed** once no block's end races with an access (`main` after it joined
every thread: `freeRaces_of_joined`). -/
theorem BlkOk.freeable_races {m : Mem} {b : BlockId} (h : S.BlkOk m) (hb : S.b = b)
    (hr : ∀ b k, m.freeRaces b k = false) : m.Freeable b := by
  subst hb
  obtain ⟨blk, h1, h2, -, h4⟩ := h
  exact Mem.Freeable.intro h1 h2 (by rw [h4]; nofun) (hr _ _)

/-- Two words whose bytes are apart: the condition of `Word.keep_op` and `FCond.MStep.word`. -/
theorem apart_of {V V' : Word 32 4} (h : ∀ l, V'.In l → ¬ V.In l) :
    V.b ≠ V'.b ∨ V.o + 4 ≤ V'.o ∨ V'.o + 4 ≤ V.o := by
  by_cases hb : V.b = V'.b
  · refine .inr (Classical.byContradiction fun hc => ?_)
    by_cases h2 : V'.o ≤ V.o
    · exact h (V'.b, V.o) ⟨rfl, h2, by dsimp only; omega⟩
        ⟨hb.symm, Nat.le_refl _, by dsimp only; omega⟩
    · exact h (V'.b, V'.o) ⟨rfl, Nat.le_refl _, by dsimp only; omega⟩
        ⟨hb.symm, by dsimp only; omega, by dsimp only; omega⟩
  · exact .inl hb

/-- **A client's family `F` of futex words in the rest** (its condition's state and epoch, an
event's word): each in the struct's block, 4-aligned, with its bytes among the words `W`. -/
def Words (S : StructLo) (F : Word 32 4 → Prop) : Prop :=
  ∀ V, F V → V.b = S.b ∧ V.o % 4 = 0 ∧ ∀ l, V.In l → S.W l

theorem Words.b {F : Word 32 4 → Prop} (h : S.Words F) {V : Word 32 4} (hV : F V) : V.b = S.b :=
  (h V hV).1

/-- A word of the family is in the rest's words. -/
theorem Words.box {F : Word 32 4 → Prop} (h : S.Words F) {V : Word 32 4} (hV : F V) :
    ∀ l, V.In l → S.W l :=
  (h V hV).2.2

/-- Two words of the family: the same, or their bytes apart. -/
theorem Words.apart {F : Word 32 4 → Prop} (h : S.Words F) {V V' : Word 32 4} (hV : F V)
    (hV' : F V') : V' = V ∨ ∀ l, V'.In l → ¬ V.In l := by
  obtain ⟨hb, ho, -⟩ := h V hV
  obtain ⟨hb', ho', -⟩ := h V' hV'
  by_cases e : V'.o = V.o
  · left
    obtain ⟨b, o, _⟩ := V; obtain ⟨b', o', _⟩ := V'
    have e1 : b' = b := hb'.trans hb.symm
    have e2 : o' = o := e
    subst e1 e2; rfl
  · right; rintro l ⟨-, h2, h3⟩ ⟨-, h5, h6⟩; omega

/-- Two words of the family: the same, or apart as `Word.keep_op` and `FCond.MStep.word` state
it. -/
theorem Words.word {F : Word 32 4 → Prop} (h : S.Words F) {V V' : Word 32 4} (hV : F V)
    (hV' : F V') : V' = V ∨ V.b ≠ V'.b ∨ V.o + 4 ≤ V'.o ∨ V'.o + 4 ≤ V.o :=
  (h.apart hV hV').imp_right apart_of

/-- An access at a word of the family is in the struct at or past `lo`, for every `lo` below the
family's offsets (a client's lock lies before its words: `FCond.MStep`'s footprint). -/
theorem Words.fp {F : Word 32 4 → Prop} (h : S.Words F) {lo : Nat} (hlo : ∀ V, F V → lo ≤ V.o)
    {e : FootprintEntry} {V : Word 32 4} (hV : F V) (he : e.block = V.b ∧ e.off = V.o ∧ e.len = 4) :
    e.block = S.b ∧ lo ≤ e.off :=
  ⟨he.1.trans (h.b hV), he.2.1 ▸ hlo V hV⟩

/-- An address aligned for the struct is aligned for each `a` that divides the struct's
alignment. -/
theorem mod_of_dvd {a A : Nat} (ha : a ∣ S.align) (hA : A % S.align = 0) : A % a = 0 :=
  Nat.mod_eq_zero_of_dvd (Nat.dvd_trans ha (Nat.dvd_of_mod_eq_zero hA))

/-! ## `io` and the field pointers -/

/-- **`io` is in `io`'s part of the rest**, for a struct with an `io` prefix of the size of `io`'s
type `T` whose load alignment `a` divides the struct's: its bytes, which decode to the value `v`
(`hdec`), at the struct's aligned address. -/
theorem IoRest.io_rest {T : Type} [Enc T] {v : T} {a : Nat} (hio : S.io = Enc.size T)
    (hdec : ∀ bs, bs.size = Enc.size T → S.ioB bs → Enc.decode bs = pure v) (ha : a ∣ S.align)
    {r : Res} (h : S.IoRest r) :
    ∃ r₁ A Z K' bs, up (bytesAt S.ptr A Z K' bs) r₁ ∧
      (∀ l fc, r₁.heap l = some fc → r.heap l = some fc) ∧ bs.size = Enc.size T ∧
      Enc.decode bs = pure v ∧ (A + S.ptr.off.toNat) % a = 0 ∧ K' ≠ .constGlobal := by
  obtain ⟨_, _, -, hr, ⟨A, bs, hA, hbs, hB, r₁, r₂, -, rfl, h₁, -⟩, -⟩ := h
  refine ⟨r₁, A, _, _, bs, h₁, fun l fc hl => by rw [hr]; simp [FHeap.union_apply, hl],
    by rw [hbs, hio], hdec bs (by rw [hbs, hio]) hB, ?_, by decide⟩
  simpa using mod_of_dvd ha hA

/-- `io`'s part of the rest is in the rest (it has none of the words' cells). -/
theorem Rest.ioPart {rX : Res} {m : Mem} (hr : S.Rest rX m) :
    ∃ rIO, S.IoRest rIO ∧ ∀ l fc, rIO.heap l = some fc → rX.heap l = some fc := by
  obtain ⟨rIO, hIO, hIOoff, hrX⟩ := hr
  refine ⟨rIO, hIO, fun l fc hl => ?_⟩
  have hb : ¬ S.W l := fun hb => by rw [hIOoff l hb] at hl; cases hl
  rw [hrX]; simp [FHeap.union_apply, cellsAt_none hb, hl]

/-- `io`'s accesses cover its bytes (`FLock.Fits.wp_readRest`). -/
theorem io_cov {n : Nat} (hio : S.io = n) : Conc.Covers S.IoR S.b S.ptr.off.toNat n :=
  fun _ hb hl _ h2 => ⟨hb, hl, by simp at h2; omega⟩

/-- A field pointer of the struct is formed (`ptrProject`, MM-3). -/
theorem proj {m : Mem} (hb : S.BlkOk m) {k : Nat} (hk : k ≤ S.size) :
    (ptrProject S.ptr (·.add k)).run m = pure (S.ptr.add k, m) := by
  obtain ⟨blk, hb, -, hsz, -⟩ := hb
  exact ptrProject_block_run hb rfl (Int.le_refl _) (by simp [hsz]; omega)

/-! ### The struct at `main`'s start -/

theorem off_add {b : BlockId} (k : Nat) : ((⟨some b, 0⟩ : Ptr).add k).off.toNat = k := by
  simp [Ptr.add]

/-- A fork's clocks: no clock gets smaller. -/
theorem clk_fork {cs : Array VClock} {t : ThreadId} (ht : t < cs.size) (u : ThreadId) :
    VClock.le (cs[u]!) (((cs.set! t (VClock.bump (cs[t]!) t)).push
      (VClock.bump (cs[t]!) t))[u]!) = true := by
  by_cases hu : u < cs.size
  · exact (Conc.fork_clocks ht).1 u hu
  · rw [getElem!_neg cs u hu]; exact VClock.le_default _

/-- The bytes `a .. c` of `bs` at `a` are the bytes `a .. b` and `b .. c`. -/
theorem split_at {p : Ptr} {bs : Array Byte} {A Sz a b c : Nat} {r : Res}
    (h : up (bytesAt (p.add a) A Sz .stack (bs.extract a c)) r) (hab : a ≤ b) (hbc : b ≤ c)
    (hc : c ≤ bs.size) :
    (up (bytesAt (p.add a) A Sz .stack (bs.extract a b)) ⋆
      up (bytesAt (p.add b) A Sz .stack (bs.extract b c))) r := by
  have hsz : (bs.extract a c).size = c - a := by simp; omega
  have := up_sep ⟨bytesAt_split h.1 (k := b - a) (by omega), h.2⟩
  have e1 : (bs.extract a c).extract 0 (b - a) = bs.extract a b := by
    rw [Array.extract_extract]; congr 1 <;> omega
  have e2 : (bs.extract a c).extract (b - a) (bs.extract a c).size = bs.extract b c := by
    rw [Array.extract_extract, hsz]; congr 1 <;> omega
  have e3 : (p.add (a : Int)).add ((b - a : Nat) : Int) = p.add (b : Int) := by
    rw [Ptr.add_add]; congr 1; omega
  rwa [e1, e2, e3] at this

/-- **`io`'s part of the rest at the start**, for a client with no words in the rest: thread `t`
(`main`) owns `r` and `io` with the extent (`rS`), and the globals are in the rest (`rG`,
`FOwned.start_globals`). It keeps `r` and gives `rS`. -/
theorem IoRest.start {own : ThreadId → Res} {r rS rG : Res} {m : Mem} {t : ThreadId}
    (ht : t < m.threads.size) (ho : FOwned (upd own t (rsum r rS)) rG m)
    (hd : FHeap.Disjoint r.heap rS.heap) (hS : S.IoExt rS) (hG : Backdrop S.env rG) :
    S.IoRest (rsum rS rG) ∧ FOwned (upd own t r) (rsum rS rG) m := by
  have hdG := ho.disj_rest ht
  rw [upd_self] at hdG
  have ho' := ho.give (t := t) ht (by rw [upd_self]) hd
  rw [Proto.upd_upd] at ho'
  exact ⟨.make hS hG (FHeap.disjoint_union_left.mp hdG).2, ho'⟩

/-- **The protocol's rest at the start** (every client's `inv_start`): thread `t` (`main`) owns `r`,
the bytes `rB` of the words `W`, and `io` with the extent (`rS`); the globals are in the rest
(`rG`, `FOwned.start_globals`). It keeps `r` and gives the others (`FOwned.give`): the bytes of the
words are then read as the memory's cells (`Rest`), next to `io`'s part (`IoRest.make`). -/
theorem Rest.start {own : ThreadId → Res} {r rB rS rG : Res} {m : Mem} {t : ThreadId}
    (ht : t < m.threads.size) (ho : FOwned (upd own t (rsum r (rsum rB rS))) rG m)
    (hd : FHeap.Disjoint r.heap (rsum rB rS).heap) (hdB : FHeap.Disjoint rB.heap rS.heap)
    (hW : ∀ l, rB.heap l ≠ none ↔ S.W l) (hk : rB.know = Know.none) (hg : rB.gh = Ghost.unit)
    (hS : S.IoExt rS) (hG : Backdrop S.env rG) :
    ∃ rX, S.Rest rX m ∧ FOwned (upd own t r) rX m := by
  have hdG := ho.disj_rest ht
  rw [upd_self] at hdG
  obtain ⟨hdBG, hdSG⟩ := FHeap.disjoint_union_left.mp (FHeap.disjoint_union_left.mp hdG).2
  have hoff : ∀ l, S.W l → (rsum rS rG).heap l = none := fun l hl => by
    have hl := (hW l).mpr hl
    simp [FHeap.union_apply, (hdB l).resolve_left hl, (hdBG l).resolve_left hl]
  have hoffB : ∀ l, ¬ S.W l → rB.heap l = none := fun l hb =>
    Classical.byContradiction fun h => hb ((hW l).mp h)
  have hu : ∀ (a b : Res) l, (rsum a b).heap l = (a.heap l).or (b.heap l) := fun _ _ _ => rfl
  have ho' := ho.give (t := t) ht (by rw [upd_self]) hd
  have hIO := IoRest.make hS hG hdSG
  rw [Proto.upd_upd, rsum_assoc] at ho'
  generalize rsum rS rG = rIO at hoff ho' hIO
  refine ⟨_, ⟨rIO, hIO, hoff, rfl⟩,
    ho'.congrRestU (fun l => ?_) (fun l fc' hl => ?_) ?_ ?_⟩
  · by_cases hb : S.W l
    · obtain ⟨fc, hfc⟩ := Option.ne_none_iff_exists'.mp ((hW l).mpr hb)
      have := ho'.rest_cell (l := l) (fc := fc) (by rw [hu, hfc]; rfl)
      rw [hu, hu, cellsAt_of hb, hoff l hb, hfc]
      cases e : m.heap l with
      | none => rw [e] at this; cases this
      | some c => rw [e] at this; simpa [Cell.norm] using this
    · rw [hu, hu, cellsAt_none hb, hoffB l hb]
  · by_cases hb : S.W l
    · rw [hu, cellsAt_of hb, hoff l hb, Option.or_none, Option.map_eq_some_iff] at hl
      obtain ⟨c, -, rfl⟩ := hl
      exact .inl rfl
    · rw [hu, cellsAt_none hb, Option.none_or] at hl
      exact .inr ⟨fc', by rw [hu, hoffB l hb, Option.none_or, hl], rfl⟩
  · simp [cellsAt, hk, Know.none_union]
  · simp [cellsAt, hg]

/-- **A shared word at the start**, of every width: no atomic location, each access to it
happened before every thread, and the value 0, written at no clock (so before every clock). -/
theorem word_init {n nb : Nat} {W : Word n nb} {m : Mem} {b : BlockId} {blk : Block} (hW : W.b = b)
    (hal : (blk.addr + W.o) % nb = 0) (hsz : W.o + nb ≤ blk.bytes.size)
    (hb : m.blocks[b]? = some blk) (hl : blk.live = true) (hk : blk.kind = .stack)
    (hat : m.atomics = #[])
    (hv : (intOfBytes n (blk.bytes.extract W.o (W.o + nb))).run = some (.ok 0))
    (hfp : ∀ e ∈ m.footprint, W.Hits e → AllLe m e.clock) :
    W.Ok m ∧ (W.hist m).size = 1 ∧ (W.hist m)[0]!.Val (0 : BitVec n) ∧
      ∀ c, VClock.le (W.hist m)[0]!.clock c = true := by
  have hno : ∀ i l, ¬ W.Loc m i l := fun i l hl => by
    have := (Word.loc_get hl).1; rw [hat] at this; simp at this
  have hu : W.Holds m 0 := by unfold Word.Holds Proto.curBytes; rw [hW, hb]; exact hv
  refine ⟨⟨⟨blk, by rw [hW]; exact hb, hl, hsz, hal, by rw [hk]; simp⟩,
    fun l hl' => by rw [hat] at hl'; simp at hl', fun i l h => absurd h (hno i l),
    fun e he hh => .inr ((hfp e he hh).on _), ⟨0, hu⟩, fun i l h => absurd h (hno i l)⟩, ?_, ?_, ?_⟩
  · rw [Word.hist_none hno]; rfl
  · rw [Word.hist_none hno]; exact hu
  · intro c; rw [Word.hist_none hno]; exact VClock.le_default c

/-- A join call (`Thread.claim`) keeps the rest. -/
theorem Rest.claim {rX : Res} {m : Mem} {u : ThreadId} {rec : ThreadRec} (h : S.Rest rX m) :
    S.Rest rX (m.claimed u rec) := h

/-- A join call (`Thread.claim`) keeps the struct's block. -/
theorem BlkOk.claim {m : Mem} {u : ThreadId} {rec : ThreadRec} (h : S.BlkOk m) :
    S.BlkOk (m.claimed u rec) := h

end StructLo

/-- `Before` reads only the atomics (a client's step that keeps them keeps it). -/
theorem LockWord.before_atomics {L : LockWord} {m m' : Mem} (ha : m'.atomics = m.atomics)
    {c : VClock} (h : L.Before m c) : L.Before m' c := by
  obtain ⟨i, l, ⟨h1, h2⟩, h3⟩ := h
  exact ⟨i, l, ⟨by rw [ha]; exact h1, by rw [ha]; exact h2⟩, h3⟩

/-- **A read of `io`** at the start of a struct `S` on the stack (`FLock.Fits.wp_readRest` with
its obligations discharged once: `StructLo.IoRest.io_rest`, `StructLo.io_cov`), for an `io` prefix of
the size of `io`'s type `T` that holds the value `v` (`hdec`) and whose load alignment `a` divides
the struct's. The protocol supplies where its `U` keeps `io`'s part of the rest
(`StructLo.Rest.ioPart`) and `io`'s read shares, and that a read's record keeps `U`. -/
theorem FLock.Fits.wp_readIoV {γ : Type} {L : FLock γ} {K : FPrim γ} {Tgt : Type}
    {P : Proto Tgt γ} {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}
    (hF : L.Fits K P U ok) (S : StructLo) {T : Type} [Enc T] {v : T} {a : Nat}
    (hio : S.io = Enc.size T) (hpos : 0 < Enc.size T)
    (hdec : ∀ bs, bs.size = Enc.size T → S.ioB bs → Enc.decode bs = pure v) (ha : a ∣ S.align)
    (hrest : ∀ G rX m, U G rX m →
      ∃ rIO, S.IoRest rIO ∧ ∀ l fc, rIO.heap l = some fc → rX.heap l = some fc)
    (hsh : ∀ G rX m, U G rX m → ReadShared S.IoR m)
    (hrec : ∀ G rX m, U G rX m → m.current < m.threads.size → joinedB m m.current = false →
      m.clocks.size = m.threads.size → U G rX (m.recordAt S.b 0 (Enc.size T) .read))
    {G G' : ThreadId → γ} {t : ThreadId} {m : Mem} {d : Nat}
    {Q : T → (ThreadId → γ) → Mem → Nat → Prop}
    (hi : P.inv G' m) (hc : m.current = t) (hg : L.ph (G' t) ≠ .gone)
    (h : ∀ m', m'.current = t → m'.threads = m.threads → P.inv G' m' → Q v G m' d) :
    P.WP t (ConcM.liftMem (load T a S.ptr) : ConcM Tgt T) Q G m d :=
  hF.wp_readRest rfl hpos (fun G rX m hu => by
      obtain ⟨rIO, hIO, hsub⟩ := hrest G rX m hu
      obtain ⟨r, A, Z, K', bs, h₁, hr₁, h₃⟩ := hIO.io_rest hio hdec ha
      exact ⟨r, A, Z, K', bs, h₁, fun l fc hl => hsub l fc (hr₁ l fc hl), h₃⟩)
    hsh (StructLo.io_cov hio) hrec hi hc hg h

/-- `FLock.Fits.wp_readIoV` of a struct with the handle `Io`, of a program with no `Io` of its
own. -/
theorem FLock.Fits.wp_readIo {γ : Type} {L : FLock γ} {K : FPrim γ} {Tgt : Type}
    {P : Proto Tgt γ} {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}
    (hF : L.Fits K P U ok) (S : StructLo) {a : Nat} (hio : S.io = Enc.size Io) (ha : a ∣ S.align)
    (hrest : ∀ G rX m, U G rX m →
      ∃ rIO, S.IoRest rIO ∧ ∀ l fc, rIO.heap l = some fc → rX.heap l = some fc)
    (hsh : ∀ G rX m, U G rX m → ReadShared S.IoR m)
    (hrec : ∀ G rX m, U G rX m → m.current < m.threads.size → joinedB m m.current = false →
      m.clocks.size = m.threads.size → U G rX (m.recordAt S.b 0 (Enc.size Io) .read))
    (hdec : ∀ bs, bs.size = Enc.size Io → S.ioB bs → Enc.decode bs = pure (⟨⟩ : Io) := by
      exact fun _ hs h => h hs)
    {G G' : ThreadId → γ} {t : ThreadId} {m : Mem} {d : Nat}
    {Q : Io → (ThreadId → γ) → Mem → Nat → Prop}
    (hi : P.inv G' m) (hc : m.current = t) (hg : L.ph (G' t) ≠ .gone)
    (h : ∀ m', m'.current = t → m'.threads = m.threads → P.inv G' m' → Q ⟨⟩ G m' d) :
    P.WP t (ConcM.liftMem (load Io a S.ptr) : ConcM Tgt Io) Q G m d :=
  hF.wp_readIoV S hio (by decide) hdec ha hrest hsh hrec hi hc hg h

/-- Zig up to 0.16.0's `bool` (`store i1`, bit 0 defined) as a client struct's `bool` encoding
(`BoolEnc`, `Mem/Typed.lean`): `boolEncLoose` (premise TRU-07). -/
def BoolEnc.loose : BoolEnc := ⟨boolEncLoose, rfl⟩

end Zig
