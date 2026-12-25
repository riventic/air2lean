import ZigLean.Sep.Sync.IoFutex
import ZigLean.Sep.Os.FutexOwned

/-!
# A futex wait on a word of the thread's own part

`IoFutexImpl.waitSched_wp` and `waitCancelableSched_wp` ask a client for facts about its invariant.
A client whose protocol keeps the memory in its threads' parts (`FOwned`), and that waits on a word
of its own part, has all of them from one fact: its invariant survives a step of the thread that
changes only the spare part `x` (`OwnedWait`). `OwnedWait.wait_wp` and `OwnedWait.waitCancelable_wp`
are the two waits for such a client.

The word's part `c` keeps no tag constraint (`c.untag = c`): the kernel's compare is an atomic load,
which puts an atomic location over the word (`FTTriple.futexWord_own`).
-/

namespace Zig

open Conc Proto FAssn

variable {Tgt γ : Type}

namespace Conc.Proto

/-- **A step of thread `t` on the spare part `r`** next to the part `c`, which stays
(`WP.liftMem_fownedCurS` with the frame `c`). -/
theorem WP.liftMem_fownedSpare {P : Proto Tgt γ} {t : ThreadId} {G : ThreadId → γ} {m : Mem} {n : Nat}
    {own : ThreadId → Res} {rO c r : Res} {α : Type} {x : MemM α} {Pa : FAssn} {Qa : α → FAssn}
    {Q : α → (ThreadId → γ) → Mem → Nat → Prop}
    (ht : FTTriple (Pa ⋆ cur t) x (fun a => Qa a ⋆ cur t)) (ho : FOwned own rO m)
    (hc : m.current = t) (htl : t < m.threads.size) (hown : own t = rsum c r)
    (hd : FHeap.Disjoint c.heap r.heap) (hp : Pa r)
    (h : ∀ a m' r' hF, (x.run m).run = some (.ok (a, m')) → FOwned (upd own t (rsum c r')) rO m' →
      FHeap.Disjoint c.heap r'.heap → Qa a r' → FStepIn (rO.heap.erase ∪ hF) m m' → Q a G m' n)
    (hpar : P.Partial) : P.WP t (ConcM.liftMem x : ConcM Tgt α) Q G m n := by
  have e : ∀ A : FAssn, (((· = c) ⋆ A) ⋆ cur t) = ((A ⋆ cur t) ⋆ (· = c)) := fun A => by ac_rfl
  refine WP.liftMem_fownedCurS (Pa := (· = c) ⋆ Pa) (Qa := fun a => (· = c) ⋆ Qa a)
    ((ht.frame (R := (· = c))).conseq (fun _ h => by rwa [e] at h) fun a _ h => by rwa [e]) ho hc
    htl ⟨c, r, hd, hown, rfl, hp⟩ (fun a m' r' hF hr ho' hq hs => ?_) (.inl hpar)
  obtain ⟨_, r₂, hd', rfl, rfl, hq⟩ := hq
  exact h a m' r₂ hF hr ho' hd' hq hs

end Conc.Proto

/-- **What a client shows to wait on a word of its own part** (module doc): while thread `t` is at
`put x`, its part of `own G m` is `c` next to the spare part `x`, and `c` has the word at `p`. The
protocol's rest is `rO G`. -/
structure OwnedWait (P : Proto Tgt γ) (t : ThreadId) (put : Res → γ) (p : Ptr)
    (own : (ThreadId → γ) → Mem → ThreadId → Res) (rO : (ThreadId → γ) → Res) (c : Res) : Prop where
  /-- The word's bytes, a `u32` in memory that is no `const` global. -/
  word : ∃ (A S : Nat) (K : BlockKind) (v : BitVec 32) (R : FAssn),
    (up (bytesAt p A S K (Enc.encode v)) ⋆ R) c ∧ (A + p.off.toNat) % 4 = 0 ∧ K ≠ .constGlobal
  untag : c.untag = c
  part : ∀ x G m, G t = put x → P.inv G m → FOwned (own G m) (rO G) m ∧ t < m.threads.size ∧
    own G m t = rsum c x ∧ FHeap.Disjoint c.heap x.heap
  /-- **The invariant survives a step of `t` that changes only the spare part**, and touches no cell
  of the rest. -/
  step : ∀ x x' G m m' hF, G t = put x → P.inv G m → FOwned (upd (own G m) t (rsum c x')) (rO G) m' →
    FHeap.Disjoint c.heap x'.heap → FStepIn ((rO G).heap.erase ∪ hF) m m' →
    P.inv (upd G t (put x')) m'
  /-- The invariant does not depend on the scheduler's futex state. -/
  sched : ∀ x G m m', G t = put x → P.inv G m → m.SchedOnly m' → P.inv G m'

namespace OwnedWait

variable {P : Proto Tgt γ} {t : ThreadId} {put : Res → γ} {p : Ptr}
  {own : (ThreadId → γ) → Mem → ThreadId → Res} {rO : (ThreadId → γ) → Res} {c : Res}
  (h : OwnedWait P t put p own rO c)

include h

/-- The invariant survives a step of `t` that changes nothing of the parts. -/
theorem same {x : Res} {G : ThreadId → γ} {m m' : Mem} (hg : G t = put x) (hi : P.inv G m)
    {hF : Heap} (ho : FOwned (own G m) (rO G) m') (hs : FStepIn ((rO G).heap.erase ∪ hF) m m') :
    P.inv G m' := by
  obtain ⟨-, -, he, hd⟩ := h.part x G m hg hi
  have := h.step x x G m m' hF hg hi (by rwa [← he, upd_same]) hd hs
  rwa [← hg, upd_same] at this

/-- The word at a state of the invariant: its access and its bytes. -/
theorem access {x : Res} {G : ThreadId → γ} {m : Mem} (hg : G t = put x) (hi : P.inv G m) :
    ∃ (v : BitVec 32) (b : BlockId) (blk : Block), m.access p 4 4 = pure (b, blk, p.off.toNat) ∧
      blk.kind ≠ .constGlobal ∧ curBytes m b p.off.toNat 4 = Enc.encode v ∧
      ∀ y, p.off.toNat ≤ y → y < p.off.toNat + 4 → (own G m t).heap (b, y) ≠ none := by
  obtain ⟨A, S, K, v, R, hw, hal, hK⟩ := h.word
  obtain ⟨ho, ht, he, hd⟩ := h.part x G m hg hi
  obtain ⟨r₁, r₂, hd₁, rfl, hw, -⟩ := hw
  obtain ⟨rR, -, -, hh⟩ := ho.part ht
  have hs : (Enc.encode v).size = 4 := LawfulEnc.size_encode v
  rw [he, show rsum (rsum r₁ r₂) x = rsum r₁ (rsum r₂ x) from rsum_assoc] at hh
  obtain ⟨b, blk, ha, hk, hb⟩ := (Holds.split (FHeap.disjoint_union_right.mpr
    ⟨hd₁, (FHeap.disjoint_union_left.mp hd).1⟩) hh).access_word hs hal hw
  refine ⟨v, b, blk, ha, norm_ne_constGlobal hk hK, hb, fun y h1 h2 => ?_⟩
  have := (up_bytesAt_some hw (access_eq ha).1 (b, y)).mpr ⟨rfl, h1, by rw [hs]; exact h2⟩
  rw [he]
  simp only [FHeap.union_apply]
  cases e : r₁.heap (b, y) with
  | none => exact absurd e this
  | some _ => simp

/-- What the client knows of the kernel's compare. -/
theorem compare (x : Res) : FutexCompare P t (put x) p where
  word G m hg hi := by
    obtain ⟨v, b, blk, ha, hk, -⟩ := h.access hg hi
    simp [Mem.wordAt, Mem.accessW, ha, hk]
  err G m e hg hi hc hr := by
    obtain ⟨A, S, K, v, R, hw, hal, hK⟩ := h.word
    obtain ⟨ho, ht, he, hd⟩ := h.part x G m hg hi
    have := ho.futexWord (v := v) (LawfulEnc.size_encode v) hal hK (LawfulEnc.decode_encode v) hc ht he hd hw
      h.untag
    rw [hr] at this
    subst this; rfl
  keep G m v' m' hg hi hc hr := by
    obtain ⟨A, S, K, v, R, hw, hal, hK⟩ := h.word
    obtain ⟨ho, ht, he, hd⟩ := h.part x G m hg hi
    have := ho.futexWord (v := v) (LawfulEnc.size_encode v) hal hK (LawfulEnc.decode_encode v) hc ht he hd hw
      h.untag
    rw [hr] at this
    obtain ⟨ho', hF, hs⟩ := this
    exact h.same hg hi ho' hs

/-- The bytes that the wait reads are a `u32`. -/
theorem bytes (x : Res) (G : ThreadId → γ) (m : Mem) (hg : G t = put x) (hi : P.inv G m) :
    ∃ v : BitVec 32, ∀ b, p.block = some b → curBytes m b p.off.toNat 4 = Enc.encode v := by
  obtain ⟨v, b, blk, ha, -, hb, -⟩ := h.access hg hi
  exact ⟨v, fun b' hb' => by rw [(access_eq ha).1] at hb'; cases hb'; exact hb⟩

/-- The scheduler's recorded read of the word keeps the invariant. -/
theorem read (x : Res) (G : ThreadId → γ) (m m' : Mem) (bid : BlockId) (blk : Block) (o : Nat)
    (hg : G t = put x) (hi : P.inv G m) (hc : m.current = t)
    (ha : m.access p 4 4 = pure (bid, blk, o))
    (hr : ((recordAccess bid o 4 .atomicRead).run m).run = some (.ok ((), m'))) : P.inv G m' := by
  obtain ⟨-, rfl⟩ := recordAccess_ok hr
  obtain ⟨v, b, blk', ha', -, -, hin⟩ := h.access hg hi
  obtain ⟨rfl, rfl, rfl⟩ := access_inj (ha'.symm.trans ha)
  obtain ⟨ho, ht, -, -⟩ := h.part x G m hg hi
  have hb := (Array.getElem?_eq_some_iff.mp (access_eq ha).2.1).1
  -- the word is in the thread's part, so it is not in the rest
  exact h.same (hF := Heap.empty) hg hi (ho.recordAt hc ht hin hb)
    (.recordAt_of (by rw [hc, ho.csize]; exact ht) (fun y h1 h2 => by
      cases e : (rO G).heap (bid, y) with
      | none => simp [FHeap.erase, Heap.empty, e]
      | some _ => exact absurd (ho.part_off ht (by rw [e]; simp)) (hin y h1 h2)) hb
      fun h => absurd h (by decide))

/-- The thread's steps on its spare part keep the invariant. -/
theorem steps (hpar : P.Partial) {α : Type} {x : MemM α} {Pa : FAssn} {Qa : α → FAssn} {r : Res}
    {G : ThreadId → γ} {m : Mem} {d : Nat} {Q : α → (ThreadId → γ) → Mem → Nat → Prop}
    (ht : FTTriple (Pa ⋆ cur t) x (fun a => Qa a ⋆ cur t)) (hc : m.current = t) (hp : Pa r)
    (hi : P.inv (upd G t (put r)) m)
    (hQ : ∀ a m' r', (x.run m).run = some (.ok (a, m')) → Qa a r' → m'.current = t →
      P.inv (upd G t (put r')) m' → Q a G m' d) :
    P.WP t (ConcM.liftMem x : ConcM Tgt α) Q G m d := by
  obtain ⟨ho, htl, he, hd⟩ := h.part r _ m (upd_self _ _ _) hi
  refine WP.liftMem_fownedSpare ht ho hc htl he hd hp (fun a m' r' hF hr ho' hd' hq hs =>
    hQ a m' r' hr hq (hs.current.trans hc) ?_) hpar
  have := h.step r r' _ m m' hF (upd_self _ _ _) hi ho' hd' hs
  rwa [upd_upd] at this

variable (F : IoFutexImpl Tgt) {r₀ : Res} {e : BitVec 32} {G : ThreadId → γ} {m : Mem} {n : Nat}

/-- **The wait on a word of the thread's own part** (`IoFutexImpl.waitSched_wp`), from the spare
part `r₀`, which it gives back. -/
theorem wait_wp {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop} (io : Io) (hcost : P.cost = none)
    (hs : P.strict = false) (hc : m.current = t) (hpre : F.waitPre t r₀)
    (hi : P.inv (upd G t (put r₀)) m)
    (hQ : ∀ d, d ≤ n → ∀ G₁ m', m'.current = t → P.inv (upd G₁ t (put r₀)) m' → Q () G₁ m' d) :
    P.WP t (F.wait io p e) Q G m n :=
  F.waitSched_wp io hcost hs hc hpre hi (h.steps (.inl hs)) h.sched h.bytes h.read h.compare hQ

/-- **The cancelable wait on a word of the thread's own part**
(`IoFutexImpl.waitCancelableSched_wp`), from the spare part `r₀`, which it gives back. -/
theorem waitCancelable_wp {Q : Except ErrName Unit → (ThreadId → γ) → Mem → Nat → Prop} (io : Io)
    (hcost : P.cost = none) (hs : P.strict = false) (hc : m.current = t) (hpre : F.waitPre t r₀)
    (hrdy : F.Ready t r₀ m) (hi : P.inv (upd G t (put r₀)) m)
    (hQ : ∀ d, d ≤ n → ∀ a G₁ m', m'.current = t → P.inv (upd G₁ t (put r₀)) m' →
      (a = .ok () ∨ a = .error "Canceled" ∧ ∃ G₀ m₀, P.inv (upd G₀ t (put r₀)) m₀ ∧
        F.Pending t m₀) → Q a G₁ m' d) :
    P.WP t (F.waitCancelable io p e) Q G m n :=
  F.waitCancelableSched_wp io hcost hs hc hpre hrdy hi (h.steps (.inl hs)) h.sched h.bytes h.read
    h.compare hQ

end OwnedWait

end Zig
