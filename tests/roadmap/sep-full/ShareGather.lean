import ZigLean.Conc.Base.Lock
import ZigLean.Conc.RunResult
import ZigLean.Sep.Fsym.AutoAll
import ZigLean.Sep.Sync.RwLockImpl
import ZigLean.Sep.Thread.ThreadFacts

/-!
# Two readers, both joined, then a write (`docs/sep-full-state.md` §Read shares)

`prog v w` stores `v` in a stack word, spawns two threads that read the word, joins both, then
stores `w` and reads it back. The readers run concurrently, each with a half share of the word.
At the second join `main` holds one half and gets the other: the two gather into the whole share,
which is exclusive, so `main` may write.

The gather needs that every read happened before `main` (`Mem.OwnsGather`, the premise of
`FOwned.join`). The invariant records who may have read the word: every access to it happened
before `main` or before a reader that is not joined (`Mem.OwnsBy`). A reader's load keeps that
(`Mem.OwnsBy.fstep`), a spawn too (`Mem.OwnsBy.fork`), and each join takes the joined reader out
(`Mem.OwnsBy.join`), so after the second join `main` is the only holder left
(`Mem.OwnsGather.of_by`). Without the joins the gather is refused
(`ShareRaceCX.gather_not_owned`).

`prog_spec` and `prog_safe` hold for every schedule: the result is `w`, and no run has a data race
or any other error but a stack overflow. `prog_completes` runs one schedule.

Kernel-checked; the expected axioms are `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Zig.ShareGather

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn

/-! ## The program -/

inductive Tgt where
  | read (p : Ptr)

/-- A reader: one load of the word. -/
def dispatch : Tgt → ConcM Tgt Unit
  | .read p => (fun _ => ()) <$> ConcM.liftMem (Zig.load (BitVec 32) 4 p)

/-- The word, with `v`. -/
def initWord (v : BitVec 32) : MemM Ptr := do
  let p ← Zig.allocStack 4 4
  Zig.store (α := BitVec 32) 4 p v
  pure p

/-- The write after the joins, and its value read back. -/
def rewrite (p : Ptr) (w : BitVec 32) : MemM (BitVec 32) := do
  Zig.store (α := BitVec 32) 4 p w
  Zig.load (BitVec 32) 4 p

def body (v w : BitVec 32) : CM Tgt Unit (BitVec 32) := do
  let p ← callMC (initWord v)
  match ← spawnC (.read p) with
  | .error _ => callMC (throw .panic)
  | .ok a =>
    match ← spawnC (.read p) with
    | .error _ => callMC (throw .panic)
    | .ok b =>
      joinC a
      joinC b
      callMC (rewrite p w)

def prog (v w : BitVec 32) : ConcM Tgt (BitVec 32) := (body v w).run' ()

def mem0 (σ : Placement) : Mem := Mem.ofGlobals σ []

/-! ## Shares of the word -/

/-- A reader's fraction of the word. -/
abbrev half : Frac := Frac.one.half

theorem half_pos : 0 < half.val := Frac.half_pos (by decide)

/-- The whole share of `H` is its two halves. -/
theorem share_halves (H : FHeap) :
    shareRes H Frac.one = rsum (shareRes H half) (shareRes H half) := by
  rw [FRw.shareRes_add, Frac.half_add_half]

/-- The whole share of `H` holds `H`'s bytes exclusively. -/
theorem share_excl {H : FHeap} {l : Loc} (h : H l ≠ none) : (shareRes H Frac.one).excl l ≠ none := by
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp h
  refine Res.excl_ne.mpr (.inr ⟨c, ?_⟩)
  simp only [shareRes, Ghost.sharesOf_share, hc, Option.elim_some, SCell.of_self]
  exact Rat.le_refl

theorem erase_ne {H : FHeap} {l : Loc} : H.erase l ≠ none ↔ H l ≠ none := by
  simp [FHeap.erase]

/-! ## The steps of the threads -/

/-- `main`'s other resources (the word's extent, the plain mode): no read share. -/
def Rest : FAssn := fun r => ∀ l, r.shared l = none

variable {v w : BitVec 32} {p : Ptr}

theorem initWord_spec : FTTriple plain (initWord v) (fun p => Rest ⋆ spts p 4 Frac.one v) := by
  refine FTTriple.eupd_post (Q := fun p => Rest ⋆ up (pts p 4 v)) ?_ fun p =>
    EUpd.frameL EUpd.spts_whole
  have h : FTTriple plain (initWord v) (fun p => FAssn.ex fun b : BlockId =>
      (bext b 4 .stack ⋆ plain) ⋆ up (pts p 4 v)) := by
    unfold initWord
    fsym
  exact h.conseq (fun _ h => h) fun p r ⟨b, hr⟩ => sep_mono_left (fun _ h =>
    (FAssn.Unshared.bext b 4 .stack).sep FAssn.Unshared.plain _ h) hr

theorem rewrite_spec : FTTriple (Rest ⋆ spts p 4 Frac.one v) (rewrite p w)
    (fun x => ⟪x = w⟫ ⋆ (Rest ⋆ up (pts p 4 w))) := by
  refine FTTriple.eupd (EUpd.frameL EUpd.spts_unwhole) ?_
  unfold rewrite
  fsym

/-! ## The protocol -/

/-- Where `main` is: at its two spawns, before each join (`j1`, `j2`), waiting at it (`w1`, `w2`), after
them. -/
inductive Ph where
  | pre | one | j1 | w1 | j2 | w2 | done

/-- The word: its pointer, its cells and `main`'s other resources. -/
structure Word where
  p : Ptr
  H : FHeap
  E : Res

inductive Gh where
  | none
  | main (ph : Ph) (S : Word)
  /-- A reader of the word at `p`; `done`: it read. -/
  | kid (p : Ptr) (done : Bool)

/-- The readers that hold a half share: spawned and not joined. -/
def live : Ph → ThreadId → Prop
  | .pre, _ | .done, _ => False
  | .one, u => u = 1
  | .j1, u | .w1, u => u = 1 ∨ u = 2
  | .j2, u | .w2, u => u = 2

/-- `main`'s part: the word's share that the readers do not hold. -/
noncomputable def mainRes (S : Word) : Ph → Res
  | .pre | .done => rsum S.E (shareRes S.H Frac.one)
  | .one | .j2 | .w2 => rsum S.E (shareRes S.H half)
  | .j1 | .w1 => S.E

open Classical in
/-- The parts of the threads. -/
noncomputable def ownAt (S : Word) (ph : Ph) (u : ThreadId) : Res :=
  if u = 0 then mainRes S ph else if live ph u then shareRes S.H half else rnil

/-- The threads' records: a join call consumes the handle (`joiner`), its end sets `joined`. -/
def recs : Ph → Array ThreadRec
  | .pre => #[{ spawner := 0, joined := true }]
  | .one => #[{ spawner := 0, joined := true }, { spawner := 0, joined := false }]
  | .j1 => #[{ spawner := 0, joined := true }, { spawner := 0, joined := false },
      { spawner := 0, joined := false }]
  | .w1 => #[{ spawner := 0, joined := true }, { spawner := 0, joined := false, joiner := some 0 },
      { spawner := 0, joined := false }]
  | .j2 => #[{ spawner := 0, joined := true }, { spawner := 0, joined := true, joiner := some 0 },
      { spawner := 0, joined := false }]
  | .w2 => #[{ spawner := 0, joined := true }, { spawner := 0, joined := true, joiner := some 0 },
      { spawner := 0, joined := false, joiner := some 0 }]
  | .done => #[{ spawner := 0, joined := true }, { spawner := 0, joined := true, joiner := some 0 },
      { spawner := 0, joined := true, joiner := some 0 }]

/-- The invariant at `main`'s phase `ph` for the word `S`. -/
structure At (v : BitVec 32) (ph : Ph) (S : Word) (G : ThreadId → Gh) (m : Mem) : Prop where
  main : G 0 = .main ph S
  word : up (pts S.p 4 v) ⟨S.H, Know.none, Ghost.unit⟩
  rest : Rest S.E
  own : ∃ rO, FOwned (ownAt S ph) rO m
  /-- Every access to the word happened before `main` or a reader that is not joined. -/
  by_ : m.OwnsBy (fun u => u = 0 ∨ live ph u) S.H.erase
  threads : m.threads = recs ph
  kids : ∀ u q, 0 < u → G u = .kid q false → live ph u ∧ q = S.p

/-- The protocol, in strict mode. -/
def proto (v : BitVec 32) : Proto Tgt Gh where
  inv G m := ∃ ph S, At v ph S G m
  init tgt g := ∃ p, tgt = .read p ∧ g = .kid p false
  fin g := ∃ p, g = .kid p true
  strict := true
  joins g := ∃ S, g = .main .w1 S ∨ g = .main .w2 S

instance {v : BitVec 32} : (proto v).ErrnoStable where
  keeps t G m _ hi := by
    obtain ⟨ph, S, hi⟩ := hi
    obtain ⟨rO, ho⟩ := hi.own
    have ho := (ho.current t).changeErrno
    have hs := Mem.changeErrno_size { m with current := t }
    obtain ⟨_, _, e⟩ := ({ m with current := t } : Mem).changeErrno_eq
    rw [e] at ho hs ⊢
    -- `by_` also speaks of the blocks that do not exist yet: their number stays.
    exact ⟨ph, S, hi.main, hi.word, hi.rest, ⟨rO, ho⟩,
      fun e he h => hi.by_ e he (h.imp_right (hs ▸ ·)), hi.threads, hi.kids⟩

theorem live_lt {ph : Ph} {u : ThreadId} (h : live ph u) : 0 < u ∧ u < (recs ph).size := by
  cases ph <;> simp only [live] at h
  all_goals first | (subst h; decide) | (rcases h with rfl | rfl <;> decide)

/-! ## The readers -/

/-- A reader keeps the protocol and ends done. -/
theorem dispatch_spec (tgt : Tgt) (g : Gh) (hg : (proto v).init tgt g) (u : ThreadId)
    (G : ThreadId → Gh) (m : Mem) (d : Nat) (hu : 0 < u) (hgu : G u = g) (hi : (proto v).inv G m) :
    (proto v).WP u (dispatch tgt) ((proto v).QKid u) G { m with current := u } d := by
  obtain ⟨p, rfl, rfl⟩ := hg
  obtain ⟨ph, S, hi⟩ := hi
  obtain ⟨hl, rfl⟩ := hi.kids u p hu hgu
  have hu0 : u ≠ 0 := Nat.ne_of_gt hu
  obtain ⟨rO, ho⟩ := hi.own
  have hown : ownAt S ph u = shareRes S.H half := by
    unfold ownAt; rw [ite_eq_right hu0, ite_eq_left hl]
  refine WP.map (WP.liftMem_fowned (FTTotalTriple.load_sheap (H := S.H) (q := half) (v := v)
      half_pos (by decide) hi.word).1 (ho.current u) rfl
    (by show u < m.threads.size; rw [hi.threads]; exact (live_lt hl).2)
    (by rw [hown]; exact shareRes_sheap _ _) fun x m' r' hF _ ho' hq _ hth _ _ _ _ hs => ?_)
  obtain ⟨-, hq⟩ := Zig.sep_lift.mp hq
  obtain rfl := sheap_eq hq
  rw [← hown, upd_same] at ho'
  refine ⟨.kid S.p true, ⟨ph, S, by rw [upd_ne _ _ (Ne.symm hu0)]; exact hi.main, hi.word, hi.rest,
    ⟨rO, ho'⟩, Mem.OwnsBy.fstep (m := { m with current := u }) hi.by_ hs (.inl (.inr hl)),
    hth.trans hi.threads, fun u' q h0 hk => ?_⟩, ⟨_, rfl⟩⟩
  by_cases e : u' = u
  · subst e; rw [upd_self] at hk; cases hk
  · rw [upd_ne _ _ e] at hk; exact hi.kids u' q h0 hk

/-! ## `main` -/

/-- After the word's store the protocol starts. -/
theorem at_start {m : Mem} {r : Res} (ho : FOwned (upd (fun _ => rnil) 0 r) rnil m)
    (hr : (Rest ⋆ spts p 4 Frac.one v) r)
    (hth : m.threads = #[{ spawner := 0, joined := true }]) :
    ∃ S : Word, S.p = p ∧ At v .pre S (upd (fun _ => .none) 0 (.main .pre S)) m := by
  obtain ⟨E, rS, -, rfl, hE, -, H, hH, hs⟩ := hr
  obtain rfl := sheap_eq hs
  refine ⟨⟨p, H, E⟩, rfl, upd_self _ _ _, hH, hE, ⟨rnil, ?_⟩, ?_, hth, fun u q h0 hk => ?_⟩
  · have e : ownAt ⟨p, H, E⟩ .pre = upd (fun _ => rnil) 0 (rsum E (shareRes H Frac.one)) := by
      funext u; simp [ownAt, live, mainRes, upd]
    rw [e]; exact ho
  · have h0 := ho.owns 0 (by rw [hth]; decide)
    rw [upd_self] at h0
    exact (h0.1.by (.inl rfl)).sub fun l hl =>
      Res.excl_sep rfl rfl (.inr (share_excl (erase_ne.mp hl)))
  · rw [upd_ne _ _ (Nat.ne_of_gt h0)] at hk; cases hk

/-- **A spawn of a reader**: it gets a half share of `main`'s. -/
theorem at_spawn {G : ThreadId → Gh} {m m' : Mem} {S : Word} {ph ph' : Ph} {c : ThreadId}
    (hi : At v ph S G m) (hph : ph = .pre ∧ ph' = .one ∨ ph = .one ∧ ph' = .j1)
    (hf : (Thread.fork.run { m with current := 0 }).run = some (.ok (c, m'))) :
    At v ph' S (upd (upd G c (.kid S.p false)) 0 (.main ph' S)) m' := by
  obtain ⟨hc, hth⟩ := fork_threads hf
  rw [hi.threads] at hc hth
  obtain ⟨rO, ho⟩ := hi.own
  have hsplit : ownAt S ph 0 = rsum (mainRes S ph') (shareRes S.H half) := by
    rcases hph with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [ownAt, mainRes, ↓reduceIte, share_halves, rsum_assoc]
    · simp only [ownAt, mainRes, ↓reduceIte]
  have ho' := FOwned.fork (ho.current 0) (by show 0 < m.threads.size; rw [hi.threads]
                                             rcases hph with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide)
    hsplit (fun _ => .inr rfl) hf
  refine ⟨upd_self _ _ _, hi.word, hi.rest, ⟨rO, ?_⟩, (hi.by_.fork hf).mono fun u hu => hu.imp id
    fun h => ?_, ?_, fun u q h0 hk => ?_⟩
  · have e : ownAt S ph' = upd (upd (ownAt S ph) 0 (mainRes S ph')) c (shareRes S.H half) := by
      funext u
      rcases hph with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [recs] at hc <;> subst hc <;>
        by_cases h0 : u = 0 <;> by_cases h1 : u = 1 <;> by_cases h2 : u = 2 <;>
          simp_all [ownAt, live, upd]
    rw [e]; exact ho'
  · rcases hph with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h.elim
    · exact .inl h
  · rw [hth]; rcases hph with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · rw [upd_ne _ _ (Nat.ne_of_gt h0)] at hk
    by_cases e : u = c
    · subst e; rw [upd_self] at hk; cases hk
      refine ⟨?_, rfl⟩
      rcases hph with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hc
      · exact .inr hc
    · rw [upd_ne _ _ e] at hk
      obtain ⟨hl, hq⟩ := hi.kids u q h0 hk
      refine ⟨?_, hq⟩
      rcases hph with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hl.elim
      · exact .inl hl

/-- **`main`'s join call**: it consumes the reader's handle and waits; nobody's part changes. -/
theorem at_call {G : ThreadId → Gh} {m : Mem} {S : Word} {ph ph' : Ph} {u : ThreadId}
    {rec : ThreadRec} (hi : At v ph S G m) (hc : m.current = 0) (hr : m.threads[u]? = some rec)
    (hph : ph = .j1 ∧ u = 1 ∧ ph' = .w1 ∨ ph = .j2 ∧ u = 2 ∧ ph' = .w2) :
    At v ph' S (upd G 0 (.main ph' S)) (m.claimed u rec) := by
  have hl : ∀ x, live ph' x ↔ live ph x := by
    intro x; rcases hph with ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩ <;> exact Iff.rfl
  have e : ownAt S ph' = ownAt S ph := by
    funext x; rcases hph with ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩ <;> rfl
  obtain ⟨rO, ho⟩ := hi.own
  refine ⟨upd_self _ _ _, hi.word, hi.rest, ⟨rO, by rw [e]; exact ho.setThread u _⟩, ?_, ?_,
    fun x q h0 hk => ?_⟩
  · exact Mem.OwnsBy.mono (m := m.claimed u rec) hi.by_ fun x hx => hx.imp id (hl x).mpr
  · show m.threads.set! u { rec with joiner := some m.current } = _
    rw [hc]; rw [hi.threads] at hr ⊢
    rcases hph with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> cases hr <;> rfl
  · rw [upd_ne _ _ (Nat.ne_of_gt h0)] at hk
    exact ⟨(hl x).mpr (hi.kids x q h0 hk).1, (hi.kids x q h0 hk).2⟩

/-- **A join of a reader**: `main` gets its half share. At the second join the two halves gather
into the whole share, and `main` is the only holder left: every read happened before it. -/
theorem at_join {G : ThreadId → Gh} {m m' : Mem} {S : Word} {ph ph' : Ph} {u : ThreadId}
    (hi : At v ph S G m) (hph : ph = .w1 ∧ u = 1 ∧ ph' = .j2 ∨ ph = .w2 ∧ u = 2 ∧ ph' = .done)
    (hdone : ∃ q, G u = .kid q true)
    (hj : ((Thread.join u).run { m with current := 0 }).run = some (.ok ((), m'))) :
    At v ph' S (upd G 0 (.main ph' S)) m' := by
  have hu0 : u ≠ 0 := by rcases hph with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> decide
  have hl : live ph u := by
    rcases hph with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
    · exact .inl rfl
    · exact rfl
  have hsz : 0 < m.threads.size := by
    rw [hi.threads]; rcases hph with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  have hr : m.threads[u]? = some { spawner := 0, joined := false, joiner := some 0 } := by
    rw [hi.threads]; rcases hph with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> rfl
  obtain ⟨-, hth⟩ := join_threads hr hj
  obtain ⟨rO, ho⟩ := hi.own
  have hown0 : ownAt S ph 0 = mainRes S ph := ite_eq_left rfl
  have hownu : ownAt S ph u = shareRes S.H half := by
    unfold ownAt; rw [ite_eq_right hu0, ite_eq_left hl]
  -- the readers left
  have hby : m'.OwnsBy (fun x => (x = 0 ∨ live ph x) ∧ x ≠ u) S.H.erase :=
    hi.by_.join (by rw [ho.csize]; exact hsz) (.inl rfl) hu0 hj
  have ho' := FOwned.join (ho.current 0) hsz hu0 hj (by
    rw [hown0, hownu]
    rcases hph with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
    · exact .none fun l => .inl (hi.rest l)
    · exact .of_by hby (fun x ⟨hx, hne⟩ => hx.resolve_right hne) fun l _ hs =>
        erase_ne.mpr ((shareRes_owned half_pos).mp (Res.owned_of_shared hs)))
  refine ⟨upd_self _ _ _, hi.word, hi.rest, ⟨rO, ?_⟩, hby.mono fun x ⟨hx, hne⟩ => hx.imp id fun h => ?_,
    ?_, fun x q h0 hk => ?_⟩
  · have e : ownAt S ph' =
        upd (upd (ownAt S ph) u rnil) 0 (rsum (ownAt S ph 0) (ownAt S ph u)) := by
      rw [hown0, hownu]
      funext x
      rcases hph with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        by_cases h0 : x = 0 <;> by_cases h1 : x = 1 <;> by_cases h2 : x = 2 <;>
          simp_all [ownAt, live, upd, mainRes, share_halves, rsum_assoc]
    rw [e]; exact ho'
  · rcases hph with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact h.resolve_left hne
    · exact hne h
  · rw [hth, hi.threads]; rcases hph with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> rfl
  · rw [upd_ne _ _ (Nat.ne_of_gt h0)] at hk
    obtain ⟨hx, hq⟩ := hi.kids x q h0 hk
    refine ⟨?_, hq⟩
    have hne : x ≠ u := by rintro rfl; obtain ⟨q', e⟩ := hdone; rw [e] at hk; cases hk
    rcases hph with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact hx.resolve_left hne
    · exact hne hx

/-- `main`'s phase and word are its ghost value's. -/
theorem at_of {G : ThreadId → Gh} {m : Mem} {ph : Ph} {S : Word} (hi : (proto v).inv G m)
    (hg : G 0 = .main ph S) : At v ph S G m := by
  obtain ⟨ph', S', hi⟩ := hi
  have := hi.main
  rw [hg] at this; cases this; exact hi

/-- **A join in `main`'s walk** (`WP.joinC`, `at_join`). -/
theorem wp_join {G : ThreadId → Gh} {m : Mem} {n : Nat} {S : Word} {ph ph' : Ph} {u : ThreadId}
    {Q : Unit × Unit → (ThreadId → Gh) → Mem → Nat → Prop}
    (hph : ph = .j1 ∧ u = 1 ∧ ph' = .j2 ∨ ph = .j2 ∧ u = 2 ∧ ph' = .done)
    (hi : At v ph S (upd G 0 (.main ph S)) m) (hcur : m.current = 0)
    (h : ∀ k G₁ m', m'.current = 0 → At v ph' S (upd G₁ 0 (.main ph' S)) m' → Q ((), ()) G₁ m' k) :
    (proto v).WP 0 ((joinC u : CM Tgt Unit Unit).run ()) Q G m n := by
  obtain ⟨pw, hw, hw'⟩ : ∃ pw : Ph, (ph = .j1 ∧ u = 1 ∧ pw = .w1 ∨ ph = .j2 ∧ u = 2 ∧ pw = .w2) ∧
      (pw = .w1 ∧ u = 1 ∧ ph' = .j2 ∨ pw = .w2 ∧ u = 2 ∧ ph' = .done) := by
    rcases hph with ⟨h, hu, h'⟩ | ⟨h, hu, h'⟩
    · exact ⟨.w1, .inl ⟨h, hu, rfl⟩, .inl ⟨rfl, hu, h'⟩⟩
    · exact ⟨.w2, .inr ⟨h, hu, rfl⟩, .inr ⟨rfl, hu, h'⟩⟩
  have hu0 : u ≠ 0 := by rcases hph with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> decide
  have hr : m.threads[u]? = some { spawner := 0, joined := false } := by
    rw [hi.threads]; rcases hph with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> rfl
  refine WP.joinC hr (handleOpen_own hr hcur.symm rfl) (by rw [hcur]; exact hu0) fun k _ =>
    ⟨_, ⟨pw, S, upd_upd G 0 _ (Gh.main pw S) ▸ at_call hi hcur hr hw⟩, fun G₁ m₁ hg hi₁ => ?_⟩
  have h₁ := at_of hi₁ hg
  have h0 : m₁.threads[0]? = some { spawner := 0, joined := true } := by
    rw [h₁.threads]; rcases hw' with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
  have hr₁ : m₁.threads[u]? = some { spawner := 0, joined := false, joiner := some 0 } := by
    rw [h₁.threads]; rcases hw' with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> rfl
  refine ⟨fun _ => ⟨Nat.pos_of_ne_zero hu0, (Array.getElem?_eq_some_iff.mp hr₁).1, ⟨S, ?_⟩,
    joinValid_main h0 rfl hr₁⟩, fun hf m' hj =>
    h k G₁ m' (join_threads hr₁ hj).1 (at_join h₁ hw' hf hj)⟩
  rcases hw' with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact .inl rfl
  · exact .inr rfl

/-- **A spawn in `main`'s walk** (`WP.spawnC`, `at_spawn`). -/
theorem wp_spawn {G : ThreadId → Gh} {m : Mem} {n : Nat} {S : Word} {ph ph' : Ph}
    {Q : Except ErrName ThreadId × Unit → (ThreadId → Gh) → Mem → Nat → Prop}
    (hph : ph = .pre ∧ ph' = .one ∨ ph = .one ∧ ph' = .j1)
    (hi : At v ph S (upd G 0 (.main ph S)) m)
    (h : ∀ k G₁ m', m'.current = 0 → At v ph' S (upd G₁ 0 (.main ph' S)) m' →
      Q (.ok (recs ph).size, ()) G₁ m' k) :
    (proto v).WP 0 ((spawnC (.read S.p) : CM Tgt Unit _).run ()) Q G m n := by
  refine WP.spawnC fun k _ => ⟨_, ⟨ph, S, hi⟩, fun G₁ m₁ hg hi₁ => ⟨_, ⟨S.p, rfl, rfl⟩, fun c m' hf => ?_⟩⟩
  have h₁ := at_of hi₁ hg
  have hc : m'.current = 0 := congrArg Mem.current (fork_eq hf).2
  obtain ⟨rfl, -⟩ := fork_threads hf
  have := h k _ _ hc (at_spawn h₁ hph hf)
  rwa [← h₁.threads] at this

/-- `main`'s post: the result, and every reader joined. -/
def QM (w : BitVec 32) : BitVec 32 → (ThreadId → Gh) → Mem → Nat → Prop :=
  fun x _ m _ => x = w ∧ allConsumed m

theorem main_spec (σ : Placement) (d : Nat) :
    (proto v).WP 0 (prog v w) (QM w) (fun _ => .none) { mem0 σ with current := 0 } d := by
  obtain ⟨ho, hp, hth, -⟩ := FOwned.start0_facts (σ := σ) (m := mem0 σ) rfl
  unfold prog body
  refine WP.map ?_
  show (proto v).WP 0 (StateT.run _ ()) _ _ _ _
  simp only [StateT.run_bind]
  refine WP.bind (WP.callMC_fownedS initWord_spec ho rfl
    (by show 0 < (mem0 σ).threads.size; rw [hth]; decide) hp fun p m₁ r₁ _ _ ho₁ hr₁ hs₁ => ?_)
  rw [upd_upd] at ho₁
  obtain ⟨S, rfl, h₁⟩ := at_start ho₁ hr₁ (hs₁.threads.trans hth)
  refine WP.bind (wp_spawn (.inl ⟨rfl, rfl⟩) h₁ fun k₂ G₂ m₂ _ h₂ => ?_)
  simp only [StateT.run_bind]
  refine WP.bind (wp_spawn (.inr ⟨rfl, rfl⟩) h₂ fun k₃ G₃ m₃ hc₃ h₃ => ?_)
  simp only [StateT.run_bind]
  refine WP.bind (wp_join (.inl ⟨rfl, rfl, rfl⟩) h₃ hc₃ fun k₄ G₄ m₄ hc₄ h₄ => ?_)
  refine WP.bind (wp_join (.inr ⟨rfl, rfl, rfl⟩) h₄ hc₄ fun k₅ G₅ m₅ hc₅ h₅ => ?_)
  -- `main` holds the whole share and writes
  obtain ⟨rO, ho₅⟩ := h₅.own
  refine WP.callMC_fownedS (rewrite_spec (v := v)) ho₅ hc₅ (by rw [h₅.threads]; decide)
    ⟨S.E, shareRes S.H Frac.one, fun _ => .inr rfl, rfl, h₅.rest, by decide, S.H, h₅.word,
      shareRes_sheap _ _⟩ fun x m₆ r₆ _ _ _ hq hs₆ => ?_
  refine ⟨(Zig.sep_lift.mp hq).1, ?_⟩
  unfold allConsumed
  rw [hs₆.threads, h₅.threads]; simp [recs]

/-! ## Every schedule -/

/-- **`prog v w` returns `w` under every schedule.** -/
theorem prog_spec (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat}
    {o : Nat → Nat} {x : BitVec 32} {m : Mem}
    (h : (Sched.run env dispatch fuel o (prog v w) (mem0 σ)).run = some (.ok (x, m))) : x = w := by
  obtain ⟨_, _, hx, -⟩ := (proto v).run_sound env (Proto.of_available henv) dispatch
    (fun _ => .none) dispatch_spec (fun _ _ _ _ _ hq => hq.2) rfl (main_spec σ) h
  exact hx

/-- **No run of `prog v w` gives an error**, under any schedule: the write after the joins does
not race with the readers' loads. -/
theorem prog_safe (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat}
    {o : Nat → Nat} {e : Error} (he : e ≠ .stackOverflow) :
    (Sched.run env dispatch fuel o (prog v w) (mem0 σ)).run ≠ some (.error e) :=
  (proto v).run_safe env (Proto.of_available henv) dispatch (fun _ => .none) rfl dispatch_spec
    (fun _ _ _ _ hq => hq.2) rfl (main_spec σ) he

/-- One schedule completes with the second value. -/
theorem prog_completes : ∃ σ,
    Witness.okVal ((fun r => (.ok r.1, r.2)) <$>
      Sched.run ⟨.any, .available⟩ dispatch 100 (fun _ => 0) (prog 1 2) (mem0 σ)) = some 2 :=
  ⟨.fresh, by decide +kernel⟩

#print axioms prog_spec
#print axioms prog_safe
#print axioms prog_completes

end Zig.ShareGather
