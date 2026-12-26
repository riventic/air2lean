import ThreadLocals.Gen
import ZigLean.Simp
import ZigLean.Sep.Thread.ThreadTls
import ZigLean.Sep.Thread.ThreadFacts
import ZigLean.Sep.Thread.ThreadRest
import ZigLean.Sep.Fsym.AutoWP

/-!
# Three threads, three counters: `twoCounters` over all schedules

`twoCounters` (the retained translation of `thread_locals.twoCounters`) stores 0 in its locals
`a` and `b`, spawns `bumpTwice(&a)` and `bumpTwice(&b)`, increments its own `counter`, joins
both and returns `a * 10000 + b * 100 + counter`. Each worker increments *its own* `counter`
twice and stores the value it then reads in its output.

`twoCounters_spec`: under every placement, every schedule and every fuel, an `ok` result is
`90908`: each worker read 9 (7 + 2) and `main` read 8 (7 + 1). `twoCounters_safe`: no run gives
an error (no race, no panic, no deadlock). So the three instances of `counter` do not alias, each
starts at the initial value 7, and the concurrent increments do not race.

The proof is in the full-state concurrent separation logic (`docs/sep-threads.md`), as
`Proofs/Threads/Disjoint.lean`, with the thread-local blocks owned by their threads
(`ZigLean/Sep/Thread/ThreadTls.lean`). Each thread's walk is one `fsym` call (`dispatch_spec`,
`main_spec`); what the protocol does at a step is a lemma about its invariant:

- `main` owns its instance (block 0 of `mem0`, `cnt`) from the start (`FOwned.one` with the
  start memory's globals, `start`); its `tlsPtr` reads the record `mem0` registered
  (`main_tlsIn`, `wp_tlsPtr_in`). The protocol starts at the first spawn (`inv_start`), the
  spawns hand `a` and `b` to the kids (`inv_spawn_pre`, `inv_spawn_one`), `main`'s increment
  ends at the first join (`inv_mid`), and the joins take the kids' outputs back (`inv_join_j1`,
  `inv_join_j2`).
- A kid owns its output block (handed over at the spawn) and, after its thread start, the new
  block `tlsEnter` made (`tlsOwn_ids`); each `tlsPtr` is resolved against its record
  (`TlsIn`: `wp_tlsPtr_start`, `wp_tlsPtr_in`, kept by the loads and stores); at its end it
  frees its instance, keeps the knowledge that the instance is dead and its output (`kid_exit`,
  `kid_done`). The thread start is `WP.liftMem_tlsEnter_fowned` as a rule of the walk, and the
  thread end is the one hand step (`kid_exit`).
-/

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn

namespace ThreadLocals.Counters

/-! ## Blocks -/

/-- A `u32` block `b` at `p` (address `A`, kind `K`) that holds `v`, with its full extent. -/
abbrev u32At (p : Ptr) (A : Nat) (K : BlockKind) (b : BlockId) (v : BitVec 32) : FAssn :=
  up (bytesAt p A 4 K (Enc.encode v)) ⋆ bext b 4 K

/-- A `u32` block holds no read share, so a join that returns one gathers none (`FOwned.join`). -/
theorem u32At_unshared (p : Ptr) (A : Nat) (K : BlockKind) (b : BlockId) (v : BitVec 32) :
    (u32At p A K b v).Unshared :=
  .sep (.up _) (.bext _ _ _)

/-- Knowledge of dead instances holds no share. -/
theorem tlsDead_unshared (l : List BlockId) : (tlsDead l).Unshared := by
  induction l with
  | nil => exact FAssn.Unshared.emp
  | cons b l ih => exact FAssn.Unshared.sep (P := dead b) (FAssn.Unshared.of_gh fun _ h => h.2.2) ih

/-- `main`'s instance of `counter`: block 0 of `mem0` at the address `Ac`, and its knowledge. -/
abbrev cnt (Ac : Nat) (v : BitVec 32) : FAssn := u32At ⟨some 0, 0⟩ Ac .global 0 v ⋆ known 0 Ac

/-- The load of the `u32` that a block holds. -/
theorem u32At_load {p : Ptr} {A : Nat} {K : BlockKind} {b : BlockId} {v : BitVec 32}
    (hpb : p.block = some b) (hA : (A + p.off.toNat) % 4 = 0) :
    FTTriple (u32At p A K b v) (Zig.load (BitVec 32) 4 p) (fun r => ⟪r = v⟫ ⋆ u32At p A K b v) := by
  fsym [FTotalTriple.loadBlock (T := BitVec 32) (A := A) (S := 4) (K := K) (al := 4) hpb (by decide)
    (by rw [LawfulEnc.size_encode_u32]; decide) (LawfulEnc.decode_extract v) hA]

theorem wr (v w : BitVec 32) : writeBytes (Enc.encode v) 0 (Enc.encode w) = Enc.encode w :=
  writeBytes_all (by rw [LawfulEnc.size_encode_u32, LawfulEnc.size_encode_u32])

theorem wr0 : writeBytes (Array.replicate 4 .undef) 0 (Enc.encode (0 : BitVec 32)) =
    Enc.encode (0 : BitVec 32) :=
  writeBytes_all (by simp [LawfulEnc.size_encode_u32])

/-- `main`'s two output blocks and its instance, with their block ids and addresses. -/
structure Blks where
  a : Ptr
  b : Ptr
  ka : BlockId
  kb : BlockId
  A1 : Nat
  A2 : Nat
  Ac : Nat

def Blks.Ok (B : Blks) : Prop :=
  B.a.block = some B.ka ∧ B.b.block = some B.kb ∧ B.a.off = 0 ∧ B.b.off = 0 ∧ B.A1 % 4 = 0 ∧
    B.A2 % 4 = 0 ∧ B.Ac % 4 = 0

/-! ## Protocol -/

/-- Where `main` is: at its first spawn, its second spawn, its increment, the join of kid 1, of
kid 2. -/
inductive Ph where
  | pre | one | mid | j1 | j2
  deriving DecidableEq

inductive Gh where
  | none
  | main (ph : Ph) (r : Res) (B : Blks)
  /-- A kid: it owns `r`, its output `out` (address `A`); `done`: it wrote 9. -/
  | kid (r : Res) (out : Ptr) (A : Nat) (done : Bool)

/-- The resource that a thread owns. -/
def Gh.res : Gh → Res
  | .main _ r _ | .kid r _ _ _ => r
  | .none => rnil

/-- A kid's part at a stop: its output, 0 before it ran; 9 after, with the knowledge that its
instances are dead. -/
def KidA (out : Ptr) (A : Nat) (done : Bool) : FAssn :=
  FAssn.ex fun bo : BlockId => ⟪out.block = some bo ∧ out.off = 0 ∧ A % 4 = 0⟫ ⋆
    (if done then u32At out A .stack bo 9 ⋆ FAssn.ex tlsDead else u32At out A .stack bo 0)

/-- `main`'s part at each phase. -/
def MainA (B : Blks) : Ph → FAssn
  | .pre => cnt B.Ac 7 ⋆ (u32At B.a B.A1 .stack B.ka 0 ⋆ u32At B.b B.A2 .stack B.kb 0)
  | .one => cnt B.Ac 7 ⋆ u32At B.b B.A2 .stack B.kb 0
  | .mid => cnt B.Ac 7
  | .j1 => cnt B.Ac 8
  | .j2 => cnt B.Ac 8 ⋆ (u32At B.a B.A1 .stack B.ka 9 ⋆ FAssn.ex tlsDead)

def IsKid (B : Blks) (G : ThreadId → Gh) (u : ThreadId) (done : Option Bool) : Prop :=
  ∃ r d, (done = none ∨ done = some d) ∧
    G u = if u = 1 then .kid r B.a B.A1 d else .kid r B.b B.A2 d

/-- Kid `u`'s record: spawned by `main`, with whatever instances it registered. -/
def KidRec (m : Mem) (u : ThreadId) (joined : Bool) : Prop :=
  ∃ tls, m.threads[u]? = some { spawner := 0, joined, tls }

/-- The threads at each phase (`.mid`, `main`'s increment, has those of `.j1`). -/
def Shape (B : Blks) (G : ThreadId → Gh) (m : Mem) : Ph → Prop
  | .pre => m.threads.size = 1 ∧ ∀ u, 1 ≤ u → G u = .none
  | .one => m.threads.size = 2 ∧ KidRec m 1 false ∧ IsKid B G 1 none ∧ ∀ u, 2 ≤ u → G u = .none
  | .mid | .j1 => m.threads.size = 3 ∧ KidRec m 1 false ∧ KidRec m 2 false ∧ IsKid B G 1 none ∧
      IsKid B G 2 none ∧ ∀ u, 3 ≤ u → G u = .none
  | .j2 => m.threads.size = 3 ∧ KidRec m 1 true ∧ KidRec m 2 false ∧ IsKid B G 1 (some true) ∧
      IsKid B G 2 none ∧ ∀ u, 3 ≤ u → G u = .none

/-- The parts of the threads: a joined thread owns nothing. -/
def ownOf (G : ThreadId → Gh) (m : Mem) (u : ThreadId) : Res :=
  if joinedB m u then rnil else (G u).res

/-- The main thread's record: its instance of `counter` is block 0. -/
def mainRec : ThreadRec := { spawner := 0, joined := true, tls := #[(0, 0)] }

structure Inv (G : ThreadId → Gh) (m : Mem) : Prop where
  own : ∃ rO, FOwned (ownOf G m) rO m
  kids : ∀ u r out A d, G u = .kid r out A d → KidA out A d r
  main : ∃ ph r B, G 0 = .main ph r B ∧ B.Ok ∧ MainA B ph r ∧ Shape B G m ph
  t0 : m.threads[0]? = some mainRec
  /-- A kid's record lists no instance before it runs. -/
  fresh : ∀ u r out A, G u = .kid r out A false → m.tlsOf u = #[]

def proto : Proto Tgt Gh where
  inv := Inv
  init tgt g := match tgt with
    | .bumpTwice out => ∃ r A, g = .kid r out A false
    | .leak _ => False
  fin g := ∃ r out A, g = .kid r out A true
  strict := true
  joins g := ∃ r B, g = .main .j1 r B ∨ g = .main .j2 r B

def QM : Except ErrName (BitVec 32) → (ThreadId → Gh) → Mem → Nat → Prop :=
  fun v _ m _ => v = .ok 90908 ∧ joinedAll 0 m

/-! ## Facts about the protocol -/

theorem kid_live {G : ThreadId → Gh} {m : Mem} {u : ThreadId} {r out A}
    (hi : Inv G m) (hu : 0 < u) (hg : G u = .kid r out A false) :
    joinedB m u = false ∧ u < m.threads.size ∧ (u = 1 ∨ u = 2) := by
  obtain ⟨ph, hm, B, h0, -, -, hs⟩ := hi.main
  have hne : G u ≠ .none := fun he => by rw [hg] at he; cases he
  have jb : ∀ jn, KidRec m u jn → jn = false → joinedB m u = false := by
    rintro jn ⟨tls, hr⟩ hj; unfold joinedB; rw [hr]; simp [hj]
  have h3 : m.threads.size = 3 → KidRec m 1 false → KidRec m 2 false → (∀ u, 3 ≤ u → G u = .none) →
      joinedB m u = false ∧ u < m.threads.size ∧ (u = 1 ∨ u = 2) := by
    intro hsz r1 r2 hn
    by_cases h1 : u = 1
    · subst h1; exact ⟨jb _ r1 rfl, by rw [hsz]; decide, .inl rfl⟩
    · by_cases h2 : u = 2
      · subst h2; exact ⟨jb _ r2 rfl, by rw [hsz]; decide, .inr rfl⟩
      · exact absurd (hn u (by unfold ThreadId at *; omega)) hne
  cases ph with
  | pre => exact absurd (hs.2 u hu) hne
  | one =>
    obtain ⟨hsz, r1, -, hn⟩ := hs
    have : u = 1 := by
      by_cases h2 : 2 ≤ u
      · exact absurd (hn u h2) hne
      · unfold ThreadId at *; omega
    subst this
    exact ⟨jb _ r1 rfl, by rw [hsz]; decide, .inl rfl⟩
  | mid => obtain ⟨hsz, r1, r2, -, -, hn⟩ := hs; exact h3 hsz r1 r2 hn
  | j1 => obtain ⟨hsz, r1, r2, -, -, hn⟩ := hs; exact h3 hsz r1 r2 hn
  | j2 =>
    obtain ⟨hsz, r1, r2, ⟨h', d, hd, hk1⟩, -, hn⟩ := hs
    by_cases h1 : u = 1
    · subst h1
      simp only [↓reduceIte] at hk1
      rw [hg] at hk1; cases hk1
      simp at hd
    · by_cases h2 : u = 2
      · subst h2; exact ⟨jb _ r2 rfl, by rw [hsz]; decide, .inr rfl⟩
      · exact absurd (hn u (by unfold ThreadId at *; omega)) hne

theorem ownOf_upd {G : ThreadId → Gh} {m m' : Mem} {u : ThreadId} {g : Gh}
    (hj' : joinedB m' = joinedB m) (hj : joinedB m u = false) :
    ownOf (upd G u g) m' = upd (ownOf G m) u g.res := by
  funext w
  unfold ownOf
  rw [hj']
  by_cases hw : w = u
  · subst hw; simp only [upd_self]; rw [hj]; rfl
  · rw [upd_ne _ _ hw, upd_ne _ _ hw]

theorem spawner0 {G : ThreadId → Gh} {m : Mem} (hi : Inv G m) :
    ∀ r ∈ m.threads, r.spawner = 0 := by
  obtain ⟨ph, hm, B, h0, -, -, hs⟩ := hi.main
  have ht0 := hi.t0
  intro r hr
  obtain ⟨i, hi', rfl⟩ := Array.mem_iff_getElem.mp hr
  have hk : ∀ (j : Nat) (rec : ThreadRec), m.threads[j]? = some rec → rec.spawner = 0 →
      ∀ (hj : j < m.threads.size), m.threads[j].spawner = 0 := by
    intro j rec he hs hj
    rw [Array.getElem?_eq_getElem hj] at he
    simp only [Option.some.injEq] at he
    rw [he, hs]
  have hkr : ∀ j jn, KidRec m j jn → ∀ (hj : j < m.threads.size), m.threads[j].spawner = 0 :=
    fun j jn ⟨tls, hr⟩ hj => hk j _ hr rfl hj
  have h3 : m.threads.size = 3 → (∃ jn, KidRec m 1 jn) → KidRec m 2 false →
      m.threads[i].spawner = 0 := by
    rintro hsz ⟨_, r1⟩ r2
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · exact hk 0 _ ht0 rfl _
    · exact hkr 1 _ r1 _
    · exact hkr 2 _ r2 _
  cases ph with
  | pre =>
    have : i = 0 := by have := hs.1; omega
    subst this; exact hk 0 _ ht0 rfl _
  | one =>
    obtain ⟨hsz, r1, -⟩ := hs
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact hk 0 _ ht0 rfl _
    · exact hkr 1 _ r1 _
  | mid => obtain ⟨hsz, r1, r2, -⟩ := hs; exact h3 hsz ⟨_, r1⟩ r2
  | j1 => obtain ⟨hsz, r1, r2, -⟩ := hs; exact h3 hsz ⟨_, r1⟩ r2
  | j2 => obtain ⟨hsz, r1, r2, -⟩ := hs; exact h3 hsz ⟨_, r1⟩ r2

/-- A thread start's registration in the thread table. -/
theorem setTls_threads (m : Mem) (u : ThreadId) (ids : Array (BlockId × BlockId)) :
    (m.setTls u ids).threads = m.threads.modify u fun r => { r with tls := ids } := rfl

/-- A spawn adds a record without instances. -/
theorem fork_tlsOf {m m' : Mem} {rec : ThreadRec} {u : ThreadId} (hth : m'.threads = m.threads.push rec)
    (hr : rec.tls = #[]) (h : m.threads.size ≤ u ∨ m.tlsOf u = #[]) : m'.tlsOf u = #[] := by
  have h : m.tlsOf u = #[] := h.elim (fun h => by simp [Mem.tlsOf, Array.getElem?_eq_none h]) id
  unfold Mem.tlsOf at h ⊢
  rw [hth, Array.getElem?_push]
  split
  · simp [hr]
  · exact h

/-- A kid's thread start changes only its own record. -/
theorem setTls_get_ne {m : Mem} {u v : ThreadId} {ids : Array (BlockId × BlockId)} (h : v ≠ u) :
    (m.setTls u ids).threads[v]? = m.threads[v]? := by
  unfold Mem.setTls
  simp only [Array.getElem?_modify]
  rw [if_neg (Ne.symm h)]

theorem setTls_kidRec {m : Mem} {u v : ThreadId} {ids : Array (BlockId × BlockId)} {jn : Bool}
    (h : KidRec m v jn) : KidRec (m.setTls u ids) v jn := by
  obtain ⟨tls, hr⟩ := h
  by_cases hv : v = u
  · subst hv
    refine ⟨ids, ?_⟩
    unfold Mem.setTls
    simp [Array.getElem?_modify, hr]
  · exact ⟨tls, by rw [setTls_get_ne hv]; exact hr⟩

theorem joinedB_of_threads {m m' : Mem} (h : m'.threads = m.threads) : joinedB m' = joinedB m := by
  funext v; unfold joinedB; rw [h]

/-! ## The kids

What changes the protocol at a kid's steps is a lemma about the invariant; the walk is `fsym`'s
(`dispatch_spec`). -/

theorem tlsInit_ok : ∀ x ∈ tlsInit, 0 < x.2.2 ∧ 0 < x.2.1.size := by
  intro x hx
  simp only [tlsInit, List.mem_singleton] at hx
  subst hx
  exact ⟨by decide, by show 0 < (Enc.encode (7 : BitVec 32)).size; rw [LawfulEnc.size_encode_u32]; decide⟩

/-- The instances of one `threadlocal` global, as the thread start's array. -/
theorem tlsOwn_ids {k : BlockId} {bs : Array Byte} {a : Nat} {ids : Array (BlockId × BlockId)} :
    tlsOwn [(k, bs, a)] ids.toList = FAssn.ex (fun b => ⟪ids = #[(k, b)]⟫ ⋆ tlsInst b bs a) := by
  rw [tlsOwn_one_eq]
  funext r
  apply propext
  constructor
  · rintro ⟨b, h⟩
    obtain ⟨e, h⟩ := sep_lift.mp h
    refine ⟨b, sep_lift.mpr ⟨?_, h⟩⟩
    rcases ids with ⟨l⟩
    simp only at e
    subst e; rfl
  · rintro ⟨b, h⟩
    obtain ⟨e, hb⟩ := sep_lift.mp h
    subst e
    exact ⟨b, sep_lift.mpr ⟨rfl, hb⟩⟩

/-- A kid that is not done: its thread, its record and its part (its output). -/
theorem kid_facts {G : ThreadId → Gh} {m : Mem} {u : ThreadId} {r : Res} {out : Ptr} {A : Nat}
    (hi : proto.inv G m) (hu : 0 < u) (hgu : G u = .kid r out A false) :
    u < m.threads.size ∧ ∃ rO bo, FOwned (upd (ownOf G m) u r) rO { m with current := u } ∧
      out.block = some bo ∧ out.off = 0 ∧ A % 4 = 0 ∧ u32At out A .stack bo 0 r := by
  have hi : Inv G m := hi
  obtain ⟨hj, hut, -⟩ := kid_live hi hu hgu
  obtain ⟨bo, h⟩ := hi.kids u _ _ _ _ hgu
  obtain ⟨⟨hob, ho0, hA⟩, hcell⟩ := sep_lift.mp h
  obtain ⟨rO, ho⟩ := hi.own
  have hown : upd (ownOf G m) u r = ownOf G m := by
    rw [show r = ownOf G m u by unfold ownOf; rw [hj, hgu]; rfl, upd_same]
  exact ⟨hut, rO, bo, by rw [hown]; exact ho.current u, hob, ho0, hA, hcell⟩

/-- Thread `u`'s instance of the key `k` is the block `b`, by its record in the thread table
`ts`. -/
structure TlsIn (ts : Array ThreadRec) (u : ThreadId) (k b : BlockId) : Prop where
  find : ((((ts[u]?).map (·.tls)).getD #[]).find? (·.1 == k)).map (·.2) = some b

/-- A store keeps the thread table. -/
theorem store_tlsIn {T : Type} [Enc T] {m m' : Mem} {p : Ptr} {a : Nat} {v : T}
    {x : Unit} {u : ThreadId} {k b : BlockId}
    (h : ((store a p v).run m).run = some (.ok (x, m'))) (hk : TlsIn m.threads u k b) :
    TlsIn m'.threads u k b := by
  rw [(store_runFacts h).2.2.2.1]; exact hk

/-- A load keeps the thread table. -/
theorem load_tlsIn {T : Type} [Enc T] {m m' : Mem} {p : Ptr} {a : Nat} {v : T}
    {u : ThreadId} {k b : BlockId}
    (h : ((load T a p).run m).run = some (.ok (v, m'))) (hk : TlsIn m.threads u k b) :
    TlsIn m'.threads u k b := by
  obtain ⟨_, _, _, -, -, -, rfl⟩ := load_ok h
  rw [Mem.readAt_threads]; exact hk

/-- **A `tlsPtr` right after the thread start** that registered the one instance `b` of `k`:
the instance, and its registration for the later lookups. -/
theorem wp_tlsPtr_start {Tgt γ : Type} {P : Proto Tgt γ} {t u : ThreadId} {G : ThreadId → γ}
    {m₁ : Mem} {n : Nat} {k b : BlockId} {Q : Ptr → (ThreadId → γ) → Mem → Nat → Prop}
    (hc : m₁.current = u) (hu : u < m₁.threads.size)
    (h : TlsIn (m₁.setTls u #[(k, b)]).threads u k b → Q ⟨some b, 0⟩ G (m₁.setTls u #[(k, b)]) n) :
    P.WP t (ConcM.liftMem (tlsPtr k) : ConcM Tgt Ptr) Q G (m₁.setTls u #[(k, b)]) n := by
  have hT : TlsIn (m₁.setTls u #[(k, b)]).threads u k b :=
    ⟨by simp [Mem.setTls, Array.getElem?_modify, Array.getElem?_eq_getElem hu]⟩
  exact WP.liftMem_tlsPtr (by show (m₁.setTls u _).tlsInstance m₁.current k = some b; rw [hc]; exact hT.find)
    (h hT)

/-- **A `tlsPtr`** of a thread whose instance of `k` is registered (`TlsIn`). -/
theorem wp_tlsPtr_in {Tgt γ : Type} {P : Proto Tgt γ} {t u : ThreadId} {G : ThreadId → γ}
    {m : Mem} {n : Nat} {k b : BlockId} {Q : Ptr → (ThreadId → γ) → Mem → Nat → Prop}
    (hc : m.current = u) (hk : TlsIn m.threads u k b) (h : Q ⟨some b, 0⟩ G m n) :
    P.WP t (ConcM.liftMem (tlsPtr k) : ConcM Tgt Ptr) Q G m n :=
  WP.liftMem_tlsPtr (by show m.tlsInstance m.current k = some b; rw [hc]; exact hk.find) h

/-- The kid's end: it keeps its output, with 9, and the knowledge that its instance is dead. -/
theorem kid_done {G : ThreadId → Gh} {m m₁ m' : Mem} {u : ThreadId} {r r' rO : Res} {out : Ptr}
    {A : Nat} {bo : BlockId} {ids : Array (BlockId × BlockId)} {l : List BlockId}
    (hi : proto.inv G m) (hu : 0 < u) (hgu : G u = .kid r out A false)
    (hob : out.block = some bo) (ho0 : out.off = 0) (hA : A % 4 = 0)
    (ho : FOwned (upd (ownOf G m) u r') rO m') (hq : (tlsDead l ⋆ u32At out A .stack bo 9) r')
    (hth : m'.threads = (m₁.setTls u ids).threads) (hth₁ : m₁.threads = m.threads) :
    proto.inv (upd G u (.kid r' out A true)) m' := by
  have hi : Inv G m := hi
  obtain ⟨hj, -, -⟩ := kid_live hi hu hgu
  have hu0 : u ≠ 0 := Nat.pos_iff_ne_zero.mp hu
  have ht' : m'.threads = (m.setTls u ids).threads := by rw [hth]; simp only [Mem.setTls, hth₁]
  have hjb : joinedB m' = joinedB m := by rw [joinedB_of_threads ht', joinedB_setTls]
  have hkid : ∀ v jn, KidRec m v jn → KidRec m' v jn := by
    intro v jn hr
    obtain ⟨tls, hr'⟩ := setTls_kidRec (u := u) (ids := ids) hr
    exact ⟨tls, by rw [ht']; exact hr'⟩
  refine ⟨⟨rO, ?_⟩, fun w h' o' A'' d' hw => ?_, ?_, ?_, fun w _ _ _ hw => ?_⟩
  · rw [ownOf_upd hjb hj]; exact ho
  · by_cases hwu : w = u
    · subst hwu; rw [upd_self] at hw; cases hw
      obtain ⟨hd, hc⟩ := sep_lift.mp (sep_lift.mpr ⟨(⟨hob, ho0, hA⟩ : _ ∧ _ ∧ _), sep_comm hq⟩)
      exact ⟨bo, sep_lift.mpr ⟨hd, by
        simp only [↓reduceIte]
        exact sep_mono_right (fun _ h => ⟨l, h⟩) hc⟩⟩
    · rw [upd_ne _ _ hwu] at hw; exact hi.kids w _ _ _ _ hw
  · obtain ⟨ph, hm, B, h0, hB, hma, hsh⟩ := hi.main
    refine ⟨ph, hm, B, by rw [upd_ne _ _ (by unfold ThreadId at *; omega)]; exact h0, hB, hma, ?_⟩
    have hsz : m'.threads.size = m.threads.size := by rw [ht']; simp
    have hik : ∀ w dn, IsKid B G w dn → w ≠ u ∨ dn = none →
        IsKid B (upd G u (.kid r' out A true)) w dn := by
      intro w dn ⟨h', d', hd', hk'⟩ hw
      by_cases hwu : w = u
      · subst hwu
        rcases hw with hw | rfl
        · exact absurd rfl hw
        · refine ⟨r', true, .inl rfl, ?_⟩
          rw [upd_self]
          rw [hgu] at hk'
          by_cases h1 : w = 1
          · simp only [h1, ↓reduceIte] at hk' ⊢; cases hk'; rfl
          · simp only [h1, ↓reduceIte] at hk' ⊢; cases hk'; rfl
      · exact ⟨h', d', hd', by rw [upd_ne _ _ hwu]; exact hk'⟩
    have hnone : ∀ k, (∀ w, k ≤ w → G w = .none) → ∀ w, k ≤ w →
        upd G u (.kid r' out A true) w = .none := by
      intro k hk' w hw
      by_cases hwu : w = u
      · subst hwu; have := hk' w hw; rw [hgu] at this; cases this
      · rw [upd_ne _ _ hwu]; exact hk' w hw
    cases ph with
    | pre => exact ⟨by rw [hsz]; exact hsh.1, hnone 1 hsh.2⟩
    | one =>
      obtain ⟨hsz', r1, k1, hn⟩ := hsh
      exact ⟨by rw [hsz]; exact hsz', hkid _ _ r1, hik 1 _ k1 (.inr rfl), hnone 2 hn⟩
    | mid =>
      obtain ⟨hsz', r1, r2, k1, k2, hn⟩ := hsh
      exact ⟨by rw [hsz]; exact hsz', hkid _ _ r1, hkid _ _ r2, hik 1 _ k1 (.inr rfl),
        hik 2 _ k2 (.inr rfl), hnone 3 hn⟩
    | j1 =>
      obtain ⟨hsz', r1, r2, k1, k2, hn⟩ := hsh
      exact ⟨by rw [hsz]; exact hsz', hkid _ _ r1, hkid _ _ r2, hik 1 _ k1 (.inr rfl),
        hik 2 _ k2 (.inr rfl), hnone 3 hn⟩
    | j2 =>
      obtain ⟨hsz', r1, r2, k1, k2, hn⟩ := hsh
      have hu1 : u ≠ 1 := by
        intro h1; subst h1
        obtain ⟨h', d', hd', hk'⟩ := k1
        rw [hgu] at hk'; simp only [↓reduceIte] at hk'; cases hk'
        simp at hd'
      exact ⟨by rw [hsz]; exact hsz', hkid _ _ r1, hkid _ _ r2,
        hik 1 _ k1 (.inl (Ne.symm hu1)), hik 2 _ k2 (.inr rfl), hnone 3 hn⟩
  · rw [ht', setTls_get_ne (Ne.symm hu0)]; exact hi.t0
  · by_cases hwu : w = u
    · subst hwu; rw [upd_self] at hw; cases hw
    · rw [upd_ne _ _ hwu] at hw
      rw [Mem.tlsOf_of_threads ht', Mem.tlsOf_setTls_ne _ _ hwu]; exact hi.fresh w _ _ _ hw

/-- At a kid's end every thread record is `main`'s. -/
theorem kid_joined {G : ThreadId → Gh} {m m₁ m' : Mem} {u : ThreadId}
    {ids : Array (BlockId × BlockId)} (hi : proto.inv G m) (hu : 0 < u)
    (hth : m'.threads = (m₁.setTls u ids).threads) (hth₁ : m₁.threads = m.threads) :
    joinedAll u m' := by
  refine joinedAll_of_main (fun r hr => ?_) hu
  rw [hth] at hr
  obtain ⟨r', hr', hsr⟩ := Mem.setTls_spawner hr
  rw [hth₁] at hr'
  rw [← hsr]; exact spawner0 hi r' hr'

/-- **The kid's end** (`tlsExit`): its part is its output, with 9, and its instance `b`; the exit
frees the instance, and the kid is done.

The one hand step of the kid: `fsym` applies `WP.liftMem_tlsExit_dead_fowned` but cannot prove
its premise `(tlsDying … ⋆ ?R) (own t)` here, as a side goal's frame unknown takes one atom of
the thread's part (`assnByHyp`) and the output is two. -/
theorem kid_exit {G : ThreadId → Gh} {m m' : Mem} {u : ThreadId} {r r' rO : Res} {out : Ptr}
    {A Ai : Nat} {bo k b : BlockId} {v : BitVec 32} {n : Nat}
    (hi : proto.inv G m) (hu : 0 < u) (hgu : G u = .kid r out A false)
    (hob : out.block = some bo) (ho0 : out.off = 0) (hA : A % 4 = 0) (hut : u < m.threads.size)
    (ho : FOwned (upd (ownOf G m) u r') rO m') (hc : m'.current = u)
    (hth : m'.threads = m.threads.modify u fun t => { t with tls := #[(k, b)] })
    (hp : (u32At out A .stack bo 9 ⋆ u32At ⟨some b, 0⟩ Ai .global b v) r') :
    proto.WP u (ConcM.liftMem tlsExit) (proto.QKid u) G m' n := by
  have hT : m'.tlsOf u = #[(k, b)] := by
    unfold Mem.tlsOf
    rw [hth, Array.getElem?_modify, if_pos rfl, Array.getElem?_eq_getElem hut]
    rfl
  refine WP.liftMem_tlsExit_dead_fowned (R := u32At out A .stack bo 9) ho hc
    (by rw [hth, Array.size_modify]; exact hut) ?_
    (fun m'' r'' ho' hq _ ht' => ?_)
  · rw [upd_self, hT]
    show (tlsDying [b] ⋆ u32At out A .stack bo 9) r'
    refine Zig.sep_mono_left (fun r₀ hx => ?_) (Zig.sep_comm hp)
    simp only [tlsDying]
    refine Zig.sep_emp.mpr
      ⟨Ai, Enc.encode v, Zig.sep_lift.mpr ⟨by simp [LawfulEnc.size_encode_u32], ?_⟩⟩
    simpa only [gblk, LawfulEnc.size_encode_u32] using hx
  · rw [upd_upd] at ho'
    have h₁ : m''.threads = (m.setTls u #[(k, b)]).threads := by rw [ht', hth]; rfl
    exact ⟨_, kid_done hi hu hgu hob ho0 hA ho' hq h₁ rfl, ⟨_, _, _, rfl⟩,
      fun _ => kid_joined hi hu h₁ rfl⟩

/-- The worker in normal form: three `tlsPtr`s, two increments and the output. -/
theorem bumpTwice_eq (out : Ptr) : bumpTwice out =
    (tlsPtr 0 >>= fun p₁ => load (BitVec 32) 4 p₁ >>= fun v₁ =>
      (monadLift (Zig.add false v₁ 1) : MemM (BitVec 32)) >>= fun w₁ =>
      store (α := BitVec 32) 4 p₁ w₁ >>= fun _ =>
      tlsPtr 0 >>= fun p₂ => load (BitVec 32) 4 p₂ >>= fun v₂ =>
      (monadLift (Zig.add false v₂ 1) : MemM (BitVec 32)) >>= fun w₂ =>
      store (α := BitVec 32) 4 p₂ w₂ >>= fun _ =>
      tlsPtr 0 >>= fun p₃ => load (BitVec 32) 4 p₃ >>= fun v₃ => store (α := BitVec 32) 4 out v₃) := by
  unfold bumpTwice
  simp [StateT.run'_eq, StateT.run_bind, StateT.run_monadLift]

set_option maxHeartbeats 4000000 in
theorem dispatch_spec (tgt : Tgt) (g : Gh) (hg : proto.init tgt g) (u : ThreadId)
    (G : ThreadId → Gh) (m : Mem) (d : Nat) (hu : 0 < u) (hgu : G u = g) (hi : proto.inv G m) :
    proto.WP u (dispatch tgt) (proto.QKid u) G { m with current := u } d := by
  cases tgt with
  | leak _ => exact hg.elim
  | bumpTwice out =>
    obtain ⟨r, A, rfl⟩ := hg
    obtain ⟨hut, rO, bo, ho, hob, ho0, hA, hp⟩ := kid_facts hi hu hgu
    have hfr : ({ m with current := u } : Mem).tlsOf u = #[] := Inv.fresh hi u _ _ _ hgu
    unfold dispatch
    fsym [WP.liftMem_tlsEnter_fowned (P := proto) tlsInit_ok, bumpTwice_eq, tlsInit, tlsOwn_ids,
      Mem.setTls_current, Mem.setTls_threads_size, setTls_threads, Array.size_modify,
      wp_tlsPtr_start, wp_tlsPtr_in, store_tlsIn (T := BitVec 32), load_tlsIn (T := BitVec 32),
      u32At_load, LawfulEnc.size_encode_u32, wr, kid_exit hi hu hgu hob ho0 hA hut]

/-! ## `main`

What changes the protocol at a step of `main` is a lemma about the invariant; the walk is
`fsym`'s (`main_spec`). -/

theorem ownOf_main (m : Mem) (g : Gh) :
    ownOf (upd (fun _ => .none) 0 g) m = upd (fun _ => rnil) 0 g.res := by
  funext u
  by_cases hu : u = 0
  · subst hu; simp [ownOf, joinedB, upd]
  · simp only [ownOf, upd, hu, ↓reduceIte, Gh.res]; split <;> rfl

/-- The globals of `mem0`. -/
abbrev gs0 : List (Array Byte × Nat × BlockKind) := [(Enc.encode ((7 : BitVec 32) : BitVec 32), 4, .global)]

theorem mem0_threads (σ : Placement) : (mem0 σ).threads = #[mainRec] := by
  simp [mem0, Mem.mainTls, Mem.setTls, Mem.ofGlobals, Mem.addGlobal, mainRec]

theorem mem0_size (σ : Placement) : (mem0 σ).threads.size = 1 := rfl

/-- **`main` owns its instance of `counter` from the start**: the start memory's globals and the
plain mode (`initRes_holds_plain`) are its part. -/
theorem start (σ : Placement) : ∃ rO Ac, Ac % 4 = 0 ∧ ∃ r, (cnt Ac 7 ⋆ plain) r ∧
    FOwned (upd (fun _ => rnil) 0 r) rO { mem0 σ with current := 0 } := by
  obtain ⟨hh, r1, r2, hd, he, hg, hp⟩ :=
    initRes_holds_plain σ gs0 (by intro g hg; simp at hg; subst hg; rfl)
  have hs := Mem.init_fseq σ gs0 (by simp [Mem.GlobalsFit, gs0, LawfulEnc.size_encode_u32])
  have ho := FOwned.one (m := { mem0 σ with current := 0 })
    (hh.setTls (t := 0) rfl _) rfl rfl rfl hs.2.1 hs.2.2
    (Mem.MsgCov.of_atomics rfl) (fun v => by simp [Ghost.plain]) (fun _ => rfl)
  have hg' : (gblock 0 (Enc.encode (7 : BitVec 32)) 4 .global ⋆ emp) r1 := hg
  obtain ⟨Ac, hg⟩ := sep_emp.mp hg'
  obtain ⟨hAc, hg⟩ := sep_lift.mp hg
  rw [LawfulEnc.size_encode_u32, gext, if_pos (by decide : (0 : Nat) < 4)] at hg
  exact ⟨_, Ac, hAc.2 (by decide), _,
    ⟨r1, r2, hd, he, sep_assoc' (sep_mono_right (fun _ h => sep_comm h) hg), hp⟩, ho⟩

/-- `main`'s record registers its instance of `counter`: block 0. -/
theorem main_tlsIn {ts : Array ThreadRec} (h0 : ts[0]? = some mainRec) : TlsIn ts 0 0 0 :=
  ⟨by rw [h0]; rfl⟩

/-- A `u32` stack block after `main`'s store of 0. -/
abbrev zero4 (p : Ptr) (A : Nat) (k : BlockId) : FAssn :=
  up (bytesAt p A 4 .stack (writeBytes (Array.replicate 4 .undef) 0 (Enc.encode (0 : BitVec 32)))) ⋆
    bext k 4 .stack

/-- The protocol's start at the first spawn: `main` alone, with its instance and the zeroed `a`
and `b`; its plain mode goes to the rest. -/
theorem inv_start {m : Mem} {r rO : Res} {a b : Ptr} {ka kb : BlockId} {Aa Ab Ac : Nat}
    (ho : FOwned (upd (fun _ => rnil) 0 r) rO m)
    (hF : ((cnt Ac 7 ⋆ (zero4 b Ab kb ⋆ zero4 a Aa ka)) ⋆ plain) r)
    (hab : a.block = some ka) (hbb : b.block = some kb) (ha0 : a.off = 0) (hb0 : b.off = 0)
    (hAa : Aa % 4 = 0) (hAb : Ab % 4 = 0) (hAc : Ac % 4 = 0)
    (hth : m.threads = #[mainRec]) :
    ∃ (B : Blks) (rM rK : Res), B = ⟨a, b, ka, kb, Aa, Ab, Ac⟩ ∧
      FHeap.Disjoint rM.heap rK.heap ∧ MainA B .one rM ∧ u32At B.a B.A1 .stack B.ka 0 rK ∧
      Inv (upd (fun _ => .none) 0 (.main .pre (rsum rM rK) B)) m := by
  let B : Blks := ⟨a, b, ka, kb, Aa, Ab, Ac⟩
  have hB : B.Ok := ⟨hab, hbb, ha0, hb0, hAa, hAb, hAc⟩
  simp only [zero4, wr0] at hF
  obtain ⟨rB, rMode, hdMode, rfl, hBlocks, _⟩ := hF
  have ho' := ho.give (t := 0) (by rw [hth]; decide) (by rw [upd_self]) hdMode
  rw [upd_upd] at ho'
  have hAll : MainA B .pre _ := Zig.sep_mono_right (fun _ h => Zig.sep_comm h) hBlocks
  obtain ⟨rM, rK, hd, rfl, hM, hK⟩ := sep_assoc' hBlocks
  refine ⟨B, rM, rK, rfl, hd, hM, hK, ⟨_, by rw [ownOf_main]; exact ho'⟩, fun u _ _ _ _ hu => ?_,
    ⟨.pre, rsum rM rK, B, upd_self _ _ _, hB, hAll, by rw [hth]; rfl, fun u hu => ?_⟩,
    by rw [hth]; rfl, fun u _ _ _ hu => ?_⟩
  rotate_right
  all_goals try
    by_cases h0 : u = 0
    · subst h0; rw [upd_self] at hu; cases hu
    · rw [upd_ne _ _ h0] at hu; cases hu
  · rw [upd_ne _ _ (by unfold ThreadId at *; omega)]

/-- The first spawn: kid 1 gets `a`; `main` keeps its instance and `b`. -/
theorem inv_spawn_pre {G : ThreadId → Gh} {m m' : Mem} {child : ThreadId} {B : Blks}
    {rP rK : Res} (hi : Inv G m) (hg : G 0 = .main .pre (rsum rP rK) B)
    (hd : FHeap.Disjoint rP.heap rK.heap) (hPa : (cnt B.Ac 7 ⋆ u32At B.b B.A2 .stack B.kb 0) rP)
    (hKa : u32At B.a B.A1 .stack B.ka 0 rK)
    (hf : (Thread.fork.run { m with current := 0 }).run = some (.ok (child, m'))) :
    child = 1 ∧ m'.current = 0 ∧
      (∃ rC rK₂, rP = rsum rC rK₂ ∧ FHeap.Disjoint rC.heap rK₂.heap ∧ cnt B.Ac 7 rC ∧
        u32At B.b B.A2 .stack B.kb 0 rK₂) ∧
      Inv (upd (upd G 1 (.kid rK B.a B.A1 false)) 0 (.main .one rP B)) m' := by
  obtain ⟨ph, r, B', h0, hB, -, hsh⟩ := hi.main
  rw [hg] at h0; cases h0
  have hsplit : ∃ rC rK₂, rP = rsum rC rK₂ ∧ FHeap.Disjoint rC.heap rK₂.heap ∧ cnt B.Ac 7 rC ∧
      u32At B.b B.A2 .stack B.kb 0 rK₂ := by
    obtain ⟨rC, rK₂, hd₂, e, hC, hK₂⟩ := hPa
    exact ⟨rC, rK₂, e, hd₂, hC, hK₂⟩
  obtain ⟨hsz, hn⟩ := hsh
  obtain ⟨rfl, hth⟩ := fork_threads hf
  obtain ⟨rO, ho⟩ := hi.own
  have hown : ownOf G m 0 = rsum rP rK := by simp [ownOf, joinedB, hg, Gh.res]
  have ho' := FOwned.fork (ho.current 0) (by rw [hsz]; decide) hown hd hf
  rw [hsz] at ho' ⊢
  have hc : m'.current = 0 := congrArg Mem.current (fork_eq hf).2
  refine ⟨rfl, hc, hsplit, ?_⟩
  have hjb : joinedB m' = joinedB m := joinedB_fork hf
  have hjb1 : joinedB m 1 = false := by
    simp [joinedB, Array.getElem?_eq_none (show m.threads.size ≤ 1 by omega)]
  obtain ⟨hab, -, ha0, -, hAa, -⟩ := id hB
  refine ⟨⟨rO, ?_⟩, fun u h c ac dn hu => ?_, ⟨.one, rP, B, upd_self _ _ _, hB, hPa, ?_⟩, ?_,
    fun u _ _ _ hu => fork_tlsOf hth rfl (.inl ?_)⟩
  · have e : ownOf (upd (upd G 1 (.kid rK B.a B.A1 false)) 0 (.main .one rP B)) m' =
        upd (upd (ownOf G m) 0 rP) 1 rK := by
      funext u
      unfold ownOf
      rw [hjb]
      by_cases h0 : u = 0
      · subst h0; simp [joinedB, upd, Gh.res]
      · by_cases h1 : u = 1
        · subst h1; simp [hjb1, upd, Gh.res]
        · simp [upd, h0, h1]
    rw [e]; exact ho'
  · by_cases h0 : u = 0
    · subst h0; rw [upd_self] at hu; cases hu
    · rw [upd_ne _ _ h0] at hu
      by_cases h1 : u = 1
      · subst h1; rw [upd_self] at hu; cases hu
        exact ⟨B.ka, sep_lift.mpr ⟨⟨hab, ha0, hAa⟩, by simp only [Bool.false_eq_true, ↓reduceIte]; exact hKa⟩⟩
      · rw [upd_ne _ _ h1, hn u (by unfold ThreadId at *; omega)] at hu; cases hu
  · refine ⟨by rw [hth]; simp [hsz], ⟨#[], ?_⟩, ⟨rK, false, .inl rfl, by simp [upd]⟩, fun u hu => ?_⟩
    · rw [hth, Array.getElem?_push, if_pos hsz.symm]
    · rw [upd_ne _ _ (by unfold ThreadId at *; omega), upd_ne _ _ (by unfold ThreadId at *; omega),
        hn u (by unfold ThreadId at *; omega)]
  · rw [hth, Array.getElem?_push, if_neg (by omega)]; exact hi.t0
  · rw [hsz]
    exact Nat.pos_of_ne_zero fun h0 => by subst h0; rw [upd_self] at hu; cases hu

/-- The second spawn: kid 2 gets `b`; `main` keeps its instance, which it then increments
(`.mid`). -/
theorem inv_spawn_one {G : ThreadId → Gh} {m m' : Mem} {child : ThreadId} {B : Blks}
    {rC rK : Res} (hi : Inv G m) (hg : G 0 = .main .one (rsum rC rK) B)
    (hd : FHeap.Disjoint rC.heap rK.heap) (hCa : cnt B.Ac 7 rC)
    (hKa : u32At B.b B.A2 .stack B.kb 0 rK)
    (hf : (Thread.fork.run { m with current := 0 }).run = some (.ok (child, m'))) :
    child = 2 ∧ m'.current = 0 ∧ TlsIn m'.threads 0 0 0 ∧ ∃ rO,
      Inv (upd (upd G 2 (.kid rK B.b B.A2 false)) 0 (.main .mid rC B)) m' ∧
      FOwned (upd (ownOf (upd (upd G 2 (.kid rK B.b B.A2 false)) 0 (.main .mid rC B)) m') 0 rC)
        rO m' := by
  obtain ⟨ph, r, B', h0, hB, -, hsh⟩ := hi.main
  rw [hg] at h0; cases h0
  obtain ⟨hsz, r1, k1, hn⟩ := hsh
  obtain ⟨rfl, hth⟩ := fork_threads hf
  obtain ⟨rO, ho⟩ := hi.own
  have hown : ownOf G m 0 = rsum rC rK := by simp [ownOf, joinedB, hg, Gh.res]
  have ho' := FOwned.fork (ho.current 0) (by rw [hsz]; decide) hown hd hf
  rw [hsz] at ho' ⊢
  have hc : m'.current = 0 := congrArg Mem.current (fork_eq hf).2
  have ht0 : m'.threads[0]? = some mainRec := by
    rw [hth, Array.getElem?_push, if_neg (by omega)]; exact hi.t0
  have hjb : joinedB m' = joinedB m := joinedB_fork hf
  have hjb2 : joinedB m 2 = false := by
    simp [joinedB, Array.getElem?_eq_none (show m.threads.size ≤ 2 by omega)]
  have e : ownOf (upd (upd G 2 (.kid rK B.b B.A2 false)) 0 (.main .mid rC B)) m' =
      upd (upd (ownOf G m) 0 rC) 2 rK := by
    funext u
    unfold ownOf
    rw [hjb]
    by_cases h0 : u = 0
    · subst h0; simp [joinedB, upd, Gh.res]
    · by_cases h2 : u = 2
      · subst h2; simp [hjb2, upd, Gh.res]
      · simp [upd, h0, h2]
  have hX : upd (upd (upd (ownOf G m) 0 rC) 2 rK) 0 rC = upd (upd (ownOf G m) 0 rC) 2 rK := by
    funext w
    by_cases hw : w = 0
    · subst hw; simp [upd]
    · simp [upd, hw]
  obtain ⟨-, hbb, -, hb0, -, hAb, -⟩ := id hB
  refine ⟨rfl, hc, main_tlsIn ht0, rO, ⟨⟨rO, by rw [e]; exact ho'⟩, fun u h c ac dn hu => ?_,
    ⟨.mid, rC, B, upd_self _ _ _, hB, hCa, ?_⟩, ht0, fun u _ _ _ hu => fork_tlsOf hth rfl ?_⟩,
    by rw [e, hX]; exact ho'⟩
  · by_cases h0 : u = 0
    · subst h0; rw [upd_self] at hu; cases hu
    · rw [upd_ne _ _ h0] at hu
      by_cases h2 : u = 2
      · subst h2; rw [upd_self] at hu; cases hu
        exact ⟨B.kb, sep_lift.mpr ⟨⟨hbb, hb0, hAb⟩, by simp only [Bool.false_eq_true, ↓reduceIte]; exact hKa⟩⟩
      · rw [upd_ne _ _ h2] at hu; exact hi.kids u _ _ _ _ hu
  · refine ⟨by rw [hth]; simp [hsz], ?_, ⟨#[], ?_⟩, ?_, ⟨rK, false, .inl rfl, by simp [upd]⟩,
      fun u hu => ?_⟩
    · obtain ⟨tls, hr⟩ := r1
      exact ⟨tls, by rw [hth, Array.getElem?_push, if_neg (by omega)]; exact hr⟩
    · rw [hth, Array.getElem?_push, if_pos hsz.symm]
    · obtain ⟨h', d', hd', hk⟩ := k1
      exact ⟨h', d', hd', by rw [upd_ne _ _ (by decide), upd_ne _ _ (by decide)]; exact hk⟩
    · rw [upd_ne _ _ (by unfold ThreadId at *; omega), upd_ne _ _ (by unfold ThreadId at *; omega),
        hn u (by unfold ThreadId at *; omega)]
  · by_cases h0 : u = 0
    · subst h0; rw [upd_self] at hu; cases hu
    · by_cases h2 : u = 2
      · exact .inl (by rw [hsz, h2]; exact Nat.le_refl 2)
      · rw [upd_ne _ _ h0, upd_ne _ _ h2] at hu; exact .inr (hi.fresh u _ _ _ hu)

/-- `main`'s increment ends at the first join: its instance holds 8. -/
theorem inv_mid {G : ThreadId → Gh} {m m' : Mem} {k : Gh} {r r' rO : Res} {B : Blks}
    (hi : Inv (upd (upd G 2 k) 0 (.main .mid r B)) m)
    (ho : FOwned (upd (ownOf (upd (upd G 2 k) 0 (.main .mid r B)) m) 0 r') rO m')
    (hC : cnt B.Ac 8 r') (hth : m'.threads = m.threads) :
    proto.inv (upd (upd G 2 k) 0 (.main .j1 r' B)) m' := by
  show Inv _ _
  obtain ⟨ph, r₀, B', h0, hB, -, hsh⟩ := hi.main
  rw [upd_self] at h0; cases h0
  have hG : ∀ w, w ≠ 0 →
      upd (upd G 2 k) 0 (.main .j1 r' B) w = upd (upd G 2 k) 0 (.main .mid r B) w :=
    fun w hw => by rw [upd_ne _ _ hw, upd_ne _ _ hw]
  have hrec : ∀ w jn, KidRec m w jn → KidRec m' w jn := by
    intro w jn hr; unfold KidRec; rw [hth]; exact hr
  have hik : ∀ w, w ≠ 0 → IsKid B (upd (upd G 2 k) 0 (.main .mid r B)) w none →
      IsKid B (upd (upd G 2 k) 0 (.main .j1 r' B)) w none :=
    fun w hw ⟨h', d', hd', hk⟩ => ⟨h', d', hd', by rw [hG w hw]; exact hk⟩
  refine ⟨⟨rO, ?_⟩, fun u h c ac dn hu => ?_, ⟨.j1, r', B, upd_self _ _ _, hB, hC, ?_⟩, ?_,
    fun u _ _ _ hu => ?_⟩
  · have e : ownOf (upd (upd G 2 k) 0 (.main .j1 r' B)) m' =
        upd (ownOf (upd (upd G 2 k) 0 (.main .mid r B)) m) 0 r' := by
      funext w
      unfold ownOf
      rw [joinedB_of_threads hth]
      by_cases hw : w = 0
      · subst hw; simp [joinedB, upd, Gh.res]
      · simp [upd, hw]
    rw [e]; exact ho
  · by_cases h0 : u = 0
    · subst h0; rw [upd_self] at hu; cases hu
    · exact hi.kids u _ _ _ _ (by rw [← hG u h0]; exact hu)
  · obtain ⟨hsz, r1, r2, k1, k2, hn⟩ := hsh
    exact ⟨by rw [hth]; exact hsz, hrec _ _ r1, hrec _ _ r2, hik 1 (by decide) k1,
      hik 2 (by decide) k2, fun w hw => by rw [hG w (by unfold ThreadId at *; omega)]; exact hn w hw⟩
  · rw [hth]; exact hi.t0
  · by_cases h0 : u = 0
    · subst h0; rw [upd_self] at hu; cases hu
    · rw [Mem.tlsOf_of_threads hth]; exact hi.fresh u _ _ _ (by rw [← hG u h0]; exact hu)

/-- The first join: kid 1's record is fresh. -/
theorem ready_j1 {G : ThreadId → Gh} {m : Mem} {r : Res} {B : Blks}
    (hi : Inv G m) (hg : G 0 = .main .j1 r B) :
    1 < m.threads.size ∧ Thread.joinValid m 0 1 = true ∧
      ∃ m', ((Thread.join 1).run { m with current := 0 }).run = some (.ok ((), m')) := by
  obtain ⟨ph, r₀, B', h0, -, -, hsh⟩ := hi.main
  rw [hg] at h0; cases h0
  obtain ⟨hsz, ⟨tls1, hr1⟩, -⟩ := hsh
  exact ⟨by rw [hsz]; decide, by simp [Thread.joinValid, Mem.isGated, hr1],
    join_run (m := { m with current := 0 }) hr1 rfl rfl⟩

/-- The second join: kid 2's record is fresh. -/
theorem ready_j2 {G : ThreadId → Gh} {m : Mem} {r : Res} {B : Blks}
    (hi : Inv G m) (hg : G 0 = .main .j2 r B) :
    2 < m.threads.size ∧ Thread.joinValid m 0 2 = true ∧
      ∃ m', ((Thread.join 2).run { m with current := 0 }).run = some (.ok ((), m')) := by
  obtain ⟨ph, r₀, B', h0, -, -, hsh⟩ := hi.main
  rw [hg] at h0; cases h0
  obtain ⟨hsz, -, ⟨tls2, hr2⟩, -⟩ := hsh
  exact ⟨by rw [hsz]; decide, by simp [Thread.joinValid, Mem.isGated, hr2],
    join_run (m := { m with current := 0 }) hr2 rfl rfl⟩

/-- The join of kid 1: `main` gets `a` back, with 9. -/
theorem inv_join_j1 {G : ThreadId → Gh} {m m' : Mem} {B : Blks} {r rk1 : Res} {out : Ptr}
    {A : Nat} (hi : Inv G m) (hg : G 0 = .main .j1 r B) (hf1 : G 1 = .kid rk1 out A true)
    (hj : ((Thread.join 1).run { m with current := 0 }).run = some (.ok ((), m'))) :
    ∃ r', m'.current = 0 ∧ Inv (upd G 0 (.main .j2 r' B)) m' := by
  obtain ⟨ph, r₀, B', h0, hB, hma, hsh⟩ := hi.main
  rw [hg] at h0; cases h0
  obtain ⟨hsz, ⟨tls1, hr1⟩, r2, k1, k2, hn⟩ := hsh
  obtain ⟨h', d', -, hk1'⟩ := k1
  simp only [↓reduceIte] at hk1'
  rw [hf1] at hk1'; cases hk1'
  obtain ⟨ka1, hka1⟩ := hi.kids 1 _ _ _ _ hf1
  obtain ⟨⟨hka1b, -⟩, hka1⟩ := sep_lift.mp hka1
  rw [hB.1] at hka1b; cases hka1b
  simp only [↓reduceIte] at hka1
  obtain ⟨hc, hth⟩ := join_threads hr1 hj
  obtain ⟨rO, ho⟩ := hi.own
  have e0 : ownOf G m 0 = r := by simp [ownOf, joinedB, hg, Gh.res]
  have e1 : ownOf G m 1 = rk1 := by simp [ownOf, joinedB, hr1, hf1, Gh.res]
  -- kid 1's part is its output block and knowledge, without read shares: the join gathers none
  have hun : (u32At B.a B.A1 .stack B.ka 9 ⋆ FAssn.ex tlsDead).Unshared :=
    .sep (u32At_unshared _ _ _ _ _) (.ex tlsDead_unshared)
  have ho' := FOwned.join (ho.current 0) (by rw [hsz]; decide) (by decide) hj
    (.none fun l => .inr (by rw [e1]; exact hun rk1 hka1 l))
  rw [e0, e1] at ho'
  have hjb : ∀ u, joinedB m' u = if u = 1 then true else joinedB m u := by
    intro u
    unfold joinedB
    rw [hth]
    by_cases h1 : u = 1
    · subst h1
      rw [Array.getElem?_setIfInBounds_self_of_lt (by rw [hsz]; decide)]; rfl
    · rw [Array.getElem?_setIfInBounds_ne (Ne.symm h1)]; simp [h1]
  have hdk : FHeap.Disjoint r.heap rk1.heap := by
    have := ho.disj (u := 0) (v := 1) (by rw [hsz]; decide) (by rw [hsz]; decide) (by decide)
    rwa [e0, e1] at this
  refine ⟨rsum r rk1, hc, ⟨rO, ?_⟩, fun u h c ac dn hu => ?_, ⟨.j2, rsum r rk1, B, upd_self _ _ _,
    hB, ⟨r, rk1, hdk, rfl, hma, hka1⟩, ?_⟩, ?_, fun u _ _ _ hu => ?_⟩
  · have e : ownOf (upd G 0 (.main .j2 (rsum r rk1) B)) m' =
        upd (upd (ownOf G m) 1 rnil) 0 (rsum r rk1) := by
      funext u
      unfold ownOf
      rw [hjb]
      by_cases h0 : u = 0
      · subst h0; simp [joinedB, upd, Gh.res]
      · by_cases h1 : u = 1
        · subst h1; simp [upd]
        · simp [upd, h0, h1]
    rw [e]; exact ho'
  · by_cases h0 : u = 0
    · subst h0; rw [upd_self] at hu; cases hu
    · rw [upd_ne _ _ h0] at hu; exact hi.kids u _ _ _ _ hu
  · refine ⟨by rw [hth, Array.size_setIfInBounds, hsz], ⟨tls1, ?_⟩, ?_,
      ⟨rk1, true, .inr rfl, by rw [upd_ne _ _ (by decide)]; exact hf1⟩, ?_, fun u hu => ?_⟩
    · rw [hth, Array.getElem?_setIfInBounds_self_of_lt (by rw [hsz]; decide)]
    · obtain ⟨tls2, hr2⟩ := r2
      exact ⟨tls2, by rw [hth, Array.getElem?_setIfInBounds_ne (by decide)]; exact hr2⟩
    · obtain ⟨h'', d'', hd'', hk⟩ := k2
      exact ⟨h'', d'', hd'', by rw [upd_ne _ _ (by decide)]; exact hk⟩
    · rw [upd_ne _ _ (by unfold ThreadId at *; omega), hn u hu]
  · rw [hth, Array.getElem?_setIfInBounds_ne (by decide)]; exact hi.t0
  · by_cases h0 : u = 0
    · subst h0; rw [upd_self] at hu; cases hu
    · rw [upd_ne _ _ h0] at hu
      have h1 : (1 : Nat) ≠ u := fun h => by subst h; rw [hf1] at hu; cases hu
      unfold Mem.tlsOf
      rw [hth, Array.getElem?_setIfInBounds_ne h1]; exact hi.fresh u _ _ _ hu

/-- The join of kid 2: `main` gets `b` back, with 9; every record is consumed. -/
theorem inv_join_j2 {G : ThreadId → Gh} {m m' : Mem} {B : Blks} {r rk2 : Res} {out : Ptr}
    {A : Nat} (hi : Inv G m) (hg : G 0 = .main .j2 r B) (hf2 : G 2 = .kid rk2 out A true)
    (hj : ((Thread.join 2).run { m with current := 0 }).run = some (.ok ((), m'))) :
    m'.current = 0 ∧ 0 < m'.threads.size ∧ TlsIn m'.threads 0 0 0 ∧ joinedAll 0 m' ∧
      ∃ rO r', FOwned (upd (upd (ownOf G m) 2 rnil) 0 r') rO m' ∧
      ((cnt B.Ac 8 ⋆ (u32At B.a B.A1 .stack B.ka 9 ⋆ FAssn.ex tlsDead)) ⋆
        (u32At B.b B.A2 .stack B.kb 9 ⋆ FAssn.ex tlsDead)) r' := by
  obtain ⟨ph, r₀, B', h0, hB, hma, hsh⟩ := hi.main
  rw [hg] at h0; cases h0
  obtain ⟨hsz, r1, ⟨tls2, hr2⟩, -, k2, -⟩ := hsh
  obtain ⟨h'', d'', -, hk2'⟩ := k2
  simp only [show (2 : Nat) ≠ 1 by decide, ↓reduceIte] at hk2'
  rw [hf2] at hk2'; cases hk2'
  obtain ⟨kb2, hka2⟩ := hi.kids 2 _ _ _ _ hf2
  obtain ⟨⟨hkb2, -⟩, hka2⟩ := sep_lift.mp hka2
  rw [hB.2.1] at hkb2; cases hkb2
  simp only [↓reduceIte] at hka2
  obtain ⟨hc, hth⟩ := join_threads hr2 hj
  obtain ⟨rO, ho⟩ := hi.own
  have e0 : ownOf G m 0 = r := by simp [ownOf, joinedB, hg, Gh.res]
  have e2 : ownOf G m 2 = rk2 := by simp [ownOf, joinedB, hr2, hf2, Gh.res]
  have hun : (u32At B.b B.A2 .stack B.kb 9 ⋆ FAssn.ex tlsDead).Unshared :=
    .sep (u32At_unshared _ _ _ _ _) (.ex tlsDead_unshared)
  have ho' := FOwned.join (ho.current 0) (by rw [hsz]; decide) (by decide) hj
    (.none fun l => .inr (by rw [e2]; exact hun rk2 hka2 l))
  have hd : FHeap.Disjoint r.heap rk2.heap := by
    have := ho.disj (u := 0) (v := 2) (by rw [hsz]; decide) (by rw [hsz]; decide) (by decide)
    rwa [e0, e2] at this
  rw [e0, e2] at ho'
  have hja : joinedAll 0 m' := by
    intro rec hr _
    rw [hth] at hr
    obtain ⟨i, hi', he⟩ := Array.mem_iff_getElem.mp hr
    have hi'' : i < 3 := by simpa [hsz] using hi'
    have hget : (m.threads.setIfInBounds 2
        { ({ spawner := 0, joined := false, tls := tls2 } : ThreadRec) with joined := true })[i]? =
        some rec := by
      rw [Array.getElem?_eq_getElem hi', he]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · rw [Array.getElem?_setIfInBounds_ne (by decide), hi.t0] at hget; cases hget; rfl
    · obtain ⟨tls1', hr1'⟩ := r1
      rw [Array.getElem?_setIfInBounds_ne (by decide), hr1'] at hget; cases hget; rfl
    · rw [Array.getElem?_setIfInBounds_self_of_lt (by rw [hsz]; decide)] at hget; cases hget; rfl
  exact ⟨hc, by rw [hth, Array.size_setIfInBounds, hsz]; decide,
    main_tlsIn (by rw [hth, Array.getElem?_setIfInBounds_ne (by decide)]; exact hi.t0), hja,
    rO, rsum r rk2, ho', ⟨r, rk2, hd, rfl, hma, hka2⟩⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem main_spec (σ : Placement) (d : Nat) :
    proto.WP 0 twoCounters QM (fun _ => .none) { mem0 σ with current := 0 } d := by
  obtain ⟨rO, Ac, hAc, r₀, hC₀, ho₀⟩ := start σ
  have hth : ({ mem0 σ with current := 0 } : Mem).threads = #[mainRec] := mem0_threads σ
  letI : Inhabited Res := ⟨rnil⟩
  unfold twoCounters
  fsym [inv_start, inv_spawn_pre, inv_spawn_one, inv_mid, ready_j1, inv_join_j1, ready_j2,
    inv_join_j2, wp_tlsPtr_in, store_tlsIn (T := BitVec 32), load_tlsIn (T := BitVec 32),
    u32At_load, wr, proto, KidRec, joinedAll_of_threads, QM]

/-! ## The results -/

/-- **`twoCounters` returns 90908 under every placement and every schedule**: each worker read 9
from its own `counter` and `main` read 8 from its own. -/
theorem twoCounters_spec (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat}
    {o : Nat → Nat} {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env dispatch fuel o twoCounters (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok 90908 := by
  obtain ⟨_, _, hv, -⟩ := proto.run_sound env (Proto.of_available henv) dispatch (fun _ => .none)
    dispatch_spec (fun _ _ _ _ _ hq => hq.2) (mem0_size σ) (main_spec σ) h
  exact hv

/-- **No run of `twoCounters` gives an error**: the concurrent increments of the three
instances do not race. -/
theorem twoCounters_safe (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat}
    {o : Nat → Nat} {e : Error} :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o twoCounters (mem0 σ)).run ≠ some (.error e) :=
  proto.run_safe env (Proto.of_available henv) dispatch (fun _ => .none) rfl dispatch_spec
    (fun _ _ _ _ hq => hq.2) (mem0_size σ) (main_spec σ)

end ThreadLocals.Counters
