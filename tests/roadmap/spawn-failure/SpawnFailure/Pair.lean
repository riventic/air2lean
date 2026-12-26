import SpawnFailure.Group

/-!
# `threadPair`: failed assignments leave ownership with the caller

`threadPair(v)` (`spawn_failure.zig`, fresh Zig 0.16.0 AIR translated with
`--spawn-policy fallible`) zeroes `left` and `right`, spawns `writeWorker(&left, v)`, then
`writeWorker(&right, v +% 1)`, joins both and returns `left +% right`. A failed first spawn
returns its error; a failed second spawn joins the first child (`errdefer`) and returns its error.

Each spawn hands its child exactly the C01 grant of the generated `Tgt.captures`
(`[.ptr out, .value]`, `FCapture.grant`). A failed assignment is a pure step of the fallible
spawn (`spawnOutcomeC`): no thread is created and no captured region moves, so `main` still owns
the refused capture and frees it itself, which strict mode only permits for a region that no
running child holds.

`main` and each child are one `fsym` walk (`main_spec`, `dispatch_spec`). What the protocol
does at a stop is a lemma about its invariant: the two fallible spawns (`wp_spawn1`,
`wp_spawn2`: `WP.spawnFallibleC` with every outcome) and the three joins (`wp_join1`,
`wp_join2`, `wp_joinBack`); the walk takes the stack blocks, stores, loads and frees between
them.

`threadPair_spec` and `threadPair_safe` hold for every schedule, every resource outcome, every
initial budget and every placement: the result is the sum or one of the declared spawn errors,
and every child is joined.

The proof is in the full-state concurrent separation logic (`docs/sep-threads.md`), as
`SpawnFailure.Group`: the threads' parts are `FOwned`, a child's part is its grant
(`FCapture.fork_grant`), and a join returns it (`FOwned.join`).
-/

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn SpawnFailure
open SpawnFailure.Group (flagA flagA_unshared KidA writeWorker_spec)

namespace SpawnFailure.Pair

/-- How a spawn of `writeWorker(x, w)` hands over its captured pointer: the `u32` at `x`. -/
def transfer (x : Ptr) (ax : Nat) (w : BitVec 32) : Ptr → FTransfer :=
  fun _ => .owned (KidA x ax w false)

theorem captures (x : Ptr) (w : BitVec 32) :
    Tgt.captures (.writeWorker (x, w)) = [.ptr x, .value] := rfl

/-- A child's starting part is exactly the grant of its captured fields. -/
theorem grant_iff {x : Ptr} {ax : Nat} {w : BitVec 32} {r : Res} :
    FCapture.grant (transfer x ax w) (Tgt.captures (.writeWorker (x, w))) r ↔
      KidA x ax w false r := by
  rw [captures]
  constructor
  · rintro ⟨h, -⟩
    exact sep_emp.mp (sep_mono_right (fun _ h => sep_emp.mp h) h)
  · intro hk
    refine ⟨sep_mono_right (fun _ h => sep_emp.mpr h) (sep_emp.mpr hk), fun c hc => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> trivial

/-- The two blocks of `threadPair`, with their block ids and addresses. -/
structure Blks where
  l : Ptr
  r : Ptr
  kl : BlockId
  kr : BlockId
  al : Nat
  ar : Nat

def Blks.Ok (B : Blks) : Prop :=
  B.l.block = some B.kl ∧ B.r.block = some B.kr ∧ B.l.off = 0 ∧ B.r.off = 0 ∧ B.al % 4 = 0 ∧
    B.ar % 4 = 0

/-- Where `main` is: before the first spawn (`pre`), after one (`one`) or two (`two`) spawns,
in the join of child 1 (`w1`) and after it (`j1`), in the join of child 2 (`w2`), or in the
errdefer join that follows a failed second spawn (`wb`). A join call consumes the handle. -/
inductive Ph where
  | pre | one | two | w1 | j1 | w2 | wb
  deriving DecidableEq

inductive Gh where
  | none
  | main (ph : Ph) (r : Res) (B : Blks)
  /-- A child: it owns `r`, the `u32` at `x` (address `ax`); `done`: it wrote `w`. -/
  | kid (r : Res) (x : Ptr) (ax : Nat) (w : BitVec 32) (done : Bool)

/-- The resource that a thread owns. -/
def Gh.res : Gh → Res
  | .main _ r _ | .kid r _ _ _ _ => r
  | .none => rnil

variable (v : BitVec 32)

/-- `main`'s part at each phase, with the plain mode (`plain`) it keeps from its start; a join
adds the child's part on the right. -/
def MainA (B : Blks) : Ph → FAssn
  | .pre => flagA B.l B.al B.kl 0 ⋆ (flagA B.r B.ar B.kr 0 ⋆ plain)
  | .one | .wb => flagA B.r B.ar B.kr 0 ⋆ plain
  | .two | .w1 => plain
  | .j1 | .w2 => plain ⋆ flagA B.l B.al B.kl v

/-- Thread `u` is child 1 (`left`, `v`) or child 2 (`right`, `v +% 1`). -/
def IsKid (B : Blks) (G : ThreadId → Gh) (u : ThreadId) (done : Option Bool) : Prop :=
  ∃ r d, (done = none ∨ done = some d) ∧
    G u = if u = 1 then .kid r B.l B.al v d else .kid r B.r B.ar (addWrap v 1) d

def KidRec (m : Mem) (u : ThreadId) (joined : Bool) (joiner : Option ThreadId) : Prop :=
  m.threads[u]? = some { spawner := 0, joined, joiner }

def Shape (B : Blks) (G : ThreadId → Gh) (m : Mem) : Ph → Prop
  | .pre => m.threads.size = 1 ∧ ∀ u, 1 ≤ u → G u = .none
  | .one => m.threads.size = 2 ∧ KidRec m 1 false none ∧ IsKid v B G 1 none ∧
      ∀ u, 2 ≤ u → G u = .none
  | .wb => m.threads.size = 2 ∧ KidRec m 1 false (some 0) ∧ IsKid v B G 1 none ∧
      ∀ u, 2 ≤ u → G u = .none
  | .two => m.threads.size = 3 ∧ KidRec m 1 false none ∧ KidRec m 2 false none ∧
      IsKid v B G 1 none ∧ IsKid v B G 2 none ∧ ∀ u, 3 ≤ u → G u = .none
  | .w1 => m.threads.size = 3 ∧ KidRec m 1 false (some 0) ∧ KidRec m 2 false none ∧
      IsKid v B G 1 none ∧ IsKid v B G 2 none ∧ ∀ u, 3 ≤ u → G u = .none
  | .j1 => m.threads.size = 3 ∧ KidRec m 1 true (some 0) ∧ KidRec m 2 false none ∧
      IsKid v B G 1 (some true) ∧ IsKid v B G 2 none ∧ ∀ u, 3 ≤ u → G u = .none
  | .w2 => m.threads.size = 3 ∧ KidRec m 1 true (some 0) ∧ KidRec m 2 false (some 0) ∧
      IsKid v B G 1 (some true) ∧ IsKid v B G 2 none ∧ ∀ u, 3 ≤ u → G u = .none

/-- The parts of the threads: a joined thread owns nothing. -/
def ownOf (G : ThreadId → Gh) (m : Mem) (u : ThreadId) : Res :=
  if joinedB m u then rnil else (G u).res

structure Inv (G : ThreadId → Gh) (m : Mem) : Prop where
  own : FOwned (ownOf G m) rnil m
  kids : ∀ u r x ax w d, G u = .kid r x ax w d → KidA x ax w d r
  main : ∃ ph r B, G 0 = .main ph r B ∧ B.Ok ∧ MainA v B ph r ∧ Shape v B G m ph
  t0 : m.threads[0]? = some { spawner := 0, joined := true }

/-- The protocol, in strict mode. A child starts with exactly the grant of its captures. -/
def proto : Proto Tgt Gh where
  inv := Inv v
  init tgt g := match tgt with
    | .writeWorker (x, w) => ∃ r ax, g = .kid r x ax w false ∧
        FCapture.grant (transfer x ax w) (Tgt.captures (.writeWorker (x, w))) r
    | .writeWorker_task .. => False
  fin g := ∃ r x ax w, g = .kid r x ax w true
  strict := true
  joins g := ∃ r B, g = .main .wb r B ∨ g = .main .w1 r B ∨ g = .main .w2 r B

instance : (proto v).ErrnoStable :=
  .of_fowned fun _ _ _ _ _ hi ho => ⟨ho _ _ hi.own, hi.kids, hi.main, hi.t0⟩

/-- The declared result contract: the sum, or a declared spawn error; every child joined. -/
def QM : Except ErrName (BitVec 32) → (ThreadId → Gh) → Mem → Nat → Prop :=
  fun r _ m _ => (r = .ok (addWrap v (addWrap v 1)) ∨ ∃ e ∈ spawnErrors, r = .error e) ∧
    allConsumed m

variable {v}

/-! ## The children -/

theorem kid_live {G : ThreadId → Gh} {m : Mem} {u : ThreadId} {r x ax w}
    (hi : Inv v G m) (hu : 0 < u) (hg : G u = .kid r x ax w false) :
    joinedB m u = false ∧ u < m.threads.size ∧ (u = 1 ∨ u = 2) := by
  obtain ⟨ph, hm, B, h0, -, -, hs⟩ := hi.main
  have hne : G u ≠ .none := fun he => by rw [hg] at he; cases he
  have jb : ∀ jn jr, KidRec m u jn jr → jn = false → joinedB m u = false := by
    intro jn jr hr hj; unfold joinedB; rw [hr]; simp [hj]
  have hdone : ∀ (k : ThreadId), IsKid v B G k (some true) → u ≠ k := by
    rintro k ⟨h', d, hd, hk⟩ rfl
    rw [hg] at hk
    rcases hd with hd | hd
    · cases hd
    · cases hd; split at hk <;> cases hk
  cases ph with
  | pre => exact absurd (hs.2 u hu) hne
  | one | wb =>
    obtain ⟨hsz, r1, -, hn⟩ := hs
    have : u = 1 := by
      by_cases h2 : 2 ≤ u
      · exact absurd (hn u h2) hne
      · unfold ThreadId at *; omega
    subst this
    exact ⟨jb _ _ r1 rfl, by rw [hsz]; decide, .inl rfl⟩
  | two | w1 =>
    obtain ⟨hsz, r1, r2, -, -, hn⟩ := hs
    by_cases h1 : u = 1
    · subst h1; exact ⟨jb _ _ r1 rfl, by rw [hsz]; decide, .inl rfl⟩
    · by_cases h2 : u = 2
      · subst h2; exact ⟨jb _ _ r2 rfl, by rw [hsz]; decide, .inr rfl⟩
      · exact absurd (hn u (by unfold ThreadId at *; omega)) hne
  | j1 | w2 =>
    obtain ⟨hsz, -, r2, k1, -, hn⟩ := hs
    have h1 := hdone 1 k1
    by_cases h2 : u = 2
    · subst h2; exact ⟨jb _ _ r2 rfl, by rw [hsz]; decide, .inr rfl⟩
    · exact absurd (hn u (by unfold ThreadId at *; omega)) hne

theorem ownOf_upd {G : ThreadId → Gh} {m m' : Mem} {u : ThreadId} {g : Gh}
    (ht : m'.threads = m.threads) (hj : joinedB m u = false) :
    ownOf (upd G u g) m' = upd (ownOf G m) u g.res := by
  funext w
  unfold ownOf joinedB at *
  rw [ht]
  by_cases hw : w = u
  · subst hw; simp only [upd_self]; rw [hj]; rfl
  · rw [upd_ne _ _ hw, upd_ne _ _ hw]

/-! The child's steps: what changes the protocol is a lemma about the invariant; the walk is
`fsym`'s (`dispatch_spec`). -/

/-- A child that is not done is live and owns its flag, with `0`. -/
theorem kid_facts {G : ThreadId → Gh} {m : Mem} {u : ThreadId} {r : Res} {x : Ptr} {ax : Nat}
    {w : BitVec 32} (hi : (proto v).inv G m) (hu : 0 < u) (hgu : G u = .kid r x ax w false) :
    u < m.threads.size ∧ ∃ b, FOwned (upd (ownOf G m) u r) rnil { m with current := u } ∧
      x.block = some b ∧ x.off = 0 ∧ ax % 4 = 0 ∧ flagA x ax b 0 r := by
  have hi : Inv v G m := hi
  obtain ⟨hj, hut, -⟩ := kid_live hi hu hgu
  obtain ⟨b, hka⟩ := hi.kids u _ _ _ _ _ hgu
  obtain ⟨⟨hxb, hx0, hax⟩, hfl⟩ := sep_lift.mp hka
  have hown : upd (ownOf G m) u r = ownOf G m := by
    rw [show r = ownOf G m u by unfold ownOf; rw [hj, hgu]; rfl, upd_same]
  exact ⟨hut, b, by rw [hown]; exact hi.own.current u, hxb, hx0, hax, hfl⟩

/-- The child's end: it owns its flag, now with its value. -/
theorem kid_done {G : ThreadId → Gh} {m m' : Mem} {u : ThreadId} {r rQ : Res} {x : Ptr}
    {ax : Nat} {w : BitVec 32} {bx : BlockId} (hi : (proto v).inv G m) (hu : 0 < u)
    (hgu : G u = .kid r x ax w false) (ho' : FOwned (upd (ownOf G m) u rQ) rnil m')
    (hxb : x.block = some bx) (hx0 : x.off = 0) (hax : ax % 4 = 0) (hq : flagA x ax bx w rQ)
    (hth : m'.threads = m.threads) :
    (proto v).inv (upd G u (.kid rQ x ax w true)) m' := by
  have hi : Inv v G m := hi
  have hj : joinedB m u = false := (kid_live hi hu hgu).1
  refine ⟨?_, fun u' h' x' ax' w' d' hw => ?_, ?_, ?_⟩
  · rw [ownOf_upd hth hj]; exact ho'
  · by_cases hwu : u' = u
    · subst hwu; rw [upd_self] at hw; cases hw
      exact ⟨bx, sep_lift.mpr ⟨⟨hxb, hx0, hax⟩, hq⟩⟩
    · rw [upd_ne _ _ hwu] at hw; exact hi.kids u' _ _ _ _ _ hw
  · obtain ⟨ph, hm, B, h0, hB, hma, hsh⟩ := hi.main
    refine ⟨ph, hm, B, by rw [upd_ne _ _ (by unfold ThreadId at *; omega)]; exact h0, hB, hma,
      ?_⟩
    have hkid : ∀ k dn, IsKid v B G k dn → k ≠ u ∨ dn = none →
        IsKid v B (upd G u (.kid rQ x ax w true)) k dn := by
      intro k dn ⟨h', d', hd', hk⟩ hw
      by_cases hku : k = u
      · subst hku
        rcases hw with hw | rfl
        · exact absurd rfl hw
        · refine ⟨rQ, true, .inl rfl, ?_⟩
          rw [upd_self]
          rw [hgu] at hk
          by_cases h1 : k = 1
          · simp only [h1, ↓reduceIte] at hk ⊢; cases hk; rfl
          · simp only [h1, ↓reduceIte] at hk ⊢; cases hk; rfl
      · exact ⟨h', d', hd', by rw [upd_ne _ _ hku]; exact hk⟩
    have hnone : ∀ k, (∀ j, k ≤ j → G j = .none) →
        ∀ j, k ≤ j → upd G u (.kid rQ x ax w true) j = .none := by
      intro k hk j hkj
      by_cases hju : j = u
      · subst hju; have := hk j hkj; rw [hgu] at this; cases this
      · rw [upd_ne _ _ hju]; exact hk j hkj
    have hrec : ∀ k jn jr, KidRec m k jn jr → KidRec m' k jn jr := by
      intro k jn jr hr; unfold KidRec; rw [hth]; exact hr
    have hdone : ∀ k, IsKid v B G k (some true) → k ≠ u := by
      rintro k ⟨h', d', hd', hk⟩ rfl
      rw [hgu] at hk
      rcases hd' with hd' | hd'
      · cases hd'
      · cases hd'; split at hk <;> cases hk
    cases ph with
    | pre => exact ⟨by rw [hth]; exact hsh.1, hnone 1 hsh.2⟩
    | one | wb =>
      obtain ⟨hsz, r1, k1, hn⟩ := hsh
      exact ⟨by rw [hth]; exact hsz, hrec _ _ _ r1, hkid 1 _ k1 (.inr rfl), hnone 2 hn⟩
    | two | w1 =>
      obtain ⟨hsz, r1, r2, k1, k2, hn⟩ := hsh
      exact ⟨by rw [hth]; exact hsz, hrec _ _ _ r1, hrec _ _ _ r2, hkid 1 _ k1 (.inr rfl),
        hkid 2 _ k2 (.inr rfl), hnone 3 hn⟩
    | j1 | w2 =>
      obtain ⟨hsz, r1, r2, k1, k2, hn⟩ := hsh
      exact ⟨by rw [hth]; exact hsz, hrec _ _ _ r1, hrec _ _ _ r2,
        hkid 1 _ k1 (.inl (hdone 1 k1)), hkid 2 _ k2 (.inr rfl), hnone 3 hn⟩
  · rw [hth]; exact hi.t0

theorem dispatch_spec (tgt : Tgt) (g : Gh) (hg : (proto v).init tgt g) (u : ThreadId)
    (G : ThreadId → Gh) (m : Mem) (d : Nat) (hu : 0 < u) (hgu : G u = g) (hi : (proto v).inv G m) :
    (proto v).WP u (dispatch tgt) ((proto v).QKid u) G { m with current := u } d := by
  cases tgt with
  | writeWorker a =>
    obtain ⟨x, w⟩ := a
    obtain ⟨r, ax, rfl, -⟩ := hg
    obtain ⟨hlt, b, ho, hxb, hx0, hax, hfl⟩ := kid_facts hi hu hgu
    unfold dispatch
    fsym [writeWorker_spec w hxb hx0 hax, kid_done hi hu hgu, Proto.QKid]
  | writeWorker_task => exact hg.elim

/-! ## `main` -/

theorem ownOf_main (m : Mem) (g : Gh) :
    ownOf (upd (fun _ => .none) 0 g) m = upd (fun _ => rnil) 0 g.res := by
  funext u
  by_cases hu : u = 0
  · subst hu; simp [ownOf, joinedB, upd]
  · simp only [ownOf, upd, hu, ↓reduceIte, Gh.res]; split <;> rfl

theorem kid_grant {x : Ptr} {ax : Nat} {b : BlockId} {r : Res} (hxb : x.block = some b)
    (hx0 : x.off = 0) (hax : ax % 4 = 0) (hf : flagA x ax b 0 r) (w : BitVec 32) :
    FCapture.grant (transfer x ax w) (Tgt.captures (.writeWorker (x, w))) r :=
  grant_iff.mpr ⟨b, sep_lift.mpr ⟨⟨hxb, hx0, hax⟩, hf⟩⟩

theorem spawnErrorAt_mem {c : Nat} (hc : c < spawnErrors.size + 1) (h0 : c ≠ 0) :
    spawnErrorAt (c - 1) ∈ spawnErrors := by
  have hlt : c - 1 < spawnErrors.size := by omega
  simpa [spawnErrorAt, Array.getElem?_eq_getElem hlt] using Array.getElem_mem hlt

/-- Every handle is consumed: each record is `main`'s or a joined child's. -/
theorem joined_of {m : Mem} (h0 : m.threads[0]? = some { spawner := 0, joined := true })
    (hk : ∀ i, 0 < i → i < m.threads.size → m.threads[i]? =
      some { spawner := 0, joined := true, joiner := some 0 }) :
    allConsumed m := by
  intro r hr
  obtain ⟨i, hil, rfl⟩ := Array.mem_iff_getElem.mp hr
  have hget : m.threads[i]? = some m.threads[i] := Array.getElem?_eq_getElem hil
  by_cases hi0 : i = 0
  · subst hi0; rw [Option.some.inj (hget.symm.trans h0)] <;> rfl
  · rw [Option.some.inj (hget.symm.trans (hk i (Nat.pos_of_ne_zero hi0) hil))] <;> rfl

/-! ### The protocol's steps at `main`

What changes the protocol at a stop of `main` is a lemma about the invariant; the walk is
`fsym`'s (`main_spec`). -/

theorem wr0 : writeBytes (Array.replicate 4 Byte.undef) 0 (Enc.encode (0 : BitVec 32)) =
    Enc.encode (0 : BitVec 32) :=
  writeBytes_all (by simp [LawfulEnc.size_encode_u32])

/-- `main` resumes after a stop at its ghost value `g`, with the invariant. -/
theorem inv_resume {G : ThreadId → Gh} {m : Mem} {g : Gh} (hi : Inv v G m) (hg : G 0 = g) :
    Inv v (upd G 0 g) { m with current := 0 } := by
  rw [← hg, upd_same]; exact ⟨hi.own.current 0, hi.kids, hi.main, hi.t0⟩

/-- `main`'s part, taken out of the parts at a stop. -/
theorem own_main {G : ThreadId → Gh} {m : Mem} {ph : Ph} {r : Res} {B : Blks} (hi : Inv v G m)
    (hg : G 0 = .main ph r B) : FOwned (upd (ownOf G m) 0 r) rnil { m with current := 0 } := by
  have h : upd (ownOf G m) 0 r = ownOf G m := by
    rw [show r = ownOf G m 0 by simp [ownOf, joinedB, hg, Gh.res], upd_same]
  rw [h]; exact hi.own.current 0

/-- **The first spawn** of `writeWorker(&left, v)`, from `main`'s start: an assignment gives
`left` to thread 1 (`one`); a failed one returns a declared error, and `main` keeps both flags. -/
theorem wp_spawn1 {σ : Type} {s : σ} {m : Mem} {n : Nat} {r : Res} {L R : Ptr} {kL kR : BlockId}
    {aL aR : Nat} {Q : Except ErrName ThreadId × σ → (ThreadId → Gh) → Mem → Nat → Prop}
    (ho : FOwned (upd (fun _ => rnil) 0 r) rnil m)
    (hth : m.threads = #[{ spawner := 0, joined := true }])
    (hLb : L.block = some kL) (hRb : R.block = some kR) (hL0 : L.off = 0) (hR0 : R.off = 0)
    (haL : aL % 4 = 0) (haR : aR % 4 = 0)
    (hA : ((up (bytesAt R aR 4 .stack (writeBytes (Array.replicate 4 Byte.undef) 0
        (Enc.encode (0 : BitVec 32)))) ⋆ bext kR 4 .stack) ⋆
      up (bytesAt L aL 4 .stack (writeBytes (Array.replicate 4 Byte.undef) 0
        (Enc.encode (0 : BitVec 32)))) ⋆ bauth kL 4 .stack Frac.one ⋆ noStack ⋆ unmetered) r)
    (hok : ∀ k G₁ m' rM, m'.current = 0 →
      (proto v).inv (upd G₁ 0 (.main .one rM ⟨L, R, kL, kR, aL, aR⟩)) m' → Q (.ok 1, s) G₁ m' k)
    (herr : ∀ e k G₁ m' (own : ThreadId → Res) rM, e ∈ spawnErrors → m'.current = 0 →
      FOwned (upd own 0 rM) rnil m' →
      (flagA L aL kL 0 ⋆ (flagA R aR kR 0 ⋆ plain)) rM → m'.threads.size = 1 → allConsumed m' →
      Q (.error e, s) G₁ m' k) :
    (proto v).WP 0 ((spawnWithPolicyC .fallible (Tgt.writeWorker (L, v)) : CM Tgt σ _).run s) Q
      (fun _ => .none) m n := by
  have e : (((up (bytesAt R aR 4 .stack (Enc.encode (0 : BitVec 32))) ⋆ bext kR 4 .stack) ⋆
      up (bytesAt L aL 4 .stack (Enc.encode (0 : BitVec 32))) ⋆ bauth kL 4 .stack Frac.one ⋆
        noStack ⋆ unmetered) : FAssn) = (flagA L aL kL 0 ⋆ (flagA R aR kR 0 ⋆ plain)) := by
    simp only [flagA, plain, bext]; ac_rfl
  rw [wr0, e] at hA
  let B : Blks := ⟨L, R, kL, kR, aL, aR⟩
  have hB : B.Ok := ⟨hLb, hRb, hL0, hR0, haL, haR⟩
  have hi₀ : Inv v (upd (fun _ => .none) 0 (.main .pre r B)) m := by
    refine ⟨by rw [ownOf_main]; exact ho, fun u _ _ _ _ _ hu => ?_,
      ⟨.pre, r, B, upd_self _ _ _, hB, hA, by rw [hth]; rfl, fun u hu => ?_⟩, by rw [hth]; rfl⟩
    · by_cases h0 : u = 0
      · subst h0; rw [upd_self] at hu; cases hu
      · rw [upd_ne _ _ h0] at hu; cases hu
    · rw [upd_ne _ _ (by unfold ThreadId at *; omega)]
  refine WP.spawnFallibleC fun k _ => ⟨.main .pre r B, hi₀, fun G₁ m₅ hg₁ hi₅ c hc _ => ?_⟩
  have hi₅' := inv_resume hi₅ hg₁
  have ho₅ := own_main hi₅ hg₁
  obtain ⟨ph, hm, B', h0, -, -, hsh⟩ := hi₅.main
  rw [hg₁] at h0; cases h0
  obtain ⟨hsz₅, hn₅⟩ := hsh
  by_cases hc0 : c = 0
  rotate_left
  · -- A failed assignment: `main` keeps both flags.
    simp only [spawnOutcomeC, if_neg hc0]
    have hth := ({ m₅ with current := 0 } : Mem).changeErrno_threads
    refine WP.callC (WP.errnoReturn (herr _ k _ _ _ _ (spawnErrorAt_mem hc hc0)
      (Mem.changeErrno_current _) ho₅.changeErrno hA (by rw [hth]; exact hsz₅)
      (joined_of (by rw [hth]; exact hi₅.t0) fun i h0 hlt => ?_)))
    exfalso; rw [hth] at hlt; change i < m₅.threads.size at hlt; omega
  -- The assignment: child 1 gets `left`.
  subst hc0
  obtain ⟨rL, rRP, hdL, rfl, hLa, hRP⟩ := hA
  simp only [spawnOutcomeC, ↓reduceIte]
  refine WP.spawnC fun k' _ => ⟨.main .pre (rsum rL rRP) B, hi₅',
    fun G₂ m₆ hg₂ hi₆ => ⟨.kid rL L aL v false, ⟨_, _, rfl, kid_grant hLb hL0 haL hLa v⟩,
      fun child m₇ hf => ?_⟩⟩
  obtain ⟨ph, hm, B', h0, -, -, hsh⟩ := hi₆.main
  rw [hg₂] at h0; cases h0
  obtain ⟨hsz₆, hn₆⟩ := hsh
  obtain ⟨rfl, hth₇⟩ := fork_threads hf
  have hown₆ : ownOf G₂ m₆ 0 = rsum rRP rL := by
    simp only [ownOf, joinedB, hg₂, Gh.res]; exact rsum_comm hdL
  have ho₇ := (FCapture.fork_grant (hi₆.own.current 0) (by rw [hsz₆]; decide) hown₆ hdL.symm
    (kid_grant hLb hL0 haL hLa v) hf).1
  rw [hsz₆] at ho₇ ⊢
  have hjb₇ : joinedB m₇ = joinedB m₆ := joinedB_fork hf
  have hjb1 : joinedB m₆ 1 = false := by
    simp [joinedB, Array.getElem?_eq_none (show m₆.threads.size ≤ 1 by omega)]
  refine hok k' _ m₇ rRP (fork_current hf) ?_
  refine ⟨?_, fun u h x ax w dn hu => ?_, ⟨.one, rRP, B, upd_self _ _ _, hB, hRP, ?_⟩, ?_⟩
  · have e : ownOf (upd (upd G₂ 1 (.kid rL L aL v false)) 0 (.main .one rRP B)) m₇ =
        upd (upd (ownOf G₂ m₆) 0 rRP) 1 rL := by
      funext u
      unfold ownOf
      rw [hjb₇]
      by_cases h0 : u = 0
      · subst h0; simp [joinedB, upd, Gh.res]
      · by_cases h1 : u = 1
        · subst h1; simp [hjb1, upd, Gh.res]
        · simp [upd, h0, h1]
    rw [e]; exact ho₇
  · by_cases h0 : u = 0
    · subst h0; rw [upd_self] at hu; cases hu
    · rw [upd_ne _ _ h0] at hu
      by_cases h1 : u = 1
      · subst h1; rw [upd_self] at hu; cases hu
        exact ⟨kL, sep_lift.mpr ⟨⟨hLb, hL0, haL⟩, hLa⟩⟩
      · rw [upd_ne _ _ h1, hn₆ u (by unfold ThreadId at *; omega)] at hu; cases hu
  · refine ⟨by rw [hth₇]; simp [hsz₆], ?_, ⟨rL, false, .inl rfl, by simp [upd, B]⟩,
      fun u hu => ?_⟩
    · unfold KidRec; rw [hth₇, Array.getElem?_push, if_pos hsz₆.symm]
    · rw [upd_ne _ _ (by unfold ThreadId at *; omega), upd_ne _ _ (by unfold ThreadId at *; omega),
        hn₆ u (by unfold ThreadId at *; omega)]
  · rw [hth₇, Array.getElem?_push, if_neg (by omega)]; exact hi₆.t0

/-- **The second spawn** of `writeWorker(&right, v +% 1)`, after the first: an assignment gives
`right` to thread 2 (`two`); a failed one returns a declared error, and `main` keeps `right`
(`one`). -/
theorem wp_spawn2 {σ : Type} {s : σ} {G : ThreadId → Gh} {m : Mem} {n : Nat} {r : Res}
    {L R : Ptr} {kL kR : BlockId} {aL aR : Nat}
    {Q : Except ErrName ThreadId × σ → (ThreadId → Gh) → Mem → Nat → Prop}
    (hi : (proto v).inv (upd G 0 (.main .one r ⟨L, R, kL, kR, aL, aR⟩)) m)
    (hok : ∀ k G₁ m' rM, m'.current = 0 →
      (proto v).inv (upd G₁ 0 (.main .two rM ⟨L, R, kL, kR, aL, aR⟩)) m' → Q (.ok 2, s) G₁ m' k)
    (herr : ∀ e k G₁ m' rM, e ∈ spawnErrors → m'.current = 0 →
      (proto v).inv (upd G₁ 0 (.main .one rM ⟨L, R, kL, kR, aL, aR⟩)) m' →
      Q (.error e, s) G₁ m' k) :
    (proto v).WP 0 ((spawnWithPolicyC .fallible (Tgt.writeWorker (R, addWrap v 1)) :
      CM Tgt σ _).run s) Q G m n := by
  let B : Blks := ⟨L, R, kL, kR, aL, aR⟩
  refine WP.spawnFallibleC fun k _ => ⟨.main .one r B, hi, fun G₃ m₈ hg₃ hi₈ c hc _ => ?_⟩
  have hi₈' := inv_resume hi₈ hg₃
  by_cases hc0 : c = 0
  rotate_left
  · simp only [spawnOutcomeC, if_neg hc0]
    have ht₈ : 0 < m₈.threads.size := (Array.getElem?_eq_some_iff.mp hi₈.t0).1
    exact WP.callC (WP.errnoReturn (herr _ k _ _ r (spawnErrorAt_mem hc hc0)
      (Mem.changeErrno_current _) (ErrnoStable.keeps 0 _ { m₈ with current := 0 } ht₈ hi₈')))
  subst hc0
  obtain ⟨ph, hm, B', h0, hB, hma, hsh⟩ := hi₈.main
  rw [hg₃] at h0; cases h0
  obtain ⟨hrb, hr0, hAr⟩ := (show B.r.block = some B.kr ∧ B.r.off = 0 ∧ B.ar % 4 = 0 from
    ⟨hB.2.1, hB.2.2.2.1, hB.2.2.2.2.2⟩)
  obtain ⟨rR, rP, hd, rfl, hRa, hP⟩ := hma
  simp only [spawnOutcomeC, ↓reduceIte]
  refine WP.spawnC fun k' _ => ⟨Gh.main .one (rsum rR rP) B, hi₈',
    fun G₄ m₉ hg₄ hi₉ => ⟨Gh.kid rR R aR (addWrap v 1) false,
      ⟨_, _, rfl, kid_grant hrb hr0 hAr hRa _⟩, fun child m₁₀ hf₂ => ?_⟩⟩
  obtain ⟨ph, hm, B', h0, -, -, hsh⟩ := hi₉.main
  rw [hg₄] at h0; cases h0
  obtain ⟨hsz₉, r1₉, k1₉, hn₉⟩ := hsh
  obtain ⟨rfl, hth₁₀⟩ := fork_threads hf₂
  have hown₉ : ownOf G₄ m₉ 0 = rsum rP rR := by
    simp only [ownOf, joinedB, hg₄, Gh.res]; exact rsum_comm hd
  have ho₁₀ := (FCapture.fork_grant (hi₉.own.current 0) (by rw [hsz₉]; decide) hown₉
    hd.symm (kid_grant hrb hr0 hAr hRa (addWrap v 1)) hf₂).1
  rw [hsz₉] at ho₁₀ ⊢
  have hjb₁₀ : joinedB m₁₀ = joinedB m₉ := joinedB_fork hf₂
  have hjb2 : joinedB m₉ 2 = false := by
    simp [joinedB, Array.getElem?_eq_none (show m₉.threads.size ≤ 2 by omega)]
  refine hok k' _ m₁₀ rP (fork_current hf₂) ?_
  refine ⟨?_, fun u h x ax w dn hu => ?_, ⟨.two, rP, B, upd_self _ _ _, hB, hP, ?_⟩, ?_⟩
  · have e : ownOf (upd (upd G₄ 2 (.kid rR R aR (addWrap v 1) false)) 0 (.main .two rP B)) m₁₀ =
        upd (upd (ownOf G₄ m₉) 0 rP) 2 rR := by
      funext u
      unfold ownOf
      rw [hjb₁₀]
      by_cases h0 : u = 0
      · subst h0; simp [joinedB, upd, Gh.res]
      · by_cases h2 : u = 2
        · subst h2; simp [hjb2, upd, Gh.res]
        · simp [upd, h0, h2]
    rw [e]; exact ho₁₀
  · by_cases h0 : u = 0
    · subst h0; rw [upd_self] at hu; cases hu
    · rw [upd_ne _ _ h0] at hu
      by_cases h2 : u = 2
      · subst h2; rw [upd_self] at hu; cases hu
        exact ⟨B.kr, sep_lift.mpr ⟨⟨hrb, hr0, hAr⟩, hRa⟩⟩
      · rw [upd_ne _ _ h2] at hu; exact hi₉.kids u _ _ _ _ _ hu
  · refine ⟨by rw [hth₁₀]; simp [hsz₉], ?_, ?_, ?_, ⟨rR, false, .inl rfl, by simp [upd, B]⟩,
      fun u hu => ?_⟩
    · unfold KidRec; rw [hth₁₀, Array.getElem?_push, if_neg (by omega)]; exact r1₉
    · unfold KidRec; rw [hth₁₀, Array.getElem?_push, if_pos hsz₉.symm]
    · obtain ⟨h', d', hd', hk⟩ := k1₉
      exact ⟨h', d', hd', by rw [upd_ne _ _ (by decide), upd_ne _ _ (by decide)]; exact hk⟩
    · rw [upd_ne _ _ (by unfold ThreadId at *; omega), upd_ne _ _ (by unfold ThreadId at *; omega),
        hn₉ u (by unfold ThreadId at *; omega)]
  · rw [hth₁₀, Array.getElem?_push, if_neg (by omega)]; exact hi₉.t0

/-- The join of a child `u` that is done and owns its flag `x` with `w`: what `main` regains
(`FOwned.join`, no read share). -/
theorem join_part {G : ThreadId → Gh} {m m' : Mem} {u : ThreadId} {rk : Res} {x : Ptr}
    {ax : Nat} {w : BitVec 32} (hi : Inv v G m) (hu : 0 < u) (hut : u < m.threads.size)
    (hrec : KidRec m u false (some 0)) (hf : G u = .kid rk x ax w true)
    (hj : ((Thread.join u).run { m with current := 0 }).run = some (.ok ((), m'))) :
    ∃ b, FOwned (upd (upd (ownOf G m) u rnil) 0 (rsum (ownOf G m 0) rk)) rnil m' ∧
      FHeap.Disjoint (ownOf G m 0).heap rk.heap ∧ x.block = some b ∧ flagA x ax b w rk := by
  obtain ⟨bo, hka⟩ := hi.kids u _ _ _ _ _ hf
  obtain ⟨⟨hbo, -, -⟩, hka⟩ := sep_lift.mp hka
  simp only [↓reduceIte] at hka
  have e1 : ownOf G m u = rk := by
    have r : m.threads[u]? = some { spawner := 0, joined := false, joiner := some 0 } := hrec
    simp [ownOf, joinedB, r, hf, Gh.res]
  have h0 : 0 < m.threads.size := Nat.lt_of_le_of_lt (Nat.zero_le _) hut
  have ho := FOwned.join (hi.own.current 0) h0 (Nat.pos_iff_ne_zero.mp hu) hj
    (.none fun l => .inr (by rw [e1]; exact flagA_unshared _ _ _ _ rk hka l))
  have hd : FHeap.Disjoint (ownOf G m 0).heap rk.heap := by
    have := hi.own.disj (u := 0) (v := u) h0 hut (Nat.pos_iff_ne_zero.mp hu).symm
    rwa [e1] at this
  rw [e1] at ho
  exact ⟨bo, ho, hd, hbo, hka⟩

/-- **`main`'s join call** of child `u`: it consumes the handle and waits. -/
theorem inv_call {G : ThreadId → Gh} {m : Mem} {r : Res} {B : Blks} {u : ThreadId} {ph ph' : Ph}
    (hi : (proto v).inv (upd G 0 (.main ph r B)) m) (hc : m.current = 0)
    (h : (ph = .two ∧ u = 1 ∧ ph' = .w1) ∨ (ph = .j1 ∧ u = 2 ∧ ph' = .w2) ∨
      (ph = .one ∧ u = 1 ∧ ph' = .wb)) :
    m.threads[u]? = some { spawner := 0, joined := false } ∧ u ≠ m.current ∧
      (proto v).inv (upd G 0 (.main ph' r B)) (m.claimed u { spawner := 0, joined := false }) := by
  have hi : Inv v (upd G 0 (.main ph r B)) m := hi
  obtain ⟨ph₀, hm, B', h0, hB, hma, hsh⟩ := hi.main
  rw [upd_self] at h0; cases h0
  have hr : m.threads[u]? = some { spawner := 0, joined := false } := by
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact hsh.2.1
    · exact hsh.2.2.1
    · exact hsh.2.1
  have hu : u ≠ 0 := by rcases h with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> decide
  have hrc : KidRec (m.claimed u { spawner := 0, joined := false }) u false (some 0) :=
    (claimed_rec hr).trans (by rw [hc])
  have hk : ∀ {k dn}, k ≠ 0 → IsKid v B (upd G 0 (.main ph r B)) k dn →
      IsKid v B (upd G 0 (.main ph' r B)) k dn := by
    rintro k dn h0 ⟨h', d', hd', hk⟩
    exact ⟨h', d', hd', by rw [upd_ne _ _ h0] at hk ⊢; exact hk⟩
  have hn : ∀ {k : ThreadId}, 0 < k → (∀ j, k ≤ j → upd G 0 (.main ph r B) j = .none) →
      ∀ j, k ≤ j → upd G 0 (.main ph' r B) j = .none := by
    intro k hk hn j hj
    have := hn j hj
    rw [upd_ne _ _ (by unfold ThreadId at *; omega)] at this ⊢; exact this
  refine ⟨hr, by rwa [hc], ?_, fun w h₀ x ax w₀ d hw => ?_, ⟨ph', r, B, upd_self _ _ _, hB, ?_, ?_⟩,
    (claimed_ne (Ne.symm hu)).trans hi.t0⟩
  · have e : ownOf (upd G 0 (.main ph' r B)) (m.claimed u { spawner := 0, joined := false }) =
        ownOf (upd G 0 (.main ph r B)) m := by
      funext w; unfold ownOf; rw [joinedB_claimed hr]
      by_cases h0 : w = 0
      · subst h0; simp only [upd_self, Gh.res]
      · rw [upd_ne _ _ h0, upd_ne _ _ h0]
    rw [e]; exact hi.own.setThread _ _
  · by_cases h0 : w = 0
    · subst h0; rw [upd_self] at hw; cases hw
    · exact hi.kids w h₀ x ax w₀ d (by rw [upd_ne _ _ h0] at hw ⊢; exact hw)
  · rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> exact hma
  · rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · obtain ⟨hsz, -, r2, k1, k2, hn'⟩ := hsh
      exact ⟨claimed_size.trans hsz, hrc, (claimed_ne (by decide)).trans r2, hk (by decide) k1,
        hk (by decide) k2, hn (by decide) hn'⟩
    · obtain ⟨hsz, r1, -, k1, k2, hn'⟩ := hsh
      exact ⟨claimed_size.trans hsz, (claimed_ne (by decide)).trans r1, hrc, hk (by decide) k1,
        hk (by decide) k2, hn (by decide) hn'⟩
    · obtain ⟨hsz, -, k1, hn'⟩ := hsh
      exact ⟨claimed_size.trans hsz, hrc, hk (by decide) k1, hn (by decide) hn'⟩

/-- **The join of child 1 after both spawns** (`two` to `j1`): `main` regains `left`, with
`v`. -/
theorem wp_join1 {σ : Type} {s : σ} {G : ThreadId → Gh} {m : Mem} {n : Nat} {r : Res}
    {B : Blks} {Q : Unit × σ → (ThreadId → Gh) → Mem → Nat → Prop}
    (hi : (proto v).inv (upd G 0 (.main .two r B)) m) (hcur : m.current = 0)
    (hok : ∀ k G₁ m' rM, m'.current = 0 → (proto v).inv (upd G₁ 0 (.main .j1 rM B)) m' → Q ((), s) G₁ m' k) :
    (proto v).WP 0 ((joinC 1 : CM Tgt σ Unit).run s) Q G m n := by
  obtain ⟨hr, hne, hic⟩ := inv_call hi hcur (.inl ⟨rfl, rfl, rfl⟩)
  refine WP.joinC hr (handleOpen_own hr hcur.symm rfl) hne fun k _ => ⟨Gh.main .w1 r B, hic, fun G₅ m₁₁ hg₅ hi₁₁ => ?_⟩
  obtain ⟨ph, hm, B', h0, hB, hma, hsh⟩ := hi₁₁.main
  rw [hg₅] at h0; cases h0
  obtain ⟨hsz₁₁, r1₁₁, r2₁₁, k1₁₁, k2₁₁, hn₁₁⟩ := hsh
  refine ⟨fun _ => ⟨by exact Nat.zero_lt_succ _, by rw [hsz₁₁]; decide, ⟨_, B, .inr (.inl rfl)⟩,
    joinValid_main hi₁₁.t0 rfl r1₁₁⟩, fun hfin m₁₂ hj => ?_⟩
  obtain ⟨hk1, x', ax', w', hf1⟩ := hfin
  obtain ⟨h', d', -, hk1'⟩ := k1₁₁
  simp only [↓reduceIte] at hk1'
  rw [hf1] at hk1'; cases hk1'
  obtain ⟨bo, ho₁₂, hd, hbo, hka1⟩ := join_part hi₁₁ (by decide) (by rw [hsz₁₁]; decide) r1₁₁ hf1 hj
  rw [hB.1] at hbo; cases hbo
  obtain ⟨hc₁₂, hth₁₂⟩ := join_threads r1₁₁ hj
  have e0 : ownOf G₅ m₁₁ 0 = r := by simp [ownOf, joinedB, hg₅, Gh.res]
  rw [e0] at ho₁₂ hd
  have hjb₁₂ : ∀ u, joinedB m₁₂ u = if u = 1 then true else joinedB m₁₁ u := by
    intro u
    unfold joinedB
    rw [hth₁₂]
    by_cases h1 : u = 1
    · subst h1
      rw [Array.getElem?_setIfInBounds_self_of_lt (by rw [hsz₁₁]; decide)]; rfl
    · rw [Array.getElem?_setIfInBounds_ne (Ne.symm h1)]; simp [h1]
  refine hok k _ m₁₂ (rsum r hk1) hc₁₂ ⟨?_, fun u h x ax w dn hu => ?_,
    ⟨.j1, rsum r hk1, B, upd_self _ _ _, hB, ⟨r, hk1, hd, rfl, hma, hka1⟩, ?_⟩, ?_⟩
  · have e : ownOf (upd G₅ 0 (.main .j1 (rsum r hk1) B)) m₁₂ =
        upd (upd (ownOf G₅ m₁₁) 1 rnil) 0 (rsum r hk1) := by
      funext u
      unfold ownOf
      rw [hjb₁₂]
      by_cases h0 : u = 0
      · subst h0; simp [joinedB, upd, Gh.res]
      · by_cases h1 : u = 1
        · subst h1; simp [upd]
        · simp [upd, h0, h1]
    rw [e]; exact ho₁₂
  · by_cases h0 : u = 0
    · subst h0; rw [upd_self] at hu; cases hu
    · rw [upd_ne _ _ h0] at hu; exact hi₁₁.kids u _ _ _ _ _ hu
  · refine ⟨by rw [hth₁₂, Array.size_setIfInBounds, hsz₁₁], ?_, ?_,
      ⟨hk1, true, .inr rfl, by rw [upd_ne _ _ (by decide)]; exact hf1⟩, ?_, fun u hu => ?_⟩
    · unfold KidRec; rw [hth₁₂, Array.getElem?_setIfInBounds_self_of_lt (by rw [hsz₁₁]; decide)]
    · unfold KidRec; rw [hth₁₂, Array.getElem?_setIfInBounds_ne (by decide)]; exact r2₁₁
    · obtain ⟨h'', d'', hd'', hk⟩ := k2₁₁
      exact ⟨h'', d'', hd'', by rw [upd_ne _ _ (by decide)]; exact hk⟩
    · rw [upd_ne _ _ (by unfold ThreadId at *; omega), hn₁₁ u hu]
  · rw [hth₁₂, Array.getElem?_setIfInBounds_ne (by decide)]; exact hi₁₁.t0

/-- **The join of child 2** (`j1` to the end): `main` owns both flags, with `v` and `v +% 1`, and
every child is joined. -/
theorem wp_join2 {σ : Type} {s : σ} {G : ThreadId → Gh} {m : Mem} {n : Nat} {r : Res}
    {L R : Ptr} {kL kR : BlockId} {aL aR : Nat} {Q : Unit × σ → (ThreadId → Gh) → Mem → Nat → Prop}
    (hi : (proto v).inv (upd G 0 (.main .j1 r ⟨L, R, kL, kR, aL, aR⟩)) m) (hcur : m.current = 0)
    (hok : ∀ k G₁ m' (own : ThreadId → Res) rM, m'.current = 0 → FOwned (upd own 0 rM) rnil m' →
      ((plain ⋆ flagA L aL kL v) ⋆ flagA R aR kR (addWrap v 1)) rM → m'.threads.size = 3 →
      allConsumed m' → Q ((), s) G₁ m' k) :
    (proto v).WP 0 ((joinC 2 : CM Tgt σ Unit).run s) Q G m n := by
  let B : Blks := ⟨L, R, kL, kR, aL, aR⟩
  obtain ⟨hr, hne, hic⟩ := inv_call (B := B) hi hcur (.inr (.inl ⟨rfl, rfl, rfl⟩))
  refine WP.joinC hr (handleOpen_own hr hcur.symm rfl) hne fun k _ => ⟨Gh.main .w2 r B, hic, fun G₆ m₁₃ hg₆ hi₁₃ => ?_⟩
  obtain ⟨ph, hm, B', h0, hB, hma₁₃, hsh⟩ := hi₁₃.main
  rw [hg₆] at h0; cases h0
  obtain ⟨hsz₁₃, r1₁₃, r2₁₃, k1₁₃, k2₁₃, hn₁₃⟩ := hsh
  refine ⟨fun _ => ⟨by exact Nat.zero_lt_succ _, by rw [hsz₁₃]; decide, ⟨_, B, .inr (.inr rfl)⟩,
    joinValid_main hi₁₃.t0 rfl r2₁₃⟩, fun hfin m₁₄ hj₂ => ?_⟩
  obtain ⟨hk2, x'', ax'', w'', hf2⟩ := hfin
  obtain ⟨h'', d'', -, hk2'⟩ := k2₁₃
  simp only [show (2 : Nat) ≠ 1 by decide, ↓reduceIte] at hk2'
  rw [hf2] at hk2'; cases hk2'
  obtain ⟨bo, ho₁₄, hd, hbo, hka2⟩ := join_part hi₁₃ (by decide) (by rw [hsz₁₃]; decide) r2₁₃ hf2
    hj₂
  rw [hB.2.1] at hbo; cases hbo
  obtain ⟨hc₁₄, hth₁₄⟩ := join_threads r2₁₃ hj₂
  have e0 : ownOf G₆ m₁₃ 0 = r := by simp [ownOf, joinedB, hg₆, Gh.res]
  rw [e0] at ho₁₄ hd
  have hsz₁₄ : m₁₄.threads.size = 3 := by rw [hth₁₄, Array.size_setIfInBounds, hsz₁₃]
  refine hok k _ m₁₄ _ _ hc₁₄ ho₁₄ ⟨r, hk2, hd, rfl, hma₁₃, hka2⟩ hsz₁₄ ?_
  refine joined_of ?_ fun i hi0 hlt => ?_
  · rw [hth₁₄, Array.getElem?_setIfInBounds_ne (by decide)]; exact hi₁₃.t0
  · rw [hsz₁₄] at hlt
    rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
    · rw [hth₁₄, Array.getElem?_setIfInBounds_ne (by decide)]; exact r1₁₃
    · rw [hth₁₄, Array.getElem?_setIfInBounds_self_of_lt (by rw [hsz₁₃]; decide)]

/-- **The errdefer join of child 1** after a failed second spawn (`one`): `main` regains `left`,
with `v`, and keeps `right`; every child is joined. -/
theorem wp_joinBack {σ : Type} {s : σ} {G : ThreadId → Gh} {m : Mem} {n : Nat} {r : Res}
    {L R : Ptr} {kL kR : BlockId} {aL aR : Nat} {Q : Unit × σ → (ThreadId → Gh) → Mem → Nat → Prop}
    (hi : (proto v).inv (upd G 0 (.main .one r ⟨L, R, kL, kR, aL, aR⟩)) m) (hcur : m.current = 0)
    (hok : ∀ k G₁ m' (own : ThreadId → Res) rM, m'.current = 0 → FOwned (upd own 0 rM) rnil m' →
      ((flagA R aR kR 0 ⋆ plain) ⋆ flagA L aL kL v) rM → m'.threads.size = 2 →
      allConsumed m' → Q ((), s) G₁ m' k) :
    (proto v).WP 0 ((joinC 1 : CM Tgt σ Unit).run s) Q G m n := by
  let B : Blks := ⟨L, R, kL, kR, aL, aR⟩
  obtain ⟨hr, hne, hic⟩ := inv_call (B := B) hi hcur (.inr (.inr ⟨rfl, rfl, rfl⟩))
  refine WP.joinC hr (handleOpen_own hr hcur.symm rfl) hne fun k _ => ⟨Gh.main .wb r B, hic, fun G₄ m₉ hg₄ hi₉ => ?_⟩
  obtain ⟨ph, hm, B', h0, hB, hma, hsh⟩ := hi₉.main
  rw [hg₄] at h0; cases h0
  obtain ⟨hsz₉, r1₉, k1₉, hn₉⟩ := hsh
  refine ⟨fun _ => ⟨by exact Nat.zero_lt_succ _, by rw [hsz₉]; decide, ⟨_, B, .inl rfl⟩,
    joinValid_main hi₉.t0 rfl r1₉⟩, fun hfin m₁₀ hj => ?_⟩
  obtain ⟨hk1, x', ax', w', hf1⟩ := hfin
  obtain ⟨h', d', -, hk1'⟩ := k1₉
  simp only [↓reduceIte] at hk1'
  rw [hf1] at hk1'; cases hk1'
  obtain ⟨bo, ho₁₀, hd, hbo, hka1⟩ := join_part hi₉ (by decide) (by rw [hsz₉]; decide) r1₉ hf1 hj
  rw [hB.1] at hbo; cases hbo
  obtain ⟨hc₁₀, hth₁₀⟩ := join_threads r1₉ hj
  have e0 : ownOf G₄ m₉ 0 = r := by simp [ownOf, joinedB, hg₄, Gh.res]
  rw [e0] at ho₁₀ hd
  have hsz₁₀ : m₁₀.threads.size = 2 := by rw [hth₁₀, Array.size_setIfInBounds, hsz₉]
  refine hok k _ m₁₀ _ _ hc₁₀ ho₁₀ ⟨r, hk1, hd, rfl, hma, hka1⟩ hsz₁₀ ?_
  refine joined_of ?_ fun i hi0 hlt => ?_
  · rw [hth₁₀, Array.getElem?_setIfInBounds_ne (by decide)]; exact hi₉.t0
  · rw [hsz₁₀] at hlt
    have : i = 1 := by omega
    subst this
    rw [hth₁₀, Array.getElem?_setIfInBounds_self_of_lt (by rw [hsz₉]; decide)]

/-- **`threadPair` meets its contract from any initial budget**, for every resource outcome of
both spawns. -/
theorem main_spec (σ : Placement) (lim : Option Nat) (d : Nat) :
    (proto v).WP 0 (threadPair v) (QM v) (fun _ => .none)
      { ({ mem0 σ with spawnLimit := lim } : Mem) with current := 0 } d := by
  unfold threadPair
  obtain ⟨ho, hpl, hth, hat, hq, hb, hgr⟩ := Group.start_facts σ lim
  fsym [Group.flagA_load, wp_spawn1, wp_spawn2, wp_join1, wp_join2, wp_joinBack, allConsumed_of_threads]

/-! ## The results -/

/-- **`threadPair v` meets its declared contract under every schedule, every resource outcome,
every initial budget and every placement**: it returns `v +% (v +% 1)` or a declared spawn
error, and every child is joined. -/
theorem threadPair_spec (env : Env) (henv : env.spawn = .available) {σ : Placement} {lim : Option Nat} {fuel : Nat} {o : Nat → Nat}
    {r : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env dispatch fuel o (threadPair v) { mem0 σ with spawnLimit := lim }).run =
      some (.ok (r, m))) :
    (r = .ok (addWrap v (addWrap v 1)) ∨ ∃ e ∈ spawnErrors, r = .error e) ∧ allConsumed m := by
  obtain ⟨_, _, hq⟩ := (proto v).run_sound env (Proto.of_available henv) dispatch (fun _ => .none) dispatch_spec
    (fun _ _ _ _ _ hq => hq.2) rfl (main_spec σ lim) h
  exact hq

/-- **No run of `threadPair v` gives an error**: a refused capture is freed by `main` with no
race, the errdefer join is valid, and no child outlives the stack it captured. -/
theorem threadPair_safe (env : Env) (henv : env.spawn = .available) {σ : Placement} {lim : Option Nat} {fuel : Nat} {o : Nat → Nat} {e : Error} :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o (threadPair v) { mem0 σ with spawnLimit := lim }).run ≠
      some (.error e) :=
  (proto v).run_safe env (Proto.of_available henv) dispatch (fun _ => .none) rfl dispatch_spec (fun _ _ _ _ hq => hq.2) rfl
    (main_spec σ lim)

end SpawnFailure.Pair
