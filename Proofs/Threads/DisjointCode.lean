import ZigLean
import ZigLean.Simp
import ZigLean.Conc.RunResult
import ZigLean.Conc.Base.Lock
import ZigLean.Sep.Thread.ThreadOwned
import ZigLean.Sep.Thread.ThreadFacts
import ZigLean.Sep.Mem.Local
import ZigLean.Sep.Core.Init
import ZigLean.Sep.Core.Witness
import ZigLean.Sep.Fsym.AutoAll

/-!
# `disjoint` over all schedules, once for every translation

`disjoint a b` makes two flags `x`, `y` and two contexts `c1 = {&x, a}`, `c2 = {&y, b}`, spawns
`writeFlag(&c1)` and `writeFlag(&c2)`, joins both and returns `x +% y`. It is `race` with two
flags in place of one. The result is `a + b` (wrapping) under every schedule, and no schedule
gives an error: the two threads write disjoint bytes, so no race.

This module states the proof once, for every translation of `examples/threads`: it imports none.
A translation's own module (`Proofs/Threads/Disjoint.lean` for the public one,
`Proofs/Threads/DisjointCases.lean` for each other golden case) supplies its names: the spawn
targets' protocol entry (`protoOf`'s `init`), `writeFlag`'s equation with its normal form
(`writeFlagOf`), the dispatch of a `writeFlag` target to `dispatch_writeFlag`, and the `fsym`
walk of its `disjoint` with this module's rules.

The proof is in the full-state concurrent separation logic (`docs/sep-threads.md`): each thread
owns whole blocks (their bytes and full extents, `blk`), and the blocks move at the spawns and the
joins.

- **`writeFlag`** is a thread triple (`FTTriple`) over the two blocks that the thread owns
  (`writeFlag_spec`, over its normal form `writeFlagOf`): its context and its flag.
- **Ghost values** (`Gh`). `main` has its phase, the resource it owns and the four blocks
  (`Blks`); a kid has the resource it owns, its context, its flag, its value and whether it is
  done.
- **Invariant** (`Inv`). The threads' resources are the parts of `FOwned` (a joined thread owns
  nothing); a kid's part holds its context and its flag (the value when done); `main`'s part is
  the one of its phase; the threads are those of the phase.
- **`main`**: before the first spawn it owns all four blocks; it gives `{c1, x}` to kid 1 and
  `{c2, y}` to kid 2 (`FOwned.fork`); at each join it takes the kid's blocks back
  (`FOwned.join`), with the flag written.
-/

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn

namespace Threads.Disjoint

/-! ## Assertions -/

/-- A stack block of the thread: its bytes and its full extent. -/
abbrev blk (p : Ptr) (A S : Nat) (bs : Array Byte) (b : BlockId) : FAssn :=
  up (bytesAt p A S .stack bs) ⋆ bext b S .stack

theorem sep_lcomm {P Q R : FAssn} {r : Res} (h : (P ⋆ (Q ⋆ R)) r) : (Q ⋆ (P ⋆ R)) r :=
  sep_assoc (sep_mono_left (fun _ h => sep_comm h) (sep_assoc' h))

/-! ## `writeFlag` -/

/-- `writeFlag(c)` in normal form: the load of the flag pointer `x` from the context `c`, the load
of the value at `c + 8`, and its store to `x`. A translation's `writeFlag` equals it
(`writeFlag_eq` of each translation's module). -/
def writeFlagOf (c : Ptr) : MemM Unit :=
  Zig.load Ptr 8 c >>= fun xp => ptrProject c (·.add 8) >>= fun q =>
    Zig.load (BitVec 32) 4 q >>= fun v => Zig.store (α := BitVec 32) 4 xp v

/-- `writeFlag(c)` reads the flag `x` and the value `v` of its context `c` and writes `v` to the
flag. -/
theorem writeFlag_spec {c x : Ptr} {bc bx : BlockId} {Ac Ax : Nat} {cb xb : Array Byte}
    {v : BitVec 32} (hcb : c.block = some bc) (hxb : x.block = some bx)
    (hc0 : c.off = 0) (hAc : Ac % 8 = 0) (hx0 : x.off = 0) (hAx : Ax % 4 = 0)
    (hcs : cb.size = 16) (hxs : xb.size = 4)
    (hcx : Enc.decode (cb.extract 0 8) = pure x) (hcv : Enc.decode (cb.extract 8 12) = pure v) :
    FTTriple (blk c Ac 16 cb bc ⋆ blk x Ax 4 xb bx) (writeFlagOf c)
      (fun _ => blk c Ac 16 cb bc ⋆ blk x Ax 4 (Enc.encode v) bx) := by
  have hwrite : writeBytes xb 0 (Enc.encode v) = Enc.encode v :=
    writeBytes_all (by rw [hxs, LawfulEnc.size_encode]; rfl)
  unfold writeFlagOf
  fsym [FTotalTriple.loadBlock (T := Ptr) (A := Ac) (S := 16) (K := .stack) (al := 8) hcb
      (by decide) (by rw [hcs]; decide) hcx (by simp [hc0, hAc]),
    FTotalTriple.load_bytesAt (q := c) (k := 8) (al := 4) (A := Ac) (S := 16) (K := .stack)
      (bs := cb) (T := BitVec 32) (by decide) (by rw [hcs]; decide) (by simp [hc0]; omega) hcv,
    FTTriple.ptrProjectAt, hwrite]

/-! ## Blocks and resources -/

/-- The bytes of a `RaceCtx` with the flag `f` and the value `v` (the padding is undefined). -/
def ctxBytes (f : Ptr) (v : BitVec 32) : Array Byte :=
  writeBytes (writeBytes (Array.replicate 16 .undef) 0 (Enc.encode f)) 8 (Enc.encode v)

theorem enc_ptr (f : Ptr) : (Enc.encode f).size = 8 := LawfulEnc.size_encode f


theorem ctxBytes_one (f : Ptr) :
    (writeBytes (Array.replicate 16 .undef) 0 (Enc.encode f)).size = 16 := by
  rw [writeBytes_size _ _ _ (by simp [enc_ptr])]; simp

@[fsym_arith] theorem ctxBytes_size (f : Ptr) (v : BitVec 32) : (ctxBytes f v).size = 16 := by
  unfold ctxBytes
  rw [writeBytes_size _ _ _ (by rw [ctxBytes_one, LawfulEnc.size_encode_u32]; decide), ctxBytes_one]

theorem ctxBytes_flag (f : Ptr) (v : BitVec 32) :
    Enc.decode ((ctxBytes f v).extract 0 8) = pure f := by
  unfold ctxBytes
  rw [show (8 : Nat) = 0 + 8 from rfl, extract_writeBytes_disjoint _ _ _ _ _
      (by rw [ctxBytes_one, LawfulEnc.size_encode_u32]; decide) (by rw [ctxBytes_one]; decide) (.inr (Nat.le_refl _)),
    extract_writeBytes_in _ _ _ _ _ (by simp [enc_ptr]) (Nat.le_refl _) (by simp [enc_ptr])]
  simp only [Nat.sub_zero, Nat.zero_add]
  rw [show (8 : Nat) = (Enc.encode f).size from (enc_ptr f).symm, Array.extract_size]
  exact LawfulEnc.decode_encode f

theorem ctxBytes_val (f : Ptr) (v : BitVec 32) :
    Enc.decode ((ctxBytes f v).extract 8 12) = pure v := by
  unfold ctxBytes
  rw [show (12 : Nat) = 8 + 4 from rfl, extract_writeBytes_in _ _ _ _ _
    (by rw [ctxBytes_one, LawfulEnc.size_encode_u32]; decide) (Nat.le_refl _) (by rw [LawfulEnc.size_encode_u32]; exact Nat.le_refl _)]
  simp only [Nat.sub_self, Nat.zero_add]
  rw [show (4 : Nat) = (Enc.encode v).size from (LawfulEnc.size_encode_u32 v).symm, Array.extract_size]
  exact LawfulEnc.decode_encode v

/-- A context at `c` (block `bc`, address `A`) with the flag `f` and the value `v`. -/
abbrev ctxF (c : Ptr) (bc : BlockId) (A : Nat) (f : Ptr) (v : BitVec 32) : FAssn :=
  blk c A 16 (ctxBytes f v) bc

/-- A flag at `x` (block `bx`, address `A`) that holds `w`. -/
abbrev flagF (x : Ptr) (bx : BlockId) (A : Nat) (w : BitVec 32) : FAssn :=
  blk x A 4 (Enc.encode w) bx

/-- The four blocks of `disjoint`, with their block ids and addresses. -/
structure Blks where
  x : Ptr
  y : Ptr
  c1 : Ptr
  c2 : Ptr
  kx : BlockId
  ky : BlockId
  k1 : BlockId
  k2 : BlockId
  ax : Nat
  ay : Nat
  a1 : Nat
  a2 : Nat

/-- Each block is its pointer's, starting at offset 0, at an aligned address. -/
def Blks.Ok (B : Blks) : Prop :=
  B.x.block = some B.kx ∧ B.y.block = some B.ky ∧ B.c1.block = some B.k1 ∧
    B.c2.block = some B.k2 ∧
  B.x.off = 0 ∧ B.y.off = 0 ∧ B.c1.off = 0 ∧ B.c2.off = 0 ∧ B.ax % 4 = 0 ∧ B.ay % 4 = 0 ∧
    B.a1 % 8 = 0 ∧ B.a2 % 8 = 0

/-! ## Protocol -/

/-- Where `main` is: at its first spawn, at its second spawn, before the join of kid 1, waiting for
kid 1, before the join of kid 2, waiting for kid 2. -/
inductive Ph where
  | pre | one | j1 | w1 | j2 | w2
  deriving DecidableEq

/-- A thread's ghost value. -/
inductive Gh where
  | none
  /-- `main` at the phase `ph`: it owns `r`. -/
  | main (ph : Ph) (r : Res) (B : Blks)
  /-- A kid: it owns `r`, its context `c` (address `ac`) holds its flag `x` (address `ax`) and
  its value `v`; `done`: it wrote `v`. -/
  | kid (r : Res) (c : Ptr) (ac : Nat) (x : Ptr) (ax : Nat) (v : BitVec 32) (done : Bool)

/-- The resource that a thread owns. -/
def Gh.res : Gh → Res
  | .main _ r _ | .kid r _ _ _ _ _ _ => r
  | .none => rnil

/-- A kid's part: its context and its flag, with `v` when it is done. -/
def KidA (c : Ptr) (ac : Nat) (x : Ptr) (ax : Nat) (v : BitVec 32) (done : Bool) : FAssn :=
  FAssn.ex fun bc : BlockId => FAssn.ex fun bx : BlockId =>
    ⟪c.block = some bc ∧ x.block = some bx ∧ c.off = 0 ∧ ac % 8 = 0 ∧ x.off = 0 ∧ ax % 4 = 0⟫ ⋆
      (ctxF c bc ac x v ⋆ flagF x bx ax (if done then v else 0))

variable (a b : BitVec 32)

/-- `main`'s part at each phase. -/
def MainA (B : Blks) : Ph → FAssn
  | .pre => flagF B.x B.kx B.ax 0 ⋆ (flagF B.y B.ky B.ay 0 ⋆
      (ctxF B.c1 B.k1 B.a1 B.x a ⋆ ctxF B.c2 B.k2 B.a2 B.y b))
  | .one => flagF B.y B.ky B.ay 0 ⋆ ctxF B.c2 B.k2 B.a2 B.y b
  | .j1 | .w1 => emp
  | .j2 | .w2 => ctxF B.c1 B.k1 B.a1 B.x a ⋆ flagF B.x B.kx B.ax a

/-- Thread `u` is kid 1 (`i = 1`) or kid 2 of the blocks `B`. -/
def IsKid (B : Blks) (G : ThreadId → Gh) (u : ThreadId) (done : Option Bool) : Prop :=
  ∃ r d, (done = none ∨ done = some d) ∧
    G u = if u = 1 then .kid r B.c1 B.a1 B.x B.ax a d else .kid r B.c2 B.a2 B.y B.ay b d

/-- The thread record of kid `u`: `main`'s join call consumes its handle (`joiner`). -/
def KidRec (m : Mem) (u : ThreadId) (joined : Bool) (joiner : Option ThreadId) : Prop :=
  m.threads[u]? = some { spawner := 0, joined, joiner }

/-- Both kids are spawned: `jn` says whether kid 1 was joined, `o1` and `o2` who consumed the
handles. -/
def Both (B : Blks) (G : ThreadId → Gh) (m : Mem) (jn : Bool) (o1 o2 : Option ThreadId) : Prop :=
  m.threads.size = 3 ∧ KidRec m 1 jn o1 ∧ KidRec m 2 false o2 ∧
    IsKid a b B G 1 (if jn then some true else none) ∧ IsKid a b B G 2 none ∧
    ∀ u, 3 ≤ u → G u = .none

/-- The threads at each phase of `main`. -/
def Shape (B : Blks) (G : ThreadId → Gh) (m : Mem) : Ph → Prop
  | .pre => m.threads.size = 1 ∧ ∀ u, 1 ≤ u → G u = .none
  | .one => m.threads.size = 2 ∧ KidRec m 1 false none ∧ IsKid a b B G 1 none ∧
      ∀ u, 2 ≤ u → G u = .none
  | .j1 => Both a b B G m false none none
  | .w1 => Both a b B G m false (some 0) none
  | .j2 => Both a b B G m true (some 0) none
  | .w2 => Both a b B G m true (some 0) (some 0)

/-- The parts of the threads: a joined thread owns nothing. -/
def ownOf (G : ThreadId → Gh) (m : Mem) (u : ThreadId) : Res :=
  if joinedB m u then rnil else (G u).res

/-- The invariant (module doc). -/
structure Inv (G : ThreadId → Gh) (m : Mem) : Prop where
  own : ∃ rO, FOwned (ownOf G m) rO m
  kids : ∀ u r c ac x ax v d, G u = .kid r c ac x ax v d → KidA c ac x ax v d r
  main : ∃ ph r B, G 0 = .main ph r B ∧ B.Ok ∧ MainA a b B ph r ∧ Shape a b B G m ph
  t0 : m.threads[0]? = some { spawner := 0, joined := true }

/-- The protocol, in strict mode, for a translation's spawn targets `Tgt`: `init tgt g` holds when
`tgt` is a `writeFlag` target and `g` the start of its kid (a translation's `kidInit`). -/
def protoOf {Tgt : Type} (init : Tgt → Gh → Prop) : Proto Tgt Gh where
  inv := Inv a b
  init := init
  fin g := ∃ r c ac x ax v, g = .kid r c ac x ax v true
  strict := true
  joins g := ∃ r B, g = .main .w1 r B ∨ g = .main .w2 r B

instance {Tgt : Type} {init : Tgt → Gh → Prop} : (protoOf a b init).ErrnoStable :=
  .of_fowned fun _ _ _ _ _ hi ho => ⟨hi.own.imp fun _ => ho _ _, hi.kids, hi.main, hi.t0⟩

/-- `main`'s post: the result. -/
def QM : Except ErrName (BitVec 32) → (ThreadId → Gh) → Mem → Nat → Prop :=
  fun v _ m _ => v = .ok (a + b) ∧ allConsumed m

/-! ## The kids -/

variable {a b}

/-- A kid that is not done was not joined, and is a thread. -/
theorem kid_live {G : ThreadId → Gh} {m : Mem} {u : ThreadId} {r c ac x ax v}
    (hi : Inv a b G m) (hu : 0 < u) (hg : G u = .kid r c ac x ax v false) :
    joinedB m u = false ∧ u < m.threads.size ∧ (u = 1 ∨ u = 2) := by
  obtain ⟨ph, hm, B, h0, -, -, hs⟩ := hi.main
  have hne : ∀ k, k ≤ u → G u ≠ .none := fun _ _ he => by rw [hg] at he; cases he
  have jb : ∀ jo, KidRec m u false jo → joinedB m u = false := by
    intro jo hr; unfold joinedB; rw [hr]; simp
  have both : ∀ jn o1 o2, Both a b B G m jn o1 o2 →
      joinedB m u = false ∧ u < m.threads.size ∧ (u = 1 ∨ u = 2) := by
    rintro jn o1 o2 ⟨hsz, r1, r2, ⟨h', d, hd, hk1⟩, -, hn⟩
    by_cases h1 : u = 1
    · subst h1
      simp only [↓reduceIte] at hk1
      rw [hg] at hk1; cases hk1
      cases jn
      · exact ⟨jb _ r1, by rw [hsz]; decide, .inl rfl⟩
      · simp at hd
    · by_cases h2 : u = 2
      · subst h2; exact ⟨jb _ r2, by rw [hsz]; decide, .inr rfl⟩
      · exact absurd (hn u (by unfold ThreadId at *; omega)) (hne u (Nat.le_refl _))
  cases ph with
  | pre => exact absurd (hs.2 u hu) (hne u (Nat.le_refl _))
  | one =>
    obtain ⟨hsz, r1, -, hn⟩ := hs
    have : u = 1 := by
      by_cases h2 : 2 ≤ u
      · exact absurd (hn u h2) (hne u (Nat.le_refl _))
      · unfold ThreadId at *; omega
    subst this
    exact ⟨jb _ r1, by rw [hsz]; decide, .inl rfl⟩
  | j1 | w1 | j2 | w2 => exact both _ _ _ hs

/-- A step of a thread that is not joined, with its new ghost value `g`: the parts. -/
theorem ownOf_upd {G : ThreadId → Gh} {m m' : Mem} {u : ThreadId} {g : Gh}
    (ht : m'.threads = m.threads) (hj : joinedB m u = false) :
    ownOf (upd G u g) m' = upd (ownOf G m) u g.res := by
  funext w
  unfold ownOf joinedB at *
  rw [ht]
  by_cases hw : w = u
  · subst hw; simp only [upd_self]; rw [hj]; rfl
  · rw [upd_ne _ _ hw, upd_ne _ _ hw]

/-- Finishing a kid changes its owned blocks and ghost data, preserving the invariant's shape. -/
theorem inv_kid_done {G : ThreadId → Gh} {m m' : Mem} {u : ThreadId} {r r' rO : Res}
    {c x : Ptr} {ac ax : Nat} {v : BitVec 32} {bc bx : BlockId}
    (hi : Inv a b G m) (hu : 0 < u) (hgu : G u = .kid r c ac x ax v false)
    (hcb : c.block = some bc) (hxb : x.block = some bx) (hc0 : c.off = 0) (hac : ac % 8 = 0)
    (hx0 : x.off = 0) (hax : ax % 4 = 0)
    (ho : FOwned (upd (ownOf G m) u r') rO m')
    (hq : (ctxF c bc ac x v ⋆ flagF x bx ax v) r') (hth : m'.threads = m.threads) :
    Inv a b (upd G u (.kid r' c ac x ax v true)) m' := by
  have hj := (kid_live hi hu hgu).1
  refine ⟨⟨rO, ?_⟩, fun w r₁ c' ac' x' ax' v' d' hw => ?_, ?_, ?_⟩
  · rw [ownOf_upd hth hj]; exact ho
  · by_cases hwu : w = u
    · subst hwu; rw [upd_self] at hw; cases hw
      exact ⟨bc, bx, sep_lift.mpr ⟨⟨hcb, hxb, hc0, hac, hx0, hax⟩, hq⟩⟩
    · rw [upd_ne _ _ hwu] at hw; exact hi.kids w _ _ _ _ _ _ _ hw
  · obtain ⟨ph, hm, B, h0, hB, hma, hsh⟩ := hi.main
    refine ⟨ph, hm, B, by rw [upd_ne _ _ (by unfold ThreadId at *; omega)]; exact h0, hB, hma, ?_⟩
    have hkid : ∀ w dn, IsKid a b B G w dn → w ≠ u ∨ dn = none →
        IsKid a b B (upd G u (.kid r' c ac x ax v true)) w dn := by
      intro w dn ⟨h', d', hd', hk⟩ hw
      by_cases hwu : w = u
      · subst hwu
        rcases hw with hw | rfl
        · exact absurd rfl hw
        · refine ⟨r', true, .inl rfl, ?_⟩
          rw [upd_self]
          rw [hgu] at hk
          by_cases h1 : w = 1
          · simp only [h1, ↓reduceIte] at hk ⊢; cases hk; rfl
          · simp only [h1, ↓reduceIte] at hk ⊢; cases hk; rfl
      · exact ⟨h', d', hd', by rw [upd_ne _ _ hwu]; exact hk⟩
    have hnone : ∀ k, (∀ w, k ≤ w → G w = .none) →
        ∀ w, k ≤ w → upd G u (.kid r' c ac x ax v true) w = .none := by
      intro k hk w hw
      by_cases hwu : w = u
      · subst hwu; have := hk w hw; rw [hgu] at this; cases this
      · rw [upd_ne _ _ hwu]; exact hk w hw
    have hrec : ∀ w jn jo, KidRec m w jn jo → KidRec m' w jn jo := by
      intro w jn jo hr; unfold KidRec; rw [hth]; exact hr
    have both : ∀ jn o1 o2, Both a b B G m jn o1 o2 →
        Both a b B (upd G u (.kid r' c ac x ax v true)) m' jn o1 o2 := by
      rintro jn o1 o2 ⟨hsz, r1, r2, k1, k2, hn⟩
      refine ⟨by rw [hth]; exact hsz, hrec _ _ _ r1, hrec _ _ _ r2, hkid 1 _ k1 ?_,
        hkid 2 _ k2 (.inr rfl), hnone 3 hn⟩
      cases jn
      · exact .inr rfl
      · refine .inl fun h1 => ?_
        subst h1
        obtain ⟨h', d', hd', hk⟩ := k1
        rw [hgu] at hk; simp only [↓reduceIte] at hk; cases hk
        simp at hd'
    cases ph with
    | pre => exact ⟨by rw [hth]; exact hsh.1, hnone 1 hsh.2⟩
    | one =>
      obtain ⟨hsz, r1, k1, hn⟩ := hsh
      exact ⟨by rw [hth]; exact hsz, hrec _ _ _ r1, hkid 1 _ k1 (.inr rfl), hnone 2 hn⟩
    | j1 | w1 | j2 | w2 => exact both _ _ _ hsh
  · rw [hth]; exact hi.t0

/-- A `writeFlag` kid keeps the protocol and ends done: the step of a translation's
`dispatch_spec` for its `writeFlag` target. -/
theorem dispatch_writeFlag {Tgt : Type} (init : Tgt → Gh → Prop) {c : Ptr} {r : Res} {ac : Nat}
    {x : Ptr} {ax : Nat} {v : BitVec 32} (u : ThreadId) (G : ThreadId → Gh) (m : Mem) (d : Nat)
    (hu : 0 < u) (hgu : G u = .kid r c ac x ax v false) (hi : Inv a b G m) :
    (protoOf a b init).WP u ((fun _ => ()) <$> ConcM.liftMem (writeFlagOf c))
      ((protoOf a b init).QKid u) G { m with current := u } d := by
  obtain ⟨hj, hut, _⟩ := kid_live hi hu hgu
  obtain ⟨bc, bx, hka⟩ := hi.kids u _ _ _ _ _ _ _ hgu
  obtain ⟨⟨hcb, hxb, hc0, hac, hx0, hax⟩, hcx⟩ := sep_lift.mp hka
  have hown : ownOf G m u = r := by unfold ownOf; rw [hj, hgu]; rfl
  obtain ⟨rO, ho⟩ := hi.own
  have hc := ho.current u
  have hp : (ctxF c bc ac x v ⋆ flagF x bx ax 0) (ownOf G m u) := by
    rw [hown]; exact hcx
  fsym [writeFlag_spec (xb := Enc.encode (0 : BitVec 32)) hcb hxb hc0 hac hx0 hax
    (ctxBytes_size x v) (LawfulEnc.size_encode_u32 0) (ctxBytes_flag x v) (ctxBytes_val x v)]
  all_goals
    rename_i ret m' r' hF hrun ho' hq hcurrent hthreads hwaiters hwoken hgroups hclocks hstep
    refine ⟨.kid r' c ac x ax v true, ?_, ⟨r', c, ac, x, ax, v, rfl⟩⟩
    exact inv_kid_done hi hu hgu hcb hxb hc0 hac hx0 hax ho' hq hthreads

/-! ## `main` -/

/-- `main`'s ghost value and no kid: the parts. -/
theorem ownOf_main (m : Mem) (g : Gh) :
    ownOf (upd (fun _ => .none) 0 g) m = upd (fun _ => rnil) 0 g.res := by
  funext u
  by_cases hu : u = 0
  · subst hu; simp [ownOf, joinedB, upd]
  · simp only [ownOf, upd, hu, ↓reduceIte, Gh.res]; split <;> rfl

theorem enc_zero : writeBytes (Array.replicate 4 .undef) 0 (Enc.encode (0 : BitVec 32)) =
    Enc.encode (0 : BitVec 32) :=
  writeBytes_all (by simp [LawfulEnc.size_encode_u32])

/-- `main`'s four blocks: it keeps `y`, `c2` and gives `c1`, `x` to kid 1. -/
theorem split_pre {X Y C1 C2 : FAssn} {r : Res} (hh : (X ⋆ (Y ⋆ (C1 ⋆ C2))) r) :
    ((Y ⋆ C2) ⋆ (C1 ⋆ X)) r := by
  have h1 := sep_lcomm hh
  refine sep_assoc' (sep_mono (fun _ h => h) (fun _ h => ?_) h1)
  exact sep_lcomm (sep_assoc (sep_comm h))

/-- The load of a `u32` stack word. -/
theorem blk_load {p : Ptr} {A : Nat} {w : BitVec 32} {b : BlockId} (hpb : p.block = some b)
    (h0 : p.off = 0) (hA : A % 4 = 0) :
    FTTriple (blk p A 4 (Enc.encode w) b) (Zig.load (BitVec 32) 4 p)
      (fun r => ⟪r = w⟫ ⋆ blk p A 4 (Enc.encode w) b) := by
  fsym [FTotalTriple.loadBlock (T := BitVec 32) (A := A) (S := 4) (K := .stack) (al := 4) hpb
    (by decide) (by rw [LawfulEnc.size_encode_u32]; decide) (LawfulEnc.decode_extract w) (by simp [h0, hA])]

/-- The start memory holds the parts: `main` holds the plain mode, no thread owns anything else. -/
theorem start (σ : Placement) :
    ∃ rO, FOwned plainOwn rO { Mem.ofGlobals σ [] with current := 0 } :=
  ⟨rnil, FOwned.start0_plain σ⟩

/-- The protocol starts from the four initialized blocks. The two child parts are witnesses
of the resource split; the program walk chooses neither a resource nor a ghost value. -/
theorem inv_start {m : Mem} {r : Res} {x y c1 c2 : Ptr} {kx ky k1 k2 : BlockId}
    {Ax Ay A1 A2 : Nat}
    (ho : FOwned (upd (fun _ => rnil) 0 r) rnil m)
    (hF : (((blk y Ay 4 (writeBytes (Array.replicate 4 .undef) 0 (Enc.encode (0 : BitVec 32))) ky ⋆
      ctxF c2 k2 A2 y b) ⋆ (ctxF c1 k1 A1 x a ⋆
      blk x Ax 4 (writeBytes (Array.replicate 4 .undef) 0 (Enc.encode (0 : BitVec 32))) kx)) ⋆ plain) r)
    (hxb : x.block = some kx) (hyb : y.block = some ky)
    (h1b : c1.block = some k1) (h2b : c2.block = some k2)
    (hx0 : x.off = 0) (hy0 : y.off = 0) (h10 : c1.off = 0) (h20 : c2.off = 0)
    (hAx : Ax % 4 = 0) (hAy : Ay % 4 = 0) (hA1 : A1 % 8 = 0) (hA2 : A2 % 8 = 0)
    (hth : m.threads = #[{ spawner := 0, joined := true }]) :
    ∃ (B : Blks) (rP rK : Res), B = ⟨x, y, c1, c2, kx, ky, k1, k2, Ax, Ay, A1, A2⟩ ∧
      FHeap.Disjoint rP.heap rK.heap ∧ MainA a b B .one rP ∧
      KidA B.c1 B.a1 B.x B.ax a false rK ∧
      Inv a b (upd (fun _ => .none) 0 (.main .pre (rsum rP rK) B)) m := by
  let B : Blks := ⟨x, y, c1, c2, kx, ky, k1, k2, Ax, Ay, A1, A2⟩
  have hB : B.Ok := ⟨hxb, hyb, h1b, h2b, hx0, hy0, h10, h20, hAx, hAy, hA1, hA2⟩
  rw [enc_zero] at hF
  obtain ⟨rB, rMode, hdMode, rfl, hBlocks, _⟩ := hF
  have ho' := ho.give (t := 0) (by rw [hth]; decide) (by rw [upd_self]) hdMode
  rw [upd_upd] at ho'
  simp only [rsum, FHeap.union_empty, Know.union_none, Ghost.add_unit] at ho'
  have hAll := hBlocks
  obtain ⟨rP, rK, hd, rfl, hPa, hKa⟩ := hAll
  refine ⟨B, rP, rK, rfl, hd, hPa,
    ⟨k1, kx, sep_lift.mpr ⟨⟨h1b, hxb, h10, hA1, hx0, hAx⟩, hKa⟩⟩,
    ⟨⟨rMode, ?_⟩, ?_, ⟨.pre, _, B, upd_self _ _ _, hB, ?_, ?_⟩, ?_⟩⟩
  · rw [ownOf_main]; exact ho'
  · intro u _ _ _ _ _ _ _ hu
    by_cases h0 : u = 0
    · subst h0; rw [upd_self] at hu; cases hu
    · rw [upd_ne _ _ h0] at hu; cases hu
  · exact sep_mono_right (fun _ h => sep_mono_right (fun _ h => sep_comm h) (sep_assoc h))
      (sep_comm (sep_assoc' hBlocks))
  · refine ⟨by rw [hth]; rfl, fun u hu => ?_⟩
    rw [upd_ne _ _ (by unfold ThreadId at *; omega)]
  · rw [hth]; rfl

/-- The invariant's first transfer: the child receives its context and flag; the parent
keeps the second pair. This is a fact of a fork's run, not a program proof rule. -/
theorem inv_spawn_pre {G : ThreadId → Gh} {m m' : Mem} {child : ThreadId}
    {B : Blks} {rMain : Res} (hi : Inv a b G m)
    (hg : G 0 = .main .pre rMain B)
    (hf : (Thread.fork.run { m with current := 0 }).run = some (.ok (child, m'))) :
    child = 1 ∧ m'.current = 0 ∧ ∃ rP rK,
      Inv a b (upd (upd G 1 (.kid rK B.c1 B.a1 B.x B.ax a false))
        0 (.main .one rP B)) m' := by
  obtain ⟨ph, r, B', h0, hB, hAll, hsh⟩ := hi.main
  rw [hg] at h0; cases h0
  obtain ⟨rP, rK, hd, rfl, hPa, hCtx⟩ := split_pre hAll
  have hKa : KidA B.c1 B.a1 B.x B.ax a false rK := by
    obtain ⟨hx, _, hc, _, hx0, _, hc0, _, hax, _, hac, _⟩ := hB
    exact ⟨B.k1, B.kx, sep_lift.mpr ⟨⟨hc, hx, hc0, hac, hx0, hax⟩, hCtx⟩⟩
  obtain ⟨hsz, hn⟩ := hsh
  obtain ⟨rfl, hth⟩ := fork_threads hf
  obtain ⟨rO, ho⟩ := hi.own
  have hown : ownOf G m 0 = rsum rP rK := by simp [ownOf, joinedB, hg, Gh.res]
  have ho' := FOwned.fork (ho.current 0) (by rw [hsz]; decide) hown hd hf
  rw [hsz] at ho' ⊢
  have hc : m'.current = 0 := congrArg Mem.current (fork_eq hf).2
  refine ⟨rfl, hc, rP, rK, ?_⟩
  have hjb : joinedB m' = joinedB m := joinedB_fork hf
  have hjb1 : joinedB m 1 = false := by
    simp [joinedB, Array.getElem?_eq_none (show m.threads.size ≤ 1 by omega)]
  refine ⟨⟨rO, ?_⟩, ?_, ⟨.one, rP, B, upd_self _ _ _, hB, hPa, ?_⟩, ?_⟩
  · have e : ownOf (upd (upd G 1 (.kid rK B.c1 B.a1 B.x B.ax a false))
          0 (.main .one rP B)) m' = upd (upd (ownOf G m) 0 rP) 1 rK := by
      funext u
      unfold ownOf
      rw [hjb]
      by_cases h0 : u = 0
      · subst h0; simp [joinedB, upd, Gh.res]
      · by_cases h1 : u = 1
        · subst h1; simp [hjb1, upd, Gh.res]
        · simp [upd, h0, h1]
    rw [e]; exact ho'
  · intro u r c ac x ax v dn hu
    by_cases h0 : u = 0
    · subst h0; rw [upd_self] at hu; cases hu
    · rw [upd_ne _ _ h0] at hu
      by_cases h1 : u = 1
      · subst h1; rw [upd_self] at hu; cases hu; exact hKa
      · rw [upd_ne _ _ h1, hn u (by unfold ThreadId at *; omega)] at hu; cases hu
  · refine ⟨by rw [hth]; simp [hsz], ?_, ⟨rK, false, .inl rfl, by simp [upd]⟩,
      fun u hu => ?_⟩
    · unfold KidRec; rw [hth, Array.getElem?_push, if_pos hsz.symm]
    · rw [upd_ne _ _ (by unfold ThreadId at *; omega),
        upd_ne _ _ (by unfold ThreadId at *; omega), hn u (by unfold ThreadId at *; omega)]
  · rw [hth, Array.getElem?_push, if_neg (by omega)]; exact hi.t0

/-- The invariant's second transfer: the parent gives its remaining pair to child 2. -/
theorem inv_spawn_one {G : ThreadId → Gh} {m m' : Mem} {child : ThreadId}
    {B : Blks} {rP : Res} (hi : Inv a b G m) (hg : G 0 = .main .one rP B)
    (hf : (Thread.fork.run { m with current := 0 }).run = some (.ok (child, m'))) :
    child = 2 ∧ m'.current = 0 ∧
      Inv a b (upd (upd G 2 (.kid rP B.c2 B.a2 B.y B.ay b false))
        0 (.main .j1 rnil B)) m' := by
  obtain ⟨ph, r, B', h0, hB, hPa, hsh⟩ := hi.main
  rw [hg] at h0; cases h0
  obtain ⟨hsz, r1, k1, hn⟩ := hsh
  obtain ⟨rfl, hth⟩ := fork_threads hf
  obtain ⟨rO, ho⟩ := hi.own
  have hown : ownOf G m 0 = rsum rnil rP := by
    simp [ownOf, joinedB, hg, Gh.res, rnil_rsum]
  have ho' := FOwned.fork (ho.current 0) (by rw [hsz]; decide) hown
    (FHeap.disjoint_empty _).symm hf
  rw [hsz] at ho' ⊢
  have hc : m'.current = 0 := congrArg Mem.current (fork_eq hf).2
  refine ⟨rfl, hc, ?_⟩
  have hjb : joinedB m' = joinedB m := joinedB_fork hf
  have hjb2 : joinedB m 2 = false := by
    simp [joinedB, Array.getElem?_eq_none (show m.threads.size ≤ 2 by omega)]
  refine ⟨⟨rO, ?_⟩, ?_, ⟨.j1, rnil, B, upd_self _ _ _, hB, ⟨rfl, rfl, rfl⟩, ?_⟩, ?_⟩
  · have e : ownOf (upd (upd G 2 (.kid rP B.c2 B.a2 B.y B.ay b false))
          0 (.main .j1 rnil B)) m' = upd (upd (ownOf G m) 0 rnil) 2 rP := by
      funext u
      unfold ownOf
      rw [hjb]
      by_cases h0 : u = 0
      · subst h0; simp [joinedB, upd, Gh.res]
      · by_cases h2 : u = 2
        · subst h2; simp [hjb2, upd, Gh.res]
        · simp [upd, h0, h2]
    rw [e]; exact ho'
  · intro u r c ac x ax v dn hu
    by_cases h0 : u = 0
    · subst h0; rw [upd_self] at hu; cases hu
    · rw [upd_ne _ _ h0] at hu
      by_cases h2 : u = 2
      · subst h2; rw [upd_self] at hu; cases hu
        obtain ⟨_, hyb, _, h2b, _, hy0, _, h20, _, hAy, _, hA2⟩ := hB
        exact ⟨B.k2, B.ky,
          sep_lift.mpr ⟨⟨h2b, hyb, h20, hA2, hy0, hAy⟩, sep_comm hPa⟩⟩
      · rw [upd_ne _ _ h2] at hu; exact hi.kids u _ _ _ _ _ _ _ hu
  · refine ⟨by rw [hth]; simp [hsz], ?_, ?_, ?_, ⟨rP, false, .inl rfl, by simp [upd]⟩,
      fun u hu => ?_⟩
    · unfold KidRec; rw [hth, Array.getElem?_push, if_neg (by omega)]; exact r1
    · unfold KidRec; rw [hth, Array.getElem?_push, if_pos hsz.symm]
    · obtain ⟨r, d, hd, hk⟩ := k1
      exact ⟨r, d, hd, by rw [upd_ne _ _ (by decide), upd_ne _ _ (by decide)]; exact hk⟩
    · rw [upd_ne _ _ (by unfold ThreadId at *; omega),
        upd_ne _ _ (by unfold ThreadId at *; omega), hn u (by unfold ThreadId at *; omega)]
  · rw [hth, Array.getElem?_push, if_neg (by omega)]; exact hi.t0

/-- **`main`'s join call**: it consumes the kid's handle and waits. -/
theorem inv_call {G : ThreadId → Gh} {m : Mem} {B : Blks} {r : Res} {ph ph' : Ph} {k : ThreadId}
    {rec : ThreadRec} (hi : Inv a b (upd G 0 (.main ph r B)) m) (hc : m.current = 0)
    (hr : m.threads[k]? = some rec)
    (hk : (ph = .j1 ∧ k = 1 ∧ ph' = .w1) ∨ (ph = .j2 ∧ k = 2 ∧ ph' = .w2)) :
    Inv a b (upd G 0 (.main ph' r B)) (m.claimed k rec) := by
  have hne : ∀ g u, u ≠ 0 → upd G 0 g u = G u := fun g u hu => upd_ne _ _ hu
  have hu0 : ∀ u, 1 ≤ u → u ≠ (0 : ThreadId) := fun u h e => by unfold ThreadId at *; omega
  have both : ∀ jn o1 o2 o1' o2', Both a b B (upd G 0 (.main ph r B)) m jn o1 o2 →
      (∀ {jn}, KidRec m 1 jn o1 → KidRec (m.claimed k rec) 1 jn o1') →
      (∀ {jn}, KidRec m 2 jn o2 → KidRec (m.claimed k rec) 2 jn o2') →
      Both a b B (upd G 0 (.main ph' r B)) (m.claimed k rec) jn o1' o2' := by
    rintro jn o1 o2 o1' o2' ⟨hsz, r1, r2, k1, k2, hn⟩ c1 c2
    unfold Both IsKid at *
    rw [hne _ _ (by decide)] at k1 k2 ⊢
    refine ⟨claimed_size.trans hsz, c1 r1, c2 r2, k1, by rw [hne _ _ (by decide)]; exact k2,
      fun u hu => ?_⟩
    have := hn u hu
    rwa [hne _ _ (hu0 u (Nat.le_trans (by decide) hu))] at this ⊢
  have self : ∀ {jn}, KidRec m k jn none → KidRec (m.claimed k rec) k jn (some 0) := by
    intro jn h; unfold KidRec at h ⊢; rw [hr] at h; cases h; rw [claimed_rec hr, hc]
  have other : ∀ {jn jo} u, u ≠ k → KidRec m u jn jo → KidRec (m.claimed k rec) u jn jo :=
    fun u hu h => (claimed_ne hu).trans h
  obtain ⟨rO, ho⟩ := hi.own
  obtain ⟨p, q, B', h0, hB, hma, hsh⟩ := hi.main
  rw [upd_self] at h0; cases h0
  refine ⟨⟨rO, ?_⟩, fun u r' c ac x ax v d hu => ?_, ⟨ph', r, B, upd_self _ _ _, hB, ?_, ?_⟩, ?_⟩
  · have e : ownOf (upd G 0 (.main ph' r B)) (m.claimed k rec) =
        ownOf (upd G 0 (.main ph r B)) m := by
      funext u
      unfold ownOf; rw [joinedB_claimed hr]
      by_cases h0 : u = 0
      · subst h0; rw [upd_self, upd_self]; rfl
      · rw [hne _ _ h0, hne _ _ h0]
    rw [e]; exact ho.setThread k _
  · by_cases h0 : u = 0
    · subst h0; rw [upd_self] at hu; cases hu
    · rw [hne _ _ h0] at hu; exact hi.kids u r' c ac x ax v d (by rw [hne _ _ h0]; exact hu)
  · rcases hk with ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩ <;> exact hma
  · rcases hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact both _ _ _ _ _ hsh self (other 2 (by decide))
    · exact both _ _ _ _ _ hsh (other 1 (by decide)) self
  · rw [claimed_ne (by rcases hk with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> decide)]; exact hi.t0

/-- Joining child 1 restores its completed pair to the parent. -/
theorem inv_join_j1 {G : ThreadId → Gh} {m m' : Mem} {B : Blks}
    {rk1 : Res} {c x : Ptr} {ac ax : Nat} {v : BitVec 32}
    (hi : Inv a b G m) (hg : G 0 = .main .w1 rnil B)
    (hf1 : G 1 = .kid rk1 c ac x ax v true)
    (hj : ((Thread.join 1).run { m with current := 0 }).run = some (.ok ((), m'))) :
    ∃ r, m'.current = 0 ∧ Inv a b (upd G 0 (.main .j2 r B)) m' := by
  obtain ⟨ph, r, B', h0, hB, _, hsh⟩ := hi.main
  rw [hg] at h0; cases h0
  obtain ⟨hsz, r1, r2, k1, k2, hn⟩ := hsh
  obtain ⟨_, _, _, hk1⟩ := k1
  simp only [↓reduceIte] at hk1
  rw [hf1] at hk1; cases hk1
  obtain ⟨kc1, kx1, hka⟩ := hi.kids 1 _ _ _ _ _ _ _ hf1
  obtain ⟨⟨hc1b, hx1b, _⟩, hka⟩ := sep_lift.mp hka
  rw [hB.2.2.1] at hc1b; cases hc1b
  rw [hB.1] at hx1b; cases hx1b
  simp only [↓reduceIte] at hka
  obtain ⟨hc, hth⟩ := join_threads r1 hj
  obtain ⟨rO, ho⟩ := hi.own
  have e0 : ownOf G m 0 = rnil := by simp [ownOf, joinedB, hg, Gh.res]
  have ho' := FOwned.join (ho.current 0) (by rw [hsz]; decide) (by decide) hj
    (.none fun l => .inl (by rw [e0]; exact (Res.excl_eq_erase).2 l))
  have e1 : ownOf G m 1 = rk1 := by
    have hr : m.threads[1]? = some { spawner := 0, joined := false, joiner := some 0 } := r1
    simp [ownOf, joinedB, hr, hf1, Gh.res]
  rw [e0, e1, rnil_rsum] at ho'
  have hjb : ∀ u, joinedB m' u = if u = 1 then true else joinedB m u := by
    intro u
    unfold joinedB
    rw [hth]
    by_cases h1 : u = 1
    · subst h1
      rw [Array.getElem?_setIfInBounds_self_of_lt (by rw [hsz]; decide)]; rfl
    · rw [Array.getElem?_setIfInBounds_ne (Ne.symm h1)]; simp [h1]
  refine ⟨rk1, hc, ⟨⟨rO, ?_⟩, ?_, ⟨.j2, rk1, B, upd_self _ _ _, hB, hka, ?_⟩, ?_⟩⟩
  · have e : ownOf (upd G 0 (.main .j2 rk1 B)) m' =
        upd (upd (ownOf G m) 1 rnil) 0 rk1 := by
      funext u
      unfold ownOf
      rw [hjb]
      by_cases h0 : u = 0
      · subst h0; simp [joinedB, upd, Gh.res]
      · by_cases h1 : u = 1
        · subst h1; simp [upd]
        · simp [upd, h0, h1]
    rw [e]; exact ho'
  · intro u r c ac x ax v dn hu
    by_cases h0 : u = 0
    · subst h0; rw [upd_self] at hu; cases hu
    · rw [upd_ne _ _ h0] at hu; exact hi.kids u _ _ _ _ _ _ _ hu
  · refine ⟨by rw [hth, Array.size_setIfInBounds, hsz], ?_, ?_,
      ⟨rk1, true, .inr rfl, by rw [upd_ne _ _ (by decide)]; exact hf1⟩, ?_, fun u hu => ?_⟩
    · unfold KidRec; rw [hth, Array.getElem?_setIfInBounds_self_of_lt (by rw [hsz]; decide)]
    · unfold KidRec; rw [hth, Array.getElem?_setIfInBounds_ne (by decide)]; exact r2
    · obtain ⟨r, d, hd, hk⟩ := k2
      exact ⟨r, d, hd, by rw [upd_ne _ _ (by decide)]; exact hk⟩
    · rw [upd_ne _ _ (by unfold ThreadId at *; omega), hn u hu]
  · rw [hth, Array.getElem?_setIfInBounds_ne (by decide)]; exact hi.t0

/-- Joining child 2 restores all four completed blocks; every handle is now consumed. -/
theorem inv_join_j2 {G : ThreadId → Gh} {m m' : Mem} {B : Blks} {r1 : Res}
    {rk2 : Res} {c x : Ptr} {ac ax : Nat} {v : BitVec 32}
    (hi : Inv a b G m) (hg : G 0 = .main .w2 r1 B)
    (hf2 : G 2 = .kid rk2 c ac x ax v true)
    (hj : ((Thread.join 2).run { m with current := 0 }).run = some (.ok ((), m'))) :
    ∃ rO r,
      FOwned (upd (upd (ownOf G m) 2 rnil) 0 r) rO m' ∧
      ((ctxF B.c1 B.k1 B.a1 B.x a ⋆ flagF B.x B.kx B.ax a) ⋆
        (ctxF B.c2 B.k2 B.a2 B.y b ⋆ flagF B.y B.ky B.ay b)) r ∧
      B.Ok ∧ m'.current = 0 ∧ 0 < m'.threads.size ∧ allConsumed m' := by
  obtain ⟨ph, r, B', h0, hB, hma, hsh⟩ := hi.main
  rw [hg] at h0; cases h0
  obtain ⟨hsz, hr1, hr2, _, k2, _⟩ := hsh
  obtain ⟨_, _, _, hk2⟩ := k2
  simp only [show (2 : Nat) ≠ 1 by decide, ↓reduceIte] at hk2
  rw [hf2] at hk2; cases hk2
  obtain ⟨kc2, ky2, hka⟩ := hi.kids 2 _ _ _ _ _ _ _ hf2
  obtain ⟨⟨hc2b, hy2b, _⟩, hka⟩ := sep_lift.mp hka
  rw [hB.2.2.2.1] at hc2b; cases hc2b
  rw [hB.2.1] at hy2b; cases hy2b
  simp only [↓reduceIte] at hka
  obtain ⟨hc, hth⟩ := join_threads hr2 hj
  obtain ⟨rO, ho⟩ := hi.own
  have e0 : ownOf G m 0 = r1 := by simp [ownOf, joinedB, hg, Gh.res]
  have hu : (MainA a b B .w2).Unshared :=
    .sep (.sep (.up _) (.bext _ _ _)) (.sep (.up _) (.bext _ _ _))
  have ho' := FOwned.join (ho.current 0) (by rw [hsz]; decide) (by decide) hj
    (.none fun l => .inl (by rw [e0]; exact hu r1 hma l))
  have e2 : ownOf G m 2 = rk2 := by
    have hr : m.threads[2]? = some { spawner := 0, joined := false, joiner := some 0 } := hr2
    simp [ownOf, joinedB, hr, hf2, Gh.res]
  have hd : FHeap.Disjoint r1.heap rk2.heap := by
    have := ho.disj (u := 0) (v := 2) (by rw [hsz]; decide) (by rw [hsz]; decide) (by decide)
    rwa [e0, e2] at this
  rw [e0, e2] at ho'
  refine ⟨rO, rsum r1 rk2, ho', ⟨r1, rk2, hd, rfl, hma, hka⟩, hB, hc,
    by rw [hth, Array.size_setIfInBounds, hsz]; decide, allConsumed_join hj fun i hil hne => ?_⟩
  rw [hsz] at hil
  rcases (by unfold ThreadId at *; omega : i = 0 ∨ i = 1) with rfl | rfl
  · exact ⟨_, hi.t0, rfl⟩
  · exact ⟨_, hr1, rfl⟩

/-- **The join of kid 1** (a stop): `main` consumes the handle, waits and gets the kid's pair. -/
theorem wp_join1 {Tgt σ : Type} {init : Tgt → Gh → Prop} {s : σ} {G : ThreadId → Gh} {m : Mem}
    {n : Nat} {B : Blks} (hi : Inv a b (upd G 0 (.main .j1 rnil B)) m) (hcur : m.current = 0)
    {Q : Unit × σ → (ThreadId → Gh) → Mem → Nat → Prop}
    (h : ∀ k G₁ m' r, n = k + 1 → m'.current = 0 → Inv a b (upd G₁ 0 (.main .j2 r B)) m' →
      Q ((), s) G₁ m' k) :
    (protoOf a b init).WP 0 ((joinC 1 : CM Tgt σ Unit).run s) Q G m n := by
  have hr : m.threads[1]? = some { spawner := 0, joined := false } := by
    obtain ⟨_, _, _, h0, -, -, hsh⟩ := hi.main
    rw [upd_self] at h0; cases h0; exact hsh.2.1
  refine WP.joinC hr (handleOpen_own hr hcur.symm rfl) (by rw [hcur]; decide) fun k hk =>
    ⟨_, inv_call hi hcur hr (.inl ⟨rfl, rfl, rfl⟩), fun G₁ m₁ hg hi₁ => ?_⟩
  obtain ⟨_, _, _, h0, -, -, hsh⟩ := Inv.main hi₁
  rw [hg] at h0; cases h0
  refine ⟨fun _ => ⟨Nat.zero_lt_one, by rw [hsh.1]; decide, ⟨_, _, .inl rfl⟩,
    joinValid_main (Inv.t0 hi₁) rfl hsh.2.1⟩, fun ⟨_, _, _, _, _, _, hf⟩ m' hj => ?_⟩
  obtain ⟨r, hc', hi'⟩ := inv_join_j1 hi₁ hg hf hj
  exact h k G₁ m' r hk hc' hi'

/-- **The join of kid 2** (a stop): `main` has the four blocks and every handle is consumed. -/
theorem wp_join2 {Tgt σ : Type} {init : Tgt → Gh → Prop} {s : σ} {G : ThreadId → Gh} {m : Mem}
    {n : Nat} {B : Blks} {r1 : Res} (hi : Inv a b (upd G 0 (.main .j2 r1 B)) m)
    (hcur : m.current = 0) {Q : Unit × σ → (ThreadId → Gh) → Mem → Nat → Prop}
    (h : ∀ k G₁ m' (own : ThreadId → Res) (rO r : Res), n = k + 1 → FOwned (upd own 0 r) rO m' →
      ((ctxF B.c1 B.k1 B.a1 B.x a ⋆ flagF B.x B.kx B.ax a) ⋆
        (ctxF B.c2 B.k2 B.a2 B.y b ⋆ flagF B.y B.ky B.ay b)) r →
      B.Ok → m'.current = 0 → 0 < m'.threads.size → allConsumed m' → Q ((), s) G₁ m' k) :
    (protoOf a b init).WP 0 ((joinC 2 : CM Tgt σ Unit).run s) Q G m n := by
  have hr : m.threads[2]? = some { spawner := 0, joined := false } := by
    obtain ⟨_, _, _, h0, -, -, hsh⟩ := hi.main
    rw [upd_self] at h0; cases h0; exact hsh.2.2.1
  refine WP.joinC hr (handleOpen_own hr hcur.symm rfl) (by rw [hcur]; decide) fun k hk =>
    ⟨_, inv_call hi hcur hr (.inr ⟨rfl, rfl, rfl⟩), fun G₁ m₁ hg hi₁ => ?_⟩
  obtain ⟨_, _, _, h0, -, -, hsh⟩ := Inv.main hi₁
  rw [hg] at h0; cases h0
  refine ⟨fun _ => ⟨Nat.zero_lt_two, by rw [hsh.1]; decide, ⟨_, _, .inr rfl⟩,
    joinValid_main (Inv.t0 hi₁) rfl hsh.2.2.1⟩, fun ⟨_, _, _, _, _, _, hf⟩ m' hj => ?_⟩
  obtain ⟨rO, r, ho, hr', hB, hc', hsz, hal⟩ := inv_join_j2 hi₁ hg hf hj
  exact h k G₁ m' _ rO r hk ho hr' hB hc' hsz hal

/-! ## Non-vacuity and liveness witnesses

The thread triples' admissible inputs (`Witness.FTTAdmit`, `FTTLive`) in concrete memories: all
bytes of the memory with the full extents of its blocks (`FTTAdmit.of_exts`). -/

section Witnesses

open Zig.Witness

/-- A block's bytes and its full extent, as a resource. -/
theorem blk_of {p : Ptr} {A S : Nat} {bs : Array Byte} {b : BlockId} {F : FHeap}
    (hb : bytesAt p A S .stack bs F.erase) :
    blk p A S bs b ⟨F, Know.none, Ghost.atExt b (ECell.auth1 S .stack Frac.one)⟩ :=
  ⟨⟨F, Know.none, Ghost.unit⟩, ⟨FHeap.empty, Know.none, Ghost.atExt b (ECell.auth1 S .stack Frac.one)⟩,
    FHeap.disjoint_empty _, by simp [Know.union_none], ⟨by simpa using hb, rfl, rfl⟩, rfl, rfl, rfl⟩

/-- A context block `c` (block 0) whose `x` field points to block 1 and whose value is 0. -/
abbrev ctxW : Array Byte :=
  Enc.encode Witness.p1 ++ Enc.encode (0 : BitVec 32) ++ Array.replicate 4 .undef

abbrev flagW : Mem := Witness.mem2 ctxW (Array.replicate 4 .undef) .stack .stack

theorem flagW_pre : (bytesAt Witness.p0 4096 16 .stack ctxW ∗
    bytesAt Witness.p1 8192 4 .stack (Array.replicate 4 .undef)) flagW.heap :=
  Witness.mem2_bytesAt' (by decide +kernel) rfl

theorem flagW_fseq : flagW.FSeq := by
  refine ⟨⟨singleThread_empty rfl Nat.zero_lt_one⟩, by simp [shapes, ShapesWF, Witness.mem2],
    fun b b' _ _ hne hb hb' _ => ?_, fun b bl hb _ => ?_⟩
  · have h1 := (Array.getElem?_eq_some_iff.mp hb).1
    have h2 := (Array.getElem?_eq_some_iff.mp hb').1
    simp only [Witness.mem2, List.size_toArray, List.length_cons, List.length_nil] at h1 h2
    rcases (by unfold BlockId at *; omega : b = 0 ∨ b = 1) with rfl | rfl <;>
      rcases (by unfold BlockId at *; omega : b' = 0 ∨ b' = 1) with rfl | rfl <;>
      first | exact absurd rfl hne |
        (simp only [Witness.mem2] at hb hb'; cases hb; cases hb'; decide +kernel)
  · have h1 := (Array.getElem?_eq_some_iff.mp hb).1
    simp only [Witness.mem2, List.size_toArray, List.length_cons, List.length_nil] at h1
    rcases (by unfold BlockId at *; omega : b = 0 ∨ b = 1) with rfl | rfl <;>
      (simp only [Witness.mem2] at hb; cases hb; decide +kernel)

/-- The full extents of `flagW`'s two blocks. -/
abbrev E2 : BlockId → Option (Nat × BlockKind) :=
  fun x => if x = 0 then some (16, .stack) else if x = 1 then some (4, .stack) else none

theorem exts_E2 : Ghost.exts E2 = (Ghost.atExt 0 (ECell.auth1 16 .stack Frac.one)).add
    (Ghost.atExt 1 (ECell.auth1 4 .stack Frac.one)) := by
  rw [Ghost.exts_split (b := 0) (S := 16) (K := .stack) rfl,
    Ghost.exts_split (b := 1) (S := 4) (K := .stack) rfl]
  have e : (fun x : BlockId => if x = 1 then none else if x = 0 then none else E2 x) = fun _ => none := by
    funext x; by_cases h1 : x = 1 <;> by_cases h0 : x = 0 <;> simp [E2, h0, h1]
  simp only [e, Ghost.exts_none, Ghost.add_unit]

theorem flagW_exts : ExtTrue flagW (Ghost.exts E2) := exts_true fun b S K h => by
  by_cases h0 : b = 0
  · subst h0; simp only [E2, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨_, rfl, rfl, by decide +kernel, rfl, by decide⟩
  · by_cases h1 : b = 1
    · subst h1; simp only [E2, ↓reduceIte] at h
      obtain ⟨rfl, rfl⟩ := h; exact ⟨_, rfl, rfl, by decide +kernel, rfl, by decide⟩
    · simp [E2, h0, h1] at h

theorem flagW_res : (blk Witness.p0 4096 16 ctxW 0 ⋆ blk Witness.p1 8192 4 (Array.replicate 4 .undef) 1)
    ⟨flagW.fheap, Know.none, Ghost.exts E2⟩ := by
  obtain ⟨h₁, h₂, hd, he, hb1, hb2⟩ := flagW_pre
  have hf : flagW.fheap = FHeap.ofHeap (shapes flagW) h₁ ∪ FHeap.ofHeap (shapes flagW) h₂ := by
    rw [← FHeap.ofHeap_union, ← he]; rfl
  refine ⟨_, _, FHeap.ofHeap_disjoint hd, ?_, blk_of (F := FHeap.ofHeap (shapes flagW) h₁)
    (by simpa using hb1), blk_of (F := FHeap.ofHeap (shapes flagW) h₂) (by simpa using hb2)⟩
  rw [hf, exts_E2, Know.union_none]

nonvacuity_witness writeFlag_spec :=
  ⟨Witness.p0, Witness.p1, 0, 1, 4096, 8192, ctxW, Array.replicate 4 .undef, 0, rfl, rfl, rfl,
    by decide, rfl, by decide, by decide +kernel, rfl, by with_unfolding_all rfl,
    by with_unfolding_all rfl,
    FTTAdmit.of_exts (Know.sub_none _) flagW_exts flagW_res flagW_fseq rfl⟩
liveness_witness writeFlag_spec :=
  ⟨Witness.p0, Witness.p1, 0, 1, 4096, 8192, ctxW, Array.replicate 4 .undef, 0, rfl, rfl, rfl,
    by decide, rfl, by decide, by decide +kernel, rfl, by with_unfolding_all rfl,
    by with_unfolding_all rfl,
    FTTLive.of_exts (Know.sub_none _) flagW_exts flagW_res flagW_fseq rfl
      (Witness.ok_of_okb (by decide +kernel))⟩

end Witnesses

end Threads.Disjoint
