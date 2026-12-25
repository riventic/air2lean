import ZigLean.Sep.Thread.Held

/-!
# The right to join a thread, as a resource (C07)

The join right of a thread belongs to its handle (`docs/std-models.md` §Join right of a thread
handle). In the logic it is a token of a ledger (`ZigLean/Sep/Core/Ghost.lean`), so it travels like any
other assertion: in a spawn's capture, beside a handle in memory, in a promise.

- `joinRight γ u k`: the right to join or detach thread `u`, once. An `FAssn` holds no `FAssn`, so
  the token names the promise of `u` by a number `k`, which the protocol's table explains.
- `joinDone γ u`: thread `u`'s handle is consumed. Who spawned `u` and gave the right away shows with
  it that no handle leaks.
- The protocol's rest holds the authority `gauth γ 0 M`: `M u` is the token of thread `u`.
- **The holder may consume the handle** (`Mem.BornLe`): the spawn of `u` happened before the holder's
  clock. No byte carries this fact, so the protocol keeps it: `RightsCov γ M own m` says that each token
  of `M` is in the part of a thread whose clock covers the spawn. A thread's step keeps it
  (`RightsCov.step`), since two parts hold no token of one thread (`FOwned.tok_unique`).
- **A token that a thread drops** leaves the ledger (`FOwned.ledgerMap`), so nobody finds it again
  without the spawn in its past.
-/

namespace Zig

open FAssn Conc Proto

/-! ## The tokens -/

namespace JoinRight

/-- The grant of a right whose promise has the name `k`. -/
def code (k : Nat) : GRegion := (default, k, Frac.zero, 0, .global, Frac.zero)

/-- The grant of a consumed handle. -/
def doneCode : GRegion := (default, 0, Frac.zero, 1, .global, Frac.zero)

theorem code_inj {k k' : Nat} (h : code k = code k') : k = k' := congrArg (·.2.1) h

theorem code_ne {k : Nat} : code k ≠ doneCode := fun h =>
  absurd (congrArg (·.2.2.2.1) h) (by decide : (0 : Nat) ≠ 1)

end JoinRight

/-- **The right to join or detach thread `u`** (module doc). Irreducible, so that `fsym` matches it as
one atom of a part: it would unfold a plain definition in a goal and not in the state. -/
@[irreducible] def joinRight (γ u k : Nat) : FAssn := gfrag γ 0 u (JoinRight.code k)

/-- **Thread `u`'s handle is consumed**: a join of it ended, or it is detached. An atom as `joinRight`. -/
@[irreducible] def joinDone (γ u : Nat) : FAssn := gfrag γ 0 u JoinRight.doneCode

/-- The tokens for thread `u` with the grant `g` in `r`. -/
def Res.tok (r : Res) (γ u : Nat) (g : GRegion) : Nat := (r.gh.led γ).frag (0, u, g)

/-- The resource of one token. -/
abbrev tokRes (γ u : Nat) (g : GRegion) : Res :=
  ⟨FHeap.empty, Know.none, Ghost.at γ (GCell.frag1 0 u g)⟩

/-- The resource of the authority. -/
noncomputable abbrev authRes (γ : Nat) (M : GMap) : Res :=
  ⟨FHeap.empty, Know.none, Ghost.at γ (GCell.auth1 0 M none)⟩

variable {γ u k : Nat} {g : GRegion} {M M' : GMap}

theorem gfrag_iff {r : Res} : gfrag γ 0 u g r ↔ r = tokRes γ u g :=
  ⟨fun ⟨h1, h2, h3⟩ => by rw [res_eta r, h1, h2, h3], fun h => h ▸ ⟨rfl, rfl, rfl⟩⟩

theorem joinRight_iff {r : Res} : joinRight γ u k r ↔ r = tokRes γ u (JoinRight.code k) := by
  unfold joinRight; exact gfrag_iff

theorem joinDone_iff {r : Res} : joinDone γ u r ↔ r = tokRes γ u JoinRight.doneCode := by
  unfold joinDone; exact gfrag_iff

theorem gauth_iff {r : Res} : gauth γ 0 M r ↔ r = authRes γ M :=
  ⟨fun ⟨h1, h2, h3⟩ => by rw [res_eta r, h1, h2, h3], fun h => h ▸ ⟨rfl, rfl, rfl⟩⟩

theorem Res.tok_rsum (a b : Res) : (rsum a b).tok γ u g = a.tok γ u g + b.tok γ u g := rfl

@[simp] theorem Res.tok_rnil : rnil.tok γ u g = 0 := rfl

@[simp] theorem Res.tok_tokRes {v : Nat} {g' : GRegion} :
    (tokRes γ u g).tok γ v g' = if (v, g') = (u, g) then 1 else 0 := by
  simp [Res.tok, Ghost.at, GCell.frag1]

@[simp] theorem Res.tok_authRes : (authRes γ M).tok γ u g = 0 := by
  simp [Res.tok, Ghost.at, GCell.auth1]

/-- A resource of ledger cells owns no byte. -/
theorem Res.owned_ledger (a : Res) (γ : Nat) (c : GCell) :
    (rsum a ⟨FHeap.empty, Know.none, Ghost.at γ c⟩).owned = a.owned ∧
      (rsum a ⟨FHeap.empty, Know.none, Ghost.at γ c⟩).excl = a.excl ∧
      (rsum a ⟨FHeap.empty, Know.none, Ghost.at γ c⟩).shared = a.shared := by
  have h : ∀ b : Res, b.heap = a.heap → b.gh.share = a.gh.share →
      b.owned = a.owned ∧ b.excl = a.excl ∧ b.shared = a.shared := fun b h1 h2 => by
    have ho : b.owned = a.owned := by unfold Res.owned; rw [h1, h2]
    unfold Res.excl Res.shared; rw [ho, h1, h2]; exact ⟨rfl, rfl, rfl⟩
  exact h _ (FHeap.union_empty _) (funext fun _ => SCell.add_zero _)

/-! ### In the parts -/

/-- A token of a sum of parts is in one of them. -/
theorem sepN_tok {f : Nat → FAssn} : ∀ {n : Nat} {r : Res}, sepN n f r → 0 < r.tok γ u g →
    ∃ j rj, f j rj ∧ 0 < rj.tok γ u g
  | 0, r, ⟨h1, h2, h3⟩, h => by
    rw [res_eta r, h1, h2, h3] at h; exact absurd h (Nat.lt_irrefl 0)
  | n + 1, _, ⟨r₁, r₂, _, rfl, h1, h2⟩, h => by
    rw [Res.tok_rsum] at h
    by_cases e : 0 < r₁.tok γ u g
    · exact ⟨n, r₁, h1, e⟩
    · exact sepN_tok h2 (by omega)

/-- A part holds no more tokens than the sum. -/
theorem sepN_tok_le {f : Nat → FAssn} : ∀ {n : Nat} {r : Res} {j : Nat}, sepN n f r → j < n →
    ∃ rj, f j rj ∧ rj.tok γ u g ≤ r.tok γ u g
  | 0, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | n + 1, _, j, ⟨r₁, r₂, _, rfl, h1, h2⟩, hj => by
    by_cases hjn : j = n
    · subst hjn; exact ⟨r₁, h1, by rw [Res.tok_rsum]; omega⟩
    · obtain ⟨rj, hf, hle⟩ := sepN_tok_le (j := j) h2 (by omega)
      exact ⟨rj, hf, by rw [Res.tok_rsum]; omega⟩

/-- **The tokens next to the authority**: at most one for a thread, and it is the ledger's. -/
theorem Holds.tokOk {m : Mem} {r X : Res} (hh : Holds m r (rsum X (authRes γ M))) (u : Nat)
    (g : GRegion) : r.tok γ u g + X.tok γ u g ≤ 1 ∧ (0 < r.tok γ u g + X.tok γ u g → M u = some g) := by
  have hv := hh.ghost.1.1.1 γ
  have e : (r.gh.add (X.gh.add (Ghost.at γ (GCell.auth1 0 M none)))).led γ =
      (GCell.auth1 0 M none).add ((r.gh.led γ).add (X.gh.led γ)) := by
    rw [← Ghost.add_assoc, Ghost.add_comm]
    simp [Ghost.add, Ghost.at]
  rw [show (r.gh.add (rsum X (authRes γ M)).gh).led γ = _ from e] at hv
  exact (GCell.valid_auth1_add.mp hv).2.1 u g

/-- **A change of the ledger's cell in the rest**, which the tokens around it allow. -/
theorem Holds.ledger {m : Mem} {r X : Res} {c c' : GCell}
    (hh : Holds m r (rsum X ⟨FHeap.empty, Know.none, Ghost.at γ c⟩))
    (h : (c.add ((r.gh.led γ).add (X.gh.led γ))).Valid →
      (c'.add ((r.gh.led γ).add (X.gh.led γ))).Valid ∧
      ∀ e p, (∃ M, 0 < (c'.add ((r.gh.led γ).add (X.gh.led γ))).auth (e, M, p)) ↔
        (∃ M, 0 < (c.add ((r.gh.led γ).add (X.gh.led γ))).auth (e, M, p))) :
    Holds m r (rsum X ⟨FHeap.empty, Know.none, Ghost.at γ c'⟩) := by
  have e : ∀ c, r.gh.add (X.gh.add (Ghost.at γ c)) = (Ghost.at γ c).add (r.gh.add X.gh) := fun c => by
    rw [← Ghost.add_assoc, Ghost.add_comm]
  obtain ⟨hd, hm, hk, hkF, h1, h2, h3, h4⟩ := hh
  have h1' : Ghost.Ok (Ghost.at γ c) (r.gh.add X.gh) := by unfold Ghost.Ok at h1 ⊢; rw [← e]; exact h1
  obtain ⟨h5, h6⟩ := Ghost.Ok.update (g := r.gh.add X.gh) h h1'
  refine ⟨hd, hm, hk, hkF, ?_, ?_, h3, h4⟩
  · unfold Ghost.Ok at h5 ⊢
    show Ghost.Valid (r.gh.add (X.gh.add (Ghost.at γ c'))) ∧ Ghost.Fin _
    rw [e]; exact h5
  · show ExtTrue m (r.gh.add (X.gh.add (Ghost.at γ c')))
    rw [e]; refine h6 m ?_; rw [← e]; exact h2

/-! ## The ledger beside the parts -/

namespace FOwned

variable {own : ThreadId → Res} {X r : Res} {m : Mem} {t : ThreadId}

/-- A token in a part is the ledger's. -/
theorem tok_mem (ho : FOwned own (rsum X (authRes γ M)) m) {v : ThreadId}
    (h : 0 < (own v).tok γ u g) : M u = some g := by
  by_cases hv : v < m.threads.size
  · obtain ⟨rR, -, -, hh⟩ := ho.part hv
    have hh : Holds m (own v) (rsum rR (rsum X (authRes γ M))) := hh
    rw [← rsum_assoc] at hh
    exact (hh.tokOk u g).2 (by omega)
  · have h0 := ho.outside v (Nat.le_of_not_lt hv)
    rw [res_eta (own v), h0.1, h0.2.1, h0.2.2] at h
    exact absurd h (Nat.lt_irrefl 0)

/-- A thread whose part holds a token exists. -/
theorem lt_of_tok {rO : Res} (ho : FOwned own rO m) {v : ThreadId} (h : 0 < (own v).tok γ u g) :
    v < m.threads.size := Classical.byContradiction fun hv => by
  have h0 := ho.outside v (Nat.le_of_not_lt hv)
  rw [res_eta (own v), h0.1, h0.2.1, h0.2.2] at h
  exact absurd h (Nat.lt_irrefl 0)

/-- **A thread's tokens are in one part.** -/
theorem tok_unique (ho : FOwned own (rsum X (authRes γ M)) m) {v w : ThreadId} {g' : GRegion}
    (hv : 0 < (own v).tok γ u g) (hw : 0 < (own w).tok γ u g') : v = w := by
  obtain rfl : g = g' := Option.some.inj ((ho.tok_mem hv).symm.trans (ho.tok_mem hw))
  refine Classical.byContradiction fun hne => ?_
  obtain ⟨rR, hR, -, hh⟩ := ho.part (ho.lt_of_tok hv)
  have hh : Holds m (own v) (rsum rR (rsum X (authRes γ M))) := hh
  rw [← rsum_assoc] at hh
  obtain ⟨rj, hf, hle⟩ := sepN_tok_le (γ := γ) (u := u) (g := g) hR (ho.lt_of_tok hw)
  have hne' : ¬ @Eq Nat w v := fun e => hne e.symm
  simp only [partsBut, hne', ↓reduceIte] at hf
  cases hf
  have := (hh.tokOk u g).1
  rw [Res.tok_rsum] at this
  omega

/-- **The ledger's map changes** to one that still records every token that a part holds. -/
theorem ledgerMap (ho : FOwned own (rsum X (authRes γ M)) m) (hX : ∀ u g, X.tok γ u g = 0)
    (h : ∀ v u g, 0 < (own v).tok γ u g → M' u = some g) :
    FOwned own (rsum X (authRes γ M')) m := by
  obtain ⟨rT, hT, hh⟩ := ho.holds
  refine ⟨⟨rT, hT, hh.ledger fun hv => ?_⟩, ho.owns, ho.outside, ho.csize, ho.conc, ho.noCur⟩
  obtain ⟨h1, h2, h3, h4⟩ := GCell.valid_auth1_add.mp hv
  refine ⟨GCell.valid_auth1_add.mpr ⟨h1, fun i g => ⟨(h2 i g).1, fun hp => ?_⟩, h3, h4⟩, fun e p => ?_⟩
  · have hp : 0 < rT.tok γ i g + X.tok γ i g := hp
    rw [hX, Nat.add_zero] at hp
    obtain ⟨j, rj, hf, hj⟩ := sepN_tok hT hp
    cases hf
    exact h _ _ _ hj
  · rw [GCell.ls_auth1_add, GCell.ls_auth1_add]

/-- A part and the rest exchange ledger cells: no byte moves. -/
theorem moveLedger {a a' rO rO' : Res} (ho : FOwned own rO m) (ht : t < m.threads.size)
    (hd : FHeap.Disjoint a'.heap rO'.heap) (ha : own t = a) (he : rsum a' rO' = rsum a rO)
    (hx : a'.excl = a.excl) (hs : a'.shared = a.shared) : FOwned (upd own t a') rO' m :=
  ho.move ht hd (by rw [ha]; exact he)
    ⟨by rw [hx, ← ha]; exact (ho.owns t ht).1, by rw [hs, ← ha]; exact (ho.owns t ht).2⟩

/-- **A new token** for thread `u`, which has none: it is in `t`'s part. -/
theorem issue (ho : FOwned own (rsum X (authRes γ M)) m) (hX : ∀ u g, X.tok γ u g = 0)
    (ht : t < m.threads.size) (hu : M u = none) (g : GRegion) :
    FOwned (upd own t (rsum (own t) (tokRes γ u g))) (rsum X (authRes γ (M.set u (some g)))) m := by
  have hno : ∀ v g', (own v).tok γ u g' = 0 := fun v g' => Nat.eq_zero_of_not_pos fun h => by
    rw [ho.tok_mem h] at hu; cases hu
  have ho₁ : FOwned own (rsum X (authRes γ (M.set u (some g)))) m := ho.ledgerMap hX fun v i g' h => by
    have hi := ho.tok_mem h
    rw [GMap.set_ne _ _ (fun e => by rw [e, hu] at hi; cases hi)]; exact hi
  obtain ⟨rT, hT, hh⟩ := ho₁.holds
  -- the authority with the token, in the rest
  have ho₂ : FOwned own (rsum X ⟨FHeap.empty, Know.none,
      Ghost.at γ ((GCell.auth1 0 (M.set u (some g)) none).add (GCell.frag1 0 u g))⟩) m := by
    refine ⟨⟨rT, hT, hh.ledger fun hv => ?_⟩, ho.owns, ho.outside, ho.csize, ho.conc, ho.noCur⟩
    obtain ⟨h1, h2, h3, h4⟩ := GCell.valid_auth1_add.mp hv
    have h0 : ∀ g', ((rT.gh.led γ).add (X.gh.led γ)).frag (0, u, g') = 0 := fun g' =>
      Nat.eq_zero_of_not_pos fun hp => by
        have hp : 0 < rT.tok γ u g' + X.tok γ u g' := hp
        rw [hX, Nat.add_zero] at hp
        obtain ⟨j, rj, hf, hj⟩ := sepN_tok hT hp
        cases hf
        rw [hno] at hj; exact absurd hj (Nat.lt_irrefl 0)
    rw [GCell.add_assoc]
    refine ⟨GCell.valid_auth1_add.mpr ?_, fun e p => ?_⟩
    · rw [GCell.frag1_add]
      refine ⟨h1, fun i g' => ?_, fun e i g' he => ?_, h4⟩
      · by_cases e : ((0 : Nat), i, g') = (0, u, g)
        · obtain ⟨-, rfl, rfl⟩ : (0 : Nat) = 0 ∧ i = u ∧ g' = g := by simpa using e
          simp only [↓reduceIte, h0]
          exact ⟨Nat.le_refl _, fun _ => GMap.set_same ..⟩
        · simp only [e, ↓reduceIte, Nat.zero_add]; exact h2 i g'
      · have hne : (e, i, g') ≠ (0, u, g) := fun h => by cases h; exact absurd he (Nat.lt_irrefl _)
        simp only [hne, ↓reduceIte, Nat.zero_add]; exact h3 e i g' he
    · rw [GCell.ls_auth1_add, GCell.ls_auth1_add, GCell.frag1_add_auth]
  refine ho₂.moveLedger (a := own t) ht ?_ rfl ?_ (Res.owned_ledger _ _ _).2.1
    (Res.owned_ledger _ _ _).2.2
  · show FHeap.Disjoint ((own t).heap ∪ FHeap.empty) (X.heap ∪ FHeap.empty)
    rw [FHeap.union_empty, FHeap.union_empty]
    obtain ⟨_, -, hd, hp⟩ := ho₁.part ht
    have := (FHeap.disjoint_union_right.mp hp.disj).2
    exact (FHeap.disjoint_union_right.mp this).1
  · have ac : ∀ a b c d : Ghost, (a.add b).add (c.add d) = a.add (c.add (d.add b)) := fun a b c d => by
      rw [Ghost.add_assoc, Ghost.add_comm b, Ghost.add_assoc]
    rw [← Ghost.at_add]
    simp only [rsum, FHeap.union_empty, Know.union_none, ac]

/-- **A token is spent**: `t` gives it up, and the ledger forgets thread `u`. -/
theorem spend (ho : FOwned own (rsum X (authRes γ M)) m) (hX : ∀ u g, X.tok γ u g = 0)
    (ht : t < m.threads.size) (hr : own t = rsum r (tokRes γ u g)) :
    FOwned (upd own t r) (rsum X (authRes γ (M.set u none))) m := by
  have hut : 0 < (own t).tok γ u g := by rw [hr, Res.tok_rsum, Res.tok_tokRes]; simp
  have hM := ho.tok_mem hut
  have h1t : (own t).tok γ u g ≤ 1 := by
    obtain ⟨rR, -, -, hh⟩ := ho.part ht
    have hh : Holds m (own t) (rsum rR (rsum X (authRes γ M))) := hh
    rw [← rsum_assoc] at hh
    have := (hh.tokOk u g).1; omega
  -- the token in the rest
  have ho₁ : FOwned (upd own t r) (rsum X ⟨FHeap.empty, Know.none,
      Ghost.at γ ((GCell.auth1 0 M none).add (GCell.frag1 0 u g))⟩) m := by
    refine ho.moveLedger (a := own t) ht ?_ rfl ?_
      (by rw [hr]; exact (Res.owned_ledger _ _ _).2.1.symm)
      (by rw [hr]; exact (Res.owned_ledger _ _ _).2.2.symm)
    · obtain ⟨_, -, hd, hp⟩ := ho.part ht
      have := (FHeap.disjoint_union_right.mp (hr ▸ hp.disj)).2
      have := (FHeap.disjoint_union_left.mp this).1
      exact this
    · rw [hr, ← Ghost.at_add]
      simp only [rsum, FHeap.union_empty, Know.union_none, Ghost.add_assoc]
      congr 1
      rw [← Ghost.add_assoc X.gh, Ghost.add_comm (X.gh.add _) (Ghost.at γ (GCell.frag1 0 u g))]
  obtain ⟨rT, hT, hh⟩ := ho₁.holds
  have ho₂ : FOwned (upd own t r) (rsum X (authRes γ M)) m := by
    refine ⟨⟨rT, hT, hh.ledger fun hv => ?_⟩, ho₁.owns, ho.outside |> fun _ => ho₁.outside, ho.csize,
      ho.conc, ho₁.noCur⟩
    rw [GCell.add_assoc] at hv ⊢
    obtain ⟨h1, -, -, h2, h3, h4⟩ := GCell.valid_pair hv
    exact ⟨GCell.valid_auth1_add.mpr ⟨h1, h2, h3, h4⟩, fun e p => by
      rw [GCell.ls_auth1_add, GCell.ls_auth1_add, GCell.frag1_add_auth]⟩
  refine ho₂.ledgerMap hX fun v i g' hp => ?_
  have hi := ho₂.tok_mem hp
  by_cases e : i = u
  · subst e
    obtain rfl : g = g' := Option.some.inj (hM.symm.trans hi)
    exfalso
    by_cases hv : v = t
    · subst hv
      rw [upd_self] at hp
      rw [hr, Res.tok_rsum, Res.tok_tokRes, ite_eq_left rfl] at h1t
      omega
    · rw [upd_ne _ _ hv] at hp
      exact hv (ho.tok_unique hp hut)
  · rw [GMap.set_ne _ _ e]; exact hi

end FOwned

/-! ## Who holds a token may use the handle -/

/-- The spawn of thread `u` happened before thread `v`'s clock. -/
def Mem.BornLe (m : Mem) (u v : ThreadId) : Prop :=
  ∃ b, m.born[u]? = some b ∧ VClock.le b (m.clocks[v]!) = true

theorem Mem.BornLe.mono {m m' : Mem} {u v w : ThreadId} (h : m.BornLe u v)
    (hb : ∀ b, m.born[u]? = some b → m'.born[u]? = some b)
    (hc : VClock.le (m.clocks[v]!) (m'.clocks[w]!) = true) : m'.BornLe u w :=
  let ⟨b, h1, h2⟩ := h
  ⟨b, hb b h1, VClock.le_trans h2 hc⟩

/-- A thread that the spawn of `u` happened before may consume the open handle of `u`. -/
theorem Mem.BornLe.handleOpen {m : Mem} {rec : ThreadRec} (h : m.BornLe u m.current)
    (hr : m.threads[u]? = some rec) (hj : rec.joined = false) (hn : rec.joiner = none := by exact rfl)
    (hg : rec.gated = false := by exact rfl) : Thread.handleOpen m u = true := by
  obtain ⟨b, hb, hc⟩ := h
  have hng : m.isGated u = false := by simp [Mem.isGated, hr, hg]
  simp [Thread.handleOpen, hr, hj, hn, hng, hb, hc]

/-- **Each token of the ledger is in a thread's part, and a right in that of a thread that may use
it** (module doc). -/
def RightsCov (γ : Nat) (M : GMap) (own : ThreadId → Res) (m : Mem) : Prop :=
  ∀ u g, M u = some g → ∃ v, 0 < (own v).tok γ u g ∧ (g ≠ JoinRight.doneCode → m.BornLe u v)

/-- Each right in a part may be used by its holder. -/
def RightsOk (γ : Nat) (own : ThreadId → Res) (m : Mem) : Prop :=
  ∀ v u g, 0 < (own v).tok γ u g → g ≠ JoinRight.doneCode → m.BornLe u v

/-- Each right moves to a thread that happens after its holder. -/
theorem RightsOk.mono {own own' : ThreadId → Res} {m m' : Mem} (hk : RightsOk γ own m)
    (hb : ∀ (u : Nat) b, m.born[u]? = some b → m'.born[u]? = some b)
    (h : ∀ v u g, 0 < (own' v).tok γ u g → g ≠ JoinRight.doneCode →
      ∃ w, 0 < (own w).tok γ u g ∧ VClock.le (m.clocks[w]!) (m'.clocks[v]!) = true) :
    RightsOk γ own' m' := fun v u g hv hg =>
  let ⟨_, hw, hc⟩ := h v u g hv hg
  (hk _ u g hw hg).mono (hb u) hc

namespace RightsCov

variable {own : ThreadId → Res} {X r : Res} {m m' : Mem} {t : ThreadId}

/-- The holder may use its right. -/
theorem ok (hc : RightsCov γ M own m) (ho : FOwned own (rsum X (authRes γ M)) m) : RightsOk γ own m :=
  fun v u g h hg => by
    obtain ⟨w, hw, hb⟩ := hc u g (ho.tok_mem h)
    rw [ho.tok_unique h hw]; exact hb hg

/-- **A step of thread `t`** to the part `r`: the holders stay, so each may still use its right. -/
theorem step (hc : RightsCov γ M own m) (ho : FOwned own (rsum X (authRes γ M)) m)
    (ho' : FOwned (upd own t r) (rsum X (authRes γ M)) m')
    (hb : m'.born = m.born) (hg : ∀ v : Nat, VClock.le (m.clocks[v]!) (m'.clocks[v]!) = true) :
    RightsOk γ (upd own t r) m' := fun v u g h hne => by
  obtain ⟨w, hw, hbw⟩ := hc u g (ho'.tok_mem h)
  have hwv : v = w := by
    by_cases hv : v = t
    · by_cases hw' : w = t
      · rw [hv, hw']
      · exact ho'.tok_unique h (by rw [upd_ne _ _ hw']; exact hw)
    · rw [upd_ne _ _ hv] at h; exact ho.tok_unique h hw
  rw [hwv]; exact (hbw hne).mono (fun b h => hb ▸ h) (hg w)

/-- **The ledger forgets the tokens that no part holds**; the others are covered. -/
theorem refit (ho : FOwned own (rsum X (authRes γ M)) m) (hX : ∀ u g, X.tok γ u g = 0)
    (hk : RightsOk γ own m) : ∃ M', (∀ u, M' u = none ∨ M' u = M u) ∧
      FOwned own (rsum X (authRes γ M')) m ∧ RightsCov γ M' own m := by
  classical
  let M' : GMap := fun u => if ∃ v g, 0 < (own v).tok γ u g then M u else none
  have h1 : ∀ v u g, 0 < (own v).tok γ u g → M' u = some g := fun v u g h => by
    show (if _ then _ else _) = _
    rw [ite_eq_left ⟨v, g, h⟩]; exact ho.tok_mem h
  refine ⟨M', fun u => ?_, ho.ledgerMap hX h1, fun u g h => ?_⟩
  · show (if _ then _ else _) = _ ∨ (if _ then _ else _) = _
    split
    · exact .inr rfl
    · exact .inl rfl
  · have h : (if ∃ v g, 0 < (own v).tok γ u g then M u else none) = some g := h
    split at h
    · rename_i he
      obtain ⟨v, g', hv⟩ := he
      obtain rfl : g' = g := Option.some.inj ((ho.tok_mem hv).symm.trans h)
      exact ⟨v, hv, hk v u g' hv⟩
    · cases h

end RightsCov
end Zig
