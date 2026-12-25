import ZigLean.Sep.Fsym.AutoWP
import ZigLean.Sep.Sync.ScWords

/-!
# Fork and join over owned parts

A program whose threads own their parts and only spawn and join: it shares no word that a thread
writes, no lock and no futex. The protocol is stated once, for every such program, any number of
threads and any tree of spawns. It is `ScWords` without a word (`ForkJoin`): the threads' parts are
apart (`FOwned`), and read shares may be split among threads at a spawn and gathered again at a join
(`Mem.Held`).

- **A contract per spawn target**, `C tgt B K`: a child that runs `tgt` starts with a part that
  satisfies `B` and ends with one that satisfies `K`. A target may have many (one for each argument,
  value and fraction).
- **A thread's state** (`FJ`): it runs, with the promise `K` it ends with and its children that it did
  not join, each with its promise; or it has ended. `FJ.Rel` relates the states to the thread table.
- **The rules**, for every contract `C`: `wp_step` (a thread's own code: a thread triple on its part;
  `wp_free` for a free), `wp_spawn` (it splits its part, `EUpd`, and gives the child's half), `wp_join`
  (it gets the child's promise), and `wp_spawn_upd`/`wp_join_upd`, which also turn a part into read
  shares before a spawn or back after a join (`EUpd.pts_halves`, `EUpd.halves_pts`). The caller passes
  them to `fsym` with the contract of each spawn; the planner finds the parts.
- **The results over every schedule**, `results` and `results_start` (a program without globals): a
  run that returns gives a value with `main`'s post, and no run gives an error (no data race, no
  deadlock, no panic, no thread left without a join), from the targets' contracts (`kid_of_triple`)
  and `main`'s walk.

A program that also shares `seq_cst` words is `ScWords`; one with a lock is `FLock`.
-/

namespace Zig

open FAssn Conc Conc.Proto

/-- **A thread's state** (module doc). -/
inductive FJ where
  /-- No such thread. -/
  | none
  /-- It runs: its promise, and its children that it did not join, with theirs; `w`: the child whose
  handle it consumed, for which it waits. -/
  | run (K : FAssn) (kids : List (ThreadId × FAssn)) (w : Option ThreadId := none)
  /-- It has ended and kept its promise. -/
  | fin (K : FAssn)

namespace FJ

/-- **The threads' states and the thread table**: a child in a running thread's list is a later thread
which that thread spawned and nobody joined, and runs or has ended with the promise in the list; the
list has every such child once. The parent of an unjoined thread runs: a thread ends when it joined
its children. -/
structure Rel (Y : ThreadId → FJ) (T : Array ThreadRec) : Prop where
  root : T[0]? = some { spawner := 0, joined := true }
  sp : ∀ (u : ThreadId) r, T[u]? = some r → r.spawner ≤ u
  lt : ∀ u, Y u ≠ .none → u < T.size
  live : ∀ u K ks w, Y u = .run K ks w → u ≠ 0 → (T[u]?).map (·.joined) = some false
  kid : ∀ t K ks w, Y t = .run K ks w → ∀ k ∈ ks, t < k.1 ∧
    T[k.1]? = some { spawner := t, joined := false, joiner := if w = some k.1 then some t else Option.none } ∧
      ((∃ ks' w', Y k.1 = .run k.2 ks' w') ∨ Y k.1 = .fin k.2)
  nodup : ∀ t K ks w, Y t = .run K ks w → (ks.map Prod.fst).Nodup
  all : ∀ (u : ThreadId) r, T[u]? = some r → r.joined = false →
    ∃ K ks w, Y r.spawner = .run K ks w ∧ ∃ k ∈ ks, k.1 = u

namespace Rel

variable {Y : ThreadId → FJ} {T : Array ThreadRec} {t u : ThreadId} {K R : FAssn}
  {ks ks' : List (ThreadId × FAssn)} {w : Option ThreadId}

/-- One thread, at the start. -/
theorem start : Rel (upd (fun _ => .none) 0 (.run K [])) #[{ spawner := 0, joined := true }] := by
  have h0 : ∀ u K' ks' w, upd (fun _ => FJ.none) 0 (.run K []) u = .run K' ks' w → u = 0 ∧ ks' = [] :=
    fun u K' ks' w h => by
      by_cases e : u = 0
      · subst e; rw [upd_self] at h; cases h; exact ⟨rfl, rfl⟩
      · rw [upd_ne _ _ e] at h; cases h
  refine ⟨rfl, fun u r hr => ?_, fun u h => ?_, fun u _ _ _ h hu => absurd (h0 _ _ _ _ h).1 hu,
    fun t _ _ _ h k hk => ?_, fun t _ _ _ h => ?_, fun u r hr hj => ?_⟩
  · obtain rfl : u = 0 := Nat.lt_one_iff.mp (Array.getElem?_eq_some_iff.mp hr).1
    cases hr; exact Nat.le_refl _
  · by_cases e : u = 0
    · subst e; exact Nat.one_pos
    · rw [upd_ne _ _ e] at h; exact absurd rfl h
  · rw [(h0 _ _ _ _ h).2] at hk; cases hk
  · rw [(h0 _ _ _ _ h).2]; exact .nil
  · have := (Array.getElem?_eq_some_iff.mp hr).1
    obtain rfl : u = 0 := Nat.lt_one_iff.mp this
    cases hr; cases hj

/-- A child of `t` in its list is no other thread's. -/
theorem kid_ne (h : Rel Y T) (hy : Y t = .run K ks w) {k : ThreadId × FAssn} (hk : k ∈ ks)
    {v : ThreadId} {K' : FAssn} {ks₁ : List (ThreadId × FAssn)} {w₁ : Option ThreadId}
    (hv : Y v = .run K' ks₁ w₁)
    (hvt : v ≠ t) {k' : ThreadId × FAssn} (hk' : k' ∈ ks₁) : k'.1 ≠ k.1 := fun e => by
  have h1 := (h.kid _ _ _ _ hy k hk).2.1
  have h2 := (h.kid _ _ _ _ hv k' hk').2.1
  rw [e, h1] at h2
  exact hvt (congrArg ThreadRec.spawner (Option.some.inj h2)).symm

/-- `t` spawns a child with the promise `R`. -/
theorem spawn (h : Rel Y T) (hy : Y t = .run K ks) :
    Rel (upd (upd Y T.size (.run R [])) t (.run K ((T.size, R) :: ks)))
      (T.push { spawner := t, joined := false }) := by
  have ht : t < T.size := h.lt t (by rw [hy]; nofun)
  have htc : t ≠ T.size := Nat.ne_of_lt ht
  have hold : ∀ {u : ThreadId}, u < T.size →
      (T.push { spawner := t, joined := false })[u]? = T[u]? := fun hu => by
    rw [Array.getElem?_push, if_neg (Nat.ne_of_lt hu)]
  have hnew : (T.push { spawner := t, joined := false })[T.size]? =
      some { spawner := t, joined := false } := by simp
  -- a state of another thread is its old one, or the child's
  have hst : ∀ v, v ≠ t → v ≠ T.size →
      upd (upd Y T.size (.run R [])) t (.run K ((T.size, R) :: ks)) v = Y v := fun v h1 h2 => by
    rw [upd_ne _ _ h1, upd_ne _ _ h2]
  have hsc : upd (upd Y T.size (.run R [])) t (.run K ((T.size, R) :: ks)) T.size = .run R [] := by
    rw [upd_ne _ _ (Ne.symm htc), upd_self]
  -- an old child runs or has ended as before
  have hkid : ∀ (k : ThreadId × FAssn), k.1 < T.size →
      ((∃ ks' w', Y k.1 = .run k.2 ks' w') ∨ Y k.1 = .fin k.2) →
      (∃ ks' w', upd (upd Y T.size (.run R [])) t (.run K ((T.size, R) :: ks)) k.1 =
          .run k.2 ks' w') ∨
        upd (upd Y T.size (.run R [])) t (.run K ((T.size, R) :: ks)) k.1 = .fin k.2 :=
    fun k hk hs => by
      by_cases e : k.1 = t
      · rw [e, hy] at hs
        rcases hs with ⟨_, _, hs⟩ | hs
        · cases hs; exact .inl ⟨_, _, by rw [e, upd_self]⟩
        · cases hs
      · rw [hst _ e (Nat.ne_of_lt hk)]; exact hs
  refine ⟨by rw [hold (Nat.lt_of_le_of_lt (Nat.zero_le _) ht)]; exact h.root,
    fun u r hr => ?_, fun u hu => ?_,
    fun u K' ks' w' hu h0 => ?_, fun v K' ks' w' hv k hk => ?_, fun v K' ks' w' hv => ?_,
    fun u r hr hj => ?_⟩
  · by_cases e : u = T.size
    · subst e; rw [hnew] at hr; cases hr; exact Nat.le_of_lt ht
    · have := (Array.getElem?_eq_some_iff.mp hr).1
      rw [Array.size_push] at this
      rw [hold (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ this) e)] at hr
      exact h.sp u r hr
  · rw [Array.size_push]
    by_cases e : u = T.size
    · subst e; exact Nat.lt_succ_self _
    · refine Nat.lt_succ_of_lt ?_
      by_cases e' : u = t
      · subst e'; exact ht
      · rw [hst u e' e] at hu; exact h.lt u hu
  · by_cases e : u = T.size
    · subst e; rw [hnew]; rfl
    · by_cases e' : u = t
      · subst e'; rw [hold ht]; exact h.live _ _ _ _ hy h0
      · rw [hst u e' e] at hu
        rw [hold (h.lt u (by rw [hu]; nofun))]; exact h.live _ _ _ _ hu h0
  · by_cases e : v = t
    · subst e
      rw [upd_self] at hv; cases hv
      rcases List.mem_cons.mp hk with rfl | hk
      · exact ⟨ht, hnew, .inl ⟨[], Option.none, hsc⟩⟩
      · obtain ⟨h1, h2, h3⟩ := h.kid _ _ _ _ hy k hk
        have hl := (Array.getElem?_eq_some_iff.mp h2).1
        exact ⟨h1, by rw [hold hl]; exact h2, hkid k hl h3⟩
    · by_cases e' : v = T.size
      · subst e'; rw [hsc] at hv; cases hv; cases hk
      · rw [hst v e e'] at hv
        obtain ⟨h1, h2, h3⟩ := h.kid _ _ _ _ hv k hk
        have hl := (Array.getElem?_eq_some_iff.mp h2).1
        exact ⟨h1, by rw [hold hl]; exact h2, hkid k hl h3⟩
  · by_cases e : v = t
    · subst e
      rw [upd_self] at hv; cases hv
      refine List.nodup_cons.mpr ⟨fun hm => ?_, h.nodup _ _ _ _ hy⟩
      obtain ⟨k, hk, hk'⟩ := List.mem_map.mp hm
      have := (Array.getElem?_eq_some_iff.mp (h.kid _ _ _ _ hy k hk).2.1).1
      rw [show k.1 = T.size from hk'] at this
      exact Nat.lt_irrefl _ this
    · by_cases e' : v = T.size
      · subst e'; rw [hsc] at hv; cases hv; exact .nil
      · rw [hst v e e'] at hv; exact h.nodup _ _ _ _ hv
  · by_cases eu : u = T.size
    · subst eu
      rw [hnew] at hr; cases hr
      exact ⟨_, _, _, upd_self _ _ _, _, List.mem_cons_self .., rfl⟩
    · have hul : u < T.size := by
        have := (Array.getElem?_eq_some_iff.mp hr).1
        rw [Array.size_push] at this
        exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ this) eu
      rw [hold hul] at hr
      obtain ⟨K', ks₁, w₁, hs, k, hk, hk'⟩ := h.all u r hr hj
      by_cases e : r.spawner = t
      · rw [e] at hs ⊢
        rw [hy] at hs; cases hs
        exact ⟨_, _, _, upd_self _ _ _, k, List.mem_cons_of_mem _ hk, hk'⟩
      · exact ⟨K', ks₁, w₁,
          by rw [hst _ e (Nat.ne_of_lt (h.lt _ (by rw [hs]; nofun)))]; exact hs, k, hk, hk'⟩

/-- `t` consumes the handle of its child `u`, for which it then waits (a join call). -/
theorem claim (h : Rel Y T) (hy : Y t = .run K ks) (hm : (u, R) ∈ ks) :
    Rel (upd Y t (.run K ks (some u)))
      (T.set! u { spawner := t, joined := false, joiner := some t }) := by
  have ht : t < T.size := h.lt t (by rw [hy]; nofun)
  obtain ⟨htu, hru, -⟩ := h.kid _ _ _ _ hy _ hm
  replace htu : t < u := htu
  replace hru : T[u]? = some { spawner := t, joined := false } := hru
  have hul : u < T.size := (Array.getElem?_eq_some_iff.mp hru).1
  have hold : ∀ {v : ThreadId}, v ≠ u →
      (T.set! u { spawner := t, joined := false, joiner := some t })[v]? = T[v]? := fun hv => by
    rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne (Ne.symm hv)]
  have hnew : (T.set! u { spawner := t, joined := false, joiner := some t })[u]? =
      some { spawner := t, joined := false, joiner := some t } := by
    rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt hul]
  have hsz : (T.set! u { spawner := t, joined := false, joiner := some t }).size = T.size := by
    rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
  have hkid : ∀ k : ThreadId × FAssn,
      ((∃ ks' w', Y k.1 = .run k.2 ks' w') ∨ Y k.1 = .fin k.2) →
      (∃ ks₁ w', upd Y t (.run K ks (some u)) k.1 = .run k.2 ks₁ w') ∨
        upd Y t (.run K ks (some u)) k.1 = .fin k.2 :=
    fun k hs => by
      by_cases e : k.1 = t
      · rw [e, hy] at hs
        rcases hs with ⟨_, _, hs⟩ | hs
        · cases hs; exact .inl ⟨_, _, by rw [e, upd_self]⟩
        · cases hs
      · rw [upd_ne _ _ e]; exact hs
  refine ⟨by rw [hold (Nat.ne_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) htu))]; exact h.root,
    fun v r hr => ?_, fun v hv => ?_, fun v K' ks₁ w' hv h0 => ?_, fun v K' ks₁ w' hv k hk => ?_,
    fun v K' ks₁ w' hv => ?_, fun v r hr hj => ?_⟩
  · by_cases e : v = u
    · subst e; rw [hnew] at hr; cases hr; exact Nat.le_of_lt htu
    · rw [hold e] at hr; exact h.sp v r hr
  · rw [hsz]
    by_cases e : v = t
    · subst e; exact ht
    · rw [upd_ne _ _ e] at hv; exact h.lt v hv
  · by_cases e : v = u
    · subst e; rw [hnew]; rfl
    · rw [hold e]
      by_cases e' : v = t
      · subst e'; exact h.live _ _ _ _ hy h0
      · rw [upd_ne _ _ e'] at hv; exact h.live _ _ _ _ hv h0
  · by_cases e : v = t
    · subst e
      rw [upd_self] at hv; cases hv
      obtain ⟨h1, h2, h3⟩ := h.kid _ _ _ _ hy k hk
      refine ⟨h1, ?_, hkid k h3⟩
      by_cases e : k.1 = u
      · rw [e, hnew, ite_eq_left rfl]
      · rw [hold e, h2, ite_eq_right nofun, ite_eq_right fun h => e (Option.some.inj h).symm]
    · rw [upd_ne _ _ e] at hv
      obtain ⟨h1, h2, h3⟩ := h.kid _ _ _ _ hv k hk
      exact ⟨h1, by rw [hold (h.kid_ne hy hm hv e hk)]; exact h2, hkid k h3⟩
  · by_cases e : v = t
    · subst e; rw [upd_self] at hv; cases hv; exact h.nodup _ _ _ _ hy
    · rw [upd_ne _ _ e] at hv; exact h.nodup _ _ _ _ hv
  · have key : ∀ r', T[v]? = some r' → r'.joined = false → r'.spawner = r.spawner →
        ∃ K₁ ks₁ w₁, upd Y t (.run K ks (some u)) r.spawner = .run K₁ ks₁ w₁ ∧ ∃ k ∈ ks₁, k.1 = v := by
      intro r' hr' hj' hs
      obtain ⟨K₁, ks₁, w₁, h1, h2⟩ := h.all v r' hr' hj'
      rw [hs] at h1
      by_cases e : r.spawner = t
      · rw [e] at h1 ⊢
        rw [hy] at h1; cases h1
        exact ⟨_, _, _, upd_self _ _ _, h2⟩
      · exact ⟨K₁, ks₁, w₁, by rw [upd_ne _ _ e]; exact h1, h2⟩
    by_cases e : v = u
    · subst e; rw [hnew] at hr; cases hr; exact key _ hru rfl rfl
    · rw [hold e] at hr; exact key r hr hj rfl

/-- `t` joins its child `u`, which has ended. -/
theorem join (h : Rel Y T) (hy : Y t = .run K ks (some u)) (hyu : ∃ R', Y u = .fin R')
    (hp : ks.Perm ((u, R) :: ks')) :
    Rel (upd Y t (.run K ks')) (T.set! u { spawner := t, joined := true, joiner := some t }) := by
  have ht : t < T.size := h.lt t (by rw [hy]; nofun)
  have hm : (u, R) ∈ ks := hp.mem_iff.mpr (List.mem_cons_self ..)
  obtain ⟨htu, hru, -⟩ := h.kid _ _ _ _ hy _ hm
  replace htu : t < u := htu
  have hul : u < T.size := (Array.getElem?_eq_some_iff.mp hru).1
  have hut : u ≠ t := Nat.ne_of_gt htu
  have hsub : ∀ k ∈ ks', k ∈ ks := fun k hk => hp.mem_iff.mpr (List.mem_cons_of_mem _ hk)
  have hnd : ((u, R) :: ks').map Prod.fst |>.Nodup := (hp.map _).nodup_iff.mp (h.nodup _ _ _ _ hy)
  have hold : ∀ {v : ThreadId}, v ≠ u →
      (T.set! u { spawner := t, joined := true, joiner := some t })[v]? = T[v]? := fun hv => by
    rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne (Ne.symm hv)]
  have hnew : (T.set! u { spawner := t, joined := true, joiner := some t })[u]? =
      some { spawner := t, joined := true, joiner := some t } := by
    rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt hul]
  have hsz : (T.set! u { spawner := t, joined := true, joiner := some t }).size = T.size := by
    rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
  have hkid : ∀ k : ThreadId × FAssn,
      ((∃ ks' w', Y k.1 = .run k.2 ks' w') ∨ Y k.1 = .fin k.2) →
      (∃ ks₁ w', upd Y t (.run K ks') k.1 = .run k.2 ks₁ w') ∨
        upd Y t (.run K ks') k.1 = .fin k.2 :=
    fun k hs => by
      by_cases e : k.1 = t
      · rw [e, hy] at hs
        rcases hs with ⟨_, _, hs⟩ | hs
        · cases hs; exact .inl ⟨_, _, by rw [e, upd_self]⟩
        · cases hs
      · rw [upd_ne _ _ e]; exact hs
  refine ⟨by rw [hold (Nat.ne_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) htu))]; exact h.root,
    fun v r hr => ?_, fun v hv => ?_, fun v K' ks₁ w' hv h0 => ?_, fun v K' ks₁ w' hv k hk => ?_,
    fun v K' ks₁ w' hv => ?_, fun v r hr hj => ?_⟩
  · by_cases e : v = u
    · subst e; rw [hnew] at hr; cases hr; exact Nat.le_of_lt htu
    · rw [hold e] at hr; exact h.sp v r hr
  · rw [hsz]
    by_cases e : v = t
    · subst e; exact ht
    · rw [upd_ne _ _ e] at hv; exact h.lt v hv
  · by_cases e : v = u
    · subst e
      obtain ⟨_, hf⟩ := hyu
      rw [upd_ne _ _ hut, hf] at hv; cases hv
    · rw [hold e]
      by_cases e' : v = t
      · subst e'; exact h.live _ _ _ _ hy h0
      · rw [upd_ne _ _ e'] at hv; exact h.live _ _ _ _ hv h0
  · by_cases e : v = t
    · subst e
      rw [upd_self] at hv; cases hv
      obtain ⟨h1, h2, h3⟩ := h.kid _ _ _ _ hy k (hsub k hk)
      have hku : k.1 ≠ u := fun e => (List.nodup_cons.mp hnd).1 (List.mem_map.mpr ⟨k, hk, e⟩)
      exact ⟨h1, by rw [hold hku, h2, ite_eq_right fun h => hku (Option.some.inj h).symm, ite_eq_right nofun],
        hkid k h3⟩
    · rw [upd_ne _ _ e] at hv
      obtain ⟨h1, h2, h3⟩ := h.kid _ _ _ _ hv k hk
      exact ⟨h1, by rw [hold (h.kid_ne hy hm hv e hk)]; exact h2, hkid k h3⟩
  · by_cases e : v = t
    · subst e; rw [upd_self] at hv; cases hv; exact (List.nodup_cons.mp hnd).2
    · rw [upd_ne _ _ e] at hv; exact h.nodup _ _ _ _ hv
  · by_cases ew : v = u
    · subst ew; rw [hnew] at hr; cases hr; cases hj
    · rw [hold ew] at hr
      obtain ⟨K₁, ks₁, w₁, hs, k, hk, hk'⟩ := h.all v r hr hj
      by_cases e : r.spawner = t
      · rw [e] at hs ⊢
        rw [hy] at hs; cases hs
        rcases List.mem_cons.mp (hp.mem_iff.mp hk) with rfl | hk
        · exact absurd hk'.symm ew
        · exact ⟨_, _, _, upd_self _ _ _, k, hk, hk'⟩
      · exact ⟨K₁, ks₁, w₁, by rw [upd_ne _ _ e]; exact hs, k, hk, hk'⟩

/-- A running thread that joined its children ends. -/
theorem fin (h : Rel Y T) (hy : Y t = .run K []) : Rel (upd Y t (.fin K)) T := by
  have hst : ∀ {v : ThreadId} {K' : FAssn} {ks₁ : List (ThreadId × FAssn)} {w₁ : Option ThreadId},
      upd Y t (.fin K) v = .run K' ks₁ w₁ → Y v = .run K' ks₁ w₁ := fun {v _ _ _} hv => by
    by_cases e : v = t
    · subst e; rw [upd_self] at hv; cases hv
    · rwa [upd_ne _ _ e] at hv
  refine ⟨h.root, h.sp, fun v hv => ?_, fun v _ _ _ hv => h.live _ _ _ _ (hst hv),
    fun v _ _ _ hv k hk => ?_, fun v _ _ _ hv => h.nodup _ _ _ _ (hst hv), fun v r hr hj => ?_⟩
  · by_cases e : v = t
    · subst e; exact h.lt v (by rw [hy]; nofun)
    · rw [upd_ne _ _ e] at hv; exact h.lt v hv
  · obtain ⟨h1, h2, h3⟩ := h.kid _ _ _ _ (hst hv) k hk
    refine ⟨h1, h2, ?_⟩
    by_cases e : k.1 = t
    · rw [e, hy] at h3
      rcases h3 with ⟨_, _, h3⟩ | h3
      · cases h3; exact .inr (by rw [e, upd_self])
      · cases h3
    · rw [upd_ne _ _ e]; exact h3
  · obtain ⟨K₁, ks₁, w₁, hs, k, hk, hk'⟩ := h.all v r hr hj
    by_cases e : r.spawner = t
    · rw [e, hy] at hs; cases hs; cases hk
    · exact ⟨K₁, ks₁, w₁, by rw [upd_ne _ _ e]; exact hs, k, hk, hk'⟩

/-- An unjoined thread is a later thread than its spawner, which is the only one that waits for it. -/
theorem unjoined (h : Rel Y T) {r : ThreadRec} (hr : T[u]? = some r) (hj : r.joined = false) :
    r.spawner < u ∧ (r.joiner = Option.none ∨ r.joiner = some r.spawner) := by
  obtain ⟨K₁, ks₁, w₁, hs, k, hk, rfl⟩ := h.all u r hr hj
  obtain ⟨h1, h2, -⟩ := h.kid _ _ _ _ hs k hk
  refine ⟨h1, ?_⟩
  rw [hr] at h2
  have := congrArg ThreadRec.joiner (Option.some.inj h2)
  rw [this]; split
  · exact .inr rfl
  · exact .inl rfl

/-- The joins go down the tree: no circle. -/
theorem noCycle {m : Mem} (h : Rel Y m.threads) (t : ThreadId) : Thread.joinCycle m t = false :=
  joinCycle_of_rank id (fun _ j _ hr hj hn => by
    obtain ⟨h1, h2⟩ := h.unjoined hr hj
    rcases h2 with h2 | h2
    · rw [h2] at hn; cases hn
    · rw [h2] at hn; cases hn; exact h1) t

/-- **`main` without a child joined every thread**: the ancestors of an unjoined thread all run, up to
a child of `main`. -/
theorem allConsumed {m : Mem} (h : Rel Y m.threads) (hy : Y 0 = .run K []) : allConsumed m := by
  have key : ∀ n (u : ThreadId) r, u ≤ n → m.threads[u]? = some r → r.joined = true := by
    intro n
    induction n with
    | zero =>
      intro u r hu hr
      obtain rfl : u = 0 := Nat.le_zero.mp hu
      rw [h.root] at hr; cases hr; rfl
    | succ n ih =>
      intro u r hu hr
      refine Classical.byContradiction fun hj => ?_
      replace hj : r.joined = false := by simpa using hj
      obtain ⟨K₁, ks₁, w₁, hs, k, hk, -⟩ := h.all u r hr hj
      have hlt := (h.unjoined hr hj).1
      by_cases h0 : r.spawner = 0
      · rw [h0, hy] at hs; cases hs; cases hk
      · have hl := h.live _ _ _ _ hs h0
        have hle : r.spawner ≤ n := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hu)
        cases e : m.threads[r.spawner]? with
        | none => rw [e] at hl; cases hl
        | some r' => rw [e] at hl; have := ih _ _ hle e; simp [this] at hl
  intro r hr
  obtain ⟨u, hu, rfl⟩ := Array.mem_iff_getElem.mp hr
  exact key u u _ (Nat.le_refl _) (Array.getElem?_eq_getElem hu)

end Rel
end FJ

/-! ## The protocol -/

/-- **The threads' parts without a shared word**: `ScWords` with no word and nothing beside the parts,
and `FJ.Rel` between the threads' states and the thread table. -/
def forkJoin : ScWords Empty FJ where
  bits := nofun
  bytes := nofun
  W := nofun
  apart := nofun
  R Y _ T := FJ.Rel Y T
  live x := ∃ K ks w, x = .run K ks w
  live_ok := fun {_ _ _ u} h ⟨_, _, _, hu⟩ =>
    ⟨h.lt u (by rw [hu]; nofun), fun h0 => h.live u _ _ _ hu h0⟩
  Y := emp

namespace ForkJoin

variable {Tgt σ α : Type} {C : Tgt → FAssn → FAssn → Prop} {G : ThreadId → Res × FJ} {m m' : Mem}
  {t : ThreadId} {r : Res} {n : Nat} {s : σ} {K : FAssn} {ks : List (ThreadId × FAssn)}

/-- **The protocol of the contracts `C`** (module doc), in strict mode: a child starts with a part that
its contract's `B` describes and ends with one that its promise describes. -/
def proto (C : Tgt → FAssn → FAssn → Prop) : Proto Tgt (Res × FJ) where
  inv := forkJoin.Inv
  init tgt g := ∃ B K, C tgt B K ∧ B g.1 ∧ g.2 = .run K []
  fin g := ∃ K, g.2 = .fin K ∧ K g.1
  strict := true
  joins g := ∃ K ks w, g.2 = .run K ks w

theorem isP : forkJoin.Of (proto C) := ⟨fun _ _ => Iff.rfl, rfl⟩

/-- The states of no thread. -/
def G0 : ThreadId → Res × FJ := fun _ => (rnil, .none)

/-- **The start**: the one thread has the part `r`. -/
theorem start (ho : FOwned (upd (fun _ => rnil) 0 r) rnil m)
    (hth : m.threads = #[{ spawner := 0, joined := true }]) :
    (proto C).inv (upd G0 0 (r, .run K [])) m := by
  have ht : 0 < m.threads.size := by rw [hth]; decide
  have hin : ∀ l, ¬ forkJoin.In l := fun _ ⟨i, _⟩ => i.elim
  have hc : cellsAt forkJoin.In m = rnil := by
    unfold cellsAt rnil; congr 1; funext l; exact if_neg (hin l)
  have e : ScWords.own (upd G0 0 (r, .run K [])) m = upd (fun _ => rnil) 0 r := by
    rw [ScWords.own_upd ⟨ht, by simp [joinedB]⟩]
    congr 1; funext u; unfold ScWords.own; split <;> rfl
  refine ⟨⟨rnil, ⟨rfl, rfl, rfl⟩, fun _ _ => rfl, ?_⟩, nofun, nofun, ?_, nofun, nofun, ?_⟩
  · rw [e, hc, rsum_rnil]
    exact ⟨ho, .of_alone (t := 0) ho fun u hu => upd_ne _ _ hu⟩
  · intro u r hr hu _
    have := (Array.getElem?_eq_some_iff.mp hr).1
    rw [hth] at this; exact absurd (Nat.lt_one_iff.mp this) hu
  · rw [upd_snd, hth]; exact .start

/-- The threads' states fit the thread table. -/
theorem rel (hi : (proto C).inv G m) : FJ.Rel (fun u => (G u).2) m.threads :=
  let ⟨_, _, h⟩ := isP.rel hi; h

/-- A stop: the invariant reads no current thread. -/
theorem stop (hi : (proto C).inv G m) (u : ThreadId) : (proto C).inv G { m with current := u } :=
  ScWords.Inv.stop hi u

/-- **A step of a thread's own code**: a thread triple on its part. -/
theorem wp_step {x : MemM α} {Pa : FAssn} {Qa : α → FAssn}
    {Q : α → (ThreadId → Res × FJ) → Mem → Nat → Prop} (ht : FTTriple Pa x Qa)
    (hi : (proto C).inv (upd G t (r, .run K ks)) m) (hc : m.current = t) (hp : Pa r)
    (h : ∀ a m' r', (x.run m).run = some (.ok (a, m')) →
      (proto C).inv (upd G t (r', .run K ks)) m' → Qa a r' → m'.current = t → Q a G m' n) :
    (proto C).WP t (ConcM.liftMem x : ConcM Tgt α) Q G m n :=
  isP.step_wp ⟨_, _, _, rfl⟩ hi hc ht hp nofun fun a m' r' hr hq hc' _ hi' => h a m' r' hr hi' hq hc'

/-- `wp_step` of a `free`: the caller's rule for this command, which `fsym` tries before the raw
`WP.liftMem_free` (`Mem.Freeable`, no part). -/
theorem wp_free {p : Ptr} {Pa : FAssn} {Qa : Unit → FAssn}
    {Q : Unit → (ThreadId → Res × FJ) → Mem → Nat → Prop} (ht : FTTriple Pa (free p) Qa)
    (hi : (proto C).inv (upd G t (r, .run K ks)) m) (hc : m.current = t) (hp : Pa r)
    (h : ∀ m' r', ((free p).run m).run = some (.ok ((), m')) →
      (proto C).inv (upd G t (r', .run K ks)) m' → Qa () r' → m'.current = t → Q () G m' n) :
    (proto C).WP t (ConcM.liftMem (free p) : ConcM Tgt Unit) Q G m n :=
  wp_step ht hi hc hp fun _ => h

/-- **A spawn** of `tgt` with the contract `B`, `R`: the thread splits its part into the child's `B`
and what it keeps, `A` (`hu`: what the planner of `fsym` leaves, with the read share that it keeps);
the child is in its list, with its promise. -/
theorem wp_spawn {tgt : Tgt} {Pa A B R : FAssn} (hC : C tgt B R)
    {Q : Except ErrName ThreadId × σ → (ThreadId → Res × FJ) → Mem → Nat → Prop}
    (hi : (proto C).inv (upd G t (r, .run K ks)) m) (hp : Pa r) (hu : EUpd Pa (B ⋆ A))
    (h : ∀ k G₁ m' r' c, n = k + 1 → (proto C).inv (upd G₁ t (r', .run K ((c, R) :: ks))) m' →
      A r' → m'.current = t → (∀ k ∈ ks, k.1 ≠ c) → Q (.ok c, s) G₁ m' k) :
    (proto C).WP t ((spawnC tgt : CM Tgt σ (Except ErrName ThreadId)).run s) Q G m n := by
  replace hu : EUpd Pa (A ⋆ B) := hu.trans (.of_imp fun _ h => sep_comm h)
  refine WP.spawnC_after fun k hk => ⟨_, hi, fun G₁ m₁ hg hi₁ => ?_⟩
  have key : ∀ c m', (Thread.fork.run { m₁ with current := t }).run = some (.ok (c, m')) →
      ∃ r₁ r₂, A r₁ ∧ B r₂ ∧ m'.current = t ∧ (∀ k ∈ ks, k.1 ≠ c) ∧
        (proto C).inv (upd (upd G₁ c (r₂, .run R [])) t (r₁, .run K ((c, R) :: ks))) m' :=
    fun c m' hf => by
      obtain ⟨hc, hcur, r₁, r₂, h1, h2, hi'⟩ := isP.spawn (.run R [])
        (.run K ((m₁.threads.size, R) :: ks)) ⟨K, ks, _, rfl⟩ hi₁ hg hp hu hf
        fun Y V hy hR => FJ.Rel.spawn hR hy
      refine ⟨r₁, r₂, h1, h2, hcur, fun k hk => ?_, by rw [hc] at hi' ⊢; exact hi'⟩
      have := (Array.getElem?_eq_some_iff.mp
        ((rel hi₁).kid t K ks none (by show (G₁ t).2 = _; rw [hg]) k hk).2.1).1
      rw [hc]; exact Nat.ne_of_lt this
  refine ⟨?_, fun c m' hf => ?_⟩
  · obtain ⟨_, r₂, -, h2, -⟩ := key _ _ (forkWith_run ..)
    exact ⟨(r₂, .run R []), B, R, hC, h2, rfl⟩
  · obtain ⟨r₁, r₂, h1, h2, hc, hne, hi'⟩ := key c m' hf
    exact ⟨(r₂, .run R []), ⟨B, R, hC, h2, rfl⟩, h _ _ _ _ _ hk hi' h1 hc hne⟩

/-- `wp_spawn` after an update `hj` of a part `J` of the thread's (the thread's value in read shares,
`EUpd.pts_halves`): the caller names the update, the planner finds `J`. -/
theorem wp_spawn_upd {tgt : Tgt} {Pa A B R J Y F : FAssn} (hC : C tgt B R) (hj : EUpd J Y)
    {Q : Except ErrName ThreadId × σ → (ThreadId → Res × FJ) → Mem → Nat → Prop}
    (hi : (proto C).inv (upd G t (r, .run K ks)) m) (hp : Pa r) (hJ : EUpd Pa (J ⋆ F))
    (hu : EUpd (Y ⋆ F) (B ⋆ A))
    (h : ∀ k G₁ m' r' c, n = k + 1 → (proto C).inv (upd G₁ t (r', .run K ((c, R) :: ks))) m' →
      A r' → m'.current = t → (∀ k ∈ ks, k.1 ≠ c) → Q (.ok c, s) G₁ m' k) :
    (proto C).WP t ((spawnC tgt : CM Tgt σ (Except ErrName ThreadId)).run s) Q G m n :=
  wp_spawn hC hi hp (hJ.trans (hj.frame.trans hu)) h

/-- **A join** of a child in the thread's list: it gets a part that the child's promise describes, with
the read shares that the two parts gather. -/
theorem wp_join {u : ThreadId} {Pa R : FAssn} {ks' : List (ThreadId × FAssn)}
    {Q : Unit × σ → (ThreadId → Res × FJ) → Mem → Nat → Prop}
    (hi : (proto C).inv (upd G t (r, .run K ks)) m) (hcur : m.current = t)
    (hk : ks.Perm ((u, R) :: ks')) (hp : Pa r)
    (h : ∀ k G₁ m' r', n = k + 1 → (proto C).inv (upd G₁ t (r', .run K ks')) m' → (Pa ⋆ R) r' →
      m'.current = t → Q ((), s) G₁ m' k) :
    (proto C).WP t ((joinC u : CM Tgt σ Unit).run s) Q G m n := by
  have hm : (u, R) ∈ ks := hk.mem_iff.mpr (List.mem_cons_self ..)
  have hlt : t < u := ((rel hi).kid t K ks none (by simp only [upd_self]) _ hm).1
  refine isP.join_wp (.run K ks (some u)) (.run K ks') ⟨_, _, _, rfl⟩ ⟨_, _, _, rfl⟩ (Nat.ne_of_gt hlt)
    (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt)) (fun _ _ => hlt) ⟨_, _, _, rfl⟩ hi hcur
    (fun Y V T hR hy => (hR.kid _ _ _ _ hy _ hm).2.1)
    (fun Y V T hR hy => FJ.Rel.claim hR hy hm)
    (fun Y V T hR hy => by rw [(hR.kid _ _ _ _ hy _ hm).2.1, ite_eq_left rfl])
    (fun Y V m hR _ => hR.noCycle t)
    (fun Y V T g ⟨_, hg, _⟩ hy hyt hR => FJ.Rel.join hR hyt ⟨_, hy.trans hg⟩ hk)
    fun k G₁ m' hn ⟨K', hf, hr⟩ ⟨hy, _, _, hR⟩ hd hc hi' => ?_
  obtain rfl : K' = R := by
    rcases (hR.kid _ _ _ _ hy _ hm).2.2 with ⟨_, _, e⟩ | e
    · exact FJ.noConfusion (e.symm.trans hf)
    · exact (FJ.fin.inj (e.symm.trans hf)).symm
  exact h k G₁ m' _ hn hi' ⟨r, _, hd, rfl, hp, hr⟩ hc

/-- `wp_join` with an update `hj` of a part `J` of what the thread then has (the readers' shares
together, `EUpd.halves_pts`): the caller names the update, the planner finds `J`. -/
theorem wp_join_upd {u : ThreadId} {Pa R J Y F : FAssn} {ks' : List (ThreadId × FAssn)}
    (hj : EUpd J Y) {Q : Unit × σ → (ThreadId → Res × FJ) → Mem → Nat → Prop}
    (hi : (proto C).inv (upd G t (r, .run K ks)) m) (hcur : m.current = t)
    (hk : ks.Perm ((u, R) :: ks')) (hp : Pa r)
    (hJ : EUpd (Pa ⋆ R) (J ⋆ F))
    (h : ∀ k G₁ m' r', n = k + 1 → (proto C).inv (upd G₁ t (r', .run K ks')) m' → (Y ⋆ F) r' →
      m'.current = t → Q ((), s) G₁ m' k) :
    (proto C).WP t ((joinC u : CM Tgt σ Unit).run s) Q G m n :=
  wp_join hi hcur hk hp fun k G₁ m' _ hn hi' hp' hc =>
    let ⟨r', hq, hi'⟩ := isP.eupd ⟨_, _, _, rfl⟩ hi' hc hp' (hJ.trans hj.frame)
    h k G₁ m' r' hn hi' hq hc

/-! ## The threads and the results -/

variable {env : Env} {dispatch : Tgt → ConcM Tgt Unit} {main : ConcM Tgt α} {m₀ : Mem}
  {φ : α → Prop} {fuel : Nat} {o : Nat → Nat}
  (henv : env.spawn = .available)
  (hk : ∀ tgt B K, C tgt B K → ∀ t G m r n, m.current = t → B r →
    (proto C).inv (upd G t (r, .run K [])) m → (proto C).WP t (dispatch tgt)
      (fun _ G' m' _ => ∃ r', K r' ∧ (proto C).inv (upd G' t (r', .run K [])) m') G m n)

include hk in
/-- **A target's contract gives the child's run** (`QKid`). `hk`: a child that starts with a part `B`
keeps the protocol and ends with a part that its promise describes, and joined its own children. -/
theorem kid_wp
    (tgt : Tgt) (g : Res × FJ) (hg : (proto C).init tgt g) (u : ThreadId) (G : ThreadId → Res × FJ)
    (m : Mem) (n : Nat) (_ : 0 < u) (hgu : G u = g) (hi : (proto C).inv G m) :
    (proto C).WP u (dispatch tgt) ((proto C).QKid u) G { m with current := u } n := by
  obtain ⟨B, K, hC, hb, hr⟩ := hg
  obtain ⟨r, _⟩ := g
  cases hr
  refine WP.mono (fun _ G' m' _ ⟨r', hq, hi'⟩ => ?_) (hk tgt B K hC u G _ r n rfl hb (by
    rw [← hgu, upd_same]; exact stop hi u))
  exact ⟨_, isP.move (.fin K) hi' fun _ _ hy h => h.fin hy, ⟨K, rfl, hq⟩⟩

/-- A child whose body is one thread's code: its contract is a thread triple. -/
theorem kid_of_triple {x : MemM α} {B : FAssn} (ht : FTTriple B x (fun _ => K)) (hc : m.current = t)
    (hb : B r) (hi : (proto C).inv (upd G t (r, .run K [])) m) :
    (proto C).WP t (discard (ConcM.liftMem x) : ConcM Tgt Unit)
      (fun _ G' m' _ => ∃ r', K r' ∧ (proto C).inv (upd G' t (r', .run K [])) m') G m n :=
  WP.map (wp_step ht hi hc hb fun _ _ r' _ hi' hq _ => ⟨r', hq, hi'⟩)

include henv hk in
/-- **Every schedule**: from the targets' runs (`kid_wp`) and `main`'s walk, a run that returns gives a
value with `φ` and no run gives an error: no data race, no deadlock, no panic, no thread left without
a join (`Proto.run_sound`, `Proto.run_safe`). -/
theorem results
    (hsz : m₀.threads.size = 1)
    (hmain : ∀ n, (proto C).WP 0 main
      (fun v G m _ => φ v ∧ ∃ r K, (proto C).inv (upd G 0 (r, .run K [])) m) G0
      { m₀ with current := 0 } n) :
    (∀ v m, (Sched.run env dispatch fuel o main m₀).run = some (.ok (v, m)) → φ v) ∧
    ∀ e, e ≠ .stackOverflow → (Sched.run env dispatch fuel o main m₀).run ≠ some (.error e) := by
  have hj : ∀ (v : α) G m (d : Nat), (φ v ∧ ∃ r K, (proto C).inv (upd G 0 (r, .run K [])) m) →
      allConsumed m := fun _ _ _ _ ⟨_, _, _, hi⟩ =>
    (rel hi).allConsumed (by simp only [upd_self]; rfl)
  refine ⟨fun v m hr => ?_, fun e he =>
    (proto C).run_safe env (Proto.of_available henv) dispatch G0 rfl (kid_wp hk) hj hsz hmain he⟩
  obtain ⟨_, _, h, -⟩ := (proto C).run_sound env (Proto.of_available henv) dispatch G0 (kid_wp hk)
    (fun _ => hj) hsz hmain hr
  exact h

include henv hk in
/-- **`results` of a program without globals**: `main` starts with a part of the plain mode,
which allows its allocations. -/
theorem results_start {pl : Placement}
    (hmain : ∀ m r n, m.current = 0 → plain r → (proto C).inv (upd G0 0 (r, .run emp [])) m →
      (proto C).WP 0 main (fun v G m _ => φ v ∧ ∃ r K, (proto C).inv (upd G 0 (r, .run K [])) m)
        G0 m n) :
    (∀ v m, (Sched.run env dispatch fuel o main (Mem.ofGlobals pl [])).run = some (.ok (v, m)) → φ v) ∧
    ∀ e, e ≠ .stackOverflow → (Sched.run env dispatch fuel o main (Mem.ofGlobals pl [])).run ≠
      some (.error e) := by
  obtain ⟨ho, hpl, hth, -⟩ := FOwned.start0_facts (σ := pl) (m := .ofGlobals pl []) rfl
  rw [upd_self] at hpl
  exact results henv hk (by rw [hth]; rfl) fun n => hmain _ _ n rfl hpl (start ho hth)

end ForkJoin
end Zig
