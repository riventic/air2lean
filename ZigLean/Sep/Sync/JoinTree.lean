import ZigLean.Sep.Thread.JoinRight

/-!
# The threads of a program that spawns, joins and detaches, against the thread table

- **A thread's state** (`FJ`): it runs, with the promise `K` it ends with, its children that it may
  still join, each with its promise, the thread for which it waits in a join, and the children whose
  join right it gave away; or it has ended.
- **A thread's place** (`JoinAt`): a level and whether it is a leaf. A thread spawned into the
  spawner's list has the spawner's place; one whose right becomes a token (`joinRight`) has the place
  that the table `prom` gives the token's name.
- **The order of the joins** (`FJ.Below`): a thread waits only for one of a higher level, or of its own
  level that is later. So no joins make a circle, whoever holds the handles (`FJ.Rel.noCycle`), and
  every thread has a rank (`FJ.rank`).
- **A leaf spawns nothing.** Only a leaf may be detached: `main`'s end then finds every thread joined
  or detached (`FJ.Rel.allConsumed`), as a detached thread leaves none behind that nobody joined.
- `FJ.Rel` relates the states, the ledger of the join rights and the thread table. It asks nothing
  of a token that is gone (`FJ.Rel.mono`), so a thread may drop one; the thread it was for then
  stays in its spawner's list of rights given away, and the spawner needs the receipt (`joinDone`) to
  end.
-/

namespace Zig

open FAssn Conc Conc.Proto

/-- **A thread's place** in the order of the joins (module doc). The level is a rational, so there is a
place between any two. -/
structure JoinAt where
  lvl : Rat := 0
  /-- It spawns no thread, so it may be detached. -/
  leaf : Bool := false

/-- **A thread's state** (module doc). -/
inductive FJ where
  /-- No such thread. -/
  | none
  /-- It runs: its promise; its children whose handles it has, with their promises; `w`: the thread
  whose handle it consumed, for which it waits, with its promise; its place; `gv`: its children whose
  join right it gave away. -/
  | run (K : FAssn) (kids : List (ThreadId × FAssn)) (w : Option (ThreadId × FAssn) := none)
      (a : JoinAt := {}) (gv : List ThreadId := [])
  /-- It has ended and kept its promise. -/
  | fin (K : FAssn) (a : JoinAt := {})

namespace FJ

/-- A thread's promise and place, which it has for its whole life. -/
def sig : FJ → Option (FAssn × JoinAt)
  | .none => Option.none
  | .run K _ _ a _ => some (K, a)
  | .fin K a => some (K, a)

@[simp, grind =] theorem sig_none : sig .none = Option.none := rfl
@[simp, grind =] theorem sig_run {K ks w a gv} : sig (.run K ks w a gv) = some (K, a) := rfl
@[simp, grind =] theorem sig_fin {K a} : sig (.fin K a) = some (K, a) := rfl

/-- Thread `t` at the place `a` may wait for thread `u` at the place `b` (module doc). -/
def Below (a : JoinAt) (t : ThreadId) (b : JoinAt) (u : ThreadId) : Prop :=
  a.lvl < b.lvl ∨ (a.lvl = b.lvl ∧ t < u)

/-- **The threads' states `Y`, the ledger `M` of the join rights and the thread table `T`** (module
doc); `prom`: the promise and the place that a right's name stands for. -/
structure Rel (prom : Nat → FAssn × JoinAt) (M : GMap) (Y : ThreadId → FJ) (T : Array ThreadRec) :
    Prop where
  root : T[0]? = some { spawner := 0, joined := true }
  lt : ∀ u, Y u ≠ .none → u < T.size
  /-- A joined thread does not run; a detached one may, and is a leaf. -/
  live : ∀ u K ks w a gv, Y u = .run K ks w a gv → u ≠ 0 →
    ∃ r, T[u]? = some r ∧ (r.joined = true → r.released = true ∧ a.leaf = true)
  leaf : ∀ t K ks w a gv, Y t = .run K ks w a gv → a.leaf = true → ks = [] ∧ gv = []
  /-- A child in the list has an open handle and no token. -/
  kid : ∀ t K ks w a gv, Y t = .run K ks w a gv → ∀ u R, (u, R) ∈ ks → t < u ∧
    T[u]? = some { spawner := t, joined := false } ∧ (Y u).sig = some (R, a) ∧ M u = Option.none
  nodup : ∀ t K ks w a gv, Y t = .run K ks w a gv → (ks.map Prod.fst).Nodup
  /-- The thread for which `t` waits: `t` consumed its handle. -/
  wait : ∀ t K ks u R a gv, Y t = .run K ks (some (u, R)) a gv → M u = Option.none ∧ ∃ s b,
    T[u]? = some { spawner := s, joined := false, joiner := some t } ∧ (Y u).sig = some (R, b) ∧
      Below a t b u
  /-- The right to join `u`: its handle is open, and `u` keeps the promise that the name stands for. -/
  right : ∀ u k, M u = some (JoinRight.code k) →
    ∃ s, T[u]? = some { spawner := s, joined := false } ∧ (Y u).sig = some (prom k)
  done : ∀ u, M u = some JoinRight.doneCode → ∃ r, T[u]? = some r ∧ r.joined = true
  dom : ∀ u g, M u = some g → g = JoinRight.doneCode ∨ ∃ k, g = JoinRight.code k
  /-- The spawner of an unjoined thread is an earlier one that runs, and it knows the thread. -/
  all : ∀ u r, T[u]? = some r → r.joined = false → r.spawner < u ∧ ∃ K ks w a gv,
    Y r.spawner = .run K ks w a gv ∧ a.leaf = false ∧
      ((∃ R, (u, R) ∈ ks) ∨ u ∈ gv ∨ ∃ R, w = some (u, R))
  waiter : ∀ u r j, T[u]? = some r → r.joined = false → r.joiner = some j →
    ∃ K ks R a gv, Y j = .run K ks (some (u, R)) a gv

namespace Rel

variable {prom : Nat → FAssn × JoinAt} {M M' : GMap} {Y : ThreadId → FJ} {T T' : Array ThreadRec}
  {t u : ThreadId} {K R : FAssn} {ks ks' : List (ThreadId × FAssn)} {a : JoinAt} {gv : List ThreadId}
  {k : Nat}

theorem start : Rel prom GMap.empty (upd (fun _ => .none) 0 (.run K [] Option.none a)) #[{ spawner := 0, joined := true }] := by
  have h1 : ∀ (u : Nat) r, (#[{ spawner := 0, joined := true }] : Array ThreadRec)[u]? = some r → u = 0 ∧ r.joined = true := by
    intro u r h
    obtain rfl : u = 0 := Nat.lt_one_iff.mp (Array.getElem?_eq_some_iff.mp h).1
    cases h; exact ⟨rfl, rfl⟩
  have h2 : ∀ u K' ks' w b gv, upd (fun _ => FJ.none) 0 (.run K [] Option.none a) u = .run K' ks' w b gv →
      u = 0 ∧ ks' = [] ∧ w = Option.none ∧ gv = [] := by
    intro u K' ks' w b gv h
    unfold upd at h; split at h
    · cases h; exact ⟨by assumption, rfl, rfl, rfl⟩
    · cases h
  constructor <;> grind [GMap.empty, upd]

theorem mono (h : Rel prom M Y T) (hM : ∀ u, M' u = Option.none ∨ M' u = M u) : Rel prom M' Y T := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  constructor <;> grind

/-- The table after a write of `u`'s record. -/
theorem set_get {rec : ThreadRec} (hu : u < T.size) (v : ThreadId) :
    (T.set! u rec)[v]? = if v = u then some rec else T[v]? := by
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]; grind

theorem push_get {rec : ThreadRec} (v : ThreadId) :
    (T.push rec)[v]? = if v = T.size then some rec else T[v]? := by
  rw [Array.getElem?_push]

theorem size_none (h : Rel prom M Y T) : M T.size = Option.none ∧ Y T.size = .none := by
  have : T[T.size]? = Option.none := Array.getElem?_eq_none (Nat.le_refl _)
  refine ⟨?_, Classical.byContradiction fun e => Nat.lt_irrefl _ (h.lt _ e)⟩
  cases hM : M T.size with
  | none => rfl
  | some g =>
    rcases h.dom _ _ hM with rfl | ⟨k, rfl⟩
    · obtain ⟨_, hr, -⟩ := h.done _ hM
      rw [this] at hr; cases hr
    · obtain ⟨_, hr, -⟩ := h.right _ _ hM
      rw [this] at hr; cases hr

theorem spawn (h : Rel prom M Y T) (hy : Y t = .run K ks Option.none a gv) (hl : a.leaf = false) :
    Rel prom M (upd (upd Y T.size (.run R [] Option.none a)) t (.run K ((T.size, R) :: ks) Option.none a gv))
      (T.push { spawner := t, joined := false }) := by
  have hT := fun v => push_get (T := T) (rec := { spawner := t, joined := false }) v
  have hsz : (T.push { spawner := t, joined := false }).size = T.size + 1 := Array.size_push ..
  obtain ⟨hMc, hYc⟩ := h.size_none
  have hlt : ∀ (v : Nat) r, T[v]? = some r → v < T.size := fun v r h => (Array.getElem?_eq_some_iff.mp h).1
  have htl := h.lt t (by rw [hy]; nofun)
  have hY : ∀ v, upd (upd Y T.size (.run R [] Option.none a)) t (.run K ((T.size, R) :: ks) Option.none a gv) v =
      if v = t then .run K ((T.size, R) :: ks) Option.none a gv else if v = T.size then .run R [] Option.none a else Y v :=
    fun v => rfl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  generalize upd (upd Y T.size (.run R [] Option.none a)) t (.run K ((T.size, R) :: ks) Option.none a gv) = Y' at *
  generalize T.push { spawner := t, joined := false } = T' at *
  generalize T.size = c at *
  have hs : ∀ v, v ≠ c → (Y' v).sig = (Y v).sig := by grind
  have hsc : (Y' c).sig = some (R, a) := by grind
  have hTc := (hT c).trans (ite_eq_left rfl)
  have hYt := (hY t).trans (ite_eq_left rfl)
  constructor
  · clear h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs; grind
  · clear h1 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs; grind
  · clear h1 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs; grind
  · clear h1 h3 h5 h6 h7 h8 h9 h10 h11 h12 hs; grind
  · clear h1 h3 h4 h6 h7 h8 h9 h10 h11 h12; grind
  · clear h1 h3 h4 h7 h8 h9 h10 h11 h12 hs; intro t' K' ks' w' a' gv' hy'
    by_cases e : t' = t
    · subst e; rw [hY, ite_eq_left rfl] at hy'; cases hy'
      rw [List.map_cons, List.nodup_cons]
      exact ⟨by grind, h6 _ _ _ _ _ _ hy⟩
    · grind
  · clear h1 h3 h4 h5 h6 h8 h9 h10 h11 h12; grind
  · clear h1 h3 h4 h5 h6 h7 h9 h10 h11 h12; grind
  · clear h1 h3 h4 h5 h6 h7 h8 h10 h11 h12 hs; grind
  · exact h10
  · intro u r hu hj
    by_cases e : u = c
    · subst e; rw [hTc] at hu; cases hu
      exact ⟨htl, _, _, _, _, _, hYt, hl, .inl ⟨R, List.mem_cons_self ..⟩⟩
    · rw [hT, ite_eq_right e] at hu
      obtain ⟨q1, _, _, _, _, _, q2, q3, q4⟩ := h11 u r hu hj
      by_cases e' : r.spawner = t
      · rw [e'] at q1 q2 ⊢
        rw [hy] at q2; cases q2
        exact ⟨q1, _, _, _, _, _, hYt, hl, by grind⟩
      · have e2 : r.spawner ≠ c := fun e2 => by rw [e2, hYc] at q2; cases q2
        exact ⟨q1, _, _, _, _, _, by rw [hY, ite_eq_right e', ite_eq_right e2]; exact q2, q3, q4⟩
  · clear h1 h3 h4 h5 h6 h7 h8 h9 h10 h11 hs; grind

/-- `t` spawns a child whose right it holds as a token. -/
theorem spawnRight (h : Rel prom M Y T) (hy : Y t = .run K ks Option.none a gv) (hl : a.leaf = false) :
    Rel prom (M.set T.size (some (JoinRight.code k)))
      (upd (upd Y T.size (.run (prom k).1 [] Option.none (prom k).2)) t (.run K ks Option.none a (T.size :: gv)))
      (T.push { spawner := t, joined := false }) := by
  have hT := fun v => push_get (T := T) (rec := { spawner := t, joined := false }) v
  have hsz : (T.push { spawner := t, joined := false }).size = T.size + 1 := Array.size_push ..
  obtain ⟨hMc, hYc⟩ := h.size_none
  have hlt : ∀ (v : Nat) r, T[v]? = some r → v < T.size := fun v r h => (Array.getElem?_eq_some_iff.mp h).1
  have htl := h.lt t (by rw [hy]; nofun)
  have hY : ∀ v, upd (upd Y T.size (.run (prom k).1 [] Option.none (prom k).2)) t
      (.run K ks Option.none a (T.size :: gv)) v =
      if v = t then .run K ks Option.none a (T.size :: gv) else
        if v = T.size then .run (prom k).1 [] Option.none (prom k).2 else Y v :=
    fun v => rfl
  have hM : ∀ v, (M.set T.size (some (JoinRight.code k))) v = if v = T.size then some (JoinRight.code k) else M v :=
    fun v => rfl
  have hcd := @JoinRight.code_ne
  have hci := @JoinRight.code_inj
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  generalize upd (upd Y T.size _) t _ = Y' at *
  generalize M.set T.size _ = M' at *
  generalize T.push { spawner := t, joined := false } = T' at *
  generalize T.size = c at *
  have hs : ∀ v, v ≠ c → (Y' v).sig = (Y v).sig := by grind
  have hsc : (Y' c).sig = some (prom k) := by grind
  have hTc := (hT c).trans (ite_eq_left rfl)
  have hYt := (hY t).trans (ite_eq_left rfl)
  constructor
  · clear h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs; grind
  · clear h1 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs; grind
  · clear h1 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs; grind
  · clear h1 h3 h5 h6 h7 h8 h9 h10 h11 h12 hs; grind
  · clear h1 h3 h4 h6 h7 h8 h9 h10 h11 h12; grind
  · clear h1 h3 h4 h7 h8 h9 h10 h11 h12 hs; grind
  · clear h1 h3 h4 h5 h6 h8 h9 h10 h11 h12; grind
  · clear h1 h3 h4 h5 h6 h7 h9 h10 h11 h12; grind
  · clear h1 h3 h4 h5 h6 h7 h8 h10 h11 h12 hs; grind
  · clear h1 h3 h4 h5 h6 h7 h8 h9 h11 h12 hs; grind
  · intro u r hu hj
    by_cases e : u = c
    · subst e; rw [hTc] at hu; cases hu
      exact ⟨htl, _, _, _, _, _, hYt, hl, .inr (.inl (List.mem_cons_self ..))⟩
    · rw [hT, ite_eq_right e] at hu
      obtain ⟨q1, _, _, _, _, _, q2, q3, q4⟩ := h11 u r hu hj
      by_cases e' : r.spawner = t
      · rw [e'] at q1 q2 ⊢
        rw [hy] at q2; cases q2
        exact ⟨q1, _, _, _, _, _, hYt, hl, by grind⟩
      · have e2 : r.spawner ≠ c := fun e2 => by rw [e2, hYc] at q2; cases q2
        exact ⟨q1, _, _, _, _, _, by rw [hY, ite_eq_right e', ite_eq_right e2]; exact q2, q3, q4⟩
  · clear h1 h3 h4 h5 h6 h7 h8 h9 h10 h11 hs; grind

/-- `t` consumes the handle of its child `u` (a join call), for which it then waits. -/
theorem claim (h : Rel prom M Y T) (hy : Y t = .run K ks Option.none a gv)
    (hp : ks.Perm ((u, R) :: ks')) :
    Rel prom M (upd Y t (.run K ks' (some (u, R)) a gv))
      (T.set! u { spawner := t, joined := false, joiner := some t }) := by
  have hm : (u, R) ∈ ks := hp.mem_iff.mpr (List.mem_cons_self ..)
  have hm' : ∀ k, k ∈ ks ↔ k = (u, R) ∨ k ∈ ks' := fun k => by rw [hp.mem_iff, List.mem_cons]
  have hnd : u ∉ ks'.map Prod.fst ∧ (ks'.map Prod.fst).Nodup :=
    List.nodup_cons.mp ((hp.map Prod.fst).nodup_iff.mp (h.nodup _ _ _ _ _ _ hy))
  have hnm : ∀ R', (u, R') ∉ ks' := fun R' h => hnd.1 (List.mem_map.mpr ⟨_, h, rfl⟩)
  obtain ⟨htu, hru, hsu, hMu⟩ := h.kid _ _ _ _ _ _ hy _ _ hm
  have hul : u < T.size := (Array.getElem?_eq_some_iff.mp hru).1
  have hT := fun v => set_get (T := T) (rec := { spawner := t, joined := false, joiner := some t }) hul v
  have hsz : (T.set! u { spawner := t, joined := false, joiner := some t }).size = T.size := by simp
  have hY : ∀ v, upd Y t (.run K ks' (some (u, R)) a gv) v =
      if v = t then .run K ks' (some (u, R)) a gv else Y v := fun v => rfl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  generalize upd Y t _ = Y' at *
  generalize T.set! u _ = T' at *
  have hYt := (hY t).trans (ite_eq_left rfl)
  have hs : ∀ v, (Y' v).sig = (Y v).sig := by grind
  constructor
  · clear h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs; grind
  · clear h1 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs; grind
  · clear h1 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs; grind
  · clear h1 h3 h5 h6 h7 h8 h9 h10 h11 h12 hs; grind
  · clear h1 h3 h4 h6 h7 h8 h9 h10 h11 h12; grind
  · clear h1 h3 h4 h7 h8 h9 h10 h11 h12 hs; grind
  · clear h1 h3 h4 h5 h6 h8 h9 h10 h11 h12; grind [Below]
  · clear h1 h3 h4 h5 h6 h7 h9 h10 h11 h12; grind
  · clear h1 h3 h4 h5 h6 h7 h8 h10 h11 h12 hs; grind
  · exact h10
  · clear h1 h3 h4 h5 h6 h7 h8 h9 h10 h12 hs; grind
  · clear h1 h3 h4 h5 h6 h7 h8 h9 h10 h11 hs; grind

/-- `t` consumes the handle of `u` with its right: the ledger's token is spent. -/
theorem claimRight (h : Rel prom M Y T) (hy : Y t = .run K ks Option.none a gv)
    (hM : M u = some (JoinRight.code k)) (hl : a.lvl < (prom k).2.lvl) {s : ThreadId}
    (hr : T[u]? = some { spawner := s, joined := false }) :
    Rel prom (M.set u Option.none) (upd Y t (.run K ks (some (u, (prom k).1)) a gv))
      (T.set! u { spawner := s, joined := false, joiner := some t }) := by
  have hul : u < T.size := (Array.getElem?_eq_some_iff.mp hr).1
  have hT := fun v => set_get (T := T) (rec := { spawner := s, joined := false, joiner := some t }) hul v
  have hsz : (T.set! u { spawner := s, joined := false, joiner := some t }).size = T.size := by simp
  have hY : ∀ v, upd Y t (.run K ks (some (u, (prom k).1)) a gv) v =
      if v = t then .run K ks (some (u, (prom k).1)) a gv else Y v := fun v => rfl
  have hM' : ∀ v, (M.set u Option.none) v = if v = u then Option.none else M v := fun v => rfl
  have hsu : (Y u).sig = some (prom k) := let ⟨_, _, h⟩ := h.right _ _ hM; h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  generalize upd Y t _ = Y' at *
  generalize T.set! u _ = T' at *
  generalize M.set u _ = M' at *
  have hYt := (hY t).trans (ite_eq_left rfl)
  have hs : ∀ v, (Y' v).sig = (Y v).sig := by grind
  constructor
  · clear h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs; grind
  · clear h1 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs; grind
  · clear h1 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs; grind
  · clear h1 h3 h5 h6 h7 h8 h9 h10 h11 h12 hs; grind
  · clear h1 h3 h4 h6 h7 h8 h9 h10 h11 h12; grind
  · clear h1 h3 h4 h7 h8 h9 h10 h11 h12 hs; grind
  · clear h1 h3 h4 h5 h6 h8 h9 h10 h11 h12; grind [Below]
  · clear h1 h3 h4 h5 h6 h7 h9 h10 h11 h12; grind
  · clear h1 h3 h4 h5 h6 h7 h8 h10 h11 h12 hs; grind
  · clear h1 h3 h4 h5 h6 h7 h8 h9 h11 h12 hs; grind
  · clear h1 h3 h4 h5 h6 h7 h8 h9 h10 h12 hs; grind
  · clear h1 h3 h4 h5 h6 h7 h8 h9 h10 h11 hs; grind

/-- `t` waited for `u`, which has ended: `u` is joined. With `M' = M.set u doneCode` the ledger records
it. -/
theorem join (h : Rel prom M Y T) (hy : Y t = .run K ks (some (u, R)) a gv)
    (hyu : ∃ R' b, Y u = .fin R' b) (hM' : ∀ v, M' v = M v ∨ (v = u ∧ M' v = some JoinRight.doneCode))
    {s : ThreadId} (hr : T[u]? = some { spawner := s, joined := false, joiner := some t }) :
    Rel prom M' (upd Y t (.run K ks Option.none a gv))
      (T.set! u { spawner := s, joined := true, joiner := some t }) := by
  have hul : u < T.size := (Array.getElem?_eq_some_iff.mp hr).1
  have hT := fun v => set_get (T := T) (rec := { spawner := s, joined := true, joiner := some t }) hul v
  have hsz : (T.set! u { spawner := s, joined := true, joiner := some t }).size = T.size := by simp
  have hY : ∀ v, upd Y t (.run K ks Option.none a gv) v =
      if v = t then .run K ks Option.none a gv else Y v := fun v => rfl
  have hcd := @JoinRight.code_ne
  have hMu := (h.wait _ _ _ _ _ _ _ hy).1
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  generalize upd Y t _ = Y' at *
  generalize T.set! u _ = T' at *
  have hYt := (hY t).trans (ite_eq_left rfl)
  have hs : ∀ v, (Y' v).sig = (Y v).sig := by grind
  have hut : u ≠ t := by grind
  constructor
  · clear h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs; grind
  · clear h1 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs; grind
  · clear h1 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs; grind
  · clear h1 h3 h5 h6 h7 h8 h9 h10 h11 h12 hs; grind
  · clear h1 h3 h4 h6 h7 h8 h9 h10 h11 h12; grind
  · clear h1 h3 h4 h7 h8 h9 h10 h11 h12 hs; grind
  · clear h1 h3 h4 h5 h6 h8 h9 h10 h11 h12; grind
  · clear h1 h3 h4 h5 h6 h7 h9 h10 h11 h12; grind
  · clear h1 h3 h4 h5 h6 h7 h8 h10 h11 h12 hs; grind
  · clear h1 h3 h4 h5 h6 h7 h8 h9 h11 h12 hs; grind
  · clear h1 h3 h4 h5 h6 h7 h8 h9 h10 h12 hs; grind
  · clear h1 h3 h4 h5 h6 h7 h8 h9 h10 h11 hs; grind

/-- The holder of `u`'s right detaches it: `u`'s place is a leaf. -/
theorem detach (h : Rel prom M Y T) (hM : M u = some (JoinRight.code k)) (hl : (prom k).2.leaf = true)
    {s : ThreadId} (hr : T[u]? = some { spawner := s, joined := false }) :
    Rel prom (M.set u (some JoinRight.doneCode)) Y
      (T.set! u { spawner := s, joined := true, released := true }) := by
  have hul : u < T.size := (Array.getElem?_eq_some_iff.mp hr).1
  have hT := fun v => set_get (T := T) (rec := { spawner := s, joined := true, released := true }) hul v
  have hsz : (T.set! u { spawner := s, joined := true, released := true }).size = T.size := by simp
  have hM' : ∀ v, (M.set u (some JoinRight.doneCode)) v = if v = u then some JoinRight.doneCode else M v :=
    fun v => rfl
  have hcd := @JoinRight.code_ne
  have hsu : (Y u).sig = some (prom k) := let ⟨_, _, h⟩ := h.right _ _ hM; h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  generalize T.set! u _ = T' at *
  generalize M.set u _ = M' at *
  constructor
  · clear h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12; grind
  · clear h1 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12; grind
  · clear h1 h4 h5 h6 h7 h8 h9 h10 h11 h12; grind
  · exact h4
  · clear h1 h3 h4 h6 h7 h8 h9 h10 h11 h12; grind
  · exact h6
  · clear h1 h3 h4 h5 h6 h8 h9 h10 h11 h12; grind
  · clear h1 h3 h4 h5 h6 h7 h9 h10 h11 h12; grind
  · clear h1 h3 h4 h5 h6 h7 h8 h10 h11 h12; grind
  · clear h1 h3 h4 h5 h6 h7 h8 h9 h11 h12; grind
  · clear h1 h3 h4 h5 h6 h7 h8 h9 h10 h12; grind
  · clear h1 h3 h4 h5 h6 h7 h8 h9 h10 h11; grind

/-- A running thread that joined its children, and knows that the others' handles are consumed, ends. -/
theorem fin (h : Rel prom M Y T) (hy : Y t = .run K [] Option.none a gv)
    (hg : ∀ u ∈ gv, M u = some JoinRight.doneCode) : Rel prom M (upd Y t (.fin K a)) T := by
  have hY : ∀ v, upd Y t (.fin K a) v = if v = t then .fin K a else Y v := fun v => rfl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  generalize upd Y t _ = Y' at *
  have hYt := (hY t).trans (ite_eq_left rfl)
  have hs : ∀ v, (Y' v).sig = (Y v).sig := by grind
  constructor
  · exact h1
  · clear h1 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs; grind
  · clear h1 h4 h5 h6 h7 h8 h9 h10 h11 h12 hs; grind
  · clear h1 h3 h5 h6 h7 h8 h9 h10 h11 h12 hs; grind
  · clear h1 h3 h4 h6 h7 h8 h9 h10 h11 h12; grind
  · clear h1 h3 h4 h5 h7 h8 h9 h10 h11 h12 hs; grind
  · clear h1 h3 h4 h5 h6 h8 h9 h10 h11 h12; grind
  · clear h1 h3 h4 h5 h6 h7 h9 h10 h11 h12; grind
  · exact h9
  · exact h10
  · clear h1 h3 h4 h5 h6 h7 h8 h10 h12 hs; grind
  · clear h1 h3 h4 h5 h6 h7 h8 h9 h10 h11 hs; grind

/-- **`main` at its end joined or detached every thread**: the ancestors of an unjoined thread all
run, up to a child of `main`. -/
theorem allConsumed {m : Mem} (h : Rel prom M Y m.threads) (hy : Y 0 = .run K [] Option.none a gv)
    (hg : ∀ u ∈ gv, M u = some JoinRight.doneCode) : ∀ r ∈ m.threads, r.joined = true := by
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
      obtain ⟨hlt, K₁, ks₁, w₁, a₁, gv₁, hs, hl, hc⟩ := h.all u r hr hj
      by_cases h0 : r.spawner = 0
      · rw [h0, hy] at hs; cases hs
        rcases hc with ⟨_, hc⟩ | hc | ⟨_, hc⟩
        · cases hc
        · obtain ⟨r', hr', hj'⟩ := h.done u (hg u hc)
          rw [hr] at hr'; cases hr'; rw [hj] at hj'; cases hj'
        · cases hc
      · obtain ⟨r', hr', hc'⟩ := h.live _ _ _ _ _ _ hs h0
        have := (hc' (ih _ _ (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hu)) hr')).2
        rw [hl] at this; cases this
  intro r hr
  obtain ⟨u, hu, rfl⟩ := Array.mem_iff_getElem.mp hr
  exact key u u _ (Nat.le_refl _) (Array.getElem?_eq_getElem hu)

end Rel

/-! ### The order of the joins -/

/-- Thread `t` is below thread `u`. -/
def Before (Y : ThreadId → FJ) (t u : ThreadId) : Prop :=
  ∃ K a R b, (Y t).sig = some (K, a) ∧ (Y u).sig = some (R, b) ∧ Below a t b u

theorem Before.trans {Y : ThreadId → FJ} {t u v : ThreadId} (h : Before Y t u) (h' : Before Y u v) :
    Before Y t v := by
  obtain ⟨K, a, R, b, h1, h2, h3⟩ := h
  obtain ⟨_, _, _, c, h1', h2', h3'⟩ := h'
  rw [h2] at h1'; cases h1'
  refine ⟨_, _, _, _, h1, h2', ?_⟩
  unfold Below at *; grind

theorem Before.irrefl {Y : ThreadId → FJ} {t : ThreadId} : ¬ Before Y t t := by
  rintro ⟨K, a, R, b, h1, h2, h3⟩
  rw [h1] at h2; cases h2
  unfold Below at h3; grind

open Classical in
/-- **A thread's rank**: how many of `n` threads are below it. -/
noncomputable def rank (Y : ThreadId → FJ) (n : Nat) (t : ThreadId) : Nat :=
  (List.range n).countP fun v => decide (Before Y v t)

theorem rank_lt {Y : ThreadId → FJ} {n : Nat} {t u : ThreadId} (h : Before Y t u) (ht : t < n) :
    rank Y n t < rank Y n u := by
  have key : ∀ l : List Nat, t ∈ l →
      l.countP (fun v => @decide (Before Y v t) (Classical.propDecidable _)) <
        l.countP (fun v => @decide (Before Y v u) (Classical.propDecidable _)) := by
    intro l
    have hle : ∀ l : List Nat, l.countP (fun v => @decide (Before Y v t) (Classical.propDecidable _)) ≤
        l.countP (fun v => @decide (Before Y v u) (Classical.propDecidable _)) := fun l =>
      List.countP_mono_left fun v _ hv => by simpa using Before.trans (by simpa using hv) h
    induction l with
    | nil => intro h; cases h
    | cons x l ih =>
      intro hm
      have hx : Before Y x t → Before Y x u := fun hx => hx.trans h
      rw [List.countP_cons, List.countP_cons]
      rcases List.mem_cons.mp hm with rfl | hm
      · have := hle l
        simp only [Before.irrefl, h, decide_false, decide_true]
        simp; omega
      · have := ih hm
        by_cases hx' : Before Y x t
        · simp [hx', hx hx']; exact this
        · simp only [hx', decide_false]
          simp; omega
  exact key _ (List.mem_range.mpr ht)

/-- The joins go up the ranks: no circle. -/
theorem Rel.noCycle {prom : Nat → FAssn × JoinAt} {M : GMap} {Y : ThreadId → FJ} {m : Mem}
    (h : Rel prom M Y m.threads) (t : ThreadId) : Thread.joinCycle m t = false :=
  joinCycle_of_rank (rank Y m.threads.size) (fun x j r hr hj hn => by
    obtain ⟨K, ks, R, a, gv, hy⟩ := h.waiter _ _ _ hr hj hn
    obtain ⟨-, s, b, -, hs, hb⟩ := h.wait _ _ _ _ _ _ _ hy
    exact rank_lt ⟨K, a, R, b, by rw [hy]; rfl, hs, hb⟩ (h.lt j (by rw [hy]; nofun))) t

end FJ
end Zig
