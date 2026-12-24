import FairProgress.Futex
import FairProgress.Proto.Adequacy

/-!
# A futex client with excused turns

`main` spawns a thread that waits at a futex until the word is published, publishes, wakes it and
joins. `futex_returns`: it returns under every weakly fair oracle, whatever waits return without a
wake.
-/

namespace Zig.FutexCx
open Zig Zig.Conc Zig.Conc.Proto


/-! ## The program: the thread waits at the futex until `main` publishes and wakes it -/

/-! ## The reachable memories -/

def Q : Mem := after publish (cur P1 0)
def Qs : Mem := after publish (cur P1s 0)
def Qe : Mem := after look (cur Q 1)
def R : Mem := after (Thread.futexWakePtr w 1 []) (cur Q 0)
def Rs : Mem := after (Thread.futexWakePtr w 1 []) (cur Qs 0)
def Re : Mem := after (Thread.futexWakePtr w 1 []) (cur Qe 0)
def R' : Mem := after look (cur R 1)
def Rs' : Mem := after look (cur Rs 1)

/-- `m` is `X`, except the running thread. -/
def Sim (m : Mem) (l : List Mem) : Prop := ∃ X ∈ l, ∃ c, m = cur X c

/-- `main`'s ghost value counts down its stops; the thread's is `1` until it ends. -/
def Inv (a b : Nat) (m : Mem) : Prop :=
  a = 13 ∧ b = 0 ∧ Sim m [m0] ∨ a = 12 ∧ b = 1 ∧ Sim m [P1, P1s] ∨
  a = 11 ∧ (b = 1 ∧ Sim m [Q, Qs] ∨ b = 0 ∧ Sim m [Q, Qs, Qe]) ∨
  a = 10 ∧ (b = 1 ∧ Sim m [R, Rs] ∨ b = 0 ∧ Sim m [R, Rs, Re, R', Rs'])

/-- `main` is due until it has woken the thread. -/
def proto : Proto Unit Nat where
  inv G m := Inv (G 0) (G 1) m ∧ ∀ u, 2 ≤ u → G u = 0
  init _ g := g = 1
  fin g := g = 0
  strict := true
  joins g := g = 10
  cost := some fun N G => G 0 + if N = 1 then 0 else G 1
  due G u := u = 0 ∧ (G 0 = 11 ∨ G 0 = 12)

/-! ## The steps -/

theorem s_Q : (look.run (cur Q 1)).run = some (.ok (false, Qe)) := run_bool (by decide +kernel)
theorem s_R : (look.run (cur R 1)).run = some (.ok (false, R')) := run_bool (by decide +kernel)
theorem s_Rs : (look.run (cur Rs 1)).run = some (.ok (false, Rs')) := run_bool (by decide +kernel)
theorem s_pub : (publish.run (cur P1 0)).run = some (.ok ((), Q)) := run_unit (by decide +kernel)
theorem s_pubs : (publish.run (cur P1s 0)).run = some (.ok ((), Qs)) := run_unit (by decide +kernel)

/-- What the invariant reads of a memory: the threads, the flag and whether the thread sleeps. -/
def view (m : Mem) : Nat × Nat × Bool × Nat × Bool × Bool :=
  (m.threads.size, m.ticks, m.waiters.any (·.1 == 1), m.waiters.size, m.waiters.any (·.1 == 0),
    Thread.joinValid m 0 1)
theorem v_m0 : view m0 = (1, 0, false, 0, false, false) := by decide +kernel
theorem v_P1 : view P1 = (2, 0, false, 0, false, true) := by decide +kernel
theorem v_P1s : view P1s = (2, 0, true, 1, false, true) := by decide +kernel
theorem v_Q : view Q = (2, 1, false, 0, false, true) := by decide +kernel
theorem v_Qs : view Qs = (2, 1, true, 1, false, true) := by decide +kernel
theorem v_Qe : view Qe = (2, 1, false, 0, false, true) := by decide +kernel
theorem v_R : view R = (2, 1, false, 0, false, true) := by decide +kernel
theorem v_Rs : view Rs = (2, 1, false, 0, false, true) := by decide +kernel
theorem v_Re : view Re = (2, 1, false, 0, false, true) := by decide +kernel
theorem v_R' : view R' = (2, 1, false, 0, false, true) := by decide +kernel
theorem v_Rs' : view Rs' = (2, 1, false, 0, false, true) := by decide +kernel

theorem w_Q : ((Thread.futexWakePtr w 1 []).run (cur Q 0)).run = some (.ok ((), R)) :=
  run_unit (by decide +kernel)
theorem w_Qs : ((Thread.futexWakePtr w 1 []).run (cur Qs 0)).run = some (.ok ((), Rs)) :=
  run_unit (by decide +kernel)
theorem w_Qe : ((Thread.futexWakePtr w 1 []).run (cur Qe 0)).run = some (.ok ((), Re)) :=
  run_unit (by decide +kernel)

/-- The memory after the join, its flag and its thread records. -/
def Joins (m : Mem) : Prop := ((Thread.join 1).run (cur m 0)).run =
    some (.ok ((), after (Thread.join 1) (cur m 0))) ∧
  ((after (Thread.join 1) (cur m 0)).ticks,
    (after (Thread.join 1) (cur m 0)).threads.all (fun r => r.spawner != 0 || r.joined),
    (after (Thread.join 1) (cur m 0)).threads.size) = (1, true, 2)
theorem j_R : Joins R := ⟨run_unit (by decide +kernel), by decide +kernel⟩
theorem j_Rs : Joins Rs := ⟨run_unit (by decide +kernel), by decide +kernel⟩
theorem j_Re : Joins Re := ⟨run_unit (by decide +kernel), by decide +kernel⟩
theorem j_R' : Joins R' := ⟨run_unit (by decide +kernel), by decide +kernel⟩
theorem j_Rs' : Joins Rs' := ⟨run_unit (by decide +kernel), by decide +kernel⟩

theorem view_cur (m : Mem) (c : ThreadId) : view (cur m c) = view m := rfl

theorem sim_view {m : Mem} {l : List Mem} {v} (h : Sim m l) (hl : ∀ X ∈ l, view X = v) : view m = v := by
  obtain ⟨X, hX, c, rfl⟩ := h; rw [view_cur]; exact hl X hX

/-- Every choice list wakes the same threads when at most one waits. -/
theorem wake_cs (m : Mem) (cs : List Nat) (h : m.waiters.size ≤ 1) :
    (Thread.futexWakePtr w 1 cs).run m = (Thread.futexWakePtr w 1 []).run m := by
  have hp : ∀ (l : List ThreadId), l.length ≤ 1 → Thread.wakePick 1 l cs = Thread.wakePick 1 l [] := by
    intro l hl
    match l, hl with
    | [], _ => simp [Thread.wakePick]
    | [a], _ => simp [Thread.wakePick, Nat.mod_one]
  simp only [Thread.futexWakePtr, StateT.run_modify]
  cases m.keyAt w false with
  | none => rfl
  | some k =>
    have hl : ((m.waiters.filter (·.2 == k)).toList.map (·.1)).length ≤ 1 := by
      have := Array.size_filter_le (p := fun x => x.2 == k) (xs := m.waiters)
      simp only [List.length_map, Array.length_toList]; omega
    simp only [Thread.wakeSet, hp _ hl]

/-! ## The protocol proof -/

theorem due_iff (G : ThreadId → Nat) (u : ThreadId) :
    proto.Due G u ↔ u = 0 ∧ (G 0 = 11 ∨ G 0 = 12) := by
  simp only [Due, proto]
  constructor
  · exact fun h => h.1
  · exact fun h => ⟨h, by rw [h.1]; omega⟩

/-- While the thread exists and is not asleep, its wait sleeps before the flag is set and returns
after it. -/
theorem look_cases {a : Nat} {m : Mem} (hi : Inv a 1 m)
    (hq : m.waiters.any (·.1 == 1) = false) :
    (a = 12 ∧ cur m 1 = cur P1 1) ∨
    ∃ Y, (look.run (cur m 1)).run = some (.ok (false, Y)) ∧ Y.ticks = 1 ∧ Y.threads.size = 2 ∧ Inv a 0 Y := by
  have hv : ∀ {X c}, m = cur X c → (view X).2.2.1 = false := by
    rintro X c rfl; exact hq
  have hY : ∀ Y, view Y = (2, 1, false, 0, false, true) → Y.ticks = 1 ∧ Y.threads.size = 2 := by
    intro Y h; simp only [view, Prod.mk.injEq] at h; exact ⟨h.2.1, h.1⟩
  have hc : ∀ Y : Mem, Y.current = 1 → Y = cur Y 1 := by rintro Y h; rw [← h]
  rcases hi with ⟨-, h, -⟩ | ⟨ha, -, X, hX, c, h⟩ | ⟨ha, ⟨-, X, hX, c, h⟩ | ⟨h, -⟩⟩ |
    ⟨ha, ⟨-, X, hX, c, h⟩ | ⟨h, -⟩⟩
  · cases h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl
    · exact .inl ⟨ha, by rw [h]⟩
    · have := hv h; rw [v_P1s] at this; cases this
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl
    · exact .inr ⟨Qe, by rw [h]; exact s_Q, (hY _ v_Qe).1, (hY _ v_Qe).2,
        .inr (.inr (.inl ⟨ha, .inr ⟨rfl, Qe, by simp, Qe.current, rfl⟩⟩))⟩
    · have := hv h; rw [v_Qs] at this; cases this
  · cases h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl
    · exact .inr ⟨R', by rw [h]; exact s_R, (hY _ v_R').1, (hY _ v_R').2,
        .inr (.inr (.inr ⟨ha, .inr ⟨rfl, R', by simp, R'.current, rfl⟩⟩))⟩
    · exact .inr ⟨Rs', by rw [h]; exact s_Rs, (hY _ v_Rs').1, (hY _ v_Rs').2,
        .inr (.inr (.inr ⟨ha, .inr ⟨rfl, Rs', by simp, Rs'.current, rfl⟩⟩))⟩
  · cases h

/-- While the thread sleeps, `main` has not woken it yet. -/
theorem asleep_main {a : Nat} {m : Mem} (hi : Inv a 1 m) (hq : m.waiters.any (·.1 == 1) = true) :
    (a = 11 ∨ a = 12) ∧ m.threads.size = 2 ∧ m.waiters.any (·.1 == 0) = false := by
  have hv : ∀ {X c}, m = cur X c → view X = view m := by rintro X c rfl; rfl
  have hq' : (view m).2.2.1 = true := hq
  have hok : ∀ {X : Mem} {v : Nat × Nat}, view X = view m → view X = (2, v.1, true, v.2, false, true) →
      m.threads.size = 2 ∧ m.waiters.any (·.1 == 0) = false := by
    intro X v h1 h2; rw [h1] at h2; simp only [view, Prod.mk.injEq] at h2; exact ⟨h2.1, h2.2.2.2.2.1⟩
  rcases hi with ⟨-, h, -⟩ | ⟨ha, -, X, hX, c, h⟩ | ⟨ha, ⟨-, X, hX, c, h⟩ | ⟨h, -⟩⟩ |
    ⟨ha, ⟨-, X, hX, c, h⟩ | ⟨h, -⟩⟩
  · cases h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl
    · rw [← hv h, v_P1] at hq'; cases hq'
    · exact ⟨.inr ha, hok (hv h) (v := (0, 1)) v_P1s⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl
    · rw [← hv h, v_Q] at hq'; cases hq'
    · exact ⟨.inl ha, hok (hv h) (v := (1, 1)) v_Qs⟩
  · cases h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl
    · rw [← hv h, v_R] at hq'; cases hq'
    · rw [← hv h, v_Rs] at hq'; cases hq'
  · cases h

/-- No record of the thread as a spawner. -/
theorem no_kids {a b : Nat} {m : Mem} (hi : Inv a b m) : joinedAll 1 m := by
  have hv : ∀ X ∈ [m0, P1, P1s, Q, Qs, Qe, R, Rs, Re, R', Rs'],
      X.threads.all (·.spawner != 1) = true := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩
  have hs : ∀ l, Sim m l → (∀ X ∈ l, X ∈ [m0, P1, P1s, Q, Qs, Qe, R, Rs, Re, R', Rs']) →
      joinedAll 1 m := by
    rintro l ⟨X, hX, c, rfl⟩ hl r hr hsp
    have := Array.all_eq_true_iff_forall_mem.mp (hv X (hl X hX)) r hr
    simp [hsp] at this
  rcases hi with ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩ | ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩ <;>
    exact hs _ h (by simp)

/-- **The waiting thread**: every wait that returns before the flag is set is excused, because
`main` is due; the turn that sees the flag pays. -/
theorem waiter_safe : ∀ (n : Nat) (G : ThreadId → Nat) (m : Mem), G 1 = 1 →
    (∀ u, 2 ≤ u → G u = 0) →
    (G 0 = 12 ∧ Sim m [P1, P1s] ∨ m.ticks = 1 ∧ m.threads.size = 2 ∧ Inv (G 0) 0 m) →
    proto.Safe 1 (proto.QEnd 1) m.threads.size G (waiter n m) := by
  intro n
  induction n with
  | zero => intro G m _ _ _; exact .inr rfl
  | succ n ih =>
    intro G m h1 h2 h
    have hG : upd G 1 1 = G := by have := upd_same G 1; rwa [h1] at this
    rcases h with ⟨h0, hs⟩ | ⟨ht, hsz, hi⟩
    rotate_left
    · -- the flag is set: the thread ends and pays
      have : waiter (n + 1) m = .leaf (some (.ok ((), m))) := by simp [waiter, ht]
      rw [this]
      refine ⟨rfl, 0, ⟨by rw [upd1_0, upd_self]; exact hi, fun u hu => by
        rw [upd_ne _ _ (Nat.ne_of_gt hu)]; exact h2 u hu⟩, rfl, fun _ => no_kids hi, ?_⟩
      intro cr hcr; cases hcr
      have ha : 10 ≤ G 0 := by
        rcases hi with h | h | h | h <;> have := h.1 <;> omega
      simp only [upd1_0, upd_self, hsz, h1]; exact ⟨by simp; omega, by simp⟩
    · have hv : m.threads.size = 2 ∧ m.ticks = 0 := by
        obtain ⟨X, hX, c, rfl⟩ := hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
        rcases hX with rfl | rfl
        · have := v_P1; simp only [view, Prod.mk.injEq] at this; exact ⟨this.1, this.2.1⟩
        · have := v_P1s; simp only [view, Prod.mk.injEq] at this; exact ⟨this.1, this.2.1⟩
      have : waiter (n + 1) m = .sync (.wait w 0 false) m fun _ m' => waiter n m' := by
        simp [waiter, hv.2]
      rw [this]
      refine ⟨rfl, 1, by rw [hG]; exact ⟨.inr (.inl ⟨h0, h1, hs⟩), h2⟩, ?_, ?_⟩
      · intro cr hcr; cases hcr
        refine ⟨0, ⟨by simp [proto], fun G' m' hg hi hq => ?_⟩, by rw [hG]; simp; omega, .inr ⟨by rw [hG]; exact Nat.le_refl _, ?_⟩⟩
        · have := asleep_main (by simpa [hg] using (show Inv (G' 0) (G' 1) m' from hi.1)) hq
          exact ⟨fun h => absurd ((due_iff _ _).mp h).1 (by decide), 0, by rw [this.2.1]; decide,
            (due_iff _ _).mpr ⟨rfl, this.1⟩⟩
        · rw [hG]
          exact ⟨fun h => absurd ((due_iff _ _).mp h).1 (by decide), fun _ _ h => h, 0,
            by rw [hv.1]; decide, (due_iff _ _).mpr ⟨rfl, .inr h0⟩⟩
      · intro G₁ m₁ hg hi hlt
        have h2 := hi.2
        have hi : Inv (G₁ 0) 1 m₁ := by simpa [hg] using (show Inv (G₁ 0) (G₁ 1) m₁ from hi.1)
        refine ⟨fun _ hq hall => ?_, fun hq => ?_⟩
        · obtain ⟨ha, hsz, h0⟩ := asleep_main hi hq
          rcases hall 0 (by rw [hsz]; decide) with h | h | h
          · simp only [proto] at h; omega
          · rw [h0] at h; cases h
          · simp only [proto] at h; omega
        · rcases look_cases hi hq with ⟨ha, hm⟩ | ⟨Y, hr, hY, hYs, hYi⟩
          · have hr : ((Thread.futexWait w 0 false).run { m₁ with current := 1 }).run = some (.ok (true, P1s)) := by
              rw [show ({ m₁ with current := 1 } : Mem) = cur P1 1 from hm]; exact s_P1
            refine ⟨fun _ => ⟨_, _, hr⟩, fun e he => (by rw [hr] at he; cases he), fun b m' he => ?_⟩
            rw [hr] at he; cases he
            exact ⟨⟨.inr (.inl ⟨ha, hg, P1s, by simp, P1s.current, rfl⟩), h2⟩,
              ih G₁ _ hg h2 (.inl ⟨ha, P1, by simp, 1, hm⟩)⟩
          · have hr : ((Thread.futexWait w 0 false).run { m₁ with current := 1 }).run = some (.ok (false, Y)) := hr
            refine ⟨fun _ => ⟨_, _, hr⟩, fun e he => (by rw [hr] at he; cases he), fun b m' he => ?_⟩
            rw [hr] at he; cases he
            exact ih G₁ _ hg h2 (.inr ⟨hY, hYs, hYi⟩)

/-- The spawned thread keeps the protocol. -/
theorem disp : ∀ tgt g, proto.init tgt g → ∀ u G m n, 0 < u → G u = g → proto.inv G m →
    proto.WP u (dispatch tgt) (proto.QEnd u) G { m with current := u } n := by
  rintro _ g hg0 u G m n hu hG ⟨hi, h2⟩
  obtain rfl : g = 1 := hg0
  obtain rfl : u = 1 := by
    rcases Nat.lt_or_ge u 2 with h | h
    · unfold ThreadId at *; omega
    · have := h2 u h; omega
  unfold WP
  refine waiter_safe n G _ hG h2 ?_
  rw [hG] at hi
  have hv : ∀ X ∈ [Q, Qs, R, Rs], X.ticks = 1 ∧ X.threads.size = 2 := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  rcases hi with ⟨-, h, -⟩ | ⟨ha, -, X, hX, c, rfl⟩ | ⟨ha, ⟨-, X, hX, c, rfl⟩ | ⟨h, -⟩⟩ |
    ⟨ha, ⟨-, X, hX, c, rfl⟩ | ⟨h, -⟩⟩
  · cases h
  · exact .inl ⟨ha, X, hX, 1, rfl⟩
  · have := hv X (by simp at hX ⊢; rcases hX with h | h <;> simp [h])
    exact .inr ⟨this.1, this.2, .inr (.inr (.inl ⟨ha, .inr ⟨rfl, X, by simp at hX ⊢; rcases hX with h | h <;> simp [h], 1, rfl⟩⟩))⟩
  · cases h
  · have := hv X (by simp at hX ⊢; rcases hX with h | h <;> simp [h])
    exact .inr ⟨this.1, this.2, .inr (.inr (.inr ⟨ha, .inr ⟨rfl, X, by simp at hX ⊢; rcases hX with h | h <;> simp [h], 1, rfl⟩⟩))⟩
  · cases h

abbrev G0 : ThreadId → Nat := fun u => if u = 0 then 15 else 0



/-- `main`'s result: the flag is set and the thread is joined. -/
def QM : Unit → (ThreadId → Nat) → Mem → Nat → Prop := fun _ _ m _ => joinedAll 0 m ∧ m.ticks = 1

/-- A paid stop of `main` in a program of two threads. -/
theorem pay {op : SyncOp Unit} {G : ThreadId → Nat} {N g : Nat} (hg : 1 ≤ g) (h : g < G 0)
    (hop : ∀ cr k, proto.StopOk cr 0 op g k) : proto.Charged 0 op N G g := by
  intro cr hcr; cases hcr
  refine ⟨0, hop _ _, ?_, .inl ?_⟩ <;> simp only [upd_self, upd0_1] <;> split <;> omega

theorem main_wp (n : Nat) : proto.WP 0 main QM G0 { m0 with current := 0 } n := by
  have h0 : ∀ {G : ThreadId → Nat}, (∀ u, 2 ≤ u → G u = 0) → ∀ g, ∀ u, 2 ≤ u → upd G 0 g u = 0 :=
    fun h g u hu => by rw [upd_ne _ _ (by unfold ThreadId at *; omega)]; exact h u hu
  unfold main
  -- the spawn
  refine WP.bind (WP.syncC fun k _ => ⟨13, ⟨.inl ⟨rfl, rfl, m0, by simp, 0, rfl⟩,
    h0 (fun u hu => by simp [G0, show u ≠ 0 by unfold ThreadId at *; omega]) _⟩, ?_, ?_⟩)
  · intro cr hcr; cases hcr
    refine ⟨1, ⟨by simp [proto], ?_⟩, by decide, .inl (by decide)⟩
    rintro g₀ rfl
    refine ⟨by simp [proto], fun G m hg hi => ?_⟩
    have hsz : m.threads.size = 1 := by
      rcases hi.1 with ⟨-, -, X, hX, c, rfl⟩ | h | h | h
      · simp only [List.mem_singleton] at hX; subst hX
        exact (by decide +kernel : m0.threads.size = 1)
      all_goals (have := h.1; omega)
    rw [hsz]
    refine ⟨by simp [upd1_0], fun u _ hd => ?_⟩
    rw [due_iff] at hd ⊢; rw [upd1_0]; exact hd
  rintro G₁ m₁ hg ⟨hi, h2⟩ -
  have hm : cur m₁ 0 = cur m0 0 := by
    rcases hi with ⟨-, -, X, hX, c, rfl⟩ | h | h | h
    · simp only [List.mem_singleton] at hX; subst hX; rfl
    all_goals (have := h.1; omega)
  refine ⟨fun h => (by cases h), 1, rfl, fun child m' hf => ?_⟩
  rw [show ({ m₁ with current := 0 } : Mem) = cur m0 0 from hm, s_fork] at hf; cases hf
  replace h2 : ∀ u, 2 ≤ u → upd G₁ 1 1 u = 0 := fun u hu => by
    rw [upd_ne _ _ (by unfold ThreadId at *; omega)]; exact h2 u hu
  have hG0 : upd G₁ 1 1 0 = 13 := by rw [upd1_0]; exact hg
  have hG1 : upd G₁ 1 1 1 = 1 := upd_self _ _ _
  generalize upd G₁ 1 1 = G at h2 hG0 hG1
  clear hm hi hg G₁ m₁
  -- the yield
  refine WP.bind (WP.syncC fun k _ => ⟨12, ⟨.inr (.inl ⟨rfl, by rw [upd0_1]; exact hG1, P1, by simp, 0, rfl⟩),
    h0 h2 _⟩, pay (by decide) (by omega) fun _ _ => ⟨by simp [proto], trivial⟩, ?_⟩)
  rintro G₁ m₁ hg ⟨hi, h2⟩ -
  obtain ⟨hG1, hs⟩ : G₁ 1 = 1 ∧ Sim m₁ [P1, P1s] := by
    rcases hi with h | h | h | h
    · have := h.1; omega
    · exact h.2
    all_goals (have := h.1; omega)
  -- the flag, the word and the wake
  have hpub : ∃ Y, (publish.run { m₁ with current := 0 }).run = some (.ok ((), Y)) ∧ Y ∈ [Q, Qs] := by
    obtain ⟨X, hX, c, rfl⟩ := hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl
    · exact ⟨Q, s_pub, by simp⟩
    · exact ⟨Qs, s_pubs, by simp⟩
  obtain ⟨Y, hY, hYm⟩ := hpub
  have hsz : ({ m₁ with current := 0 } : Mem).threads.size = 2 := by
    obtain ⟨X, hX, c, rfl⟩ := hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl
    · exact congrArg Prod.fst v_P1
    · exact congrArg Prod.fst v_P1s
  have hYsz : Y.threads.size = 2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hYm
    rcases hYm with rfl | rfl
    · exact congrArg Prod.fst v_Q
    · exact congrArg Prod.fst v_Qs
  refine WP.bind (WP.liftMem' (fun e he => by rw [hY] at he; cases he) (fun a m' he => ?_)
    (fun he => by rw [hY] at he; cases he))
  rw [hY] at he; cases he
  refine ⟨by rw [hYsz, hsz], ?_⟩
  refine WP.bind (WP.syncC fun k _ => ⟨11, ⟨.inr (.inr (.inl ⟨rfl, .inl ⟨by rw [upd0_1]; exact hG1, Y, hYm,
    Y.current, rfl⟩⟩)), h0 h2 _⟩, pay (by decide) (by omega) fun _ _ => ⟨by simp [proto], trivial⟩, ?_⟩)
  clear hi hs hG1 h2 hY hYm hsz hYsz hg
  rintro G₁ m₁ hg ⟨hi, h2⟩ - cs m' hw
  -- the join
  have hpost : Inv 10 (G₁ 1) m' := by
    have hwk : ∀ X ∈ [Q, Qs, Qe], ∀ c, m₁ = cur X c → m' = after (Thread.futexWakePtr w 1 []) (cur X 0) := by
      intro X hX c hc
      rw [hc] at hw
      have hle : (cur X 0).waiters.size ≤ 1 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
        rcases hX with rfl | rfl | rfl
        · have := v_Q; simp only [view, Prod.mk.injEq] at this; exact Nat.le_trans (Nat.le_of_eq this.2.2.2.1) (by decide)
        · have := v_Qs; simp only [view, Prod.mk.injEq] at this; exact Nat.le_trans (Nat.le_of_eq this.2.2.2.1) (by decide)
        · have := v_Qe; simp only [view, Prod.mk.injEq] at this; exact Nat.le_trans (Nat.le_of_eq this.2.2.2.1) (by decide)
      have hw' : ((Thread.futexWakePtr w 1 cs).run (cur X 0)).run = some (.ok ((), m')) := hw
      rw [wake_cs _ _ hle] at hw'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
      rcases hX with rfl | rfl | rfl
      · rw [w_Q] at hw'; cases hw'; rfl
      · rw [w_Qs] at hw'; cases hw'; rfl
      · rw [w_Qe] at hw'; cases hw'; rfl
    refine .inr (.inr (.inr ⟨rfl, ?_⟩))
    rcases hi with h | h | ⟨-, ⟨hb, X, hX, c, h⟩ | ⟨hb, X, hX, c, h⟩⟩ | h
    · have := h.1; omega
    · have := h.1; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
      refine .inl ⟨hb, ?_⟩
      rcases hX with rfl | rfl
      · exact ⟨R, by simp, R.current, hwk _ (by simp) c h⟩
      · exact ⟨Rs, by simp, Rs.current, hwk _ (by simp) c h⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
      refine .inr ⟨hb, ?_⟩
      rcases hX with rfl | rfl | rfl
      · exact ⟨R, by simp, R.current, hwk _ (by simp) c h⟩
      · exact ⟨Rs, by simp, Rs.current, hwk _ (by simp) c h⟩
      · exact ⟨Re, by simp, Re.current, hwk _ (by simp) c h⟩
    · have := h.1; omega
  refine WP.syncC fun k _ => ⟨10, ⟨by rw [upd_self, upd0_1]; exact hpost, h0 h2 _⟩,
    pay (by decide) (by omega) fun _ _ => ⟨by simp [proto], fun G m hg _ hd => ?_⟩, ?_⟩
  · have := ((due_iff _ _).mp hd).2; omega
  clear hpost hi h2 hg hw
  rintro G₁ m₁ hg ⟨hi, h2⟩ hlt
  have hview : view m₁ = (2, 1, false, 0, false, true) := by
    rcases hi with h | h | h | ⟨-, ⟨-, hs⟩ | ⟨-, hs⟩⟩
    · have := h.1; omega
    · have := h.1; omega
    · have := h.1; omega
    · exact sim_view hs (by simp [v_R, v_Rs])
    · exact sim_view hs (by simp [v_R, v_Rs, v_Re, v_R', v_Rs'])
  simp only [view, Prod.mk.injEq] at hview
  refine ⟨fun _ => ⟨by decide, by rw [hview.1]; decide, hg, hview.2.2.2.2.2⟩, fun hf => ?_⟩
  have hj : ∃ X, m₁.threads.size = 2 ∧ Joins X ∧ ∃ c, m₁ = cur X c := by
    rcases hi with h | h | h | ⟨-, ⟨hb, hs⟩ | ⟨-, X, hX, c, h⟩⟩
    · have := h.1; omega
    · have := h.1; omega
    · have := h.1; omega
    · have hf : G₁ 1 = 0 := hf
      omega
    · refine ⟨X, hview.1, ?_, c, h⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
      rcases hX with rfl | rfl | rfl | rfl | rfl
      · exact j_R
      · exact j_Rs
      · exact j_Re
      · exact j_R'
      · exact j_Rs'
  obtain ⟨X, -, ⟨hj, hjv⟩, c, rfl⟩ := hj
  refine ⟨fun _ => ⟨_, hj⟩, fun m' he => ?_⟩
  have he' : ((Thread.join 1).run (cur X 0)).run = some (.ok ((), m')) := he
  rw [hj] at he'; cases he'
  simp only [Prod.mk.injEq] at hjv
  refine ⟨fun r hr hsp => ?_, hjv.1⟩
  have := Array.all_eq_true_iff_forall_mem.mp hjv.2.1 r hr
  simpa [hsp] using this

/-- **A futex wait that returns without a wake does not refute progress**: the client returns
under every weakly fair oracle, whatever waits the kernel ends early. -/
theorem futex_returns : ∀ o, Sched.WeakFair env dispatch main m0 o → ∃ bound, ∀ fuel, bound ≤ fuel →
    ∃ r, (Sched.run env dispatch fuel o main m0).run = some r ∧
      ((∃ v m', r = .ok (v, m') ∧ ∃ G d, QM v G m' d) ∨ r = .error .stackOverflow) :=
  returnsFair env (of_available rfl) dispatch G0 rfl rfl disp (fun _ _ _ _ h => h.1)
    (by decide +kernel) main_wp

end Zig.FutexCx
