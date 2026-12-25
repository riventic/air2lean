import Proofs.Shared.EventRounds.Steps
import Proofs.Shared.Handoff.Ops
import ZigLean.Sep.Sync.EventTimed

/-!
# The operations of an event's two rounds, from the contracts

Each lemma is one call of the program as the contract's rule at the protocol's places: the mutex
(`MutexImpl.lock_wp`, `unlock_wp`), the holder's steps on the value (`U_hold`), and the event
(`EventImpl`): a task's `set_wp`, `main`'s `wait_wp`, `isSet_wp` and `reset_wp`. No file of this
client unfolds an implementation.

- **The wait** of a round (`wp_ewait`): its sleep is no deadlock, because the round's task is there
  and sets the event (`ewait_live`; `FEvent.SleepLive` gives `main`'s place, so the round).
- **The wait with a timeout** (`wp_ewaitTimeout`, `EventTimedImpl`): with `ok` it is that wait
  (`ewait_set`), with an error `main` is where it was and can wait again.
- **`isSet` after the wait** is `true` (`wp_isSetT`): the round's `is_set` write happened before
  `main`. **After the reset** it is `false` (`wp_isSetF`): no task sets the event before the second
  spawn.
- **The reset** (`wp_reset`): the first round's task has set, so no other thread may access the word
  (`FEvent.MayReset`).
-/

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn

namespace Zig.EventRounds

variable [TlsSite] {Tgt : Type} {taskOf : Tgt → Option Ptr}

open Zig.Handoff (timed) in
/-- `inv_of_box_part` for a `main` that starts with `K` and the plain mode. -/
theorem inv_of_box_timed {K : FAssn} {m : Mem} {r rG : Res} {A : Nat} {bs : Array Byte}
    (hEv : Backdrop StructSite.env rG) (ho : FOwned (upd (fun _ => rnil) 0 r) rG m)
    (hF : ((up (bytesAt sPtr A 12 .stack bs) ⋆ bext StructSite.b 12 .stack) ⋆ (K ⋆ plain)) r)
    (hs : bs.size = 12) (hM : bs.extract 0 4 = Enc.encode (0 : BitVec 32))
    (hE : bs.extract 4 8 = Enc.encode (0 : BitVec 32))
    (hN : bs.extract 8 12 = Enc.encode (0 : BitVec 32)) (hA : A % 4 = 0)
    (hth : m.threads = #[{ spawner := 0, joined := true, tls := TlsSite.tls }])
    (hat : m.atomics = #[]) (hq : m.waiters = #[]) :
    ∃ rM, timed K rM ∧ (proto taskOf).inv (upd G0 0 (gO rM { ph := .pre })) m :=
  let ⟨rM, hp, hi⟩ := inv_of_box_part hEv ho hF hs hM hE hN hA hth hat hq
  ⟨rM, sep_mono_right (fun _ h => Res.plain_of h) hp, hi⟩

/-! ## The value -/

omit [TlsSite] in
theorem cnt_le3 (x : X) : x.cnt ≤ 3 := by unfold X.cnt; split <;> omega

theorem cnt1_le {Y : ThreadId → X} {m : Mem} (_ : Shape Y m) : (Y 1).cnt ≤ 3 := cnt_le3 _

theorem cnt2_le {Y : ThreadId → X} {m : Mem} (_ : Shape Y m) : (Y 2).cnt ≤ 3 := cnt_le3 _

omit [TlsSite] in
theorem cnt_hl (i : Array (BlockId × BlockId)) : ({ ph := .hl, tls := i } : X).cnt = 0 := rfl

omit [TlsSite] in
/-- A task's store (`hl` to `un`), on either side of the sum in `R`. -/
theorem cnt_un_l (n : Nat) (i : Array (BlockId × BlockId)) : ({ ph := .un, tls := i } : X).cnt + n =
    ({ ph := .hl, tls := i } : X).cnt + n + 3 := by
  show 3 + n = 0 + n + 3; omega

omit [TlsSite] in
theorem cnt_un_r (n : Nat) (i : Array (BlockId × BlockId)) : n + ({ ph := .un, tls := i } : X).cnt =
    n + ({ ph := .hl, tls := i } : X).cnt + 3 := rfl

/-- What `main` reads after its wait. -/
def Ph.val : Ph → Nat
  | .s1 => 3
  | _ => 6

/-- `main` after a wait of the round. -/
abbrev AfterWait (p : Ph) : Prop := p = .s1 ∨ p = .s2

/-- A task that set the event stored the value. -/
theorem U.cnt_pst {G : ThreadId → Gh} {rX : Res} {m : Mem} (hu : U G rX m) {u : ThreadId}
    (h : (G u).2.Pst) : (G u).2.cnt = 3 := by
  unfold X.cnt; rcases hu.pst h with e | e <;> rw [e] <;> rfl

/-- In the first round there is no second task. -/
theorem U.none2 {G : ThreadId → Gh} {rX : Res} {m : Mem} (hu : U G rX m)
    (h : (G 0).2.ph.one = true) : (G 2).2 = {} := by
  rcases hu.shape.2.2.2 with ⟨-, -, -, a⟩ | ⟨-, -, -, -, a⟩ | ⟨-, a, -⟩
  · exact a
  · exact a
  · revert h a; cases (G 0).2.ph <;> simp [Ph.one, Ph.late]

/-- **What `main` reads after its wait**: the value that the tasks it waited for stored. -/
theorem U.val_main {G : ThreadId → Gh} {rX : Res} {m : Mem} (hu : U G rX m) {p : Ph}
    (h : (G 0).2.ph = p) (hp : AfterWait p) : (G 1).2.cnt + (G 2).2.cnt = p.val := by
  have h1 : (G 1).2.cnt = 3 := hu.cnt_pst (hu.facts.d1 (by
    show (G 0).2.ph.d1 = true; rw [h]; rcases hp with rfl | rfl <;> rfl))
  rcases hp with rfl | rfl
  · rw [h1, hu.none2 (by rw [h]; rfl)]; rfl
  · rw [h1, hu.cnt_pst (hu.facts.d2 (by show (G 0).2.ph.d2 = true; rw [h]; rfl))]; rfl

/-! ## The mutex -/

section Lock

variable {ι : Type} (mi : MutexImpl Tgt ι) (hLc : L.c = mi.c) {p : Ptr} (hp : p = L.ptr) (io : ι)
  (hgv : (proto taskOf).Gives (mi.env io))

include hLc hp hgv

/-- **A task's `lock`**: it holds the mutex at `hl`. -/
theorem wp_lockT {t : ThreadId} {G : ThreadId → Gh} {m : Mem} {d : Nat} {rp : Res} (hpP : rp.Plain)
    {i : Array (BlockId × BlockId)}
    (hi : (proto taskOf).inv (upd G t (gO rp { ph := .lk, tls := i })) m) :
    (proto taskOf).WP t (mi.lock p io) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧
      ∃ rL, (proto taskOf).inv (upd G' t (gH rp rL { ph := .hl, tls := i })) m') G m d :=
  WP.mono (fun _ _ _ _ ⟨hd, hc, rL, hi'⟩ => ⟨hd, hc, rL, inv_task hi' rfl (.inl rfl) rfl⟩)
    (mi.lock_wp fitsL rfl hp hLc t (gO rp { ph := .lk, tls := i }) rfl ⟨rfl, nofun⟩ trivial hpP io
      hgv G m d hi)

/-- **`main`'s `lock`** after its wait: it knows the value. -/
theorem wp_lockM {q : Ph} (hq : AfterWait q) {G : ThreadId → Gh} {m : Mem} {d : Nat} {rM : Res}
    (hpM : rM.Plain) (hi : (proto taskOf).inv (upd G 0 (gO rM { ph := q })) m) :
    (proto taskOf).WP 0 (mi.lock p io) (fun _ G' m' d' => d' < d ∧ m'.current = 0 ∧
      ∃ rL, (proto taskOf).inv (upd G' 0 (gH rM rL { ph := q })) m' ∧
        (G' 1).2.cnt + (G' 2).2.cnt = q.val) G m d :=
  WP.mono (fun _ _ _ _ ⟨hd, hc, rL, hi'⟩ => ⟨hd, hc, rL, hi', by
      obtain ⟨_, _, hu⟩ := hi'
      have := hu.val_main (by rw [upd_self]; rfl) hq
      rwa [upd_ne _ _ (by decide), upd_ne _ _ (by decide)] at this⟩)
    (mi.lock_wp fitsL rfl hp hLc 0 (gO rM { ph := q }) rfl
      ⟨rfl, by rcases hq with rfl | rfl <;> nofun⟩ trivial hpM io hgv G m d hi)

/-- **`unlock`** at a place `q` where the value holds what the tasks stored. -/
theorem wp_unlock {t : ThreadId} {q : Ph} (hq : q ≠ .hl) {G : ThreadId → Gh} {m : Mem} {d : Nat}
    {rp rL : Res} (hpP : rp.Plain) {i : Array (BlockId × BlockId)}
    (hi : (proto taskOf).inv (upd G t (gH rp rL { ph := q, tls := i })) m) (hc : m.current = t) :
    (proto taskOf).WP t (mi.unlock p io) (fun _ G' m' d' => d' ≤ d ∧ m'.current = t ∧
      (proto taskOf).inv (upd G' t (gO rp { ph := q, tls := i })) m') G m d :=
  mi.unlock_wp fitsL rfl hp hLc t (gH rp rL { ph := q, tls := i }) rfl ⟨rfl, hq⟩
    (mi.unlock_unmetered_pre _ _ hpP.unmetered) io hgv G m d hi hc

end Lock

/-- **The holder's load and store of the value** keep `U` (the obligation of
`FLock.Fits.wp_hold`): its step (`U_own`), then its next place: the same one (a load), or a task's
`un` from `hl` (its store). -/
theorem U_hold {G G' : ThreadId → Gh} {rX : Res} {hO : Heap} {m m' : Mem} {t : ThreadId}
    {rp rL r : Res} {q₀ q₁ : Ph} {i : Array (BlockId × BlockId)} (hq : q₀ = q₁ ∨ q₀ = .hl ∧ q₁ = .un)
    (hu : U (upd G t (gH rp rL { ph := q₀, tls := i })) rX m)
    (hs : FStepIn (rsum (L.wordR m) rX).owned m m' ((rsum (L.wordR m) rX).shared.inter hO))
    (hL : L.Inv G' rX m') : U (upd G t (gH rp r { ph := q₁, tls := i })) rX m' := by
  have h1 := U_own (g := gH rp r { ph := q₀, tls := i }) hu hs.cells hL (by rw [upd_self]; rfl)
    (by rw [upd_self]; rfl)
  rw [upd_upd] at h1
  rcases hq with rfl | ⟨rfl, rfl⟩
  · exact h1
  · exact U.task h1 rfl (.inl rfl)

/-! ## The event -/

section Event

variable {ι : Type} (ei : EventImpl Tgt ι) {p : Ptr}

/-- **A task's `set`**, at `un`: the task has set the event. -/
theorem wp_set (io : ι) (hgv : (proto taskOf).Gives (ei.env io)) (hp : p = EV.ptr) {t : ThreadId}
    {G : ThreadId → Gh} {m : Mem} {d : Nat} {rp : Res} (hpP : rp.Plain)
    {i : Array (BlockId × BlockId)}
    (hi : (proto taskOf).inv (upd G t (gO rp { ph := .un, tls := i })) m) :
    (proto taskOf).WP t (ei.set p io) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧
      (proto taskOf).inv (upd G' t (gO rp { ph := .fin, tls := i })) m') G m d :=
  WP.mono (fun _ _ _ _ ⟨hd, hc, _, hi'⟩ => ⟨hd, hc, inv_fin hi'⟩)
    (ei.set_wp fitsE rfl hp t (gO rp { ph := .st, tls := i }) rfl (.inl rfl) rfl
      (fun h => by cases h) io hgv G m d hpP.unmetered (inv_task hi rfl (.inr rfl) rfl))

/-- `main` at the first or the second wait, and after it. -/
abbrev Waits (q₀ q₁ : Ph) : Prop := q₀ = .w1 ∧ q₁ = .s1 ∨ q₀ = .w2 ∧ q₁ = .s2

/-- `main` is the only waiter, and each `waiting` write of the round is its own. -/
theorem ewait_ok {G : ThreadId → Gh} {m : Mem} {g : Gh} (hi : (proto taskOf).inv (upd G 0 g) m) :
    (∀ u, u ≠ 0 → ¬ (E.ph (G u)).Waiting) ∧
    ∀ j < (E.W.hist m).size, FEvent.Cur (E.W.hist m) j →
      (E.W.hist m)[j]!.Val (1 : BitVec 32) →
      VClock.le (E.W.hist m)[j]!.clock (m.clocks[0]!) = true := by
  obtain ⟨rX, -, hu⟩ := hi
  refine ⟨fun u h0 hw => h0 (hu.shape.main (hu.einv.wx u ?_)), fun j hj hcur hv => ?_⟩
  · rwa [upd_ne _ _ h0]
  · obtain ⟨u, hwx, hc⟩ := hu.einv.wby j hj hcur hv
    rwa [hu.shape.main hwx] at hc

/-- A thread inside an operation keeps its place in the program. -/
theorem moved_ph {g x : Gh} (h : E.Moved L g x) : x.2.ph = g.2.ph := by
  induction h with
  | refl => rfl
  | place _ _ ih => exact ih
  | lock _ _ _ ih => exact ih
  | part _ _ ih => exact ih

/-- **`main`'s sleep at the event is no deadlock**: if the round's task ended, it set the event; a
task asleep at a futex waits at none (the mutex: `Fits.noWaits`; the event: only `main` waits
there), and a task joins no thread. -/
theorem ewait_live {q₀ q₁ : Ph} (hq : Waits q₀ q₁) {g : Gh} (hg : g.2.ph = q₀) :
    E.SleepLive L (proto taskOf) 0 g := by
  intro G₁ m₁ hmv _ _ hi hs _ hall
  obtain ⟨rX, hL, hu⟩ := hi
  have h0 : (G₁ 0).2.ph = q₀ := (moved_ph hmv).trans hg
  -- the round's task
  obtain ⟨hsz, htk⟩ : (G₁ 0).2.ph.cur < m₁.threads.size ∧
      (G₁ (G₁ 0).2.ph.cur).2.ph.isTask = true := by
    rcases hu.shape.2.2.2 with ⟨-, a, -⟩ | ⟨a, b, -, c, -⟩ | ⟨a, b, -, c, -⟩
    · have a' : (G₁ 0).2.ph = .pre := a
      rw [h0] at a'; rcases hq with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases a'
    · have b' : (G₁ 0).2.ph.one = true := b
      rw [h0] at b' ⊢
      rcases hq with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact ⟨by rw [a]; decide, c⟩
      · cases b'
    · have b' : (G₁ 0).2.ph.late = true := b
      rw [h0] at b' ⊢
      rcases hq with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · cases b'
      · exact ⟨by rw [a]; decide, c⟩
  refine hs ((hu.facts.iss (by
    show (G₁ 0).2.ph ≠ .rs; rw [h0]; rcases hq with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide)).mpr ?_)
  show (G₁ (G₁ 0).2.ph.cur).2.Pst
  generalize (G₁ 0).2.ph.cur = c at hsz htk
  rcases hall c hsz with h | h | h
  · exact .inr h.2.1
  · exfalso
    obtain ⟨w, hw, he⟩ := Array.any_eq_true'.mp h
    have e : w.1 = c := by simpa using he
    rcases hu.q w hw with hk | hk
    · exact (fitsL (taskOf := taskOf)).noWaits hL hu hall
        (Array.any_eq_true'.mpr ⟨w, hw, by simp [hk]⟩)
    · have hm : (G₁ w.1).2.ph.isMain = true := hu.einv.wx w.1 (.inr (hu.einv.q w hw hk).1)
      rw [e] at hm; exact Ph.main_task hm htk
  · exfalso
    rcases h.2.1 with h | h <;> rw [h] at htk <;> cases htk

/-- **After `main`'s wait** of a round found the event set: the round's task has set it, and its write
happened before `main`. -/
theorem ewait_set {q₀ q₁ : Ph} (hq : Waits q₀ q₁) {G' : ThreadId → Gh} {m' : Mem} {rM : Res}
    (hset : E.IsSet m') (hsy : E.Synced 0 m')
    (hi' : (proto taskOf).inv (upd G' 0 (gO rM { ph := q₀ })) m') :
    (proto taskOf).inv (upd G' 0 (gO rM { ph := q₁ })) m' := by
  have hm₀ : q₀.isMain = true := by rcases hq with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
  refine inv_main hi' hm₀ ?_ ?_ ?_ ?_ ?_ fun rX hu => ?_
  iterate 4 rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
  have h0 : ((upd G' 0 (gO rM { ph := q₀ })) 0).2.ph = q₀ := by rw [upd_self]; rfl
  have hset' : (EV.hist m')[(EV.hist m').size - 1]!.Val (2 : BitVec 32) := hset
  have hP := (hu.facts.iss (by
    show ((upd G' 0 (gO rM { ph := q₀ })) 0).2.ph ≠ .rs
    rw [h0]; rcases hq with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide)).mp hset'
  have hnw : VClock.le (EV.hist m')[(EV.hist m').size - 1]!.clock (m'.clocks[0]!) = true :=
    hu.einv.synced_first hsy (Nat.sub_lt (FEvent.hist_pos hu.ev) Nat.one_pos) FEvent.Cur.last hset
      fun i hi hcur hv => by
        have := hu.facts.one i (by omega) hcur hv
        omega
  replace hP : ((upd G' 0 (gO rM { ph := q₀ })) q₀.cur).2.Pst := by
    have := hP; rw [upd_self] at this; exact this
  rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hu.facts.main rfl (fun _ => iff_of_true hset' hP) (fun _ => hP) (fun h => by cases h)
      fun _ => hnw
  · exact hu.facts.main rfl (fun _ => iff_of_true hset' hP)
      (fun _ => hu.facts.d1 (by rw [upd_self]; rfl)) (fun _ => hP) fun _ => hnw

/-- **`main`'s wait** of a round: the round's task has set the event, and its write happened before
`main`. -/
theorem wp_ewait (io : ι) (hgv : (proto taskOf).Gives (ei.env io)) (hp : p = EV.ptr) {q₀ q₁ : Ph}
    (hq : Waits q₀ q₁) {G : ThreadId → Gh} {m : Mem} {d : Nat} {rM : Res} (hpl : rM.Plain)
    (hi : (proto taskOf).inv (upd G 0 (gO rM { ph := q₀ })) m) :
    (proto taskOf).WP 0 (ei.wait p io) (fun _ G' m' d' => d' < d ∧ m'.current = 0 ∧
      (proto taskOf).inv (upd G' 0 (gO rM { ph := q₁ })) m') G m d := by
  obtain ⟨hone, hhb⟩ := ewait_ok hi
  have hm₀ : q₀.isMain = true := by rcases hq with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
  refine WP.mono ?_ (ei.wait_wp fitsE rfl hp 0 (gO rM { ph := q₀ }) rfl rfl hm₀ io hgv G m d
    hone hhb (ewait_live hq rfl) hpl hi)
  rintro _ G' m' d' ⟨hd, hc, hset, hsy, hi'⟩
  exact ⟨hd, hc, ewait_set hq hset hsy hi'⟩

open Zig.Handoff (timed) in
omit ei in
/-- **`main`'s wait with a timeout** (`EventTimedImpl`) of a round: with `ok` as after `wp_ewait`; with
`error.Canceled` or `error.Timeout` it is still before the wait, and knows nothing of the event. It
has the clock's state again. -/
theorem wp_ewaitTimeout {T : Type} {Ok Ends Expired : T → Prop}
    (eti : EventTimedImpl Tgt ι Ok Ends Expired) (io : ι)
    (hgv : (proto taskOf).Gives (eti.timedEnv io)) (hp : p = EV.ptr) {q₀ q₁ : Ph} (hq : Waits q₀ q₁)
    {to : T} (hto : Ok to) {G : ThreadId → Gh} {m : Mem} {d : Nat} {rM : Res}
    (hK : timed (eti.clock io) rM)
    (hrdy : ∀ G₁ m₁ r, timed (eti.clock io) r → L.part (G₁ 0) = r → m₁.current = 0 →
      (proto taskOf).inv G₁ m₁ → eti.Ready 0 r m₁)
    (hi : (proto taskOf).inv (upd G 0 (gO rM { ph := q₀ })) m) :
    (proto taskOf).WP 0 (eti.waitTimeout p io to) (fun r G' m' d' => d' < d ∧ m'.current = 0 ∧
      ∃ rM', timed (eti.clock io) rM' ∧
        (r = .ok () ∧ (proto taskOf).inv (upd G' 0 (gO rM' { ph := q₁ })) m' ∨
          (r = .error "Canceled" ∨ r = .error "Timeout" ∧ Expired to) ∧
            (proto taskOf).inv (upd G' 0 (gO rM' { ph := q₀ })) m')) G m d := by
  obtain ⟨hone, hhb⟩ := ewait_ok hi
  obtain ⟨rR, rF, hdis, rfl, hR, hpl⟩ := hK
  have hm₀ : q₀.isMain = true := by rcases hq with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
  refine WP.mono ?_ (eti.wait_timeout_wp_resource fitsE rfl hp 0 (gO (rsum rR rF) { ph := q₀ }) rfl
    rfl hm₀ io hgv to hto G m d rR rF hR hpl hdis rfl hone hhb (fun _ => ewait_live hq rfl)
    (fun G₁ m₁ rR' hR' hdis' _ hr₁ => hrdy G₁ m₁ _ ⟨rR', rF, hdis', rfl, hR', hpl⟩ hr₁) hi)
  rintro r G' m' d' ⟨hd, hc, hr, rR', hR', hdis', hi'⟩
  refine ⟨hd, hc, _, ⟨rR', rF, hdis', rfl, hR', hpl⟩, ?_⟩
  rcases hr with ⟨rfl, hset, hsy⟩ | ⟨rfl, -⟩ | ⟨rfl, he⟩
  · exact .inl ⟨rfl, ewait_set hq hset hsy hi'⟩
  · exact .inr ⟨.inl rfl, hi'⟩
  · exact .inr ⟨.inr ⟨rfl, he⟩, hi'⟩

/-- **`isSet` after `main`'s wait** is `true`. -/
theorem wp_isSetT (hp : p = EV.ptr) {q : Ph} (hq : AfterWait q) {G : ThreadId → Gh} {m : Mem}
    {d : Nat} {rM : Res} (hi : (proto taskOf).inv (upd G 0 (gO rM { ph := q })) m) :
    (proto taskOf).WP 0 (ei.isSet p) (fun b G' m' d' => d' < d ∧ m'.current = 0 ∧ b = true ∧
      (proto taskOf).inv (upd G' 0 (gO rM { ph := q })) m') G m d := by
  have hm : q.isMain = true := by rcases hq with rfl | rfl <;> rfl
  refine WP.mono ?_ (ei.isSet_wp fitsE rfl hp 0 (gO rM { ph := q }) rfl (.inl rfl) (.inl hm) G m d hi)
  rintro b G' m' d' ⟨hd, hc, -, hf, hi'⟩
  refine ⟨hd, hc, ?_, hi'⟩
  cases b with
  | true => rfl
  | false =>
    exfalso
    obtain ⟨G₁, m₁, hg, ⟨rX, -, hu⟩, -, hno⟩ := hf rfl
    have h0 : (G₁ 0).2.ph = q := by rw [hg]; rfl
    refine hno _ (Nat.sub_lt (FEvent.hist_pos hu.ev) Nat.one_pos) FEvent.Cur.last
      ((hu.facts.iss (by
        show (G₁ 0).2.ph ≠ .rs; rw [h0]; rcases hq with rfl | rfl <;> decide)).mpr ?_)
      (hu.facts.nw (by show (G₁ 0).2.ph.sy = true; rw [h0]; rcases hq with rfl | rfl <;> rfl))
    show (G₁ (G₁ 0).2.ph.cur).2.Pst
    rw [h0]
    rcases hq with rfl | rfl
    · exact hu.facts.d1 (by show (G₁ 0).2.ph.d1 = true; rw [h0]; rfl)
    · exact hu.facts.d2 (by show (G₁ 0).2.ph.d2 = true; rw [h0]; rfl)

/-- **`main` may reset the event** after its first wait: the first task has set. -/
theorem mayReset {rM : Res} : E.MayReset (proto taskOf) 0 (gO rM { ph := .rs }) := by
  rintro G₁ m₁ hg ⟨rX, -, hu⟩
  have h0 : (G₁ 0).2.ph = .rs := by rw [hg]; rfl
  refine ⟨⟨h0, fun u hl => ?_⟩, hu.facts.nw (by show (G₁ 0).2.ph.sy = true; rw [h0]; rfl)⟩
  obtain ⟨hr, hS⟩ := hl
  rcases hu.shape.lt (u := u) (fun e => by
    have e' : (G₁ u).2.ph = .none := e
    rcases hr with h | h | h
    · have h' : (G₁ u).2.ph.isMain = true := h
      rw [e'] at h'; cases h'
    · cases e'.symm.trans h
    · cases e'.symm.trans h) with rfl | rfl | rfl
  · rfl
  · exfalso
    rcases hu.facts.d1 (by show (G₁ 0).2.ph.d1 = true; rw [h0]; rfl) with h | h
    · exact hS h
    · have h' : (G₁ 1).2.ph = .fin := h
      rcases hr with h | h | h
      · have h'' : (G₁ 1).2.ph.isMain = true := h
        rw [h'] at h''; cases h''
      · cases h'.symm.trans h
      · cases h'.symm.trans h
  · exfalso
    have h' := hu.none2 (by rw [h0]; rfl)
    rcases hr with h | h | h
    · have h'' : (G₁ 2).2.ph.isMain = true := h
      rw [h'] at h''; cases h''
    · have h'' : (G₁ 2).2.ph = .st := h
      rw [h'] at h''; cases h''
    · have h'' : (G₁ 2).2.ph = .rs := h
      rw [h'] at h''; cases h''

/-- **`main`'s reset** after its first wait: the event is unset, in its second round. -/
theorem wp_reset (hp : p = EV.ptr) {G : ThreadId → Gh} {m : Mem} {d : Nat} {rM : Res}
    (hi : (proto taskOf).inv (upd G 0 (gO rM { ph := .s1 })) m) :
    (proto taskOf).WP 0 (ei.reset p) (fun _ G' m' d' => d' < d ∧ m'.current = 0 ∧
      (proto taskOf).inv (upd G' 0 (gO rM { ph := .zr })) m') G m d := by
  have hi₁ : (proto taskOf).inv (upd G 0 (gO rM { ph := .rs })) m :=
    inv_main hi rfl rfl (by decide) (by decide) (by decide) ⟨rfl, rfl⟩ fun rX hu =>
      hu.facts.main rfl (fun h => absurd rfl h) (fun _ => hu.facts.d1 (by rw [upd_self]; rfl))
        (fun h => by cases h) (fun _ => hu.facts.nw (by rw [upd_self]; rfl))
  refine WP.mono ?_ (ei.reset_wp fitsE rfl hp 0 (gO rM { ph := .rs }) rfl (.inl rfl) mayReset
    G m d hi₁)
  rintro _ G' m' d' ⟨hd, hc, ⟨hz, -⟩, hi'⟩
  refine ⟨hd, hc, inv_main hi' rfl rfl (by decide) (by decide) (by decide) ⟨rfl, rfl⟩ fun rX hu => ?_⟩
  refine hu.facts.main rfl (fun _ => iff_of_false (fun h =>
    absurd (FEvent.val_eq h hz) (by decide)) ?_) (fun _ => hu.facts.d1 (by rw [upd_self]; rfl))
    (fun h => by cases h) (fun h => by cases h)
  have h2 := hu.none2 (by rw [upd_self]; rfl)
  show ¬ (upd G' 0 (⟨.out, rM, rnil⟩, { ph := .rs }) 2).2.Pst
  rw [h2]
  rintro ((h | h) | h) <;> cases h

/-- **`isSet` after `main`'s reset** is `false`: no task of the second round is there yet. -/
theorem wp_isSetF (hp : p = EV.ptr) {G : ThreadId → Gh} {m : Mem} {d : Nat} {rM : Res}
    (hi : (proto taskOf).inv (upd G 0 (gO rM { ph := .zr })) m) :
    (proto taskOf).WP 0 (ei.isSet p) (fun b G' m' d' => d' < d ∧ m'.current = 0 ∧ b = false ∧
      (proto taskOf).inv (upd G' 0 (gO rM { ph := .zr })) m') G m d := by
  refine WP.mono ?_ (ei.isSet_wp fitsE rfl hp 0 (gO rM { ph := .zr }) rfl (.inl rfl) (.inl rfl)
    G m d hi)
  rintro b G' m' d' ⟨hd, hc, ht, -, hi'⟩
  refine ⟨hd, hc, ?_, hi'⟩
  cases b with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨rX, -, hu⟩ := hi'
    have h0 : (upd G' 0 (gO rM { ph := .zr }) 0).2.ph = .zr := by rw [upd_self]; rfl
    have hP := (hu.facts.iss (by rw [h0]; decide)).mp (ht rfl).1
    rw [h0, show Ph.zr.cur = 2 from rfl, hu.none2 (by rw [h0]; rfl)] at hP
    rcases hP with (h | h) | h <;> cases h

end Event

end Zig.EventRounds
