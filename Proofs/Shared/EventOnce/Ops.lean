import Proofs.Shared.EventOnce.Steps
import Proofs.Shared.Handoff.Ops
import ZigLean.Sep.Sync.EventTimed

/-!
# The operations of one event and one round, from the contracts

Each lemma is one call of the program as the contract's rule at the protocol's places: the task's
`set` (`EventImpl.set_wp`), `main`'s wait with a timeout (`EventTimedImpl.wait_timeout_wp_resource`) and
its `isSet` (`EventImpl.isSet_wp`). No file of this client unfolds an implementation.

- **The wait** (`wp_ewaitTimeout`): with `ok` the task has set the event, and that happened before
  `main` (`s`). With an error `main` knows nothing of the event (`w`). Its sleep is no deadlock: the
  task is there and sets the event (`ewait_live`).
- **`isSet`** (`wp_isSet`) is `true` at `s`. At `w` it is either value.
-/

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn
open Zig.Handoff (timed)

namespace Zig.EventOnce

variable [TlsSite] {Tgt : Type} {taskOf : Tgt → Option Ptr}

/-- `inv_of_box_part` for a `main` that starts with `K` and the plain mode. -/
theorem inv_of_box_timed {K : FAssn} {m : Mem} {r rG : Res} {A : Nat} {bs : Array Byte}
    (hEv : Backdrop StructSite.env rG) (ho : FOwned (upd (fun _ => rnil) 0 r) rG m)
    (hF : ((up (bytesAt sPtr A 4 .stack bs) ⋆ bext StructSite.b 4 .stack) ⋆ (K ⋆ plain)) r)
    (hs : bs.size = 4) (hE : bs = Enc.encode (0 : BitVec 32)) (hA : A % 4 = 0)
    (hth : m.threads = #[{ spawner := 0, joined := true, tls := TlsSite.tls }])
    (hat : m.atomics = #[]) (hq : m.waiters = #[]) :
    ∃ rM, timed K rM ∧ (proto taskOf).inv (upd G0 0 (gO rM { ph := .pre })) m :=
  let ⟨rM, hp, hi⟩ := inv_of_box_part hEv ho hF hs hE hA hth hat hq
  ⟨rM, sep_mono_right (fun _ h => Res.plain_of h) hp, hi⟩

variable {ι : Type} {p : Ptr}

/-- **The task's `set`.** -/
theorem wp_set (ei : EventImpl Tgt ι) (io : ι) (hgv : (proto taskOf).Gives (ei.env io))
    (hp : p = EV.ptr) {t : ThreadId} {G : ThreadId → Gh} {m : Mem} {d : Nat} {rp : Res}
    (hpP : rp.Plain) {i : Array (BlockId × BlockId)}
    (hi : (proto taskOf).inv (upd G t (gO rp { ph := .st, tls := i })) m) :
    (proto taskOf).WP t (ei.set p io) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧
      (proto taskOf).inv (upd G' t (gO rp { ph := .fin, tls := i })) m') G m d :=
  WP.mono (fun _ _ _ _ ⟨hd, hc, _, hi'⟩ => ⟨hd, hc, inv_fin hi'⟩)
    (ei.set_wp fitsE rfl hp t (gO rp { ph := .st, tls := i }) rfl (.inl rfl) rfl
      (fun h => by cases h) io hgv G m d hpP.unmetered hi)

/-- `main` is the only waiter, and each `waiting` write is its own. -/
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

/-- **`main`'s sleep at the event is no deadlock**: if the task ended, it set the event. The task is
not asleep (only `main` waits at the event, and there is no other futex), and it joins no thread. -/
theorem ewait_live {g : Gh} (hg : g.2.ph = .w) : E.SleepLive L (proto taskOf) 0 g := by
  intro G₁ m₁ hmv _ _ hi hs _ hall
  obtain ⟨rX, -, hu⟩ := hi
  have h0 : (G₁ 0).2.ph = .w := (moved_ph hmv).trans hg
  obtain ⟨hsz, -, htk⟩ := hu.shape.two (by show (G₁ 0).2.ph.run = true; rw [h0]; rfl)
  refine hs (hu.facts.iss.mpr ?_)
  rcases hall 1 (by rw [hsz]; decide) with h | h | h
  · exact .inr h.2.1
  · exfalso
    obtain ⟨w, hw, he⟩ := Array.any_eq_true'.mp h
    have e : w.1 = 1 := by simpa using he
    have hm : (G₁ w.1).2.ph.isMain = true := hu.einv.wx w.1 (.inr (hu.einv.q w hw (hu.q w hw)).1)
    rw [e] at hm; exact Ph.main_task hm htk
  · exact (Ph.main_task (p := (G₁ 1).2.ph) (by rw [h.2.1]; rfl) htk).elim

/-- **`main`'s wait with a timeout** (`EventTimedImpl`): with `ok` the task has set the event, and its
write happened before `main`. With an error `main` is still before the wait, and knows nothing of the
event. It has the clock's state again. -/
theorem wp_ewaitTimeout {T : Type} {Ok Ends Expired : T → Prop}
    (eti : EventTimedImpl Tgt ι Ok Ends Expired) (io : ι)
    (hgv : (proto taskOf).Gives (eti.timedEnv io)) (hp : p = EV.ptr)
    {to : T} (hto : Ok to) {G : ThreadId → Gh} {m : Mem} {d : Nat} {rM : Res}
    (hK : timed (eti.clock io) rM)
    (hrdy : ∀ G₁ m₁ r, timed (eti.clock io) r → L.part (G₁ 0) = r → m₁.current = 0 →
      (proto taskOf).inv G₁ m₁ → eti.Ready 0 r m₁)
    (hi : (proto taskOf).inv (upd G 0 (gO rM { ph := .w })) m) :
    (proto taskOf).WP 0 (eti.waitTimeout p io to) (fun r G' m' d' => d' < d ∧ m'.current = 0 ∧
      ∃ rM', timed (eti.clock io) rM' ∧
        (r = .ok () ∧ (proto taskOf).inv (upd G' 0 (gO rM' { ph := .s })) m' ∨
          (∃ e, r = .error e) ∧ (proto taskOf).inv (upd G' 0 (gO rM' { ph := .w })) m')) G m d := by
  obtain ⟨hone, hhb⟩ := ewait_ok hi
  obtain ⟨rR, rF, hdis, rfl, hR, hpl⟩ := hK
  refine WP.mono ?_ (eti.wait_timeout_wp_resource fitsE rfl hp 0 (gO (rsum rR rF) { ph := .w }) rfl
    rfl rfl io hgv to hto G m d rR rF hR hpl hdis rfl hone hhb (fun _ => ewait_live rfl)
    (fun G₁ m₁ rR' hR' hdis' _ hr₁ => hrdy G₁ m₁ _ ⟨rR', rF, hdis', rfl, hR', hpl⟩ hr₁) hi)
  rintro r G' m' d' ⟨hd, hc, hr, rR', hR', hdis', hi'⟩
  refine ⟨hd, hc, _, ⟨rR', rF, hdis', rfl, hR', hpl⟩, ?_⟩
  rcases hr with ⟨rfl, hset, hsy⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  · refine .inl ⟨rfl, inv_main hi' fun rX hu => ⟨hset, ?_⟩⟩
    exact hu.einv.synced_first hsy (Nat.sub_lt (FEvent.hist_pos hu.ev) Nat.one_pos) FEvent.Cur.last hset
      fun i hi hcur hv => by
        have := hu.facts.one i (by omega) hcur hv
        omega
  · exact .inr ⟨⟨_, rfl⟩, hi'⟩
  · exact .inr ⟨⟨_, rfl⟩, hi'⟩

/-- **`main`'s `isSet`**, whether its wait returned or not: `true` after a wait that returned. -/
theorem wp_isSet (ei : EventImpl Tgt ι) (hp : p = EV.ptr) {q : Ph} (hq : q.run = true)
    {G : ThreadId → Gh} {m : Mem} {d : Nat} {rM : Res}
    (hi : (proto taskOf).inv (upd G 0 (gO rM { ph := q })) m) :
    (proto taskOf).WP 0 (ei.isSet p) (fun b G' m' d' => d' < d ∧ m'.current = 0 ∧
      (q = .s → b = true) ∧ (proto taskOf).inv (upd G' 0 (gO rM { ph := q })) m') G m d := by
  refine WP.mono ?_ (ei.isSet_wp fitsE rfl hp 0 (gO rM { ph := q }) rfl (.inl rfl)
    (.inl (Ph.run_main hq)) G m d hi)
  rintro b G' m' d' ⟨hd, hc, -, hf, hi'⟩
  refine ⟨hd, hc, fun hs => ?_, hi'⟩
  cases b with
  | true => rfl
  | false =>
    exfalso
    obtain ⟨G₁, m₁, hg, ⟨rX, -, hu⟩, -, hno⟩ := hf rfl
    obtain ⟨hset, hle⟩ := hu.facts.dn (by show (G₁ 0).2.ph = .s; rw [hg]; exact hs)
    exact hno _ (Nat.sub_lt (FEvent.hist_pos hu.ev) Nat.one_pos) FEvent.Cur.last hset hle

end Zig.EventOnce
