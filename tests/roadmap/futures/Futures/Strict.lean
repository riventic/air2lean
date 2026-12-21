import Futures.Proofs
import ZigLean.Sep.Full.Future
import ZigLean.Sep.Full.ThreadFacts
import ZigLean.Sep.Full.AutoAll

/-!
# C08 strict mode: the future clients' tasks over the threads' parts

Instances of the strict future protocol (`ZigLean/Sep/Full/Future.lean`, `FutureS.proto`) for the
generated code `tests/roadmap/futures/futures.zig` (`Futures/Gen.lean`). Each instance picks the
protocol's parameters (the spawn target's record `slotOf`, the task's capture `Cap`, its end
state `Done`, the result's property `R`) and discharges the per-item obligations; the protocol's
lemmas (`task_start`, `task_wp`, `wp_async`, `wp_await`, `wp_cancel`) are stated once for every
client and every task body.

`awaitValue` and `awaitError` capture values. `cancelValue` also stops at a cancelation point.
`awaitOwned` transfers the output block to the task until its join. `awaitPair` joins
the older of two handles while preserving the newer handle. For all five clients,
`run_safe` rules out scheduler errors other than stack overflow under available spawn.
-/

open Zig Zig.Conc Zig.Conc.Proto Zig.Full Zig.Full.FAssn

namespace Futures.Strict

open FutureS
open Futures.Proofs (squareSlot square_run square_dispatch undef_u32 checkedSlot checkedSpec
  checked_dispatch checked_run checkedSpec_lawful zeroEnc undef_zero)

/-- The pending `Future(void)` that `awaitOwned` stores decodes with a result already
present. Its task still selects the pending branch of both await and cancel. -/
theorem pending_unit_decode (slot : Ptr) :
    (Enc.decode (Enc.encode ({ task := some slot, result := none } : Future Unit)) :
      Result (Future Unit)) = pure { task := some slot, result := some () } :=
  Future.decode_pending_zero slot rfl rfl

/-- The load obligation for `wp_await_task` and `wp_cancel_task` on this storage. -/
theorem pending_unit_load (p slot : Ptr) (A S : Nat) (K : BlockKind)
    (ha : (A + p.off.toNat) % Future.align Unit = 0) :
    FTTriple (up (bytesAt p A S K (Enc.encode ({ task := some slot, result := none } : Future Unit))))
      (load (Future Unit) (Future.align Unit) p)
      (fun g => ⟪g.task = some slot⟫ ⋆
        up (bytesAt p A S K (Enc.encode ({ task := some slot, result := none } : Future Unit)))) :=
  loadPending_tt ha (fun _ => ⟨(), rfl⟩)

/- The dispatch and pure-result equations are shared with the partial proofs. -/

/-- The strict protocol of `square x`: a by-value capture (`emp`), no end state beyond the
result, which is `x *% x`. -/
abbrev squareProto (x : BitVec 32) :=
  FutureS.proto (α := BitVec 32) (squareSlot x) (fun _ => emp) (fun _ _ => emp)
    (fun r => r = x * x)

/-- **Every `square` task completes under the protocol** (`run_safe`'s dispatch obligation):
from its start (`task_start`) the body computes `x *% x` with no memory access, and
`Future.complete` writes it into the record (`task_wp`). -/
theorem square_task (x : BitVec 32) (tgt : Tgt) (g : Gh Tgt) (hg : (squareProto x).init tgt g)
    (u : ThreadId) (G : ThreadId → Gh Tgt) (m : Mem) (n : Nat) (_hu : 0 < u) (hgu : G u = g)
    (hi : (squareProto x).inv G m) :
    (squareProto x).WP u (Futures.dispatch tgt) ((squareProto x).QKid u) G
      { m with current := u } n := by
  obtain ⟨r, A, slot, rfl, hsl, hi', hp⟩ := task_start hg hgu hi
  cases tgt with
  | square_future slot' y =>
    simp only [squareSlot] at hsl
    split at hsl
    · rename_i hy
      cases hsl; subst y
      rw [square_dispatch]
      exact task_wp_value hi' hp (by simp [squareSlot]) (square_run x)
        (LawfulEnc.size_encode _) (by decide)
    · cases hsl
  | _ => cases hsl

/-- The postcondition includes the scheduler's requirement that no child remains unjoined. -/
def squarePost (x v : BitVec 32) (_ : ThreadId → Gh Tgt) (m : Mem) (_ : Nat) : Prop :=
  v = x * x ∧ joinedAll 0 m

set_option maxHeartbeats 1000000 in
theorem awaitValue_main (σ : Placement) (io : Io) (x : BitVec 32) (n : Nat) :
    (squareProto x).WP 0 (Futures.awaitValue io x) (squarePost x)
      (fun _ => .none) { Futures.mem0 σ with current := 0 } n := by
  unfold Futures.awaitValue
  obtain ⟨ho, hp, ht, -⟩ := FOwned.start0_facts (σ := σ) (m := Futures.mem0 σ) rfl
  refine WP.bind (WP.liftMem_fowned (by fsym [FTriple.allocStackDrop] : FTTriple plain _ _)
    ho rfl (by simp [Futures.mem0, Mem.ofGlobals]) hp fun p m r _ _ ho₁ hq₁ hc₁ ht₁ _ _ _ _ _ => ?_)
  obtain ⟨A, b, hr⟩ := hq₁
  obtain ⟨⟨hb, h0, -, ha⟩, hr⟩ := sep_lift.mp hr
  have hal : (A + p.off.toNat) % Future.align (BitVec 32) = 0 := by
    rw [h0]; exact ha
  rw [upd_upd] at ho₁
  have hi : FutureS.Inv (squareSlot x) (fun _ _ => emp) (fun v => v = x * x)
      (upd (fun _ => .none) 0 (.main r [])) m := Inv.init ho₁ (by rw [ht₁]; exact ht)
  refine WP.bind ?_
  rw [StateT.run'_eq]
  refine WP.map ?_
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  refine wp_async_await_value hi (sep_comm hr) (Unshared.bext _ _ _)
    (fun slot => by simp [squareSlot]) (square_run x) hal (by decide) (by decide)
    (by decide) (by decide) LawfulEnc.size_encode (LawfulEnc.decode_encode _) undef_u32
    (by decide) fun _ _ _ _ hi' hc hpart => WP.pure' ?_
  exact wp_free_last hi' hc hpart hb h0 (FutureProto.consumed_size
    (LawfulEnc.size_encode _)) (by decide) fun _ hj => ⟨rfl, hj⟩

/-- Every schedule of the generated client avoids errors other than stack overflow. -/
theorem awaitValue_safe (env : Env) (henv : env.spawn = .available) {σ : Placement}
    (io : Io) (x : BitVec 32) {fuel : Nat} {o : Nat → Nat} {e : Error} :
    e ≠ .stackOverflow →
      (Sched.run env Futures.dispatch fuel o (Futures.awaitValue io x) (Futures.mem0 σ)).run ≠
        some (.error e) :=
  (squareProto x).run_safe env (Proto.of_available henv) Futures.dispatch
    (fun _ => .none) rfl (square_task x) (fun _ _ _ _ hq => hq.2) rfl (awaitValue_main σ io x)

section Checked

local instance : Enc (Except ErrName (BitVec 32)) := zeroEnc

abbrev checkedProto (x : BitVec 32) :=
  FutureS.proto (α := Except ErrName (BitVec 32)) (checkedSlot x) (fun _ => emp)
    (fun _ _ => emp) (fun r => r = checkedSpec x)

theorem checked_task (x : BitVec 32) (tgt : Tgt) (g : Gh Tgt) (hg : (checkedProto x).init tgt g)
    (u : ThreadId) (G : ThreadId → Gh Tgt) (m : Mem) (n : Nat) (_hu : 0 < u) (hgu : G u = g)
    (hi : (checkedProto x).inv G m) :
    (checkedProto x).WP u (Futures.dispatch tgt) ((checkedProto x).QKid u) G
      { m with current := u } n := by
  obtain ⟨r, A, slot, rfl, hsl, hi', hp⟩ := task_start hg hgu hi
  cases tgt with
  | checked_future slot' y =>
    simp only [checkedSlot] at hsl
    split at hsl
    · cases hsl; subst y
      rw [checked_dispatch]
      exact task_wp_value hi' hp (by simp [checkedSlot]) (checked_run x)
        (checkedSpec_lawful x).1 (by decide)
    · cases hsl
  | _ => cases hsl

set_option maxHeartbeats 1000000 in
theorem awaitError_main (σ : Placement) (io : Io) (x : BitVec 32) (n : Nat) :
    (checkedProto x).WP 0 (Futures.awaitError io x)
      (fun v _ m _ => v = checkedSpec x ∧ joinedAll 0 m)
      (fun _ => .none) { Futures.mem0 σ with current := 0 } n := by
  unfold Futures.awaitError
  obtain ⟨ho, hp, ht, -⟩ := FOwned.start0_facts (σ := σ) (m := Futures.mem0 σ) rfl
  refine WP.bind (WP.liftMem_fowned (by fsym [FTriple.allocStackDrop] : FTTriple plain _ _)
    ho rfl (by simp [Futures.mem0, Mem.ofGlobals]) hp fun p m r _ _ ho₁ hq₁ hc₁ ht₁ _ _ _ _ _ => ?_)
  obtain ⟨A, b, hr⟩ := hq₁
  obtain ⟨⟨hb, h0, -, ha⟩, hr⟩ := sep_lift.mp hr
  have hal : (A + p.off.toNat) % Future.align (Except ErrName (BitVec 32)) = 0 := by
    rw [h0]; exact ha
  rw [upd_upd] at ho₁
  have hi : FutureS.Inv (checkedSlot x) (fun _ _ => emp) (fun v => v = checkedSpec x)
      (upd (fun _ => .none) 0 (.main r [])) m := Inv.init ho₁ (by rw [ht₁]; exact ht)
  refine WP.bind ?_
  rw [StateT.run'_eq]
  refine WP.map ?_
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  refine wp_async_await_value hi (sep_comm hr) (Unshared.bext _ _ _)
    (fun slot => by simp [checkedSlot]) (checked_run x) hal (by decide) (by decide)
    (by decide) (by decide) (fun w => errorUnionEnc_size_encode
      (d := ⟨#["Zero"], by decide, by decide⟩) w) (checkedSpec_lawful x).2 undef_zero
    (by decide) fun _ _ _ _ hi' hc hpart => WP.pure' ?_
  exact wp_free_last hi' hc hpart hb h0 (FutureProto.consumed_size
    (checkedSpec_lawful x).1) (by decide) fun _ hj => ⟨rfl, hj⟩

/-- A Zig error such as `error.Zero` is a valid result of the task. -/
theorem awaitError_safe (env : Env) (henv : env.spawn = .available) {σ : Placement}
    (io : Io) (x : BitVec 32) {fuel : Nat} {o : Nat → Nat} {e : Error} :
    e ≠ .stackOverflow →
      (Sched.run env Futures.dispatch fuel o (Futures.awaitError io x) (Futures.mem0 σ)).run ≠
        some (.error e) :=
  (checkedProto x).run_safe env (Proto.of_available henv) Futures.dispatch
    (fun _ => .none) rfl (checked_task x) (fun _ _ _ _ hq => hq.2) rfl (awaitError_main σ io x)

end Checked

section Cancellation

open Futures.Proofs (cancelSlot canceledEnc cancelSpec_lawful undef_canceled cancellable_dispatch)

local instance : Enc (Except ErrName (BitVec 32)) := canceledEnc

abbrev cancelResult (x : BitVec 32) (v : Except ErrName (BitVec 32)) :=
  v = .ok (x + 1) ∨ v = .error "Canceled"

abbrev cancelProto (x : BitVec 32) :=
  FutureS.proto (cancelSlot x) (fun _ => emp) (fun _ _ => emp) (cancelResult x)

/-- In both a task and the eager branch, only checkCancel can observe a request. -/
theorem cancellable_body (x : BitVec 32) (io : Io) (u : ThreadId) (g : Gh Tgt)
    (G : ThreadId → Gh Tgt) (m : Mem) (n : Nat)
    (hi : FutureS.Inv (cancelSlot x) (fun _ _ => emp) (cancelResult x) (upd G u g) m) :
    (cancelProto x).WP u (Futures.cancellable io x) (fun v G' m' _ =>
      cancelResult x v ∧ FutureS.Inv (cancelSlot x) (fun _ _ => emp) (cancelResult x)
        (upd G' u g) m' ∧ m'.current = u) G m n := by
  unfold Futures.cancellable
  refine WP.bind ?_
  rw [StateT.run'_eq]
  refine WP.map ?_
  simp only [StateT.run_bind]
  refine WP.bind (wp_checkCancel hi fun c G₁ m₁ k h hi₁ hc => ?_)
  rcases h with rfl | rfl
  · exact WP.pure' (WP.pure' ⟨.inl rfl, hi₁, hc⟩)
  · dsimp only
    simp only [StateT.run_bind]
    refine WP.bind (WP.callRC_ok rfl ?_)
    exact WP.pure' (WP.pure' ⟨.inr rfl, hi₁, hc⟩)

theorem cancellable_task (x : BitVec 32) (tgt : Tgt) (g : Gh Tgt) (hg : (cancelProto x).init tgt g)
    (u : ThreadId) (G : ThreadId → Gh Tgt) (m : Mem) (n : Nat) (_hu : 0 < u) (hgu : G u = g)
    (hi : (cancelProto x).inv G m) :
    (cancelProto x).WP u (Futures.dispatch tgt) ((cancelProto x).QKid u) G
      { m with current := u } n := by
  obtain ⟨r, A, slot, rfl, hsl, hi', hp⟩ := task_start hg hgu hi
  cases tgt with
  | cancellable_future slot' args =>
    obtain ⟨io, y⟩ := args
    simp only [cancelSlot] at hsl
    split at hsl
    · cases hsl; subst y
      rw [cancellable_dispatch]
      refine task_wp (tgt := .cancellable_future slot (io, x)) (A := A)
        (fun v hv => (cancelSpec_lawful x v hv).1) (by decide) ?_
      exact WP.mono (fun _ _ _ _ ⟨hv, hi₁, hc⟩ =>
        ⟨hv, hc, r, hi₁, sep_lift.mpr ⟨by simp [cancelSlot], hp⟩⟩)
        (cancellable_body x io u _ G _ n (hi'.current u))
    · cases hsl
  | _ => cases hsl

set_option maxHeartbeats 1000000 in
theorem cancelValue_main (σ : Placement) (io : Io) (x : BitVec 32) (n : Nat) :
    (cancelProto x).WP 0 (Futures.cancelValue io x)
      (fun v _ m _ => cancelResult x v ∧ joinedAll 0 m)
      (fun _ => .none) { Futures.mem0 σ with current := 0 } n := by
  unfold Futures.cancelValue
  obtain ⟨ho, hp, ht, -⟩ := FOwned.start0_facts (σ := σ) (m := Futures.mem0 σ) rfl
  refine WP.bind (WP.liftMem_fowned (by fsym [FTriple.allocStackDrop] : FTTriple plain _ _)
    ho rfl (by simp [Futures.mem0, Mem.ofGlobals]) hp fun p m r _ _ ho₁ hq₁ hc₁ ht₁ _ _ _ _ _ => ?_)
  obtain ⟨A, b, hr⟩ := hq₁
  obtain ⟨⟨hb, h0, -, ha⟩, hr⟩ := sep_lift.mp hr
  have hal : (A + p.off.toNat) % Future.align (Except ErrName (BitVec 32)) = 0 := by
    rw [h0]; exact ha
  rw [upd_upd] at ho₁
  have hi : FutureS.Inv (cancelSlot x) (fun _ _ => emp) (cancelResult x)
      (upd (fun _ => .none) 0 (.main r [])) m := Inv.init ho₁ (by rw [ht₁]; exact ht)
  refine WP.bind ?_
  rw [StateT.run'_eq]
  refine WP.map ?_
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  refine wp_async_value (io := io) hi (sep_comm hr) (Unshared.bext _ _ _)
    (fun slot => by simp [cancelSlot]) (.inr rfl)
    (fun G₁ m₁ k hi₁ _ => cancellable_body x io 0 _ _ _ k (by rw [upd_upd]; exact hi₁))
    hal (by decide) (by decide) (by decide) (by decide)
    (fun w => errorUnionEnc_size_encode (d := ⟨#["Canceled"], by decide, by decide⟩) w)
    (fun w hw => (cancelSpec_lawful x w hw).2) undef_canceled (by decide)
    fun v _ _ _ _ hv hi' hc hpart => WP.pure' ?_
  exact wp_free_last hi' hc hpart hb h0 (FutureProto.consumed_size
    (cancelSpec_lawful x v hv).1) (by decide) fun _ hj => ⟨hv, hj⟩

theorem cancelValue_safe (env : Env) (henv : env.spawn = .available) {σ : Placement}
    (io : Io) (x : BitVec 32) {fuel : Nat} {o : Nat → Nat} {e : Error} :
    e ≠ .stackOverflow →
      (Sched.run env Futures.dispatch fuel o (Futures.cancelValue io x) (Futures.mem0 σ)).run ≠
        some (.error e) :=
  (cancelProto x).run_safe env (Proto.of_available henv) Futures.dispatch
    (fun _ => .none) rfl (cancellable_task x) (fun _ _ _ _ hq => hq.2) rfl (cancelValue_main σ io x)

end Cancellation

section Owned

/-- A captured output block carries its storage and the extent needed to free it after join. -/
def output (p : Ptr) (w : BitVec 32) : FAssn :=
  FAssn.ex fun A : Nat => FAssn.ex fun b : BlockId =>
    ⟪p.block = some b ∧ p.off = 0 ∧ A % 4 = 0⟫ ⋆
      (up (bytesAt p A 4 .stack (Enc.encode w)) ⋆ bext b 4 .stack)

def fillSlot : Tgt → Option Ptr
  | .fill_future slot _ => some slot
  | _ => none

def fillCap : Tgt → FAssn
  | .fill_future _ (p, _) => output p 0
  | _ => emp

def fillDone : Tgt → Unit → FAssn
  | .fill_future _ (p, w), _ => output p w
  | _, _ => emp

abbrev fillProto := FutureS.proto fillSlot fillCap fillDone (fun _ => True)

theorem fill_spec (p : Ptr) (w : BitVec 32) :
    FTTriple (output p 0) (Futures.fill p w) (fun _ => ⟪True⟫ ⋆ output p w) := by
  refine FTTriple.ex fun A => FTTriple.ex fun b => FTTriple.lift fun ⟨hb, h0, ha⟩ => ?_
  have hwrite : writeBytes (Enc.encode (0 : BitVec 32)) 0 (Enc.encode w) = Enc.encode w :=
    writeBytes_all (by rw [LawfulEnc.size_encode, LawfulEnc.size_encode])
  have ht : FTTriple (up (bytesAt p A 4 .stack (Enc.encode (0 : BitVec 32))) ⋆ bext b 4 .stack)
      (Futures.fill p w) (fun _ => up (bytesAt p A 4 .stack (Enc.encode w)) ⋆ bext b 4 .stack) := by
    unfold Futures.fill
    fsym [hwrite]
  exact ht.post fun _ _ h => sep_lift.mpr ⟨trivial, A, b, sep_lift.mpr ⟨⟨hb, h0, ha⟩, h⟩⟩

theorem fill_task (tgt : Tgt) (g : Gh Tgt) (hg : fillProto.init tgt g)
    (u : ThreadId) (G : ThreadId → Gh Tgt) (m : Mem) (n : Nat) (_hu : 0 < u) (hgu : G u = g)
    (hi : fillProto.inv G m) :
    fillProto.WP u (Futures.dispatch tgt) (fillProto.QKid u) G { m with current := u } n := by
  obtain ⟨r, A, slot, rfl, hsl, hi', hp⟩ := task_start hg hgu hi
  cases tgt with
  | fill_future slot' args =>
    obtain ⟨p, w⟩ := args
    cases hsl
    rw [Futures.Proofs.fill_dispatch]
    exact task_wp_memory hi' hp rfl (fill_spec p w) (fun _ _ => rfl) (by decide)
  | _ => cases hsl

set_option maxHeartbeats 1500000 in
theorem awaitOwned_main (σ : Placement) (io : Io) (x : BitVec 32) (n : Nat) :
    fillProto.WP 0 (Futures.awaitOwned io x) (fun v _ m _ => v = x ∧ joinedAll 0 m)
      (fun _ => .none) { Futures.mem0 σ with current := 0 } n := by
  unfold Futures.awaitOwned
  obtain ⟨ho, hp, ht, -⟩ := FOwned.start0_facts (σ := σ) (m := Futures.mem0 σ) rfl
  refine WP.bind (WP.liftMem_fowned (by fsym : FTTriple plain _ _)
    ho rfl (by simp [Futures.mem0, Mem.ofGlobals]) hp fun out m₁ r₁ _ _ ho₁ hq₁ hc₁ ht₁ _ _ _ _ _ => ?_)
  obtain ⟨Ax, bx, hx⟩ := hq₁
  obtain ⟨⟨hxb, hx0, -, hxa⟩, hx⟩ := sep_lift.mp hx
  refine WP.bind (WP.liftMem_fowned (by fsym [FTriple.allocStackDrop] : FTTriple plain _ _).frameL
    ho₁ hc₁ (by rw [ht₁]; simp [Futures.mem0, Mem.ofGlobals]) hx
    fun p m₂ r₂ _ _ ho₂ hq₂ hc₂ ht₂ _ _ _ _ _ => ?_)
  obtain ⟨A, hq⟩ := Full.sep_ex.mp (Full.sep_comm hq₂)
  obtain ⟨b, hq⟩ := Full.sep_ex.mp hq
  obtain ⟨⟨hb, h0, -, ha⟩, hq⟩ := sep_lift_right (Full.sep_comm hq)
  have hal : (A + p.off.toNat) % Future.align Unit = 0 := by rw [h0]; exact ha
  have ht₂' : m₂.threads = #[{ spawner := 0, joined := true }] := by rw [ht₂, ht₁]; exact ht
  refine WP.bind ?_
  rw [StateT.run'_eq]
  refine WP.map ?_
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  refine WP.bind (WP.liftM_fowned ((FTTriple.storeAt (k := 0) (a := 4) (0 : BitVec 32) hxb
    (by simp [Ptr.add]) (by decide) (by simp; decide) (by simp [hx0, hxa]) (by decide)).frame)
    ho₂ hc₂ (by rw [ht₂']; decide) hq fun _ m₃ r₃ _ ho₃ hq₃ hc₃ ht₃ => ?_)
  rw [upd_upd, upd_upd, upd_upd] at ho₃
  have hi : FutureS.Inv fillSlot fillDone (fun _ => True) (upd (fun _ => .none) 0 (.main r₃ [])) m₃ :=
    Inv.init ho₃ (by rw [ht₃]; exact ht₂')
  rw [writeBytes_all (by simp [LawfulEnc.size_encode_u32])] at hq₃
  have hr : ((bext b 8 .stack ⋆ up (bytesAt p A 8 .stack (Array.replicate 8 .undef))) ⋆
      output out 0) r₃ :=
    Full.sep_mono (fun _ h => Full.sep_comm h)
      (fun _ h => ⟨Ax, bx, sep_lift.mpr ⟨⟨hxb, hx0, hxa⟩, h⟩⟩) (Full.sep_comm hq₃)
  refine wp_async_capture (io := io) (D := fun _ => output out x) hi hr (Unshared.bext _ _ _)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (.inl rfl) ?_
    hal (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) (fun _ _ => rfl)
    (fun v _ => (Future.decode_consumed_cases (r := v) rfl rfl).resolve_right
      (fun h => h.1 rfl)) (fun _ => ⟨(), rfl⟩) ?_
  · intro G m k hi₀ hc
    obtain ⟨_, ho'⟩ := hi₀.own
    refine WP.liftMem_fowned (fill_spec out x).frameL ho' hc
      (Array.getElem?_eq_some_iff.mp hi₀.t0).1 (by rw [ownOf_main]; exact hr)
      fun _ m' r' _ _ ho' hpost hc' ht' _ _ _ _ _ => ?_
    obtain ⟨-, hpost'⟩ := sep_lift_right hpost
    exact ⟨trivial, hc', r', by rw [upd_upd]; exact Inv.mainStep hi₀ ho' ht',
      Full.sep_assoc' (Full.sep_mono_right (fun _ h => Full.sep_comm h) (Full.sep_assoc hpost'))⟩
  · intro _ G m k r _ hi₄ hc₄ hpost
    obtain ⟨_, ho₄⟩ := hi₄.own
    have hret := Full.sep_assoc (Full.sep_mono_left (fun _ h => Full.sep_comm h) hpost)
    obtain ⟨Ay, hret⟩ := Full.sep_ex.mp hret
    obtain ⟨by', hret⟩ := Full.sep_ex.mp hret
    obtain ⟨⟨hyb, hy0, hya⟩, hret⟩ := sep_lift.mp (Full.sep_assoc hret)
    have hld : FTTriple (up (bytesAt out Ay 4 .stack (Enc.encode x)) ⋆ bext by' 4 .stack)
        (load (BitVec 32) 4 out)
        (fun v => ⟪v = x⟫ ⋆ (up (bytesAt out Ay 4 .stack (Enc.encode x)) ⋆ bext by' 4 .stack)) := by
      fsym [FTotalTriple.loadBlock (T := BitVec 32) (A := Ay) (S := 4) (K := .stack)
        (al := 4) hyb (by decide) (by rw [LawfulEnc.size_encode_u32]; decide)
        (LawfulEnc.decode_extract x) (by simp [hy0, hya])]
    refine WP.bind (WP.liftM_fowned hld.frame ho₄ hc₄ (Array.getElem?_eq_some_iff.mp hi₄.t0).1
      (by rw [ownOf_main]; exact hret) fun v m₅ r₅ _ ho₅ hq₅ hc₅ ht₅ => WP.pure' ?_)
    obtain ⟨hv, hpost₅⟩ := sep_lift.mp (Full.sep_assoc hq₅)
    subst v
    have hi₅ := Inv.mainStep hi₄ ho₅ ht₅
    obtain ⟨_, ho₅'⟩ := hi₅.own
    have hs := FutureProto.consumed_size (r := ()) rfl
    have hf := FTTriple.ofSeq (FTotalTriple.free (A := A) (K := .stack) hb hs h0
      (by decide) (by decide)).1 (ThreadLocal.free_of (Within.refl _).sepL (Within.refl _).sepR hb hs h0)
    refine WP.bind (WP.liftMem_fowned hf.frameL ho₅' hc₅ (Array.getElem?_eq_some_iff.mp hi₅.t0).1
      (by rw [ownOf_main]; exact Full.sep_mono_right (fun _ h => Full.sep_comm h) hpost₅)
      fun _ m₆ r₆ _ _ ho₆ hq₆ hc₆ ht₆ _ _ _ _ _ => ?_)
    exact wp_free_last (Inv.mainStep hi₅ ho₆ ht₆) hc₆ (Full.sep_comm (Full.sep_emp.mp hq₆))
      hyb hy0 (LawfulEnc.size_encode_u32 x) (by decide) fun _ hj => ⟨rfl, hj⟩

theorem awaitOwned_safe (env : Env) (henv : env.spawn = .available) {σ : Placement}
    (io : Io) (x : BitVec 32) {fuel : Nat} {o : Nat → Nat} {e : Error} :
    e ≠ .stackOverflow →
      (Sched.run env Futures.dispatch fuel o (Futures.awaitOwned io x) (Futures.mem0 σ)).run ≠
        some (.error e) :=
  fillProto.run_safe env (Proto.of_available henv) Futures.dispatch
    (fun _ => .none) rfl fill_task (fun _ _ _ _ hq => hq.2) rfl (awaitOwned_main σ io x)

end Owned

section Pair

/-- Each task can have its own input. The table and ownership track the handles even
when both arguments or both results coincide. -/
def anySquareSlot : Tgt → Option Ptr
  | .square_future slot _ => some slot
  | _ => none

def isSquare (v : BitVec 32) : Prop := ∃ x : BitVec 32, v = x * x

abbrev pairProto := FutureS.proto anySquareSlot (fun _ => emp) (fun _ _ => emp) isSquare

theorem pair_task (tgt : Tgt) (g : Gh Tgt) (hg : pairProto.init tgt g)
    (u : ThreadId) (G : ThreadId → Gh Tgt) (m : Mem) (n : Nat) (_hu : 0 < u) (hgu : G u = g)
    (hi : pairProto.inv G m) :
    pairProto.WP u (Futures.dispatch tgt) (pairProto.QKid u) G { m with current := u } n := by
  obtain ⟨r, A, slot, rfl, hsl, hi', hp⟩ := task_start hg hgu hi
  cases tgt with
  | square_future slot' x =>
    cases hsl
    rw [square_dispatch]
    exact task_wp_value_of hi' hp rfl (square_run x) ⟨x, rfl⟩
      (fun w _ => LawfulEnc.size_encode w) (by decide)
  | _ => cases hsl

set_option maxHeartbeats 1500000 in
theorem awaitPair_main (σ : Placement) (io : Io) (x y : BitVec 32) (n : Nat) :
    pairProto.WP 0 (Futures.awaitPair io x y) (fun _ _ m _ => joinedAll 0 m)
      (fun _ => .none) { Futures.mem0 σ with current := 0 } n := by
  unfold Futures.awaitPair
  obtain ⟨ho, hp, ht, -⟩ := FOwned.start0_facts (σ := σ) (m := Futures.mem0 σ) rfl
  refine WP.bind (WP.liftMem_fowned (by fsym : FTTriple plain _ _)
    ho rfl (by simp [Futures.mem0, Mem.ofGlobals]) hp fun p m₁ r₁ _ _ ho₁ hq₁ hc₁ ht₁ _ _ _ _ _ => ?_)
  obtain ⟨A, b, hx⟩ := hq₁
  obtain ⟨⟨hb, h0, -, ha⟩, hx⟩ := sep_lift.mp hx
  refine WP.bind (WP.liftMem_fowned (by fsym [FTriple.allocStackDrop] : FTTriple plain _ _).frameL
    ho₁ hc₁ (by rw [ht₁]; simp [Futures.mem0, Mem.ofGlobals]) hx
    fun q m₂ r₂ _ _ ho₂ hq₂ hc₂ ht₂ _ _ _ _ _ => ?_)
  obtain ⟨B, hq⟩ := Full.sep_ex.mp (Full.sep_comm hq₂)
  obtain ⟨d, hq⟩ := Full.sep_ex.mp hq
  obtain ⟨⟨hd, hd0, -, hdA⟩, hq⟩ := sep_lift_right (Full.sep_comm hq)
  have hal : (A + p.off.toNat) % Future.align (BitVec 32) = 0 := by rw [h0]; exact ha
  have hal' : (B + q.off.toNat) % Future.align (BitVec 32) = 0 := by rw [hd0]; exact hdA
  rw [upd_upd, upd_upd] at ho₂
  have hi : FutureS.Inv anySquareSlot (fun _ _ => emp) isSquare
      (upd (fun _ => .none) 0 (.main r₂ [])) m₂ := Inv.init ho₂ (by rw [ht₂, ht₁]; exact ht)
  let E := bext b 16 .stack ⋆ bext d 16 .stack
  have he : E.Unshared := (Unshared.bext _ _ _).sep (Unshared.bext _ _ _)
  have hr : ((E ⋆ up (bytesAt q B 16 .stack (Array.replicate 16 .undef))) ⋆
      up (bytesAt p A 16 .stack (Array.replicate 16 .undef))) r₂ :=
    of_eq (by unfold E; ac_rfl) hq
  refine WP.bind ?_
  rw [StateT.run'_eq]
  refine WP.map ?_
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  refine wp_async_store hi hr (fun _ => rfl) (square_run x) ⟨x, rfl⟩ hal
    (by decide) (by decide) (by decide) (LawfulEnc.size_encode _)
    fun first G₃ m₃ k₃ r₃ hi₃ hc₃ h₃ => ?_
  have h₃' : ((E ⋆ Held anySquareSlot isSquare p A 16 .stack first) ⋆
      up (bytesAt q B 16 .stack (Array.replicate 16 .undef))) r₃ := of_eq (by ac_rfl) h₃
  refine wp_async_store hi₃ h₃' (fun _ => rfl) (square_run y) ⟨y, rfl⟩ hal'
    (by decide) (by decide) (by decide) (LawfulEnc.size_encode _)
    fun second G₄ m₄ k₄ r₄ hi₄ hc₄ h₄ => ?_
  have h₄' : ((E ⋆ Held anySquareSlot isSquare q B 16 .stack second) ⋆
      Held anySquareSlot isSquare p A 16 .stack first) r₄ := of_eq (by ac_rfl) h₄
  refine WP.bind (wp_await_held (xs := second.toList) (ys := []) hi₄ hc₄ h₄'
    (he.sep Held.unshared) hal (by decide) (by decide) (by decide)
    LawfulEnc.size_encode (fun v _ => LawfulEnc.decode_encode v) undef_u32 (by decide)
    fun a G₅ m₅ k₅ r₅ ha' hi₅ hc₅ h₅ => ?_)
  let bs := Enc.encode ({ task := none, result := some a } : Future (BitVec 32))
  have h₅' : ((E ⋆ up (bytesAt p A 16 .stack bs)) ⋆
      Held anySquareSlot isSquare q B 16 .stack second) r₅ := of_eq (by unfold bs; ac_rfl) h₅
  refine WP.bind (wp_await_held (xs := []) (ys := []) hi₅ hc₅ h₅'
    (he.sep (Unshared.up _)) hal' (by decide) (by decide) (by decide)
    LawfulEnc.size_encode (fun v _ => LawfulEnc.decode_encode v) undef_u32 (by decide)
    fun v G₆ m₆ k₆ r₆ hv hi₆ hc₆ h₆ => WP.pure' ?_)
  obtain ⟨_, ho₆⟩ := hi₆.own
  have hs := FutureProto.consumed_size (LawfulEnc.size_encode v)
  have hf := FTTriple.ofSeq (FTotalTriple.free (A := B) (K := .stack) hd hs hd0
    (by decide) (by decide)).1 (ThreadLocal.free_of (Within.refl _).sepL (Within.refl _).sepR hd hs hd0)
  refine WP.bind (WP.liftMem_fowned (hf.frameL (R := bext b 16 .stack ⋆ up (bytesAt p A 16 .stack bs)))
    ho₆ hc₆ (Array.getElem?_eq_some_iff.mp hi₆.t0).1
    (by rw [ownOf_main]; exact of_eq (by unfold E; ac_rfl) h₆)
    fun _ m₇ r₇ _ _ ho₇ hq₇ hc₇ ht₇ _ _ _ _ _ => ?_)
  exact wp_free_last (Inv.mainStep hi₆ ho₇ ht₇) hc₇ (Full.sep_emp.mp hq₇)
    hb h0 (FutureProto.consumed_size (LawfulEnc.size_encode a)) (by decide) fun _ hj => hj

/-- The first task can be joined while a later task is still outstanding. -/
theorem awaitPair_safe (env : Env) (henv : env.spawn = .available) {σ : Placement}
    (io : Io) (x y : BitVec 32) {fuel : Nat} {o : Nat → Nat} {e : Error} :
    e ≠ .stackOverflow →
      (Sched.run env Futures.dispatch fuel o (Futures.awaitPair io x y) (Futures.mem0 σ)).run ≠
        some (.error e) :=
  pairProto.run_safe env (Proto.of_available henv) Futures.dispatch
    (fun _ => .none) rfl pair_task (fun _ _ _ _ hq => hq) rfl (awaitPair_main σ io x y)

end Pair

end Futures.Strict
