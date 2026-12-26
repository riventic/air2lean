import Futures.Proofs
import ZigLean.Sep.Thread.Future
import ZigLean.Sep.Thread.ThreadFacts
import ZigLean.Sep.Fsym.AutoAll

/-!
# C08 strict mode: the future clients' tasks over the threads' parts

Instances of the strict future protocol (`ZigLean/Sep/Thread/Future.lean`, `FutureS.proto`) for the
generated code `tests/roadmap/futures/futures.zig` (`Futures/Gen.lean`). Each instance picks the
protocol's parameters (the spawn target's record `slotOf`, the task's capture `Cap`, its end
state `Done`, the result's property `R`) and discharges the per-item obligations; the protocol's
lemmas (`task_start`, `task_wp`, `wp_async`, `wp_await`, `wp_cancel`) are stated once for every
client and every task body.

`awaitValue` and `awaitError` capture values. `cancelValue` also stops at a cancelation point.
`awaitOwned` transfers the output block to the task until its join. `awaitPair` joins
the older of two handles while preserving the newer handle. For all five clients,
`run_safe` rules out scheduler errors other than stack overflow under available spawn.
`awaitOwned_result` states what `awaitOwned` returns.
-/

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn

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

/-! ## The walk of `main`

`awaitValue`, `awaitError` and `cancelValue`'s `main` are one `fsym` walk each, from
`FOwned.start0_facts`. The stops are the protocol's rules (`wp_async_from`, the await and cancel
rules below); the walk proves their side goals from these lemmas, stated for every instance. -/

section Walk
variable {Tgt α : Type} [Enc α] {slotOf : Tgt → Option Ptr} {Done : Tgt → α → FAssn}
  {R : α → Prop}

/-- `main`'s part at a stop, as the thread's part of `FOwned`. -/
theorem main_owned {G : ThreadId → Gh Tgt} {m : Mem} {r : Res} {tk : List (ThreadId × Tgt × Nat)}
    (hi : Inv slotOf Done R (upd G 0 (.main r tk)) m) :
    FOwned (upd (ownOf (upd G 0 (.main r tk)) m) 0 r) rnil m := by
  have e : upd (ownOf (upd G 0 (.main r tk)) m) 0 r = ownOf (upd G 0 (.main r tk)) m := by
    funext u
    by_cases hu : u = 0
    · subst hu; rw [upd_self, ownOf_main]
    · rw [upd_ne _ _ hu]
  rw [e]; exact hi.own

theorem main_threads {G : ThreadId → Gh Tgt} {m : Mem} (hi : Inv slotOf Done R G m) :
    0 < m.threads.size :=
  (Array.getElem?_eq_some_iff.mp hi.t0).1

theorem headCells_unshared {slot : Ptr} {A : Nat} {c : ThreadId} :
    (headCells α slot A c).Unshared :=
  (Unshared.lift _).sep (Unshared.up _)

/-- `storeFutureBytes_tt` at the alignment the generated store names. -/
theorem storeFuture_at {al : Nat} {p : Ptr} {A S : Nat} {K : BlockKind} {bs : Array Byte}
    {f' : Future α} (hal : Future.align α = al) (ha : (A + p.off.toNat) % al = 0)
    (hsz : bs.size = Future.size α) (hsz' : (Enc.encode f').size = Future.size α)
    (hK : K ≠ .constGlobal) :
    FTTriple (up (bytesAt p A S K bs)) (store al p f')
      (fun _ => up (bytesAt p A S K (Enc.encode f'))) := by
  subst hal; exact storeFutureBytes_tt ha hsz hsz' hK

/-- `storeFuture_at` for a store that the translator spells with the future's dictionary
`@Future.instEnc α enc` (an error union's `enc`) instead of the synthesized one. -/
theorem storeFutureI_at {al : Nat} {p : Ptr} {A S : Nat} {K : BlockKind} {bs : Array Byte}
    {f' : Future α} (hal : Future.align α = al) (ha : (A + p.off.toNat) % al = 0)
    (hsz : bs.size = Future.size α) (hsz' : (Enc.encode f').size = Future.size α)
    (hK : K ≠ .constGlobal) :
    FTTriple (up (bytesAt p A S K bs)) (@store (Future α) (@Future.instEnc α inferInstance) al p f')
      (fun _ => up (bytesAt p A S K (Enc.encode f'))) :=
  storeFuture_at hal ha hsz hsz' hK

variable {Cap : Tgt → FAssn} {σ : Type}

/-- A pending future's record: its address facts, from the task's part. -/
theorem Inv.pending_rec {G : ThreadId → Gh Tgt} {m : Mem} {r : Res}
    {tk : List (ThreadId × Tgt × Nat)} {c : ThreadId} {tgt : Tgt} {A : Nat} {slot : Ptr}
    (hi : Inv slotOf Done R (upd G 0 (.main r tk)) m) (hm : (c, tgt, A) ∈ tk)
    (hsl : slotOf tgt = some slot) : slot.off = 0 ∧ A % Future.align α = 0 := by
  obtain ⟨r', tk', w, h0, hp⟩ := hi.main
  rw [upd_self] at h0; cases h0
  obtain ⟨-, -, rc, d, hg⟩ := hp.1 c tgt A hm
  obtain ⟨-, hT⟩ := hi.tasks c rc tgt A d hg
  cases d with
  | false =>
    obtain ⟨sl, hs⟩ := hT
    obtain ⟨hsl', r₁, r₂, hd, rfl, ⟨r₃, r₄, hd', rfl, hc, b, hb⟩, -⟩ := sep_lift.mp hs
    obtain ⟨⟨-, h0, hA⟩, -⟩ := sep_lift.mp hb
    rw [hsl] at hsl'; cases hsl'; exact ⟨h0, hA⟩
  | true =>
    obtain ⟨sl, v, hs⟩ := hT
    obtain ⟨⟨hsl', -⟩, r₁, r₂, hd, rfl, ⟨r₃, r₄, hd', rfl, hc, b, hb⟩, -⟩ := sep_lift.mp hs
    obtain ⟨⟨-, h0, hA⟩, -⟩ := sep_lift.mp hb
    rw [hsl] at hsl'; cases hsl'; exact ⟨h0, hA⟩

/-- `wp_await_task_from` for a pending future in owned bytes, the frame `M` between them and
the task's record. -/
theorem wp_await_pending {io : Io} {p slot : Ptr} {c : ThreadId} {tgt : Tgt} {A B S : Nat}
    {K : BlockKind} {s : σ} {G : ThreadId → Gh Tgt} {m : Mem} {n : Nat} {r : Res}
    {tk : List (ThreadId × Tgt × Nat)} {M : FAssn}
    {Q : α × σ → (ThreadId → Gh Tgt) → Mem → Nat → Prop}
    (hi : Inv slotOf Done R (upd G 0 (.main r tk)) m) (hc : m.current = 0)
    (hr : (up (bytesAt p B S K (Enc.encode ({ task := some slot, result := none } : Future α))) ⋆
      M ⋆ up (bytesAt slot A (Future.size α) .heap (headBytes α c))) r)
    (hM : M.Unshared) (hm : (c, tgt, A) ∈ tk) (hsl : slotOf tgt = some slot)
    (ha : (B + p.off.toNat) % Future.align α = 0) (hK : K ≠ .constGlobal)
    (hal8 : Future.align α % 8 = 0) (hal : Future.align α % Enc.align α = 0)
    (hsize : ∀ w : α, (Enc.encode w).size = Enc.size α)
    (hdecode : ∀ v, R v → Enc.decode (Enc.encode v) = (pure v : Result α))
    (hnz : Enc.size α ≠ 0)
    (hQ : ∀ v G₁ m₁ k r₁, R v →
      Inv slotOf Done R (upd G₁ 0 (.main r₁ (tk.filter (·.1 != c)))) m₁ → m₁.current = 0 →
      ((M ⋆ Done tgt v) ⋆
        up (bytesAt p B S K (Enc.encode ({ task := none, result := some v } : Future α)))) r₁ →
      Q (v, s) G₁ m₁ k) :
    (proto slotOf Cap Done R).WP 0 ((awaitC io p : CM Tgt σ α).run s) Q G m n := by
  obtain ⟨hs0, hA⟩ := Inv.pending_rec hi hm hsl
  have hr' : ((M ⋆ up (bytesAt p B S K (Enc.encode ({ task := some slot, result := none } :
      Future α)))) ⋆ headCells α slot A c) r := by
    have h1 : ((M ⋆ up (bytesAt p B S K (Enc.encode ({ task := some slot, result := none } :
        Future α)))) ⋆ up (bytesAt slot A (Future.size α) .heap (headBytes α c))) r :=
      of_eq (by ac_rfl) hr
    exact sep_mono_right (fun _ h => (sep_lift.mpr ⟨⟨hs0, hA⟩, h⟩ : headCells α slot A c _)) h1
  exact wp_await_task_from hi hc hr'
    ((hM.sep (Unshared.up _)).sep headCells_unshared) hm hsl hal8 hal
    (fun w hw => ⟨hsize w, hdecode w hw⟩) (loadPending_tt ha (fun h => absurd h hnz))
    (fun w => storeFuture_tt ha (pending_size slot) (FutureProto.consumed_size (hsize w)) hK) hQ

/-- `wp_await_consumed_from` for a consumed future in owned bytes, its frame `M` after them. -/
theorem wp_await_settled {io : Io} {p : Ptr} {v : α} {B S : Nat} {K : BlockKind} {s : σ}
    {G : ThreadId → Gh Tgt} {m : Mem} {n : Nat} {r : Res} {tk : List (ThreadId × Tgt × Nat)}
    {M : FAssn} {Q : α × σ → (ThreadId → Gh Tgt) → Mem → Nat → Prop}
    (hi : Inv slotOf Done R (upd G 0 (.main r tk)) m) (hc : m.current = 0)
    (hr : (up (bytesAt p B S K (Enc.encode ({ task := none, result := some v } : Future α))) ⋆ M) r)
    (ha : (B + p.off.toNat) % Future.align α = 0)
    (hsize : (Enc.encode v).size = Enc.size α)
    (hdecode : Enc.decode (Enc.encode v) = (pure v : Result α))
    (hund : ∀ w : α, Enc.decode (Array.replicate (Enc.size α) Byte.undef) ≠ (pure w : Result α))
    (hQ : ∀ m₁ r₁, Inv slotOf Done R (upd G 0 (.main r₁ tk)) m₁ → m₁.current = 0 →
      (up (bytesAt p B S K (Enc.encode ({ task := none, result := some v } : Future α))) ⋆ M) r₁ →
      Q (v, s) G m₁ n) :
    (proto slotOf Cap Done R).WP 0 ((awaitC io p : CM Tgt σ α).run s) Q G m n :=
  wp_await_consumed_from hi hc (sep_comm hr)
    (loadFuture_tt ha (FutureProto.consumed_size hsize)
      (FutureProto.decode_consumed_def hsize hdecode hund))
    fun m₁ r₁ hi₁ hc₁ h => hQ m₁ r₁ hi₁ hc₁ (sep_comm h)

/-- `wp_cancel_task_from` for a pending future in owned bytes (as `wp_await_pending`). -/
theorem wp_cancel_pending {io : Io} {p slot : Ptr} {c : ThreadId} {tgt : Tgt} {A B S : Nat}
    {K : BlockKind} {s : σ} {G : ThreadId → Gh Tgt} {m : Mem} {n : Nat} {r : Res}
    {tk : List (ThreadId × Tgt × Nat)} {M : FAssn}
    {Q : α × σ → (ThreadId → Gh Tgt) → Mem → Nat → Prop}
    (hi : Inv slotOf Done R (upd G 0 (.main r tk)) m) (hc : m.current = 0)
    (hr : (up (bytesAt p B S K (Enc.encode ({ task := some slot, result := none } : Future α))) ⋆
      M ⋆ up (bytesAt slot A (Future.size α) .heap (headBytes α c))) r)
    (hM : M.Unshared) (hm : (c, tgt, A) ∈ tk) (hsl : slotOf tgt = some slot)
    (ha : (B + p.off.toNat) % Future.align α = 0) (hK : K ≠ .constGlobal)
    (hal8 : Future.align α % 8 = 0) (hal : Future.align α % Enc.align α = 0)
    (hsize : ∀ w : α, (Enc.encode w).size = Enc.size α)
    (hdecode : ∀ v, R v → Enc.decode (Enc.encode v) = (pure v : Result α))
    (hnz : Enc.size α ≠ 0)
    (hQ : ∀ v G₁ m₁ k r₁, R v →
      Inv slotOf Done R (upd G₁ 0 (.main r₁ (tk.filter (·.1 != c)))) m₁ → m₁.current = 0 →
      ((M ⋆ Done tgt v) ⋆
        up (bytesAt p B S K (Enc.encode ({ task := none, result := some v } : Future α)))) r₁ →
      Q (v, s) G₁ m₁ k) :
    (proto slotOf Cap Done R).WP 0 ((cancelC io p : CM Tgt σ α).run s) Q G m n := by
  obtain ⟨hs0, hA⟩ := Inv.pending_rec hi hm hsl
  have hr' : ((M ⋆ up (bytesAt p B S K (Enc.encode ({ task := some slot, result := none } :
      Future α)))) ⋆ headCells α slot A c) r := by
    have h1 : ((M ⋆ up (bytesAt p B S K (Enc.encode ({ task := some slot, result := none } :
        Future α)))) ⋆ up (bytesAt slot A (Future.size α) .heap (headBytes α c))) r :=
      of_eq (by ac_rfl) hr
    exact sep_mono_right (fun _ h => (sep_lift.mpr ⟨⟨hs0, hA⟩, h⟩ : headCells α slot A c _)) h1
  exact wp_cancel_task_from hi hc hr'
    ((hM.sep (Unshared.up _)).sep headCells_unshared) hm hsl hal8 hal
    (fun w hw => ⟨hsize w, hdecode w hw⟩) (loadPending_tt ha (fun h => absurd h hnz))
    (fun w => storeFuture_tt ha (pending_size slot) (FutureProto.consumed_size (hsize w)) hK) hQ

/-- `wp_cancel_consumed_from` for a consumed future in owned bytes (as `wp_await_settled`). -/
theorem wp_cancel_settled {io : Io} {p : Ptr} {v : α} {B S : Nat} {K : BlockKind} {s : σ}
    {G : ThreadId → Gh Tgt} {m : Mem} {n : Nat} {r : Res} {tk : List (ThreadId × Tgt × Nat)}
    {M : FAssn} {Q : α × σ → (ThreadId → Gh Tgt) → Mem → Nat → Prop}
    (hi : Inv slotOf Done R (upd G 0 (.main r tk)) m) (hc : m.current = 0)
    (hr : (up (bytesAt p B S K (Enc.encode ({ task := none, result := some v } : Future α))) ⋆ M) r)
    (ha : (B + p.off.toNat) % Future.align α = 0)
    (hsize : (Enc.encode v).size = Enc.size α)
    (hdecode : Enc.decode (Enc.encode v) = (pure v : Result α))
    (hund : ∀ w : α, Enc.decode (Array.replicate (Enc.size α) Byte.undef) ≠ (pure w : Result α))
    (hQ : ∀ m₁ r₁, Inv slotOf Done R (upd G 0 (.main r₁ tk)) m₁ → m₁.current = 0 →
      (up (bytesAt p B S K (Enc.encode ({ task := none, result := some v } : Future α))) ⋆ M) r₁ →
      Q (v, s) G m₁ n) :
    (proto slotOf Cap Done R).WP 0 ((cancelC io p : CM Tgt σ α).run s) Q G m n :=
  wp_cancel_consumed_from hi hc (sep_comm hr)
    (loadFuture_tt ha (FutureProto.consumed_size hsize)
      (FutureProto.decode_consumed_def hsize hdecode hund))
    fun m₁ r₁ hi₁ hc₁ h => hQ m₁ r₁ hi₁ hc₁ (sep_comm h)

end Walk

/-- The join of the table's head task removes it. -/
theorem filter_head {β : Type} (c : ThreadId) (e : β) (l : List (ThreadId × β)) :
    ((c, e) :: l).filter (fun x => x.1 != c) = l.filter (fun x => x.1 != c) := by
  simp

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

/-- The postcondition includes the scheduler's requirement that no child remains unjoined, and that
the client freed its future's storage and the task's record (`Freed`). -/
def squarePost (x v : BitVec 32) (_ : ThreadId → Gh Tgt) (m : Mem) (_ : Nat) : Prop :=
  v = x * x ∧ allConsumed m ∧ Freed m

theorem consumed_size_lawful {α : Type} [Enc α] [LawfulEnc α] (v : α) :
    (Enc.encode ({ task := none, result := some v } : Future α)).size = Future.size α :=
  FutureProto.consumed_size (LawfulEnc.size_encode v)

theorem fut_size_u32 : Future.size (BitVec 32) = 16 := rfl
theorem fut_align_u32 : Future.align (BitVec 32) = 8 := rfl

attribute [local fsym_arith] pending_size consumed_size_lawful fut_size_u32 fut_align_u32

set_option maxHeartbeats 1000000 in
theorem awaitValue_main (σ : Placement) (io : Io) (x : BitVec 32) (n : Nat) :
    (squareProto x).WP 0 (Futures.awaitValue io x) (squarePost x)
      (fun _ => .none) { Futures.mem0 σ with current := 0 } n := by
  unfold Futures.awaitValue
  obtain ⟨ho, hp, ht, -⟩ := FOwned.start0_facts (σ := σ) (m := Futures.mem0 σ) rfl
  fsym [FTriple.allocStackDrop, WP.liftMem_fownedT (x := Zig.free _),
    FTTriple.liftR_ok (square_run x), Inv.init (α := BitVec 32),
    wp_async_from (α := BitVec 32) (C := emp) (hr := sep_emp.mpr _),
    wp_await_pending (α := BitVec 32) (hsize := LawfulEnc.size_encode)
      (hdecode := fun v _ => LawfulEnc.decode_encode v),
    wp_await_settled (α := BitVec 32) (hsize := LawfulEnc.size_encode _)
      (hdecode := LawfulEnc.decode_encode _) (hund := undef_u32),
    Inv.mainStep (α := BitVec 32), Inv.allConsumed_main (α := BitVec 32),
    Inv.freed (α := BitVec 32), main_owned (α := BitVec 32), main_threads (α := BitVec 32),
    Unshared.bext, Unshared.bauth, Unshared.up, List.mem_cons_self,
    storeFuture_at (α := BitVec 32), upd_upd, ownOf_main, filter_head, List.filter_nil,
    squarePost, squareSlot]

/-- Every schedule of the generated client avoids errors other than stack overflow. -/
theorem awaitValue_safe (env : Env) (henv : env.spawn = .available) {σ : Placement}
    (io : Io) (x : BitVec 32) {fuel : Nat} {o : Nat → Nat} {e : Error} :
    e ≠ .stackOverflow →
      (Sched.run env Futures.dispatch fuel o (Futures.awaitValue io x) (Futures.mem0 σ)).run ≠
        some (.error e) :=
  (squareProto x).run_safe env (Proto.of_available henv) Futures.dispatch
    (fun _ => .none) rfl (square_task x) (fun _ _ _ _ hq => hq.2.1) rfl (awaitValue_main σ io x)

section Checked

/- The dictionary itself, not a named instance for it: the generated code spells it
`errorUnionEnc …`, which `zeroEnc` unfolds to reducibly (the walk matches commands so). -/
attribute [local instance] zeroEnc

abbrev checkedProto (x : BitVec 32) :=
  FutureS.proto (α := Except ErrName (BitVec 32)) (checkedSlot x) (fun _ => emp)
    (fun _ _ => emp) (fun r => r = checkedSpec x)

theorem zero_size (w : Except ErrName (BitVec 32)) :
    (Enc.encode w).size = Enc.size (Except ErrName (BitVec 32)) :=
  errorUnionEnc_size_encode (d := ⟨#["Zero"], by decide, by decide⟩) w

theorem consumed_size_zero (v : Except ErrName (BitVec 32)) :
    (Enc.encode ({ task := none, result := some v } : Future (Except ErrName (BitVec 32)))).size =
      16 :=
  FutureProto.consumed_size (zero_size v)

theorem pending_size_zero (slot : Ptr) :
    (Enc.encode ({ task := some slot, result := none } : Future (Except ErrName (BitVec 32)))).size =
      16 :=
  pending_size slot

theorem fut_align_zero : Future.align (Except ErrName (BitVec 32)) = 8 := rfl
theorem fut_size_zero : Future.size (Except ErrName (BitVec 32)) = 16 := rfl

attribute [local fsym_arith] consumed_size_zero pending_size_zero fut_align_zero fut_size_zero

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
      (fun v _ m _ => v = checkedSpec x ∧ allConsumed m ∧ Freed m)
      (fun _ => .none) { Futures.mem0 σ with current := 0 } n := by
  unfold Futures.awaitError
  obtain ⟨ho, hp, ht, -⟩ := FOwned.start0_facts (σ := σ) (m := Futures.mem0 σ) rfl
  fsym [FTriple.allocStackDrop, WP.liftMem_fownedT (x := Zig.free _),
    FTTriple.liftR_ok (checked_run x), Inv.init (α := Except ErrName (BitVec 32)),
    wp_async_from (α := Except ErrName (BitVec 32)) (C := emp) (hr := sep_emp.mpr _),
    wp_await_pending (α := Except ErrName (BitVec 32)) (hsize := zero_size)
      (hdecode := fun v (hv : v = checkedSpec x) => by subst hv; exact (checkedSpec_lawful x).2),
    wp_await_settled (α := Except ErrName (BitVec 32)) (hsize := (checkedSpec_lawful x).1)
      (hdecode := (checkedSpec_lawful x).2) (hund := undef_zero),
    Inv.mainStep (α := Except ErrName (BitVec 32)),
    Inv.allConsumed_main (α := Except ErrName (BitVec 32)),
    Inv.freed (α := Except ErrName (BitVec 32)),
    main_owned (α := Except ErrName (BitVec 32)), main_threads (α := Except ErrName (BitVec 32)),
    Unshared.bext, Unshared.bauth, Unshared.up, List.mem_cons_self,
    storeFutureI_at (α := Except ErrName (BitVec 32)), upd_upd, ownOf_main, filter_head,
    List.filter_nil, checkedSlot]

/-- A Zig error such as `error.Zero` is a valid result of the task. -/
theorem awaitError_safe (env : Env) (henv : env.spawn = .available) {σ : Placement}
    (io : Io) (x : BitVec 32) {fuel : Nat} {o : Nat → Nat} {e : Error} :
    e ≠ .stackOverflow →
      (Sched.run env Futures.dispatch fuel o (Futures.awaitError io x) (Futures.mem0 σ)).run ≠
        some (.error e) :=
  (checkedProto x).run_safe env (Proto.of_available henv) Futures.dispatch
    (fun _ => .none) rfl (checked_task x) (fun _ _ _ _ hq => hq.2.1) rfl (awaitError_main σ io x)

end Checked

section Cancellation

open Futures.Proofs (cancelSlot canceledEnc cancelSpec_lawful undef_canceled cancellable_dispatch)

/- The dictionary itself, as in `Checked`. -/
attribute [local instance] canceledEnc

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

/-- `cancellable_body` in `main`'s eager run of the task. -/
theorem cancellable_main (x : BitVec 32) (io : Io) (G : ThreadId → Gh Tgt) (m : Mem) (n : Nat)
    (r : Res) (tk : List (ThreadId × Tgt × Nat))
    (hi : FutureS.Inv (cancelSlot x) (fun _ _ => emp) (cancelResult x) (upd G 0 (.main r tk)) m) :
    (cancelProto x).WP 0 (Futures.cancellable io x) (fun v G' m' _ =>
      cancelResult x v ∧ FutureS.Inv (cancelSlot x) (fun _ _ => emp) (cancelResult x)
        (upd G' 0 (.main r tk)) m' ∧ m'.current = 0) (upd G 0 (.main r tk)) m n :=
  cancellable_body x io 0 _ _ m n (by rw [upd_upd]; exact hi)

theorem canceled_size (w : Except ErrName (BitVec 32)) :
    (Enc.encode w).size = Enc.size (Except ErrName (BitVec 32)) :=
  errorUnionEnc_size_encode (d := ⟨#["Canceled"], by decide, by decide⟩) w

theorem consumed_size_canceled (v : Except ErrName (BitVec 32)) :
    (Enc.encode ({ task := none, result := some v } : Future (Except ErrName (BitVec 32)))).size =
      16 :=
  FutureProto.consumed_size (canceled_size v)

theorem pending_size_canceled (slot : Ptr) :
    (Enc.encode ({ task := some slot, result := none } : Future (Except ErrName (BitVec 32)))).size =
      16 :=
  pending_size slot

theorem fut_align_canceled : Future.align (Except ErrName (BitVec 32)) = 8 := rfl
theorem fut_size_canceled : Future.size (Except ErrName (BitVec 32)) = 16 := rfl

attribute [local fsym_arith] consumed_size_canceled pending_size_canceled fut_align_canceled
  fut_size_canceled

set_option maxHeartbeats 1000000 in
theorem cancelValue_main (σ : Placement) (io : Io) (x : BitVec 32) (n : Nat) :
    (cancelProto x).WP 0 (Futures.cancelValue io x)
      (fun v _ m _ => cancelResult x v ∧ allConsumed m ∧ Freed m)
      (fun _ => .none) { Futures.mem0 σ with current := 0 } n := by
  unfold Futures.cancelValue
  obtain ⟨ho, hp, ht, -⟩ := FOwned.start0_facts (σ := σ) (m := Futures.mem0 σ) rfl
  fsym [FTriple.allocStackDrop, WP.liftMem_fownedT (x := Zig.free _),
    Inv.init (α := Except ErrName (BitVec 32)),
    wp_async_from (α := Except ErrName (BitVec 32)) (C := emp) (hr := sep_emp.mpr _),
    cancellable_main,
    wp_cancel_pending (α := Except ErrName (BitVec 32)) (hsize := canceled_size)
      (hdecode := fun v hv => (cancelSpec_lawful x v hv).2),
    wp_cancel_settled (α := Except ErrName (BitVec 32)) (hsize := (cancelSpec_lawful x _ _).1)
      (hdecode := (cancelSpec_lawful x _ _).2) (hund := undef_canceled),
    Inv.mainStep (α := Except ErrName (BitVec 32)),
    Inv.allConsumed_main (α := Except ErrName (BitVec 32)),
    Inv.freed (α := Except ErrName (BitVec 32)),
    main_owned (α := Except ErrName (BitVec 32)), main_threads (α := Except ErrName (BitVec 32)),
    Unshared.bext, Unshared.bauth, Unshared.up, List.mem_cons_self,
    storeFutureI_at (α := Except ErrName (BitVec 32)), upd_upd, ownOf_main, filter_head,
    List.filter_nil, cancelSlot]

theorem cancelValue_safe (env : Env) (henv : env.spawn = .available) {σ : Placement}
    (io : Io) (x : BitVec 32) {fuel : Nat} {o : Nat → Nat} {e : Error} :
    e ≠ .stackOverflow →
      (Sched.run env Futures.dispatch fuel o (Futures.cancelValue io x) (Futures.mem0 σ)).run ≠
        some (.error e) :=
  (cancelProto x).run_safe env (Proto.of_available henv) Futures.dispatch
    (fun _ => .none) rfl (cancellable_task x) (fun _ _ _ _ hq => hq.2.1) rfl (cancelValue_main σ io x)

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
    fillProto.WP 0 (Futures.awaitOwned io x) (fun v _ m _ => v = x ∧ allConsumed m ∧ Freed m)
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
  obtain ⟨A, hq⟩ := Zig.sep_ex.mp (Zig.sep_comm hq₂)
  obtain ⟨b, hq⟩ := Zig.sep_ex.mp hq
  obtain ⟨⟨hb, h0, -, ha⟩, hq⟩ := sep_lift_right (Zig.sep_comm hq)
  have hal : (A + p.off.toNat) % Future.align Unit = 0 := by rw [h0]; exact ha
  have ht₂' : m₂.threads = #[{ spawner := 0, joined := true }] := by rw [ht₂, ht₁]; exact ht
  refine WP.bind ?_
  rw [StateT.run'_eq]
  refine WP.map ?_
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  refine WP.bind (WP.liftM_fowned (by fsym : FTTriple _ _ _).frame ho₂ hc₂
    (by rw [ht₂']; decide) hq fun _ m₃ r₃ _ ho₃ hq₃ hc₃ ht₃ => ?_)
  rw [upd_upd, upd_upd, upd_upd] at ho₃
  have hi : FutureS.Inv fillSlot fillDone (fun _ => True) (upd (fun _ => .none) 0 (.main r₃ [])) m₃ :=
    Inv.init ho₃ (by rw [ht₃]; exact ht₂')
  rw [writeBytes_all (by simp [LawfulEnc.size_encode_u32])] at hq₃
  have hr : ((bext b 8 .stack ⋆ up (bytesAt p A 8 .stack (Array.replicate 8 .undef))) ⋆
      output out 0) r₃ :=
    Zig.sep_mono (fun _ h => Zig.sep_comm h)
      (fun _ h => ⟨Ax, bx, sep_lift.mpr ⟨⟨hxb, hx0, hxa⟩, h⟩⟩) (Zig.sep_comm hq₃)
  refine wp_async_capture (io := io) (D := fun _ => output out x) hi hr (Unshared.bext _ _ _)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (.inl rfl) ?_
    hal (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) (fun _ _ => rfl)
    (fun v _ => (Future.decode_consumed_cases (r := v) rfl rfl).resolve_right
      (fun h => h.1 rfl)) (fun _ => ⟨(), rfl⟩) ?_
  · intro G m k hi₀ hc
    have ho' := hi₀.own
    refine WP.liftMem_fowned (fill_spec out x).frameL ho' hc
      (Array.getElem?_eq_some_iff.mp hi₀.t0).1 (by rw [ownOf_main]; exact hr)
      fun _ m' r' _ _ ho' hpost hc' ht' _ _ _ _ _ => ?_
    obtain ⟨-, hpost'⟩ := sep_lift_right hpost
    exact ⟨trivial, hc', r', by rw [upd_upd]; exact Inv.mainStep hi₀ ho' ht',
      Zig.sep_assoc' (Zig.sep_mono_right (fun _ h => Zig.sep_comm h) (Zig.sep_assoc hpost'))⟩
  · intro _ G m k r _ hi₄ hc₄ hpost
    have ho₄ := hi₄.own
    have hret := Zig.sep_assoc (Zig.sep_mono_left (fun _ h => Zig.sep_comm h) hpost)
    obtain ⟨Ay, hret⟩ := Zig.sep_ex.mp hret
    obtain ⟨by', hret⟩ := Zig.sep_ex.mp hret
    obtain ⟨⟨hyb, hy0, hya⟩, hret⟩ := sep_lift.mp (Zig.sep_assoc hret)
    have hld : FTTriple (up (bytesAt out Ay 4 .stack (Enc.encode x)) ⋆ bext by' 4 .stack)
        (load (BitVec 32) 4 out)
        (fun v => ⟪v = x⟫ ⋆ (up (bytesAt out Ay 4 .stack (Enc.encode x)) ⋆ bext by' 4 .stack)) := by
      fsym [FTotalTriple.loadBlock (T := BitVec 32) (A := Ay) (S := 4) (K := .stack)
        (al := 4) hyb (by decide) (by rw [LawfulEnc.size_encode_u32]; decide)
        (LawfulEnc.decode_extract x) (by simp [hy0, hya])]
    refine WP.bind (WP.liftM_fowned hld.frame ho₄ hc₄ (Array.getElem?_eq_some_iff.mp hi₄.t0).1
      (by rw [ownOf_main]; exact hret) fun v m₅ r₅ _ ho₅ hq₅ hc₅ ht₅ => WP.pure' ?_)
    obtain ⟨hv, hpost₅⟩ := sep_lift.mp (Zig.sep_assoc hq₅)
    subst v
    have hi₅ := Inv.mainStep hi₄ ho₅ ht₅
    have ho₅' := hi₅.own
    have hs := FutureProto.consumed_size (r := ()) rfl
    have hf := FTTriple.ofSeq (FTotalTriple.free (A := A) (K := .stack) hb hs h0
      (by decide) (by decide)).1 (ThreadLocal.free_of (Within.refl _).sepL (Within.refl _).sepR hb hs h0)
    refine WP.bind (WP.liftMem_fowned hf.frameL ho₅' hc₅ (Array.getElem?_eq_some_iff.mp hi₅.t0).1
      (by rw [ownOf_main]; exact Zig.sep_mono_right (fun _ h => Zig.sep_comm h) hpost₅)
      fun _ m₆ r₆ _ _ ho₆ hq₆ hc₆ ht₆ _ _ _ _ _ => ?_)
    exact wp_free_last (Inv.mainStep hi₅ ho₆ ht₆) hc₆ (Zig.sep_comm (Zig.sep_emp.mp hq₆))
      hyb hy0 (LawfulEnc.size_encode_u32 x) (by decide) fun _ hj hf => ⟨rfl, hj, hf⟩

theorem awaitOwned_safe (env : Env) (henv : env.spawn = .available) {σ : Placement}
    (io : Io) (x : BitVec 32) {fuel : Nat} {o : Nat → Nat} {e : Error} :
    e ≠ .stackOverflow →
      (Sched.run env Futures.dispatch fuel o (Futures.awaitOwned io x) (Futures.mem0 σ)).run ≠
        some (.error e) :=
  fillProto.run_safe env (Proto.of_available henv) Futures.dispatch
    (fun _ => .none) rfl fill_task (fun _ _ _ _ hq => hq.2.1) rfl (awaitOwned_main σ io x)

/-- **Ownership transfer.** Under every schedule, every result of `awaitOwned(io, x)` is the value
the task stored through its captured pointer, `x`, with every task joined and every block freed. -/
theorem awaitOwned_result (env : Env) (henv : env.spawn = .available) {σ : Placement}
    (io : Io) (x : BitVec 32) {fuel : Nat} {o : Nat → Nat} {v : BitVec 32} {m : Mem}
    (h : (Sched.run env Futures.dispatch fuel o (Futures.awaitOwned io x) (Futures.mem0 σ)).run =
      some (.ok (v, m))) : v = x ∧ allConsumed m ∧ Freed m := by
  obtain ⟨_, _, hv⟩ := fillProto.run_sound env (Proto.of_available henv) Futures.dispatch
    (fun _ => .none) fill_task (fun _ _ _ _ _ hq => hq.2.1) rfl (awaitOwned_main σ io x) h
  exact hv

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
    pairProto.WP 0 (Futures.awaitPair io x y) (fun _ _ m _ => allConsumed m ∧ Freed m)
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
  obtain ⟨B, hq⟩ := Zig.sep_ex.mp (Zig.sep_comm hq₂)
  obtain ⟨d, hq⟩ := Zig.sep_ex.mp hq
  obtain ⟨⟨hd, hd0, -, hdA⟩, hq⟩ := sep_lift_right (Zig.sep_comm hq)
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
  have ho₆ := hi₆.own
  have hs := FutureProto.consumed_size (LawfulEnc.size_encode v)
  have hf := FTTriple.ofSeq (FTotalTriple.free (A := B) (K := .stack) hd hs hd0
    (by decide) (by decide)).1 (ThreadLocal.free_of (Within.refl _).sepL (Within.refl _).sepR hd hs hd0)
  refine WP.bind (WP.liftMem_fowned (hf.frameL (R := bext b 16 .stack ⋆ up (bytesAt p A 16 .stack bs)))
    ho₆ hc₆ (Array.getElem?_eq_some_iff.mp hi₆.t0).1
    (by rw [ownOf_main]; exact of_eq (by unfold E; ac_rfl) h₆)
    fun _ m₇ r₇ _ _ ho₇ hq₇ hc₇ ht₇ _ _ _ _ _ => ?_)
  exact wp_free_last (Inv.mainStep hi₆ ho₇ ht₇) hc₇ (Zig.sep_emp.mp hq₇)
    hb h0 (FutureProto.consumed_size (LawfulEnc.size_encode a)) (by decide) fun _ hj hf => ⟨hj, hf⟩

/-- The first task can be joined while a later task is still outstanding. -/
theorem awaitPair_safe (env : Env) (henv : env.spawn = .available) {σ : Placement}
    (io : Io) (x y : BitVec 32) {fuel : Nat} {o : Nat → Nat} {e : Error} :
    e ≠ .stackOverflow →
      (Sched.run env Futures.dispatch fuel o (Futures.awaitPair io x y) (Futures.mem0 σ)).run ≠
        some (.error e) :=
  pairProto.run_safe env (Proto.of_available henv) Futures.dispatch
    (fun _ => .none) rfl pair_task (fun _ _ _ _ hq => hq.1) rfl (awaitPair_main σ io x y)

end Pair

end Futures.Strict
