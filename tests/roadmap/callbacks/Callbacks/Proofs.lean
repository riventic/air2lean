import Callbacks.Gen
import CallbackModel
import ZigLean.Sep.Fsym.AutoAll
import Proofs.Asm.Effects

/-!
# Function-pointer call sites bound to a callback contract (E02)

`Callbacks/Gen.lean` is the translator's output for `air/0.17.1` under `registry-0.17.1.json`,
which binds the address-taken `extern fn ext_visit` to the opaque `CallbackModel.visit` with
the callback contract `visitCallback` (assumed: `air2lean_model_0_evidence`, premises EXT-02,
EXT-03). Every call through a `*const fn (*u32, u32) callconv(.c) bool` dispatches over the
callable-address table: `ext_visit`'s block runs the registry model, `sumVisit`'s block the
translated function, any other pointer throws `.illegal`.

* `evaluate_eq`: the emitted call site is `dispatch targets` (the table's targets of the type).
* `sumVisit_holds`: the translated target satisfies the same contract (a proof, no assumption).
* `site_holds`: so the call site satisfies the contract at every pointer
  (`CallbackContract.Holds.dispatch`): a client needs no callback body.
* `evaluate_spec`: the evaluator, for every function pointer.
* `callOps_spec`: a call through a vtable field loaded from memory.
* `forEach_spec`: the observer loop, for every function pointer: a run that returns gives
  `true` (the contract never cancels), keeps the context live and changes no other block
  (the callback may fail or not return, so the statement is partial). `fsym` walks the replayed program
  (`Zig.replay`) with the library's invariant of a loop of contracted calls; nothing here states one.
* `runExternal_spec`: the vtable `ext_ops` holds `&ext_visit`; the whole chain uses only the
  contract.
-/

namespace CallbacksProofs

open Zig Zig.FAssn Zig.External Callbacks CallbackModel

abbrev Visit := Ptr × BitVec 32 → MemM Bool

/-- The callable-address table's targets of `fn (*u32, u32) callconv(.c) bool`, in `mem0`
order: `ext_visit`'s block (the registry model), then `sumVisit`'s. -/
def targets : List (Ptr × Visit) :=
  [(⟨some 1, 0⟩, fun a => air2lean_model_0 a.1 a.2), (⟨some 3, 0⟩, fun a => sumVisit a.1 a.2)]

/-- The emitted call through the pointer is the table dispatch, for every pointer. -/
theorem evaluate_eq (p ctx : Ptr) (x : BitVec 32) :
    evaluate p ctx x = dispatch targets p (ctx, x) := by
  funext m
  by_cases h1 : p = ⟨some 1, 0⟩
  · subst h1
    simp [evaluate, dispatch, targets, StateT.run'_eq, callM, StateT.run_lift]
  by_cases h3 : p = ⟨some 3, 0⟩
  · subst h3
    simp [evaluate, dispatch, targets, StateT.run'_eq, callM, StateT.run_lift]
  simp [evaluate, dispatch, targets, h1, h3, StateT.run'_eq]
  rfl

/-- The registry model meets the callback contract (its assumed evidence, EXT-02, through
`contract_weaker`). -/
theorem model_holds : visitCallback.Holds (fun a => air2lean_model_0 a.1 a.2) :=
  contract_weaker air2lean_model_0_evidence.1

theorem sumVisit_eq (p : Ptr) (x : BitVec 32) :
    sumVisit p x =
      (load (BitVec 32) 4 p >>= fun v => store 4 p (addWrap v x) >>= fun _ => pure true) := by
  simp [sumVisit, StateT.run'_eq, StateT.run_bind, StateT.run_monadLift]

/-- The translated target satisfies the contract too: it writes only its context. -/
theorem sumVisit_holds : visitCallback.Holds (fun a => sumVisit a.1 a.2) := by
  refine ⟨wellFormed, fun a before _ => ?_⟩
  dsimp only
  generalize hr : sumVisit a.1 a.2 before = r
  match r, hr with
  | none, _ => exact ⟨rfl, trivial⟩
  | some (.error e), _ => exact ⟨mem_allErrors e, trivial⟩
  | some (.ok (res, after)), hr =>
    have run : (sumVisit a.1 a.2).run before = pure (res, after) := hr
    rw [sumVisit_eq] at run
    obtain ⟨v, m₁, hl, hs⟩ := Asm.run_bind_ok run
    obtain ⟨_, m₂, hst, hp⟩ := Asm.run_bind_ok hs
    have hp : some (Except.ok (true, m₂)) = some (Except.ok (res, after)) := hp
    simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    obtain ⟨b, blk, o, hacc, -, hm₁⟩ := load_inv hl
    obtain ⟨b', blk', o', hacc', -⟩ := Asm.storeBytes_inv hst
    -- The store to the same context succeeded, so its block is no `const` global: the read
    -- before it was recorded.
    have hK : blk.kind ≠ .constGlobal := by
      obtain ⟨hb0, hblk0, -, -, -, -, -⟩ := access_eq hacc
      obtain ⟨hb1, hblk1, -, -, -, -, -⟩ := access_eq (Asm.access_of_accessW hacc')
      rw [hm₁, Mem.readAt_blocks, Option.some.inj (hb1.symm.trans hb0), hblk0] at hblk1
      cases hblk1
      exact Asm.kind_of_accessW hacc'
    rw [Mem.readAt_of_ne hK] at hm₁
    subst hm₁
    obtain ⟨hb, -, -, -, -, -, -⟩ := access_eq hacc
    -- The load records one read of the context's block; the store is `store_effects`.
    obtain ⟨⟨hk, hlive⟩, ⟨δ, hlog, hδ⟩, -⟩ := store_effects (x := a.2) hst
    let e₁ : FootprintEntry := ⟨before.current,
      VClock.bump (before.clocks[before.current]!) before.current, b, o,
      Enc.size (BitVec 32), .read⟩
    refine ⟨rfl, ⟨fun c hc => hk c hc, hlive⟩, ⟨#[e₁] ++ δ, ?_, ?_⟩, fun h => nomatch h⟩
    · rw [hlog]
      simp only [Mem.recordAt, e₁, Array.push_eq_append, Array.append_assoc]
    · intro entry hentry
      simp only [Array.toList_append, List.mem_append, List.mem_singleton] at hentry
      rcases hentry with rfl | h
      · exact hb.symm
      · exact hδ entry h

theorem targets_holds : ∀ t ∈ targets, visitCallback.Holds t.2 := by
  intro t ht
  simp only [targets, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact model_holds
  · exact sumVisit_holds

/-- Every call through a pointer of the callback type satisfies the contract, whichever
pointer it is: a table target meets it, any other pointer fails with `.illegal`. -/
theorem site_holds (p : Ptr) : visitCallback.Holds (dispatch targets p) :=
  CallbackContract.Holds.dispatch targets_holds (mem_allErrors _) (fun _ _ => trivial) p
    wellFormed

/-- The evaluator, for every function pointer: a call that returns gives `true`, keeps the
context live and changes no block other than the context's. -/
theorem evaluate_spec {p ctx : Ptr} {x : BitVec 32} {before after : Mem} {r : Bool}
    (run : evaluate p ctx x before = some (.ok (r, after))) :
    r = true ∧ (Live before ctx → Live after ctx) ∧
      ∀ b, some b ≠ ctx.block → after.blocks[b]? = before.blocks[b]? := by
  rw [evaluate_eq] at run
  have h := CallbackContract.call (site_holds p) (cc := visitCallback) trivial run
  exact ⟨h.1, h.2.1, fun b hb => h.2.2 b hb (by simp [visitCallback])⟩

/-! ## The observer loop

The walks are over the replayed programs (`Zig.replay`): the memory is a value, so they speak of every
memory, and a failing run is no run. The state `calls visitCallback ctx m₀ m` and the invariant of the loop
are the library's (`Zig.replayMM.inv`, for every contract and every loop). -/

/-- The frame of a callback-only run, relative to the memory `before`: the context stays live
and no other block changes. -/
def Kept (ctx : Ptr) (before m : Mem) : Prop :=
  (Live before ctx → Live m ctx) ∧ ∀ b, some b ≠ ctx.block → m.blocks[b]? = before.blocks[b]?

/-- Calls that the contract allows keep the frame. -/
theorem kept_of_calls {ctx : Ptr} {before after : Mem} (h : Calls visitCallback ctx before after) :
    Kept ctx before after :=
  have k := h.frame wellFormed
  ⟨k.1, fun b hb => k.2 b hb (by simp [visitCallback])⟩

section Walks

variable {m₀ m : Mem} {ctx : Ptr}

/-- The contract of the table's first target, as the call's rule. -/
theorem model_call {x : BitVec 32} :
    FTriple (calls visitCallback ctx m₀ m) ((replay (air2lean_model_0 ctx x)).run m)
      (fun r => ⟪r.1 = true⟫ ⋆ calls visitCallback ctx m₀ r.2) :=
  FTriple.replay_call_never model_holds rfl trivial

/-- The contract of its second target. -/
theorem sumVisit_call {x : BitVec 32} :
    FTriple (calls visitCallback ctx m₀ m) ((replay (sumVisit ctx x)).run m)
      (fun r => ⟪r.1 = true⟫ ⋆ calls visitCallback ctx m₀ r.2) :=
  FTriple.replay_call_never sumVisit_holds rfl trivial

theorem forEach_calls {xs : Slice} {cb : Ptr} :
    FTriple (calls visitCallback ctx m₀ m) ((replay (forEach xs ctx cb)).run m)
      (fun r => ⟪r.1 = true⟫ ⋆ calls visitCallback ctx m₀ r.2) := by
  fsym [forEach, forEach.loop7, model_call, sumVisit_call]

theorem callOps_calls {ops : Ptr} {x : BitVec 32} :
    FTriple (calls visitCallback ctx m₀ m) ((replay (callOps ops ctx x)).run m)
      (fun r => ⟪r.1 = true⟫ ⋆ calls visitCallback ctx m₀ r.2) := by
  fsym [callOps, model_call, sumVisit_call]

theorem viaOps_calls {ops : Ptr} {xs : Slice} :
    FTriple (calls visitCallback ctx m₀ m) ((replay (viaOps ops xs ctx)).run m)
      (fun r => ⟪r.1 = true⟫ ⋆ calls visitCallback ctx m₀ r.2) := by
  fsym [viaOps, forEach_calls]

theorem runExternal_calls {xs : Slice} :
    FTriple (calls visitCallback ctx m₀ m) ((replay (runExternal xs ctx)).run m)
      (fun r => ⟪r.1 = true⟫ ⋆ calls visitCallback ctx m₀ r.2) := by
  fsym [runExternal, viaOps_calls]

end Walks

/-- What such a walk says of a returning run, from every memory. -/
theorem spec_of_calls {c : MemM Bool} {ctx : Ptr} {before after : Mem} {r : Bool}
    (ht : FTriple (calls visitCallback ctx before before) ((replay c).run before)
      (fun r => ⟪r.1 = true⟫ ⋆ calls visitCallback ctx before r.2))
    (run : c before = some (.ok (r, after))) : r = true ∧ Kept ctx before after :=
  have h := FTriple.replay_calls_kept ht run
  ⟨h.1, kept_of_calls h.2⟩

/-- The observer, for every function pointer: a run that returns gives `true` (the contract
never cancels), keeps the context live and changes no other block. -/
theorem forEach_spec {xs : Slice} {ctx cb : Ptr} {before after : Mem} {r : Bool}
    (run : forEach xs ctx cb before = some (.ok (r, after))) :
    r = true ∧ Kept ctx before after :=
  spec_of_calls forEach_calls run

/-- A call through the vtable field `ops.visit`, a pointer loaded from memory: whatever it holds,
a call that returns meets the contract. -/
theorem callOps_spec {ops ctx : Ptr} {x : BitVec 32} {before after : Mem} {r : Bool}
    (run : callOps ops ctx x before = some (.ok (r, after))) :
    r = true ∧ Kept ctx before after :=
  spec_of_calls callOps_calls run

/-- The observer through a vtable loaded from memory. -/
theorem viaOps_spec {ops : Ptr} {xs : Slice} {ctx : Ptr} {before after : Mem} {r : Bool}
    (run : viaOps ops xs ctx before = some (.ok (r, after))) :
    r = true ∧ Kept ctx before after :=
  spec_of_calls viaOps_calls run

/-- `runExternal` passes the vtable `ext_ops`, whose field is `&ext_visit`: the foreign
callback runs through its registry contract only. -/
theorem runExternal_spec {xs : Slice} {ctx : Ptr} {before after : Mem} {r : Bool}
    (run : runExternal xs ctx before = some (.ok (r, after))) :
    r = true ∧ Kept ctx before after :=
  spec_of_calls runExternal_calls run

end CallbacksProofs
