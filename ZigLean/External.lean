import ZigLean.Mem.Basic

/-! Typed contracts for selected sequential external models. Safety errors, returned Zig
errors, and divergence are distinct. StateT erases memory on failure, so failure predicates
cannot assert a final memory state. No binary/environment correspondence is supplied. -/
namespace Zig.External

inductive Termination where
  | total | «partial»
  deriving BEq, Repr

inductive Effects where
  | preserves | tracked
  deriving BEq, Repr

structure Contract (Args Result : Type) where
  pre : Args → Mem → Prop
  post : Args → Mem → Result → Mem → Prop
  /-- Must cover all observable state changes, including allocation/lifetime bookkeeping. -/
  frame : Args → Mem → Mem → Prop
  /-- Allowed new accesses, including their ranges, thread and read/write kind. -/
  access : Args → Mem → FootprintEntry → Prop
  failure : Args → Mem → Error → Prop
  divergence : Args → Mem → Prop

/-- A manifest-qualified obligation. `post` also constrains returned `Except ErrName` values.
Every success preserves the old access log and declares each newly recorded access. -/
def Contract.Holds {Args Result : Type} (c : Contract Args Result)
    (termination : Termination) (errors : List Error) (effects : Effects)
    (implementation : Args → MemM Result) : Prop :=
  ∀ args before, c.pre args before →
    match implementation args before with
    | none => termination = .«partial» ∧ c.divergence args before
    | some (.error error) => error ∈ errors ∧ c.failure args before error
    | some (.ok (result, after)) =>
      c.post args before result after ∧ c.frame args before after ∧
      (∃ delta : Array FootprintEntry, after.footprint = before.footprint ++ delta ∧
        ∀ entry, entry ∈ delta.toList → c.access args before entry) ∧
      (effects = .preserves → after = before)

/-- The reusable client rule is conditional on the declared precondition and evidence. -/
theorem Contract.success {Args Result : Type} (c : Contract Args Result)
    {termination : Termination} {errors : List Error} {effects : Effects}
    {implementation : Args → MemM Result}
    (evidence : c.Holds termination errors effects implementation)
    {args before result after} (pre : c.pre args before)
    (run : implementation args before = some (.ok (result, after))) :
    c.post args before result after := by
  have h := evidence args before pre
  rw [run] at h
  exact h.1

/-- **Weakening.** Evidence for a contract is evidence for every weaker one: a stronger
precondition, more errors, and weaker post, frame, access, failure and divergence predicates
(under the weaker contract's precondition), at the same termination and effects. -/
theorem Contract.Holds.weaken {Args Result : Type} {c c' : Contract Args Result}
    {termination : Termination} {errors errors' : List Error} {effects : Effects}
    {implementation : Args → MemM Result}
    (evidence : c.Holds termination errors effects implementation)
    (hpre : ∀ args before, c'.pre args before → c.pre args before)
    (herrors : ∀ e, e ∈ errors → e ∈ errors')
    (hpost : ∀ args before r after, c'.pre args before → c.post args before r after →
      c'.post args before r after)
    (hframe : ∀ args before after, c'.pre args before → c.frame args before after →
      c'.frame args before after)
    (haccess : ∀ args before entry, c'.pre args before → c.access args before entry →
      c'.access args before entry)
    (hfailure : ∀ args before e, c'.pre args before → c.failure args before e →
      c'.failure args before e)
    (hdivergence : ∀ args before, c'.pre args before → c.divergence args before →
      c'.divergence args before) :
    c'.Holds termination errors' effects implementation := by
  intro args before pre
  have h := evidence args before (hpre args before pre)
  revert h
  rcases implementation args before with _ | e | ⟨r, after⟩
  · exact fun ⟨ht, hd⟩ => ⟨ht, hdivergence args before pre hd⟩
  · exact fun ⟨he, hf⟩ => ⟨herrors e he, hfailure args before e pre hf⟩
  · rintro ⟨hp, hf, ⟨delta, hlog, hacc⟩, heff⟩
    exact ⟨hpost args before r after pre hp, hframe args before after pre hf,
      ⟨delta, hlog, fun entry mem => haccess args before entry pre (hacc entry mem)⟩, heff⟩

/-- A total contract rules out divergence within its precondition. -/
theorem Contract.terminates {Args Result : Type} (c : Contract Args Result)
    {errors : List Error} {effects : Effects} {implementation : Args → MemM Result}
    (evidence : c.Holds .total errors effects implementation)
    {args before} (pre : c.pre args before) : implementation args before ≠ none := by
  intro run
  have h := evidence args before pre
  rw [run] at h
  cases h.1

/-! ## Declared memory footprints

A footprint names the argument regions (blocks of pointer/slice arguments) that one call may
read and write. `Respects` ties it to a contract: every newly recorded access is covered, and
the frame leaves every block outside the written regions unchanged. A footprint excludes
allocation/free of other blocks; such models declare no footprint. -/

/-- The block an argument designates; `none` for a pointer without a block. -/
class Region (α : Type) where
  block : α → Option BlockId

instance : Region Ptr := ⟨Ptr.block⟩
instance : Region Slice := ⟨fun s => s.ptr.block⟩

structure Footprint (Args : Type) where
  reads : Args → List (Option BlockId)
  writes : Args → List (Option BlockId)

/-- An access is covered by a written region, or is a non-writing access of a read region. -/
def Footprint.Covers {Args : Type} (fp : Footprint Args) (args : Args) (entry : FootprintEntry) :
    Prop :=
  some entry.block ∈ fp.writes args ∨
    (some entry.block ∈ fp.reads args ∧ entry.kind.isWrite = false)

def Contract.Respects {Args Result : Type} (c : Contract Args Result) (fp : Footprint Args) :
    Prop :=
  (∀ args before entry, c.access args before entry → fp.Covers args entry) ∧
  (∀ args before after, c.pre args before → c.frame args before after →
    ∀ b, some b ∉ fp.writes args → after.blocks[b]? = before.blocks[b]?)

/-- Client frame rule: a successful call leaves every block outside its written regions
unchanged. -/
theorem Contract.frame_outside {Args Result : Type} (c : Contract Args Result)
    {termination : Termination} {errors : List Error} {effects : Effects}
    {implementation : Args → MemM Result} {fp : Footprint Args}
    (evidence : c.Holds termination errors effects implementation) (respects : c.Respects fp)
    {args before result after} (pre : c.pre args before)
    (run : implementation args before = some (.ok (result, after)))
    {b : BlockId} (outside : some b ∉ fp.writes args) : after.blocks[b]? = before.blocks[b]? := by
  have h := evidence args before pre
  rw [run] at h
  exact respects.2 args before after pre h.2.1 b outside

/-- Every access a successful call records is covered by the declared footprint. -/
theorem Contract.accesses_within {Args Result : Type} (c : Contract Args Result)
    {termination : Termination} {errors : List Error} {effects : Effects}
    {implementation : Args → MemM Result} {fp : Footprint Args}
    (evidence : c.Holds termination errors effects implementation) (respects : c.Respects fp)
    {args before result after} (pre : c.pre args before)
    (run : implementation args before = some (.ok (result, after))) :
    ∃ delta : Array FootprintEntry, after.footprint = before.footprint ++ delta ∧
      ∀ entry, entry ∈ delta.toList → fp.Covers args entry := by
  have h := evidence args before pre
  rw [run] at h
  obtain ⟨delta, hlog, hcov⟩ := h.2.2.1
  exact ⟨delta, hlog, fun entry mem => respects.1 args before entry (hcov entry mem)⟩

/-! ## Contracts of a step relation

`Contract.ofStep R K` is the contract of an action without arguments that ends in a memory
related to its first by `R`, records only accesses that satisfy `K`, or fails with an error the
evidence lists. For `R` reflexive and transitive these contracts compose along `pure`, `throw`,
`if` and `>>=`, so the evidence of a model (`Contract.Holds`) is assembled from the evidence of
its parts (`ZigLean.Env.Linux`'s vectored I/O). -/

/-- The run of a bind: the first action's failure, or the second action from its final state. -/
theorem memM_bind_apply {α β : Type} (a : MemM α) (f : α → MemM β) (m : Mem) :
    (a >>= f) m = match a m with
      | some (.ok (x, m1)) => f x m1
      | some (.error e) => some (.error e)
      | none => none := by
  simp only [bind, StateT.bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont]
  cases (a m : Option (Except Error (α × Mem))) with
  | none => rfl
  | some r => cases r <;> rfl

/-- An action that ends (no divergence) in a memory related to the first by `R`, recording only
accesses that satisfy `K`; its failures are the errors its evidence lists. -/
def Contract.ofStep {α : Type} (R : Mem → Mem → Prop) (K : FootprintEntry → Prop) :
    Contract Unit α where
  pre := fun _ _ => True
  post := fun _ before _ after => R before after
  frame := fun _ before after => R before after
  access := fun _ _ entry => K entry
  failure := fun _ _ _ => True
  divergence := fun _ _ => False

theorem Contract.ofStep_pure {α : Type} {R : Mem → Mem → Prop} {K : FootprintEntry → Prop}
    (hR : ∀ m, R m m) (errors : List Error) (x : α) :
    (Contract.ofStep R K).Holds .total errors .tracked (fun _ => (pure x : MemM α)) :=
  fun _ m _ => ⟨hR m, hR m, ⟨#[], by simp, by simp⟩, fun h => nomatch h⟩

theorem Contract.ofStep_throw {α : Type} {R : Mem → Mem → Prop} {K : FootprintEntry → Prop}
    {errors : List Error} {e : Error} (he : e ∈ errors) :
    (Contract.ofStep R K).Holds .total errors .tracked (fun _ => (throw e : MemM α)) :=
  fun _ _ _ => ⟨he, trivial⟩

theorem Contract.ofStep_bind {α β : Type} {R : Mem → Mem → Prop} {K : FootprintEntry → Prop}
    {errors : List Error} (htrans : ∀ m1 m2 m3, R m1 m2 → R m2 m3 → R m1 m3)
    {a : MemM α} {f : α → MemM β}
    (ha : (Contract.ofStep R K).Holds .total errors .tracked (fun _ => a))
    (hf : ∀ x, (Contract.ofStep R K).Holds .total errors .tracked (fun _ => f x)) :
    (Contract.ofStep R K).Holds .total errors .tracked (fun _ => a >>= f) := by
  intro u m _
  have h := ha u m trivial
  dsimp only at h ⊢
  rw [memM_bind_apply]
  revert h
  rcases (a m : Option (Except Error (α × Mem))) with _ | e | ⟨x, m1⟩
  · exact fun h => nomatch h.1
  · exact id
  · rintro ⟨h1, -, ⟨d1, f1, k1⟩, -⟩
    have h2 := hf x u m1 trivial
    dsimp only at h2 ⊢
    revert h2
    rcases (f x m1 : Option (Except Error (β × Mem))) with _ | e | ⟨y, m2⟩
    · exact id
    · exact id
    · rintro ⟨h2, -, ⟨d2, f2, k2⟩, -⟩
      refine ⟨htrans _ _ _ h1 h2, htrans _ _ _ h1 h2, ⟨d1 ++ d2, by
        rw [f2, f1, Array.append_assoc], fun e he => ?_⟩, fun h => nomatch h⟩
      simp only [Array.toList_append, List.mem_append] at he
      exact he.elim (k1 e) (k2 e)

theorem Contract.ofStep_ite {α : Type} {R : Mem → Mem → Prop} {K : FootprintEntry → Prop}
    {errors : List Error} {c : Prop} [Decidable c] {a b : MemM α}
    (ha : (Contract.ofStep R K).Holds .total errors .tracked (fun _ => a))
    (hb : (Contract.ofStep R K).Holds .total errors .tracked (fun _ => b)) :
    (Contract.ofStep R K).Holds .total errors .tracked (fun _ => if c then a else b) := by
  split
  · exact ha
  · exact hb

/-- A weaker step relation, more access kinds or more errors. -/
theorem Contract.ofStep_mono {α : Type} {R S : Mem → Mem → Prop} {K L : FootprintEntry → Prop}
    {errors errors' : List Error} {impl : Unit → MemM α}
    (hRS : ∀ m m', R m m' → S m m') (hKL : ∀ e, K e → L e)
    (herrors : ∀ e, e ∈ errors → e ∈ errors')
    (h : (Contract.ofStep R K).Holds .total errors .tracked impl) :
    (Contract.ofStep S L).Holds .total errors' .tracked impl :=
  h.weaken (fun _ _ _ => trivial) herrors (fun _ _ _ _ _ => hRS _ _) (fun _ _ _ _ => hRS _ _)
    (fun _ _ _ _ => hKL _) (fun _ _ _ _ _ => trivial) (fun _ _ _ => id)

/-! ## Calls from concurrent programs (E02, premise EXT-04)

A registry model runs as one step of the scheduler: its accesses are not interleaved with other
threads'. That matches a native run only when no other thread accesses the model's memory
without synchronization, which is a race and so `.illegal` in the model. A model need not record
its own accesses, so in a concurrent program the generated call first claims the whole block of
each declared footprint parameter (`claim`): one recorded access of the block, read or write,
checked against every concurrent access (`recordAccess`). A conflicting unsynchronized access by
another thread then throws `.illegal`, before or after the call. A model whose bytes no parameter
names proves instead that it records every access itself (`recorded`). -/

/-- Thread `t` may access block `blk` (`Mem.access`): it is live, and unless it is empty it has a byte
that the thread may access. A block that ended has none, nor has another thread's `errno` cell. -/
def _root_.Zig.Block.Open (blk : Block) (t : ThreadId) : Prop :=
  blk.live = true ∧ (blk.bytes.size = 0 ∨ blk.kind.accessLo t < blk.bytes.size)

instance (blk : Block) (t : ThreadId) : Decidable (blk.Open t) := inferInstanceAs (Decidable (_ ∧ _))

/-- Record one access to the whole block of `r` (none for a pointer without a block: the
model's own access then throws, as the contract allows). A block that the thread may not access
(`Block.Open`) throws `.illegal`: the race check does not see these conflicts, since a free and a libc
call's change of `errno` record nothing. A `const` global is never written: a
write claim of one throws `.illegal`, and a read claim records nothing (`recordAccessIn`). The
write claim is conservative: a model that declares a write but does not write would not fault
natively. -/
def claim {α : Type} [Region α] (r : α) (kind : AccessKind) : MemM Unit := fun m =>
  match Region.block r with
  | none => pure ((), m)
  | some b => match m.blocks[b]? with
    | some blk =>
      if blk.Open m.current then (recordAccessIn b blk 0 blk.bytes.size kind).run m else throw .illegal
    | none => pure ((), m)

/-- Record one access to the `n` bytes at `p`, for a model whose native counterpart may touch bytes
that one run of the model does not (`Env.Linux.readv`). It changes no byte. A range that is not in one
live block, and a write claim of a `const` global, throw `.illegal`. -/
def claimRange (p : Ptr) (n : Nat) (kind : AccessKind) : MemM Unit := do
  let (b, blk, o) ← (← get).access p n 1
  recordAccessIn b blk o n kind

/-- The call, in a concurrent program, of a model that declares `"footprint": "recorded"`. It claims
nothing: the entries that the model adds itself carry the race check, as its evidence proves
(`Contract.Recorded`, `ZigLean/External/Recorded.lean`). The name marks the use of EXT-04 for the
premise index, as `claim` does; `fsym` walks the model (`recorded_eq`). -/
def recorded {α : Type} (call : MemM α) : MemM α := call

/-- A recorded access changes no block. -/
theorem recordAccess_blocks {b o n : Nat} {kind : AccessKind} {m m' : Mem}
    (h : (recordAccess b o n kind).run m = pure ((), m')) : m'.blocks = m.blocks := by
  simp only [recordAccess, StateT.run_bind, StateT.run_get, pure_bind] at h
  -- `try`: the proof must also hold for `scripts/mutate.sh` (l), which drops the race check and
  -- with it this `match`.
  (try split at h) <;> cases h <;> rfl

/-- `recordAccessIn` changes no block. -/
theorem recordAccessIn_blocks {b : BlockId} {blk : Block} {o n : Nat} {kind : AccessKind}
    {m m' : Mem} (h : (recordAccessIn b blk o n kind).run m = pure ((), m')) :
    m'.blocks = m.blocks := by
  unfold recordAccessIn at h
  split at h
  · split at h
    · cases h
    · cases h; rfl
  · exact recordAccess_blocks h

/-- A claim changes no block: only the access log and the clocks. -/
theorem claim_blocks {α : Type} [Region α] {r : α} {kind : AccessKind} {m m' : Mem}
    (h : (claim r kind).run m = pure ((), m')) : m'.blocks = m.blocks := by
  have pure_eq : ∀ {m₁ : Mem}, (pure ((), m₁) : Result (Unit × Mem)) = pure ((), m') → m' = m₁ :=
    fun h => by
      have h : some (Except.ok ((), _)) = some (Except.ok ((), m')) := h
      simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at h
      exact h.2.symm
  change (match Region.block r with
    | none => pure ((), m)
    | some b => match m.blocks[b]? with
      | some blk =>
        if blk.Open m.current then (recordAccessIn b blk 0 blk.bytes.size kind).run m
        else (throw Error.illegal : Result (Unit × Mem))
      | none => pure ((), m)) = _ at h
  split at h
  · rw [pure_eq h]
  · split at h
    · split at h
      · exact recordAccessIn_blocks h
      · cases h
    · rw [pure_eq h]

end Zig.External
