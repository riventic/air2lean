import ZigLean.Env.Host

/-!
# Selected environment-operation interface (E03)

A boundary for handle-based reads/writes, partial success, enumerated errors, cleanup and
clock reads. `Zig.Mem` carries one installed `Host`; translated code reaches it only through
the registry-bound Linux primitives of `ZigLean/Env/Linux.lean` (ENV-03), never through a
built-in call. Every environment-dependent result is a field of `Ops` over an
arbitrary state `σ`; `σ` may hold an oracle stream, so the model fixes no host behavior.
`Contract` is the only knowledge a client gets about those results. No correspondence to
an operating system or CPython is claimed, and for host imports only ENV-04's; see
`docs/env-boundaries.md`.
-/
namespace Zig.Env

/-- The state after the request `r` (a clock read included). -/
@[simp] def Ops.next {σ : Type} (ops : Ops σ) (s : σ) : Req → σ
  | .read h max => (ops.read s h max).2
  | .write h bytes => (ops.write s h bytes).2
  | .close h => ops.close s h
  | .clock k => (ops.clock s k).2
  | .call c => (ops.call s c).2

/-- No monotone clock reads less at `s'` than at `s`. -/
def Ops.ClockLe {σ : Type} (ops : Ops σ) (s s' : σ) : Prop :=
  ∀ k : Zig.Os.Clock, k.monotone = true → (ops.clock s k).1 ≤ (ops.clock s' k).1

theorem Ops.ClockLe.refl {σ : Type} (ops : Ops σ) (s : σ) : ops.ClockLe s s :=
  fun _ _ => Nat.le_refl _

theorem Ops.ClockLe.trans {σ : Type} {ops : Ops σ} {s₁ s₂ s₃ : σ} (h₁ : ops.ClockLe s₁ s₂)
    (h₂ : ops.ClockLe s₂ s₃) : ops.ClockLe s₁ s₃ :=
  fun k hk => Nat.le_trans (h₁ k hk) (h₂ k hk)

/-- The selected contract on an open handle. Behavior on closed handles is unconstrained;
the `World` wrappers below turn such uses into faults instead. -/
structure Contract {σ : Type} (ops : Ops σ) (errors : List IoError) : Prop where
  readBound : ∀ s h max bytes s', ops.isOpen s h = true →
    ops.read s h max = (.ok bytes, s') → bytes.length ≤ max
  readError : ∀ s h max e s', ops.isOpen s h = true →
    ops.read s h max = (.error e, s') → e ∈ errors
  readFrame : ∀ s h max h', ops.isOpen s h = true →
    ops.isOpen (ops.read s h max).2 h' = ops.isOpen s h'
  writeProgress : ∀ s h buf n s', ops.isOpen s h = true → buf ≠ [] →
    ops.write s h buf = (.ok n, s') → 0 < n ∧ n ≤ buf.length
  writeError : ∀ s h buf e s', ops.isOpen s h = true →
    ops.write s h buf = (.error e, s') → e ∈ errors
  writeFrame : ∀ s h buf h', ops.isOpen s h = true →
    ops.isOpen (ops.write s h buf).2 h' = ops.isOpen s h'
  closeReleases : ∀ s h, ops.isOpen s h = true → ops.isOpen (ops.close s h) h = false
  closeFrame : ∀ s h h', h' ≠ h → ops.isOpen (ops.close s h) h' = ops.isOpen s h'
  /-- ENV-02: no request, a clock read included, makes a monotone clock read less later. -/
  clockMonotone : ∀ s r, ops.ClockLe s (ops.next s r)

/-- Client-side faults: a use or second close of a non-open handle, or a write result
outside the contract (Zig's `writeAll` would loop forever or slice out of bounds). -/
inductive Fault where
  | closedHandle (h : Handle)
  | contractBreach (h : Handle)
  deriving DecidableEq, Repr

structure World (σ : Type) where
  env : σ
  log : List Event

/-- The bytes recorded by `wrote` events. -/
def written : List Event → List UInt8
  | [] => []
  | .wrote _ b :: rest => b ++ written rest
  | _ :: rest => written rest

/-- Retry partial writes until every byte is accepted; stop at the first error. -/
def writeAll {σ : Type} (ops : Ops σ) (h : Handle) (buf : List UInt8) (w : World σ) :
    Except Fault (Except IoError Unit × World σ) :=
  if buf.isEmpty then .ok (.ok (), w)
  else if ops.isOpen w.env h then
    match ops.write w.env h buf with
    | (.error e, s) => .ok (.error e, ⟨s, w.log ++ [.failed h e]⟩)
    | (.ok n, s) =>
      if hn : 0 < n ∧ n ≤ buf.length then
        writeAll ops h (buf.drop n) ⟨s, w.log ++ [.wrote h (buf.take n)]⟩
      else .error (.contractBreach h)
  else .error (.closedHandle h)
termination_by buf.length
decreasing_by simp only [List.length_drop]; omega

/-- Release a handle; closing a non-open handle is a fault. -/
def closeOnce {σ : Type} (ops : Ops σ) (h : Handle) (w : World σ) : Except Fault (World σ) :=
  if ops.isOpen w.env h then .ok ⟨ops.close w.env h, w.log ++ [.closed h]⟩
  else .error (.closedHandle h)

/-- The client: write everything, then clean up the handle on success and on error. -/
def writeAllClose {σ : Type} (ops : Ops σ) (h : Handle) (buf : List UInt8) (w : World σ) :
    Except Fault (Except IoError Unit × World σ) :=
  match writeAll ops h buf w with
  | .error f => .error f
  | .ok (r, w') =>
    match closeOnce ops h w' with
    | .error f => .error f
    | .ok w'' => .ok (r, w'')

/-! ## The installed environment of translated code

Translated code runs in `Zig.MemM`, whose state `Zig.Mem` carries one `Host`: an `Ops` over
request histories, the current state and the event log. The bound primitives
(`ZigLean/Env/Linux.lean`) are its only readers and writers. A request history is a canonical
state: `Ops.replay` turns any `ops : Ops σ` with an initial state into an `Ops Hist` with the
same results (`replay_state`), and `Contract.replay` transfers the contract, so theorems that
quantify over every contracted `Ops Hist` cover every contracted `Ops σ`. -/

/-- The state that `ops` reaches from `s0` after the requests `hist`, in order. -/
def Ops.stateAfter {σ : Type} (ops : Ops σ) (s0 : σ) (hist : Hist) : σ :=
  hist.foldl ops.next s0

/-- `ops` from `s0`, with the request history as the state. -/
def Ops.replay {σ : Type} (ops : Ops σ) (s0 : σ) : Ops Hist where
  clock hist k := ((ops.clock (ops.stateAfter s0 hist) k).1, hist ++ [.clock k])
  isOpen hist := ops.isOpen (ops.stateAfter s0 hist)
  read hist h max := ((ops.read (ops.stateAfter s0 hist) h max).1, hist ++ [.read h max])
  write hist h bytes := ((ops.write (ops.stateAfter s0 hist) h bytes).1, hist ++ [.write h bytes])
  close hist h := hist ++ [.close h]
  call hist c := ((ops.call (ops.stateAfter s0 hist) c).1, hist ++ [.call c])

@[simp] theorem Ops.stateAfter_append {σ : Type} (ops : Ops σ) (s0 : σ) (hist : Hist) (r : Req) :
    ops.stateAfter s0 (hist ++ [r]) = ops.next (ops.stateAfter s0 hist) r := by
  simp [Ops.stateAfter, List.foldl_append]

/-- A request of the replay appends it to the history. -/
@[simp] theorem Ops.replay_next {σ : Type} (ops : Ops σ) (s0 : σ) (hist : Hist) (r : Req) :
    (ops.replay s0).next hist r = hist ++ [r] := by
  cases r <;> rfl

/-- The replay's results are the original's, at the replayed state. -/
theorem replay_state {σ : Type} (ops : Ops σ) (s0 : σ) (hist : Hist) (h : Handle) (buf : List UInt8) :
    ((ops.replay s0).write hist h buf).1 = (ops.write (ops.stateAfter s0 hist) h buf).1 ∧
    ops.stateAfter s0 ((ops.replay s0).write hist h buf).2 =
      (ops.write (ops.stateAfter s0 hist) h buf).2 := by
  simp [Ops.replay]

/-- The contract survives the replay. -/
theorem Contract.replay {σ : Type} {ops : Ops σ} {errors : List IoError} (hc : Contract ops errors)
    (s0 : σ) : Contract (ops.replay s0) errors := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s h max bytes s' ho hr
    simp only [Ops.replay, Prod.mk.injEq] at ho hr
    exact hc.readBound _ h max bytes _ ho (Prod.ext hr.1 rfl)
  · intro s h max e s' ho hr
    simp only [Ops.replay, Prod.mk.injEq] at ho hr
    exact hc.readError _ h max e _ ho (Prod.ext hr.1 rfl)
  · intro s h max h' ho
    simp only [Ops.replay] at ho ⊢
    simpa using hc.readFrame _ h max h' ho
  · intro s h buf n s' ho hne hw
    simp only [Ops.replay, Prod.mk.injEq] at ho hw
    exact hc.writeProgress _ h buf n _ ho hne (Prod.ext hw.1 rfl)
  · intro s h buf e s' ho hw
    simp only [Ops.replay, Prod.mk.injEq] at ho hw
    exact hc.writeError _ h buf e _ ho (Prod.ext hw.1 rfl)
  · intro s h buf h' ho
    simp only [Ops.replay] at ho ⊢
    simpa using hc.writeFrame _ h buf h' ho
  · intro s h ho
    simp only [Ops.replay] at ho ⊢
    simpa using hc.closeReleases _ h ho
  · intro s h h' hne
    simp only [Ops.replay]
    simpa using hc.closeFrame _ h h' hne
  · intro hist r k hk
    rw [Ops.replay_next]
    simpa only [Ops.replay, Ops.stateAfter_append] using
      hc.clockMonotone (ops.stateAfter s0 hist) r k hk

/-- The default host meets the contract: no handle is open, and its clocks read 0. -/
theorem closedAll_contract (errors : List IoError) : Contract Ops.closedAll errors where
  readBound := by intro s h max bytes s' ho; simp [Ops.closedAll] at ho
  readError := by intro s h max e s' ho; simp [Ops.closedAll] at ho
  readFrame := by intro s h max h' ho; simp [Ops.closedAll] at ho
  writeProgress := by intro s h buf n s' ho; simp [Ops.closedAll] at ho
  writeError := by intro s h buf e s' ho; simp [Ops.closedAll] at ho
  writeFrame := by intro s h buf h' ho; simp [Ops.closedAll] at ho
  closeReleases := by intro s h ho; simp [Ops.closedAll] at ho
  closeFrame := by intro s h h' _; rfl
  clockMonotone := by intro s r k _; cases r <;> simp [Ops.next, Ops.closedAll]

end Zig.Env
