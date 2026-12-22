import ZigLean.Sep.Full.Cost
import ZigLean.Sep.Full.Room

/-!
# A bounded FIFO queue: one contract for every implementation (P04, `docs/interfaces.md`)

`QueueImpl H α push pop len` is the contract of a bounded first-in-first-out queue of items of
type `α` behind handles of type `H`, in the full-state logic (`docs/sep-full-state.md`). It is
stated once, for every item type, handle type and implementation:

* `Rep h C xs` is the representation predicate: the queue at `h` has the capacity `C` and holds
  the abstract sequence `xs`, front first. Its memory layout is not part of the contract.
* `pushSteps C xs v`, `popSteps C xs` and `lenSteps C xs` are the **declared step counts** of
  the operations: how many steps (`Zig.tick`: loop-body runs and recursive entries;
  `docs/sep-full-state.md` §Step ticks) the operation runs on the queue `xs` of capacity `C`.
  They are functions of the abstract state, so a client computes its own count from them without
  knowing the implementation.
* `push_spec`: `push h v` puts `v` at the back when there is room (`xs.length < C`), and fails
  with an error and the same queue exactly when the queue is full (`QueueImpl.Pushed`). It takes
  `pushSteps C xs v` credits and returns as many receipts.
* `pop_spec`: `pop h` returns the front item and leaves the rest, or `none` for the empty queue
  (`QueueImpl.Popped`), for `popSteps C xs` credits and as many receipts.
* `len_spec`: `len h` returns the number of items, which is at most `C`, for `lenSteps C xs`
  credits and as many receipts.

The operations are parameters, not fields, so that a client that is generated code, whose body
names the generated operations, is stated for **every** contract over those operations
(`∀ S : QueueImpl Ptr (BitVec 32) Ring_push Ring_pop Ring_count, …`): its proof has `S.Rep` as an
opaque assertion and the three specifications as its only rules, so a change of the
representation, of an operation's body or of its step count that still proves the contract
changes no client proof. A client that is a program over arbitrary operations quantifies them as
well.

**Steps.** The specifications are exact in their steps: credits in, the same number of receipts
out (`ZigLean/Sep/Full/Cost.lean`: `FTotalTriple.ticks_eq`, `not_fewer_credits`). So a client's
cost bound that is stated against this contract is exact for every implementation: the client's
own loop-body runs plus the declared counts of the calls it makes. An operation that runs no step
declares 0 (`QueueImpl.ofStepFree`, from statements without credits by
`FTotalTriple.credits_zero_iff`). A client pays a call from the credits it holds: `fsym` splits the
call's declared count off them and joins the receipts (sum laws, `docs/proof-automation.md` §Sum
laws; `rotate_spec`). The loop client `pushAll` is stated for every implementation with the
declared counts of its pushes, on every outcome (`pushAll_spec`,
`tests/roadmap/queue-adt/QueueAdt/Bounds.lean`: its loop invariant holds the credits of the steps
left). The count must be a function of `C`, `xs` and the item: an implementation whose count
depends on state that `Rep` hides (an amortized bound) is not an instance.

**Stack.** `pushRoom C xs v`, `popRoom C xs` and `lenRoom C xs` are the **declared stack needs**
of the operations, in bytes and as functions of the abstract state. Each specification holds for
every room `k` that is at least the need, `room κ k` (`Full/Room`), and gives it back. It holds at
every position `κ` on the stack and in every logic `L` that pushes there (`L.Pushes κ`): partial
correctness (`FTriple`) in both stack modes and total correctness (`FTotalTriple`) under a budget;
without one a push is partial (premise STK-01). A client computes its own need from the declared
ones (`rotateRoom`, `pushAllRoom`) and is proved once for both modes. `room κ 0` is `emp`, so an
implementation that pushes nothing declares 0 (`QueueImpl.ofStackFree`), and at the need 0 the
contract is the total statement without any stack resource (`push_spec_free`, `pop_spec_free`,
`len_spec_free`). A need must bound the operation on every path: a push that does not fit the
room has no proof.

The implementations in `tests/roadmap/queue-adt` are a ring buffer of `u32` items (no step, no
stack), a linear array of `u16` items whose `pop` moves the rest down (`popSteps C xs =
xs.length`), and the ring with operations that push a stack block (`Spill`), whose needs are its
block's charge and the needs of the ring's operations it calls. They work over a caller's buffer
and are generated from `queue.zig`; the clients are proved from the contract only.

Proof-only: not reachable from `ZigLean.lean`.
-/

namespace Zig
namespace Full

open FAssn

/-- The outcome of a `push` of `v` to the queue `xs` of capacity `C` at `h`: with room, the queue
holds `v` at the back; a full queue fails and is unchanged. The cases exclude each other, so a
caller that knows `xs.length < C` gets the success. -/
def QueueImpl.Pushed {H α : Type} (Rep : H → Nat → List α → FAssn) (h : H) (C : Nat) (xs : List α)
    (v : α) : Except ErrName Unit → FAssn
  | .ok _ => ⟪xs.length < C⟫ ⋆ Rep h C (xs ++ [v])
  | .error _ => ⟪xs.length = C⟫ ⋆ Rep h C xs

/-- The outcome of a `pop` from the queue `xs` of capacity `C` at `h`: the front item and the
rest, or `none` and the empty queue. A queue holds at most `C` items, so the rest has room. -/
def QueueImpl.Popped {H α : Type} (Rep : H → Nat → List α → FAssn) (h : H) (C : Nat) (xs : List α) :
    Option α → FAssn
  | none => ⟪xs = []⟫ ⋆ Rep h C []
  | some x => FAssn.ex fun xs' => ⟪xs = x :: xs' ∧ xs'.length < C⟫ ⋆ Rep h C xs'

/-- A verified bounded FIFO queue of items of type `α` behind handles of type `H`, with the
operations `push`, `pop` and `len`, their declared step counts and their declared stack needs
(module doc). -/
structure QueueImpl (H α : Type) (push : H → α → MemM (Except ErrName Unit))
    (pop : H → MemM (Option α)) (len : H → MemM (BitVec 64)) where
  /-- The queue at `h` has the capacity `C` and holds `xs`, front first. -/
  Rep : H → Nat → List α → FAssn
  /-- The steps of a `push` of `v` to the queue `xs` of capacity `C`. -/
  pushSteps : Nat → List α → α → Nat
  /-- The steps of a `pop` from the queue `xs` of capacity `C`. -/
  popSteps : Nat → List α → Nat
  /-- The steps of a `len` of the queue `xs` of capacity `C`. -/
  lenSteps : Nat → List α → Nat
  /-- The bytes of stack that a `push` of `v` to the queue `xs` of capacity `C` needs. -/
  pushRoom : Nat → List α → α → Nat
  /-- The bytes of stack that a `pop` from the queue `xs` of capacity `C` needs. -/
  popRoom : Nat → List α → Nat
  /-- The bytes of stack that a `len` of the queue `xs` of capacity `C` needs. -/
  lenRoom : Nat → List α → Nat
  /-- `push` puts `v` at the back, or fails on a full queue and changes nothing. It returns,
  after exactly `pushSteps C xs v` steps, and gives the room on the stack back. -/
  push_spec : ∀ (L : FLogic) (κ : StackPos) [L.Pushes κ] (k : Nat) (h : H) (C : Nat) (xs : List α)
    (v : α), pushRoom C xs v ≤ k →
    L.T ((Rep h C xs ⋆ room κ k) ⋆ credits (pushSteps C xs v)) (push h v)
      (fun r => (QueueImpl.Pushed Rep h C xs v r ⋆ room κ k) ⋆ spent (pushSteps C xs v))
  /-- `pop` takes the front item, or returns `none` for the empty queue. It returns, after
  exactly `popSteps C xs` steps, and gives the room on the stack back. -/
  pop_spec : ∀ (L : FLogic) (κ : StackPos) [L.Pushes κ] (k : Nat) (h : H) (C : Nat) (xs : List α),
    popRoom C xs ≤ k →
    L.T ((Rep h C xs ⋆ room κ k) ⋆ credits (popSteps C xs)) (pop h)
      (fun r => (QueueImpl.Popped Rep h C xs r ⋆ room κ k) ⋆ spent (popSteps C xs))
  /-- `len` returns the number of items, which is at most the capacity. It returns, after
  exactly `lenSteps C xs` steps, and gives the room on the stack back. -/
  len_spec : ∀ (L : FLogic) (κ : StackPos) [L.Pushes κ] (k : Nat) (h : H) (C : Nat) (xs : List α),
    lenRoom C xs ≤ k →
    L.T ((Rep h C xs ⋆ room κ k) ⋆ credits (lenSteps C xs)) (len h)
      (fun r => ((⟪r.toNat = xs.length ∧ xs.length ≤ C⟫ ⋆ Rep h C xs) ⋆ room κ k) ⋆
        spent (lenSteps C xs))

namespace QueueImpl

variable {H α : Type} {push : H → α → MemM (Except ErrName Unit)} {pop : H → MemM (Option α)}
  {len : H → MemM (BitVec 64)}

/-- **A queue whose operations push nothing on the stack**: from the three total statements
without room, the contract with every stack need 0. -/
def ofStackFree (Rep : H → Nat → List α → FAssn) (pushSteps : Nat → List α → α → Nat)
    (popSteps lenSteps : Nat → List α → Nat)
    (hpush : ∀ (h : H) (C : Nat) (xs : List α) (v : α),
      FTotalTriple (Rep h C xs ⋆ credits (pushSteps C xs v)) (push h v)
        (fun r => Pushed Rep h C xs v r ⋆ spent (pushSteps C xs v)))
    (hpop : ∀ (h : H) (C : Nat) (xs : List α),
      FTotalTriple (Rep h C xs ⋆ credits (popSteps C xs)) (pop h)
        (fun r => Popped Rep h C xs r ⋆ spent (popSteps C xs)))
    (hlen : ∀ (h : H) (C : Nat) (xs : List α),
      FTotalTriple (Rep h C xs ⋆ credits (lenSteps C xs)) (len h)
        (fun r => (⟪r.toNat = xs.length ∧ xs.length ≤ C⟫ ⋆ Rep h C xs) ⋆ spent (lenSteps C xs))) :
    QueueImpl H α push pop len where
  Rep := Rep
  pushSteps := pushSteps
  popSteps := popSteps
  lenSteps := lenSteps
  pushRoom _ _ _ := 0
  popRoom _ _ := 0
  lenRoom _ _ := 0
  push_spec L _ _ _ h C xs v _ := L.ofTotal (hpush h C xs v).frame_room
  pop_spec L _ _ _ h C xs _ := L.ofTotal (hpop h C xs).frame_room
  len_spec L _ _ _ h C xs _ := L.ofTotal (hlen h C xs).frame_room

section StackFree

variable (S : QueueImpl H α push pop len) (h : H) (C : Nat) (xs : List α)

/-- **At the stack need 0 the contract is the statement without room** (`ofStackFree`'s
premise): a client of an implementation that pushes nothing holds no stack resource. -/
theorem push_spec_free (v : α) (h0 : S.pushRoom C xs v = 0) :
    FTotalTriple (S.Rep h C xs ⋆ credits (S.pushSteps C xs v)) (push h v)
      (fun r => Pushed S.Rep h C xs v r ⋆ spent (S.pushSteps C xs v)) :=
  .of_room_zero (S.push_spec .total (.budget 0 0 0) 0 h C xs v (Nat.le_of_eq h0))

/-- `push_spec_free` for `pop`. -/
theorem pop_spec_free (h0 : S.popRoom C xs = 0) :
    FTotalTriple (S.Rep h C xs ⋆ credits (S.popSteps C xs)) (pop h)
      (fun r => Popped S.Rep h C xs r ⋆ spent (S.popSteps C xs)) :=
  .of_room_zero (S.pop_spec .total (.budget 0 0 0) 0 h C xs (Nat.le_of_eq h0))

/-- `push_spec_free` for `len`. -/
theorem len_spec_free (h0 : S.lenRoom C xs = 0) :
    FTotalTriple (S.Rep h C xs ⋆ credits (S.lenSteps C xs)) (len h)
      (fun r => (⟪r.toNat = xs.length ∧ xs.length ≤ C⟫ ⋆ S.Rep h C xs) ⋆
        spent (S.lenSteps C xs)) :=
  .of_room_zero (S.len_spec .total (.budget 0 0 0) 0 h C xs (Nat.le_of_eq h0))

end StackFree

/-- **A queue whose operations run no step and push nothing on the stack**: from the three
statements without credits, the contract with every step count and stack need 0. -/
def ofStepFree (Rep : H → Nat → List α → FAssn)
    (hpush : ∀ (h : H) (C : Nat) (xs : List α) (v : α),
      FTotalTriple (Rep h C xs) (push h v) (Pushed Rep h C xs v))
    (hpop : ∀ (h : H) (C : Nat) (xs : List α),
      FTotalTriple (Rep h C xs) (pop h) (Popped Rep h C xs))
    (hlen : ∀ (h : H) (C : Nat) (xs : List α),
      FTotalTriple (Rep h C xs) (len h)
        (fun r => ⟪r.toNat = xs.length ∧ xs.length ≤ C⟫ ⋆ Rep h C xs)) :
    QueueImpl H α push pop len :=
  ofStackFree Rep (fun _ _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
    (fun h C xs v => FTotalTriple.credits_zero_iff.mpr (hpush h C xs v))
    (fun h C xs => FTotalTriple.credits_zero_iff.mpr (hpop h C xs))
    (fun h C xs => FTotalTriple.credits_zero_iff.mpr (hlen h C xs))

end QueueImpl

end Full
end Zig
