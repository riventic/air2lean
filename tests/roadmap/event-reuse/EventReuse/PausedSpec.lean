import EventReuse.Gen
import Proofs.Shared.Budget
import Proofs.Shared.Handoff.Ops
import ZigLean.Sep.Fsym.AutoAll

/-!
# What the solver that waits between its steps promises (C04)

The input of `air2lean-invgen` for the loop of `solvePaused` (`EventReuse/PausedInv.lean`, `--contract`): the statement of
the function that runs it (`SolvePausedStmt`), and what the call returns (`Answer`), with its laws for one more round.
`Paused.lean` proves the statement (`solvePaused_wp`), under the premises on the `Io`, the solver and the client.
-/

namespace EventReuse.Paused

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn Zig.Budget
open Zig.Handoff (timed)

/-- The nanoseconds of a timestamp. -/
abbrev nanos (t : Io_Timestamp) : Int := t.nanoseconds.toInt

/-- The verdict as `Budget.Post`'s outcome. -/
@[reducible] def outcome : Verdict → Outcome
  | .solved => .solved
  | .expired => .expired
  | .capped => .capped

variable [Ext] {κ σ : Type} (C : Model κ Io_Timestamp) (M : Model σ Bool)

/-- What the solver's thread owns between two rounds: the vtable's slot `now`, the clock in the state `c`
and the solver in the state `x`. -/
def owned (io : EventReuse.Io) (f : Ptr) (c : κ) (x : σ) : FAssn :=
  vtR (io.vtable.add 704) [f] ⋆ C.own c ⋆ M.own x

/-- What a call of the solver returns: a verdict with its meaning, or `error.Canceled` from the wait at
the end of a round. -/
inductive Answer (deadline : Int) (c : κ) (x : σ) (cap : Nat) : Except ErrName Verdict → κ → σ → Prop
  | verdict {v c' x'} : Post (Reach C.Step) C.Step M.Step nanos deadline c x cap (outcome v) c' x' →
      Answer deadline c x cap (.ok v) c' x'
  | canceled {n c' x'} : Run (Reach C.Step) C.Step M.Step nanos deadline c x (n + 1) c' x' → n < cap →
      Answer deadline c x cap (.error "Canceled") c' x'

/-! The laws of an answer (`Budget.Post`'s): `capped` at the cap `n` is the state after `n` rounds, and this is what a round
from there gives. -/

section Laws

variable {C M} {deadline : Int} {c c₁ c₂ c' : κ} {x x₁ x' : σ} {n m cap : Nat} {t : Io_Timestamp} {a : Bool}

theorem Answer.post {v : Verdict} (h : Answer C M deadline c x cap (.ok v) c' x') :
    Post (Reach C.Step) C.Step M.Step nanos deadline c x cap (outcome v) c' x' := by
  cases h with | verdict h => exact h

@[fsym] theorem Answer.none (hn : n = 0) : Answer C M deadline c x n (.ok .capped) c x := .verdict (.none hn)

@[fsym] theorem Answer.more (h : Answer C M deadline c x n (.ok .capped) c₁ x₁) (hr : C.Step c₁ t c₂)
    (hs : M.Step x₁ a x') (ha : ¬a = true) (hd : nanos t < deadline) (hw : Reach C.Step c₂ c') (hm : m = n + 1) :
    Answer C M deadline c x m (.ok .capped) c' x' := .verdict (h.post.more hr hs ha hd hw hm)

@[fsym] theorem Answer.then_solved (h : Answer C M deadline c x n (.ok .capped) c₁ x₁) (hr : C.Step c₁ t c')
    (hs : M.Step x₁ true x') (hn : n < cap) (hd : nanos t < deadline) :
    Answer C M deadline c x cap (.ok .solved) c' x' := .verdict (h.post.then_solved hr hs hn hd)

@[fsym] theorem Answer.then_expired (h : Answer C M deadline c x n (.ok .capped) c₁ x') (hr : C.Step c₁ t c')
    (hn : n < cap) (hd : deadline ≤ nanos t) :
    Answer C M deadline c x cap (.ok .expired) c' x' := .verdict (h.post.then_expired hr hn hd)

@[fsym] theorem Answer.at_cap (h : Answer C M deadline c x n (.ok .capped) c' x') (hn : n = cap) :
    Answer C M deadline c x cap (.ok .capped) c' x' := hn ▸ h

@[fsym] theorem Answer.then_canceled (h : Answer C M deadline c x n (.ok .capped) c₁ x₁) (hr : C.Step c₁ t c₂)
    (hs : M.Step x₁ a x') (ha : ¬a = true) (hn : n < cap) (hd : nanos t < deadline) (hw : Reach C.Step c₂ c') :
    Answer C M deadline c x cap (.error "Canceled") c' x' := by
  cases h.post with | capped h => exact .canceled (h.succ hr hs ha hd hw rfl) hn

end Laws

/-- What `solvePaused` promises to a thread `t` at the place `g` of a client's protocol `P`, which has the clock in the state
`c` and the solver in the state `x`: the answer, and that `t` is at `g` again. -/
def SolvePausedStmt {γ : Type} (P : Proto Tgt γ) (L : FLock γ) (E : FEvent γ) (t : ThreadId) (g : γ) (io : EventReuse.Io)
    (f : Ptr) (sv : Solver) (dl : Io_Timestamp) (cap : BitVec 32) (c : κ) (x : σ) : Prop :=
  ∀ (G : ThreadId → γ) (m : Mem) (d : Nat) (r : Res), timed (owned C M io f c x) r → m.current = t →
    P.inv (upd G t (L.setPart g r)) m →
    P.WP t (solvePaused io sv E.W.ptr dl cap) (fun a G' m' d' => d' ≤ d ∧ m'.current = t ∧
      ∃ c' x' r', Answer C M (nanos dl) c x cap.toNat a c' x' ∧ timed (owned C M io f c' x') r' ∧
        P.inv (upd G' t (L.setPart g r')) m') G m d

end EventReuse.Paused
