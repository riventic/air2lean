import Proofs.Shared.Counted.LoopInv

/-!
# The walk of a counter struct's worker thread

`Code.work_wp` is the worker's walk (`Proofs/Shared/Counted/Forms.lean`) for every protocol: two runs of the loop, given the
client's walk of one run of the body. The loop's invariant is generated (`LoopInv.lean`).
-/

namespace Zig
namespace Counted

open Conc

variable {Tgt ι : Type}

namespace Code

open Conc.Proto

variable {γ : Type} [Enc ι] [Inhabited ι] {enter leave : Ptr → ι → ConcM Tgt Unit} {so : Nat}
  {no : Int}
  (K : Code Tgt enter leave so no)

/-- The loop ends after 2 runs. -/
def Post (t : ThreadId) (I : Nat → (ThreadId → γ) → Mem → Prop) (r : K.E × K.σ)
    (G : ThreadId → γ) (m : Mem) (_ : Nat) : Prop :=
  r.1 = K.stop ∧ m.current = t ∧ ∃ k, I k G m ∧ k = 2

/-- **The worker**, for every protocol and every client fact `I`: two runs of its loop, given
one run of the loop body (`hbody`: `WP.loop`'s step with no measure but the depth, which a
client proves by its walk of the body with its protocol's rules). -/
theorem work_wp (P : Proto Tgt γ) (t : ThreadId) (I : Nat → (ThreadId → γ) → Mem → Prop)
    (p : Ptr)
    (hbody : ∀ (s : K.σ) (G : ThreadId → γ) (m : Mem) (d : Nat), Code.body.inv K t I s G m d →
      P.WP t ((K.body p).run s) (fun r G' m' d' =>
        if K.again r.1 then Code.body.inv K t I r.2 G' m' d' ∧
          (d' < d ∨ d' = d ∧ (fun _ => 0) r.2 < (fun (_ : K.σ) => 0) s)
        else K.Post t I r G' m' d') G m d)
    (G : ThreadId → γ) (m : Mem) (d : Nat) (hi : I 0 G m) (hc : m.current = t) :
    P.WP t (K.work p) (fun _ G' m' _ => m'.current = t ∧ I 2 G' m') G m d := by
  rw [K.work_eq, workOf]
  fsym [WP.loop _ _ (Code.body.inv K t I) (fun _ => 0) (K.Post t I) hbody,
    K.cnt_setCnt, K.kW_stop, K.fin_ret, body.inv, Post]

end Code

end Counted
end Zig
