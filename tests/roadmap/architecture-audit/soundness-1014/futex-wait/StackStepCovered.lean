import ZigLean.Sep.Full.LockSteps
import ZigLean.Sep.Full.AutoThread

/-!
# Audit 2026-10-14, finding 4, step D3: the positive regression

`StackStep.lean` showed that `FLock.Fits` admitted a protocol whose rest the translated
`Thread.Futex.LinuxImpl.wait`'s stack push (`allocStack 16 8`) breaks. Since
`FLock.Fits.pstep` (`FLock.PartStep`, maintainer decision 2026-12-21) every protocol with the
lock keeps its invariant over the push, at every lock place of a thread that exists and was not
joined (`Fits.wp_liftPartUnjoined`): the push is a framed step of the caller on its own part.
-/

open Zig Zig.Conc Zig.Conc.Proto Zig.Full Zig.Full.FLock

namespace AuditS6D3

variable {γ : Type} {L : FLock γ} {K : FPrim γ} {Tgt : Type} {P : Proto Tgt γ}
  {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}

/-- **Every protocol with the lock keeps its invariant over the translated wait's stack push**:
after `allocStack 16 8` on the caller's part, the protocol's invariant holds with the caller's
new part. -/
theorem stack_push_keeps (hF : L.Fits K P U ok) {G G₀ : ThreadId → γ} {g : γ} {t : ThreadId}
    {m : Mem} {d : Nat} (hi : P.inv (upd G t g) m) (hc : m.current = t)
    (ht : t < m.threads.size) (hj : joinedB m t = false) (hp : plain (L.part g))
    (hP : P.Partial) :
    P.WP t (ConcM.liftMem (allocStack 16 8) : ConcM Tgt Ptr)
      (fun _ _ m' _ => ∃ r, P.inv (upd G t (L.setPart g r)) m') G₀ m d :=
  hF.wp_liftPartUnjoined hi hc ht hj
    (FTTriple.ofSeq (FTriple.allocStack 16 8 (by decide) (by decide)) (ThreadLocal.allocStack 16 8))
    hp (fun _ _ r' _ _ _ hi' => ⟨r', hi'⟩) (.inl hP)

end AuditS6D3
