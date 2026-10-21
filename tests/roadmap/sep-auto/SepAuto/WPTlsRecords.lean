import ZigLean.Sep.Full.AutoAll

/-! Private, uncompiled controls for the two proposed ordinary TLS library rules.
The old WPTls.lean and its failed85925 source/receipts remain unchanged. -/

open Zig Zig.Conc Zig.Conc.Proto Zig.Full Zig.Full.FAssn

namespace SepAuto.WPTlsRecords

attribute [local irreducible] Proto.WP

/-- A known record lookup returns its pointer and preserves the complete ownership state. -/
theorem lookup {Tgt γ : Type} (P : Proto Tgt γ) (t : ThreadId) (G : ThreadId → γ)
    (m : Mem) (n : Nat) (key b : BlockId) (own : ThreadId → Res) (rO : Res)
    (ho : FOwned own rO m) (hk : m.tlsInstance m.current key = some b) :
    P.WP t (ConcM.liftMem (tlsPtr key))
      (fun p G' m' _ => p = ⟨some b, 0⟩ ∧ G' = G ∧ m' = m ∧ FOwned own rO m') G m n := by
  fsym

set_option linter.unusedVariables false in
/-- Even a non-strict protocol cannot prove a false post for a lookup known to return.
There is no missing-key native error whose allowance could make this post vacuous. -/
example {Tgt γ : Type} (P : Proto Tgt γ) (hs : P.strict = false)
    (t : ThreadId) (G : ThreadId → γ) (m : Mem) (n : Nat) (key b : BlockId)
    (hk : m.tlsInstance m.current key = some b) : True := by
  fail_if_success
    have : P.WP t (ConcM.liftMem (tlsPtr key)) (fun _ _ _ _ => False) G m n := by
      fsym
  trivial

set_option linter.unusedVariables false in
/-- A returning lookup cannot select a different block from the registered instance. -/
example {Tgt γ : Type} (P : Proto Tgt γ) (t : ThreadId) (G : ThreadId → γ)
    (m : Mem) (n : Nat) (key b c : BlockId) (hbc : b ≠ c)
    (hk : m.tlsInstance m.current key = some b) : True := by
  fail_if_success
    have : P.WP t (ConcM.liftMem (tlsPtr key)) (fun p _ _ _ => p = ⟨some c, 0⟩) G m n := by
      fsym
  trivial

end SepAuto.WPTlsRecords

namespace SepAuto.WPTlsRecords

attribute [local irreducible] Proto.WP

/-- Framed instance ownership supplies the registered ID; the same complete resource survives.
This initial assertion is normalized explicitly. A preceding WP step normalizes its post
through the existing `wpHyp` path; automatic normalization at WP entry is not asserted here. -/
theorem lookup_owned_ids {Tgt γ : Type} (P : Proto Tgt γ) (t : ThreadId) (G : ThreadId → γ)
    (m : Mem) (n : Nat) (key : BlockId) (bs : Array Byte) (a : Nat) (R : FAssn) (r : Res)
    (hp : (R ⋆ tlsOwn [(key, bs, a)] (m.tlsOf m.current).toList) r) :
    P.WP t (ConcM.liftMem (tlsPtr key))
      (fun p G' m' _ => p.block = m.tlsInstance m.current key ∧ p.off = 0 ∧
        G' = G ∧ m' = m ∧ (R ⋆ tlsOwn [(key, bs, a)] (m.tlsOf m.current).toList) r) G m n := by
  rw [tlsOwn_one_eq] at hp
  fsym [tlsOwn_one_eq, Mem.tlsInstance_singleton]

end SepAuto.WPTlsRecords
