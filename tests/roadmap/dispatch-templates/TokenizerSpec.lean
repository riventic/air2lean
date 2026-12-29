import Tok.Gen
import ZigLean.Sep.Fsym.AutoAll

/-!
# What the tokenizer computes

The specification of `source.zig`'s `countTokens`: the classes of the bytes, and the reference automaton `tokens`.
`air2lean-invgen` reads the loop's invariant from them (`--contract`, `Tok/Inv.lean`): each iteration keeps the count so
far plus `tokens` of the state and the bytes left. The classifiers' equations say the values of the calls.
-/

namespace Tok.Proof
open Zig

def alpha (c : BitVec 8) : Bool :=
  (97 ≤ c.toNat && c.toNat ≤ 122) || (65 ≤ c.toNat && c.toNat ≤ 90) || c.toNat == 95

def digit (c : BitVec 8) : Bool := 48 ≤ c.toNat && c.toNat ≤ 57

/-- The reference automaton: the tokens still to be counted from state `k` on input `cs`. -/
def tokens : State → List (BitVec 8) → Nat
  | .start, [] => 0
  | .start, c :: cs =>
    if alpha c then tokens .ident cs + 1 else if digit c then tokens .number cs + 1
    else tokens .start cs
  | .ident, [] => 0
  | .ident, c :: cs => if alpha c || digit c then tokens .ident cs else tokens .start cs
  | .number, [] => 0
  | .number, c :: cs =>
    if digit c then tokens .number cs else if alpha c then tokens .ident cs + 1
    else tokens .start cs
  | .done, _ => 0

-- "ab 12 c", "x1+22y_z;;9" and "": the native samples of source.zig.
example : tokens .start [97, 98, 32, 49, 50, 32, 99] = 3 := by decide
example : tokens .start [120, 49, 43, 50, 50, 121, 95, 122, 59, 59, 57] = 4 := by decide
example : tokens .start [] = 0 := by decide

/-! ## The classifiers -/

/-- A generated classifier returned `b`. -/
def agrees (r : Zig.Result Bool) (b : Bool) : Bool :=
  match r.run with
  | some (.ok v) => v == b
  | _ => false

theorem agrees_eq : ∀ {r : Zig.Result Bool} {b : Bool}, agrees r b = true → r = pure b
  | some (.ok _), _, h => by simp only [agrees, ExceptT.run, beq_iff_eq] at h; subst h; rfl
  | some (.error _), _, h => by simp [agrees, ExceptT.run] at h
  | none, _, h => by simp [agrees, ExceptT.run] at h

/-- The generated classifiers agree with `alpha`/`digit` on all 256 bytes (kernel evaluation). -/
theorem isAlpha_all : ∀ n : Fin 256, agrees (isAlpha (BitVec.ofFin n)) (alpha (BitVec.ofFin n)) := by
  decide +kernel

theorem isDigit_all : ∀ n : Fin 256, agrees (isDigit (BitVec.ofFin n)) (digit (BitVec.ofFin n)) := by
  decide +kernel

/-- `isAlpha` is `alpha`: the value of the call in the loop. -/
theorem isAlpha_eq (c : BitVec 8) : isAlpha c = pure (alpha c) := agrees_eq (isAlpha_all c.toFin)

/-- `isDigit` is `digit`. -/
theorem isDigit_eq (c : BitVec 8) : isDigit c = pure (digit c) := agrees_eq (isDigit_all c.toFin)

end Tok.Proof
