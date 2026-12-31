import DeviceEffects.Gen
import ZigLean.Sep.Fsym.AutoAll

/-!
# The UART's registers and the contract of its status register (L13)

The input of `air2lean-invgen` for `putc`'s polling loop (`DeviceEffects/Inv.lean`, `--contract`): the contract of the
status register, `Answers`, and what one read of it does under that contract (`status_poll`). The device contract
(premise DEV-01) is only that the device answers the reads that a theorem names.
-/

namespace DeviceEffectsProofs
open Zig Zig.FAssn DeviceEffects

/-- The register block's address (`uart.json`). -/
abbrev base : Nat := 268435456
abbrev uart : Ptr := ⟨none, (base : Int)⟩
abbrev STATUS : Nat := base
abbrev DATA : Nat := base + 4

/-- A status read event. -/
abbrev rd (v : BitVec 32) : DevEvent := .read STATUS 32 v.toNat

/-- A data write of the byte `c`: the walk matches it up to the arithmetic of the byte's zero
extension. -/
abbrev wr (c : BitVec 8) : DevEvent := .write DATA 32 c.toNat

/-- The registers' addresses: the facts of the contract that the device rules ask for. -/
theorem status_addr : devAddr? uart = some STATUS := by decide
theorem data_addr : devAddr? (uart.add 4) = some DATA := by decide

/-! ## The polling contract

`Answers o h vs r`: from the trace `h` on, the device answers the status reads with the busy
values `vs` (bit 0 clear), then with the ready value `r` (bit 0 set). Every oracle under which
`putc` returns has exactly one such `vs` and `r`, so this covers every terminating device. -/
def Answers (o : DevOracle) : List DevEvent → List (BitVec 32) → BitVec 32 → Prop
  | h, [], r => o h STATUS 32 = some r ∧ r &&& 1#32 ≠ 0#32
  | h, v :: vs, r => o h STATUS 32 = some v ∧ v &&& 1#32 = 0#32 ∧ Answers o (h ++ [rd v]) vs r

/-- The device state when the wait is over: every busy answer `vs` is read, then the ready answer `r`. -/
def ended (D : DevState) (vs : List (BitVec 32)) (r : BitVec 32) : DevState :=
  { D with trace := D.trace ++ (vs ++ [r]).map rd }

/-- **One read of the status register** under the polling contract. A busy answer leaves one busy answer less and
the same end of the wait; the ready answer ends it. -/
theorem status_poll {p : Ptr} (hp : devAddr? p = some STATUS) {D : DevState} {vs : List (BitVec 32)} {r : BitVec 32}
    (h : Answers D.oracle D.trace vs r) :
    FTotalTriple (devOwn D) (Zig.vload air2lean_device 32 4 p) (fun v =>
      if v &&& 1#32 = 0#32 then
        FAssn.ex fun D' : DevState => FAssn.ex fun vs' : List (BitVec 32) =>
          ⟪vs.length = vs'.length + 1 ∧ Answers D'.oracle D'.trace vs' r ∧ ended D' vs' r = ended D vs r⟫ ⋆ devOwn D'
      else ⟪vs.length = 0⟫ ⋆ devOwn (ended D vs r)) := by
  cases vs with
  | nil =>
    refine (FTotalTriple.vload hp (by decide) (by decide) h.1).post fun v _ hv => ?_
    obtain ⟨rfl, hv⟩ := sep_lift.1 hv
    rw [if_neg h.2]
    exact sep_lift.2 ⟨rfl, hv⟩
  | cons w vs =>
    refine (FTotalTriple.vload hp (by decide) (by decide) h.1).post fun v _ hv => ?_
    obtain ⟨rfl, hv⟩ := sep_lift.1 hv
    rw [if_pos h.2.1]
    exact ⟨{ D with trace := D.trace ++ [rd v] }, vs,
      sep_lift.2 ⟨⟨rfl, h.2.2, by simp [ended, List.append_assoc]⟩, hv⟩⟩

end DeviceEffectsProofs
