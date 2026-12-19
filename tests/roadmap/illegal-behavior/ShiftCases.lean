
/-! The translation of `shiftguard.zig` (`check.sh` appends this file to each version's fresh
translation, namespace `ShiftGuard`): shifts of a 24-bit integer, with Sema's shift-amount check
on some paths only. For an amount of 24 or more, a shift without the check gives `.illegal` and
a shift with it gives the check's `.overflow`; for a smaller amount every shift gives its value.
A failing row raises `illegal-behavior case …`. -/

open Zig ShiftGuard

namespace ShiftCases

def check {α : Type} [BEq α] [Repr α] (name : String) (got : Result α) (want : Except Error α) :
    IO Unit :=
  let same := match got.run, want with
    | some (.ok a), .ok b => a == b
    | some (.error a), .error b => a == b
    | _, _ => false
  unless same do
    throw (IO.userError s!"illegal-behavior case {name}: got {repr got.run}, want {repr want}")

def cases : IO Unit := do
  for xn in [0, 1, 0x800001, 0xABCDEF, 0xFFFFFF] do
    let x : BitVec 24 := BitVec.ofNat 24 xn
    for cn in [0:32] do
      let c : BitVec 5 := BitVec.ofNat 5 cn
      let row := s!"{xn} by {cn}"
      let shl : BitVec 24 := x <<< cn
      let sar : BitVec 24 := x.sshiftRight cn
      -- What a shift gives: with Sema's check, and without it.
      let checked {α : Type} (v : α) : Except Error α := if cn < 24 then .ok v else .error .overflow
      let unchecked {α : Type} (v : α) : Except Error α := if cn < 24 then .ok v else .error .illegal
      check s!"mixed unchecked {row}" (mixed x c true) (unchecked shl)
      check s!"mixed checked {row}" (mixed x c false) (checked shl)
      check s!"mixedShr unchecked {row}" (mixedShr x c true) (unchecked sar)
      check s!"mixedShr checked {row}" (mixedShr x c false) (checked sar)
      check s!"checkedFirst unchecked {row}" (checkedFirst x c true) (checked (shl <<< cn))
      check s!"checkedFirst checked {row}" (checkedFirst x c false) (checked shl)
      check s!"safe {row}" (safe x c) (checked (shl >>> cn))
      check s!"unsafeOnly {row}" (unsafeOnly x c) (unchecked shl)
      -- The first shift (by `c`) has the check; the second one (by `d`) has none.
      for dn in [0, 23, 24, 31] do
        check s!"otherCount {row} then {dn}" (otherCount x c (BitVec.ofNat 5 dn))
          (if cn ≥ 24 then .error .overflow else if dn < 24 then .ok (shl <<< dn)
            else .error .illegal)

/-- Vector shifts: the guard is decided for a scalar shift only, so every lane checks its own
amount. `<<` has Sema's check of all lanes before it, which gives `.overflow` first; `>>` has
it after the shift, so an amount out of range is `.illegal` (over-approximating the panic), as
without the check. -/
def vectorCases : IO Unit := do
  let vec {w : Nat} (f : Fin 4 → BitVec w) : Vec (BitVec w) 4 := ⟨Vector.ofFn f⟩
  let xs : List Nat := [0x800001, 0xABCDEF, 0xFFFFFF, 1]
  for cs in [[0, 1, 2, 3], [23, 0, 7, 16], [24, 0, 0, 0], [0, 0, 0, 24], [3, 31, 5, 30],
      [23, 23, 23, 23], [31, 31, 31, 31]] do
    let x : Vec (BitVec 24) 4 := vec fun i => BitVec.ofNat 24 xs[i.val]!
    let c : Vec (BitVec 5) 4 := vec fun i => BitVec.ofNat 5 cs[i.val]!
    let row := s!"{xs} by {cs}"
    let inRange := cs.all (· < 24)
    let shl : Vec (BitVec 24) 4 := vec fun i => x.lanes[i] <<< cs[i.val]!
    let sar : Vec (BitVec 24) 4 := vec fun i => x.lanes[i].sshiftRight cs[i.val]!
    check s!"vecShl {row}" (vecShl x c) (if inRange then .ok shl else .error .overflow)
    check s!"vecShr {row}" (vecShr x c) (if inRange then .ok sar else .error .illegal)
    check s!"vecUnsafe {row}" (vecUnsafe x c) (if inRange then .ok shl else .error .illegal)

/-- `<<|` is defined for every count: the product, clamped to the operand's range. The count's
type differs by version (`satConst`: the operand's signed type on 0.14.1; `satWide`: limited to
the operand's type on 0.14.1, the `u32` itself later); the values do not. Both widths are powers
of two: for another one Zig 0.14.1 adds its shift-amount check to `<<|`. -/
def saturatingCases : IO Unit := do
  for xn in [0, 1, 0x0FFFFFFF, 0x10000000, 0x7FFFFFFF, 0x80000000, 0xF0000000, 0xFFFFFFFF] do
    let product : Int := (BitVec.ofNat 32 xn).toInt * 8
    let clamped : Int :=
      if product < -(2 ^ 31) then -(2 ^ 31) else if product > 2 ^ 31 - 1 then 2 ^ 31 - 1 else product
    check s!"satConst {xn}" (satConst (BitVec.ofNat 32 xn)) (.ok (BitVec.ofInt 32 clamped))
  for xn in [0, 1, 0x0FFF, 0x1000, 0x7FFF, 0x8000, 0xFFFF] do
    for cn in [0, 1, 4, 15, 16, 31, 32, 255, 256, 0x10001, 0xFFFFFFFF] do
      -- A count of 16 or more shifts every set bit out.
      let product := xn * 2 ^ (if cn < 16 then cn else 16)
      check s!"satWide {xn} by {cn}" (satWide (BitVec.ofNat 16 xn) (BitVec.ofNat 32 cn))
        (.ok (BitVec.ofNat 16 (if product > 0xFFFF then 0xFFFF else product)))

end ShiftCases

def main : IO Unit := do
  ShiftCases.cases
  ShiftCases.vectorCases
  ShiftCases.saturatingCases
  IO.println "illegal-behavior shift guards passed"
