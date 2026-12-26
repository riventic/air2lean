import Branch.Inv
import ZigLean.Sep.Fsym.AutoAll
import ZigLean.Sep.Core.Witness
import ZigLean.Sep.Inv.TSum
import ZigLean.Sep.Inv.Prefix

/-!
# Translated branching iterations with generated invariants, in the full-state logic

`Branch/Gen.lean` is the committed translation of `branch.zig` (retained AIR in `air/`, checked byte for
byte by `check.sh`). An iteration of these loops branches and calls. `air2lean-invgen` states what it adds to
each local as a sum over the items (`tsumFrom`), the items at which the loop goes on as a prefix (`prefixLen`)
and what each exit returns (`Branch/Inv.lean`); each function is a bare `fsym` walk. Only the specifications
are written by hand: a hypothesis `hfit` says that a sum fits where the loop adds to it.
-/

namespace Branch.Proof

open Zig Zig.FAssn Zig.Auto

/-- The items that `digit` takes: `0` to `9`. -/
abbrev passed (s : Array (BitVec 8)) : Nat :=
  prefixLen (fun _ y => ¬ y.toNat = 95 ∧ 48 ≤ y.toNat ∧ y.toNat ≤ 57) s.toList

/-- `digits` is the sum of the digits, or `digit`'s error at the first item that is none. -/
theorem digits_total (P : FAssn) (s : Array (BitVec 8)) (hs : s.size < 2 ^ 64)
    (hfit : ∀ u (h : u < s.size), u < s.size → u < passed s →
      tsum u (fun u => s[u]!.toNat - 48) + (s[u].toNat - 48) < 2 ^ 32) :
    FTotalTriple P (StateT.lift (digits s) : MemM (Except ErrName (BitVec 32)))
      (fun r => ⟪match r with
        | .ok v => passed s = s.size ∧ v.toNat = tsum s.size (fun u => s[u]!.toNat - 48)
        | .error e => passed s < s.size ∧
          (s[passed s]!.toNat = 95 ∧ e = "Separator" ∨ ¬ s[passed s]!.toNat = 95 ∧ e = "NotDigit")⟫ ⋆ P) := by
  fsym

/-- What `lenient` adds for the item `c`. -/
@[fsym_arith] def digitOr1 (c : BitVec 8) : Nat :=
  if c.toNat = 95 then 1 else if c.toNat < 48 then 1 else if 57 < c.toNat then 1 else c.toNat - 48

set_option maxHeartbeats 400000 in
/-- `lenient` counts each item that is no digit as 1. -/
theorem lenient_total (P : FAssn) (s : Array (BitVec 8)) (hs : s.size < 2 ^ 64)
    (hfit : ∀ u (h : u < s.size), u < s.size → tsum u (fun u => digitOr1 s[u]!) + digitOr1 s[u] < 2 ^ 32) :
    FTotalTriple P (StateT.lift (lenient s) : MemM (BitVec 32))
      (fun r => ⟪r.toNat = tsum s.size (fun u => digitOr1 s[u]!)⟫ ⋆ P) := by
  fsym

/-- `halves` sums the small items and counts the others. -/
theorem halves_total (P : FAssn) (xs : Array (BitVec 16)) (hs : xs.size < 2 ^ 64)
    (hlow : ∀ u (h : u < xs.size), u < xs.size → tsum u (fun u => if xs[u]!.toNat < 32768 then xs[u]!.toNat else 0) +
      (if xs[u].toNat < 32768 then xs[u].toNat else 0) < 2 ^ 32)
    (hhigh : ∀ u (h : u < xs.size), u < xs.size → tsum u (fun u => if xs[u]!.toNat < 32768 then 0 else 1) +
      (if xs[u].toNat < 32768 then 0 else 1) < 2 ^ 32) :
    FTotalTriple P (StateT.lift (halves xs) : MemM (BitVec 64))
      (fun r => ⟪r.toNat = tsum xs.size (fun u => if xs[u]!.toNat < 32768 then xs[u]!.toNat else 0) * 2 ^ 32 +
        tsum xs.size (fun u => if xs[u]!.toNat < 32768 then 0 else 1)⟫ ⋆ P) := by
  fsym

/-- `budget` returns the sum of the items up to the first one that finds the limit passed. -/
theorem budget_total (P : FAssn) (xs : Array (BitVec 16)) (limit : BitVec 32) (hs : xs.size < 2 ^ 64)
    (hfit : ∀ u (h : u < xs.size), u < xs.size →
      u < prefixLen (fun u _ => tsum u (fun u => xs[u]!.toNat) ≤ limit.toNat) xs.toList →
      tsum u (fun u => xs[u]!.toNat) + xs[u].toNat < 2 ^ 32) :
    FTotalTriple P (StateT.lift (budget xs limit) : MemM (BitVec 32))
      (fun r => ⟪r.toNat = tsum (prefixLen (fun u _ => tsum u (fun u => xs[u]!.toNat) ≤ limit.toNat) xs.toList)
        (fun u => xs[u]!.toNat)⟫ ⋆ P) := by
  fsym

set_option maxHeartbeats 1000000 in
/-- `invoice` charges each order and adds the number of units before it. -/
theorem invoice_total (P : FAssn) (orders : Array Order) (fee : BitVec 16) (hs : orders.size < 2 ^ 64)
    (hnumber : ∀ u (h : u < orders.size), u < orders.size →
      tsum u (fun u => orders[u]!.count.toNat) + orders[u].count.toNat < 2 ^ 32)
    (hgift : ∀ u (h : u < orders.size), orders[u].gift = true → u < orders.size →
      fee.toNat + tsum u (fun u => orders[u]!.count.toNat) < 2 ^ 32)
    (hprice : ∀ u (h : u < orders.size), orders[u].gift = false → u < orders.size →
      orders[u].count.toNat * orders[u].price.toNat < 2 ^ 32)
    (hcharge : ∀ u (h : u < orders.size), orders[u].gift = false → u < orders.size →
      orders[u].count.toNat * orders[u].price.toNat + tsum u (fun u => orders[u]!.count.toNat) < 2 ^ 32)
    (htotal : ∀ u (h : u < orders.size), u < orders.size →
      tsum u (fun u => if orders[u]!.gift = true then fee.toNat + tsum u (fun u => orders[u]!.count.toNat)
        else orders[u]!.count.toNat * orders[u]!.price.toNat + tsum u (fun u => orders[u]!.count.toNat)) +
      (if orders[u].gift = true then fee.toNat + tsum u (fun u => orders[u]!.count.toNat)
        else orders[u].count.toNat * orders[u].price.toNat + tsum u (fun u => orders[u]!.count.toNat)) < 2 ^ 64) :
    FTotalTriple P (StateT.lift (invoice orders fee) : MemM (BitVec 64))
      (fun r => ⟪r.toNat = tsum orders.size (fun u =>
        if orders[u]!.gift = true then fee.toNat + tsum u (fun u => orders[u]!.count.toNat)
        else orders[u]!.count.toNat * orders[u]!.price.toNat + tsum u (fun u => orders[u]!.count.toNat))⟫ ⋆ P) := by
  fsym

nonvacuity_witness digits_total :=
  ⟨Zig.FAssn.emp, #[0x31#8, 0x5f#8], by decide, by decide, Zig.Witness.FAdmit.of_emp⟩
nonvacuity_witness lenient_total :=
  ⟨Zig.FAssn.emp, #[0x31#8, 0x5f#8], by decide, by decide, Zig.Witness.FAdmit.of_emp⟩
nonvacuity_witness halves_total :=
  ⟨Zig.FAssn.emp, #[1#16, 0x8000#16], by decide, by decide, by decide, Zig.Witness.FAdmit.of_emp⟩
nonvacuity_witness budget_total :=
  ⟨Zig.FAssn.emp, #[3#16, 4#16], 2#32, by decide, by decide, Zig.Witness.FAdmit.of_emp⟩
nonvacuity_witness invoice_total :=
  ⟨Zig.FAssn.emp, #[⟨2#8, 3#16, false⟩, ⟨1#8, 9#16, true⟩], 5#16, by decide, by decide, by decide, by decide, by decide,
    by decide, Zig.Witness.FAdmit.of_emp⟩

end Branch.Proof
