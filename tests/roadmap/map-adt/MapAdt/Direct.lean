import MapAdt.Gen
import ZigLean.Sep.Full.AutoAll
import ZigLean.Sep.Full.MapIface

/-!
# `Direct` of `map.zig` meets the map contract (P04)

`Direct` keeps a flag and a value per key below its capacity, in two caller buffers of the same
length. `directAbs flags vals` is the abstract map they hold; `direct self m` is the
representation predicate: the header at `self` (8-aligned: `get` and `put` recover it from the
interface's `*anyopaque` with `@alignCast`), its two buffers, and `m` their abstract map. The
flags are stored in the translation's own `bool` encoding, which it names (`boolEnc`,
`--name-bool-enc`), so this text holds over every Zig version's translation.
-/

namespace MapAdt
open Zig Zig.Full Zig.Full.FAssn Zig.Full.Auto

/-- The abstract map of the flags and values: the value of a key whose flag is set. -/
def directAbs (flags : List Bool) (vals : List (BitVec 32)) (k : BitVec 8) : Option (BitVec 32) :=
  if flags[k.toNat]? = some true then vals[k.toNat]? else none

/-- The `Direct` map at `self` holds `m`. -/
def direct (self : Ptr) (m : BitVec 8 → Option (BitVec 32)) : FAssn :=
  FAssn.ex fun b : BlockId => FAssn.ex fun A : Nat => FAssn.ex fun pb : Ptr =>
    FAssn.ex fun vb : Ptr => FAssn.ex fun cap : BitVec 64 => FAssn.ex fun flags : List Bool =>
      FAssn.ex fun vals : List (BitVec 32) =>
        ⟪self.block = some b ∧ ((A : Int) + self.off) % 8 = 0 ∧ flags.length = cap.toNat ∧
          vals.length = cap.toNat ∧ m = directAbs flags vals⟫ ⋆
        (known b A ⋆
          (up (pts self 8 ({ present := { ptr := pb, len := cap }, vals := { ptr := vb, len := cap } } : Direct)) ⋆
            (up (@arr Bool boolEnc pb flags) ⋆ up (arr vb vals))))

/-! The abstract map at the three exits of `get` and after the writes of `put`. -/

theorem directAbs_of_ge {flags : List Bool} {vals : List (BitVec 32)} {k : BitVec 8}
    (h : flags.length ≤ k.toNat) : directAbs flags vals k = none := by
  simp [directAbs, List.getElem?_eq_none h]

theorem directAbs_of_false {flags : List Bool} {vals : List (BitVec 32)} {k : BitVec 8}
    (h : k.toNat < flags.length) (hf : flags[k.toNat] = false) : directAbs flags vals k = none := by
  simp [directAbs, List.getElem?_eq_getElem h, hf]

theorem directAbs_of_true {flags : List Bool} {vals : List (BitVec 32)} {k : BitVec 8}
    (h : k.toNat < flags.length) (hv : vals.length = flags.length) (hf : flags[k.toNat] = true) :
    directAbs flags vals k = some (vals[k.toNat]'(by omega)) := by
  simp [directAbs, List.getElem?_eq_getElem h, hf]

theorem directAbs_set {flags : List Bool} {vals : List (BitVec 32)} {k : BitVec 8} (v : BitVec 32)
    (h : k.toNat < flags.length) (hv : vals.length = flags.length) :
    directAbs (flags.set k.toNat true) (vals.set k.toNat v) = FMap.put (directAbs flags vals) k v := by
  funext j
  unfold directAbs FMap.put
  by_cases hj : j = k
  · subst hj
    simp [h, show j.toNat < vals.length by omega]
  · have hn : k.toNat ≠ j.toNat := fun e => hj (BitVec.eq_of_toNat_eq e.symm)
    simp [List.getElem?_set_ne hn, hj]

theorem Direct.get_thread (self : Ptr) (k : BitVec 8) (m : BitVec 8 → Option (BitVec 32)) :
    FTTotalTriple (direct self m) (Direct_get self k) (fun r => ⟪r = m k⟫ ⋆ direct self m) := by
  unfold Direct_get
  fsym
  all_goals
    simp_all only [ge_false, decide_eq_true_eq]
    first
    | exact (directAbs_of_ge (by omega)).symm
    | exact (directAbs_of_false _ ‹_›).symm
    | exact (directAbs_of_true _ (by omega) ‹_›).symm

theorem Direct.put_thread (self : Ptr) (k : BitVec 8) (v : BitVec 32) (m : BitVec 8 → Option (BitVec 32)) :
    FTTotalTriple (direct self m) (Direct_put self k v)
      (fun r => if r then direct self (FMap.put m k v) else ⟪m k = none⟫ ⋆ direct self m) := by
  unfold Direct_put
  fsym
  all_goals
    simp_all only [ge_false, decide_eq_true_eq]
    first
    | exact directAbs_of_ge (by omega)
    | exact (directAbs_set v (by omega) (by omega)).symm
    | exact directAbs_set v (by omega) (by omega)

end MapAdt
