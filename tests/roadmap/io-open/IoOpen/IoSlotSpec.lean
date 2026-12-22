import IoOpen.IoSlot
import ZigLean.Sep.Full.Wrappers
import ZigLean.Sep.Full.Dispatch
import ZigLean.Sep.Full.Auto
import ZigLean.Sep.Full.Block
import ZigLean.Sep.Full.AutoPrim
import ZigLean.Sep.Full.Typed
import ZigLean.Sep.Full.Try
import ZigLean.Sep.Full.Region

/-!
# `ioslot.zig`: a client of every `std.Io` (docs/interfaces.md, "std.Io")

`std.Io` is the std struct `{userdata, vtable}` (`--io-model translated`), an open interface like
`std.Random`: the call through the vtable's `random` slot is a `Table` of the program's `random`
functions (`Toy.random`) with the environment `env` (the generated `Ext.call0`, premise EXT-05).
`roll`'s theorem assumes the library's fill contract (`FnSpec` with `randomFillPre`/
`randomFillPost`, the contract of `std.Random`'s `fillFn` at the context `?*anyopaque`) of the
function that the slot holds, for any generator state `R`; it knows only that one slot of the
vtable (`vtR` at the slot).
-/

namespace IoOpen.IoSlotSpec

open Zig Zig.Full Zig.Full.FAssn IoOpen.IoSlot

variable [Ext]

/-- The environment's `random` functions: `Ext.call0`. -/
def env : EnvFn Tgt (Option Ptr × Slice) Unit := fun f a => Ext.call0 f a.1 a.2

/-- The program's `random` functions: `Toy.random`, at its address in `mem0`. -/
def tbl : Table Tgt (Option Ptr × Slice) Unit :=
  [(⟨some 92, 0⟩, fun a => ConcM.liftMem (Toy_random a.1 a.2))]

set_option maxHeartbeats 2000000 in
/-- **A die roll is 1 to 6, for every `Io`**: the function `f` in the `random` slot of `io`'s
vtable (a program's or the environment's) meets the fill contract with its state `R`. -/
theorem roll_spec (io : IoSlot.Io) (f : Ptr) (R : FAssn) (hv : 0 ≤ io.vtable.off)
    (h : ∀ A S K bs, FnSpec (randomFillPre io.userdata R A S K bs) (randomFillPost R A S K)
      (tbl.callOr env f)) :
    CTriple (vtR (io.vtable.add 728) [f] ⋆ R ⋆ plain) (roll io)
      (fun v => ⟪1 ≤ v.toNat ∧ v.toNat ≤ 6⟫ ⋆ vtR (io.vtable.add 728) [f] ⋆ R ⋆ plain) := by
  fsym [FnSpec.randomFill h]

/-! ## The toy implementation -/

/-- The toy's state: its `u8` counter at `t`. -/
def toyState (t : Ptr) : FAssn := FAssn.ex fun s : BitVec 8 => up (pts t 1 s)

omit [Ext] in
set_option maxHeartbeats 2000000 in
/-- `Toy.random` (translated) steps the counter and fills the slice with it. -/
theorem toyRandom_thread (t : Ptr) (s : BitVec 8) (sl : Slice) (A S : Nat) (K : BlockKind)
    (bs : Array Byte) (hK : K ≠ .constGlobal) (hn : bs.size = sl.len.toNat) :
    FTTotalTriple (up (pts t 1 s) ⋆ up (bytesAt sl.ptr A S K bs)) (Toy_random (some t) sl)
      (fun _ => up (pts t 1 (addWrap (mulWrap s 5) 1)) ⋆
        up (bytesAt sl.ptr A S K ((Array.replicate sl.len.toNat (addWrap (mulWrap s 5) 1)).map Byte.int))) := by
  simp only [Array.map_replicate]
  fsym

omit [Ext] in
set_option maxHeartbeats 2000000 in
/-- **`Toy.random` meets the fill contract** with its state at `t`, by its translated code. -/
theorem toyRandom_fill (t : Ptr) (A S : Nat) (K : BlockKind) (bs : Array Byte) :
    FnSpec (Tgt := Tgt) (randomFillPre (some t) (toyState t) A S K bs)
      (randomFillPost (toyState t) A S K) fun a => ConcM.liftMem (Toy_random a.1 a.2) := by
  rintro ⟨u, sl⟩
  unfold randomFillPre randomFillPost toyState
  fsym [toyRandom_thread]

omit [Ext] in
/-- **The dispatch at `Toy.random`'s address meets the contract**, whatever the environment
(`Table.contract_of_sel`). -/
theorem toy_dispatch (t : Ptr) (e : EnvFn Tgt (Option Ptr × Slice) Unit) (A S : Nat)
    (K : BlockKind) (bs : Array Byte) :
    FnSpec (randomFillPre (some t) (toyState t) A S K bs) (randomFillPost (toyState t) A S K)
      (tbl.callOr e ⟨some 92, 0⟩) :=
  Table.contract_of_sel (C := FnSpec _ _) (by rfl) e (toyRandom_fill t A S K bs)

set_option maxHeartbeats 2000000 in
/-- **`rollToy`**: `roll` over the toy's `Io`, whose vtable (`Toy.vtable`, global 0) holds
`Toy.random` (global 92) in its `random` slot. -/
theorem rollToy_spec (t : Ptr) :
    CTriple (vtR ((⟨some 0, 0⟩ : Ptr).add 728) [⟨some 92, 0⟩] ⋆ toyState t ⋆ plain) (rollToy t)
      (fun v => ⟪1 ≤ v.toNat ∧ v.toNat ≤ 6⟫ ⋆ vtR ((⟨some 0, 0⟩ : Ptr).add 728) [⟨some 92, 0⟩] ⋆
        toyState t ⋆ plain) := by
  fsym [roll_spec ⟨some t, ⟨some 0, 0⟩⟩ ⟨some 92, 0⟩ (toyState t) (Int.le_refl 0) (toy_dispatch t env)]

end IoOpen.IoSlotSpec
