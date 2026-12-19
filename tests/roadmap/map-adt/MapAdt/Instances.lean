import MapAdt.Direct
import MapAdt.Bits
import MapAdt.Clients

/-!
# Both implementations meet the map contract; the clients for each of them (P04)

Each implementation's two functions meet the library's map contract with its own representation
predicate (`direct`, `bits`) by their translated code (`Direct.get_thread`, …), so the dispatch at
their addresses does too, whatever the environment (`Table.contract_of_sel`). The interface
values that `Direct.map` and `Bits.map` return (`Direct_map_spec`, `Bits_map_spec`) are therefore
instances of the clients' premises, and `swap` and `bump` hold for both without a new proof: the
representation changed, the client proofs did not. A map of the environment (a pointer that is no
function of the program) is an instance by its contract alone, premise EXT-05 (`swap_env`).
-/

namespace MapAdt
open Zig Zig.Full Zig.Full.FAssn Zig.Full.Auto

/-! ## The implementations meet the contract -/

theorem Direct.get_fn (m : BitVec 8 → Option (BitVec 32)) :
    FnSpec (Tgt := Tgt) (mapGetPre direct m) (mapGetPost direct m)
      fun a => ConcM.liftMem (Direct_get a.1 a.2) :=
  fun a => CTriple.liftMem (Direct.get_thread a.1 a.2 m).toPartial

theorem Direct.put_fn (m : BitVec 8 → Option (BitVec 32)) :
    FnSpec (Tgt := Tgt) (mapPutPre direct m) (mapPutPost direct m)
      fun a => ConcM.liftMem (Direct_put a.1 a.2.1 a.2.2) :=
  fun a => CTriple.liftMem (Direct.put_thread a.1 a.2.1 a.2.2 m).toPartial

theorem Bits.get_fn (m : BitVec 8 → Option (BitVec 32)) :
    FnSpec (Tgt := Tgt) (mapGetPre bits m) (mapGetPost bits m)
      fun a => ConcM.liftMem (Bits_get a.1 a.2) :=
  fun a => CTriple.liftMem (Bits.get_thread a.1 a.2 m).toPartial

theorem Bits.put_fn (m : BitVec 8 → Option (BitVec 32)) :
    FnSpec (Tgt := Tgt) (mapPutPre bits m) (mapPutPost bits m)
      fun a => ConcM.liftMem (Bits_put a.1 a.2.1 a.2.2) :=
  fun a => CTriple.liftMem (Bits.put_thread a.1 a.2.1 a.2.2 m).toPartial

/-! ## The interface values of the program -/

set_option maxHeartbeats 2000000 in
/-- `Direct.map` returns the interface value of `Direct`'s two functions. -/
theorem Direct_map_spec (d : Ptr) :
    FTTotalTriple FAssn.emp (Direct_map d) (fun r => ⟪r = ⟨d, ⟨some 2, 0⟩, ⟨some 3, 0⟩⟩⟫) := by
  unfold Direct_map
  fsym

set_option maxHeartbeats 2000000 in
/-- `Bits.map` returns the interface value of `Bits`' two functions. -/
theorem Bits_map_spec (b : Ptr) :
    FTTotalTriple FAssn.emp (Bits_map b) (fun r => ⟪r = ⟨b, ⟨some 0, 0⟩, ⟨some 1, 0⟩⟩⟫) := by
  unfold Bits_map
  fsym

/-! ## The dispatch at the program's addresses runs the implementations, whatever the
environment -/

theorem direct_get (e : EnvFn Tgt (Ptr × BitVec 8) (Option (BitVec 32))) (m : BitVec 8 → Option (BitVec 32)) :
    FnSpec (mapGetPre direct m) (mapGetPost direct m) (Table.callOr getTable e ⟨some 2, 0⟩) :=
  Table.contract_of_sel (C := FnSpec (mapGetPre direct m) (mapGetPost direct m)) (by rfl) e
    (Direct.get_fn m)

theorem direct_put (e : EnvFn Tgt (Ptr × BitVec 8 × BitVec 32) Bool) (m : BitVec 8 → Option (BitVec 32)) :
    FnSpec (mapPutPre direct m) (mapPutPost direct m) (Table.callOr putTable e ⟨some 3, 0⟩) :=
  Table.contract_of_sel (C := FnSpec (mapPutPre direct m) (mapPutPost direct m)) (by rfl) e
    (Direct.put_fn m)

theorem bits_get (e : EnvFn Tgt (Ptr × BitVec 8) (Option (BitVec 32))) (m : BitVec 8 → Option (BitVec 32)) :
    FnSpec (mapGetPre bits m) (mapGetPost bits m) (Table.callOr getTable e ⟨some 0, 0⟩) :=
  Table.contract_of_sel (C := FnSpec (mapGetPre bits m) (mapGetPost bits m)) (by rfl) e
    (Bits.get_fn m)

theorem bits_put (e : EnvFn Tgt (Ptr × BitVec 8 × BitVec 32) Bool) (m : BitVec 8 → Option (BitVec 32)) :
    FnSpec (mapPutPre bits m) (mapPutPost bits m) (Table.callOr putTable e ⟨some 1, 0⟩) :=
  Table.contract_of_sel (C := FnSpec (mapPutPre bits m) (mapPutPost bits m)) (by rfl) e
    (Bits.put_fn m)

variable [Ext]

/-! ## The clients, for each implementation: instances, no new proof -/

theorem swap_direct (d : Ptr) (m : BitVec 8 → Option (BitVec 32)) (a b : BitVec 8)
    (va vb : BitVec 32) (ha : m a = some va) (hb : m b = some vb) :
    CTriple (direct d m) (swap ⟨d, ⟨some 2, 0⟩, ⟨some 3, 0⟩⟩ a b)
      (fun r => ⟪r = true⟫ ⋆ direct d (FMap.put (FMap.put m a vb) b va)) :=
  swap_spec (R := direct) (mp := ⟨d, ⟨some 2, 0⟩, ⟨some 3, 0⟩⟩) (direct_get getEnv)
    (direct_put putEnv) m a b va vb ha hb

theorem swap_bits (p : Ptr) (m : BitVec 8 → Option (BitVec 32)) (a b : BitVec 8)
    (va vb : BitVec 32) (ha : m a = some va) (hb : m b = some vb) :
    CTriple (bits p m) (swap ⟨p, ⟨some 0, 0⟩, ⟨some 1, 0⟩⟩ a b)
      (fun r => ⟪r = true⟫ ⋆ bits p (FMap.put (FMap.put m a vb) b va)) :=
  swap_spec (R := bits) (mp := ⟨p, ⟨some 0, 0⟩, ⟨some 1, 0⟩⟩) (bits_get getEnv)
    (bits_put putEnv) m a b va vb ha hb

theorem bump_direct (d : Ptr) (m : BitVec 8 → Option (BitVec 32)) (k : BitVec 8) (w : BitVec 32)
    (hk : m k = some w) :
    CTriple (direct d m) (bump ⟨d, ⟨some 2, 0⟩, ⟨some 3, 0⟩⟩ k)
      (fun r => ⟪r = true⟫ ⋆ direct d (FMap.put m k (addWrap w 1))) :=
  bump_present (R := direct) (mp := ⟨d, ⟨some 2, 0⟩, ⟨some 3, 0⟩⟩) (direct_get getEnv)
    (direct_put putEnv) m k w hk

theorem bump_bits (p : Ptr) (m : BitVec 8 → Option (BitVec 32)) (k : BitVec 8) (w : BitVec 32)
    (hk : m k = some w) :
    CTriple (bits p m) (bump ⟨p, ⟨some 0, 0⟩, ⟨some 1, 0⟩⟩ k)
      (fun r => ⟪r = true⟫ ⋆ bits p (FMap.put m k (addWrap w 1))) :=
  bump_present (R := bits) (mp := ⟨p, ⟨some 0, 0⟩, ⟨some 1, 0⟩⟩) (bits_get getEnv)
    (bits_put putEnv) m k w hk

/-- **A map of the environment**: `getFn` and `putFn` are no functions of the program, so the
calls reach the environment (`Ext.call0`, `Ext.call1`), whose functions enter only through their
contract (premise EXT-05). -/
theorem swap_env (mp : Map) (R : Ptr → (BitVec 8 → Option (BitVec 32)) → FAssn)
    (hgf : Table.Fresh getTable mp.getFn) (hpf : Table.Fresh putTable mp.putFn)
    (hg : ∀ m, FnSpec (mapGetPre R m) (mapGetPost R m) fun a => extCall (getEnv mp.getFn a))
    (hp : ∀ m, FnSpec (mapPutPre R m) (mapPutPost R m) fun a => extCall (putEnv mp.putFn a))
    (m : BitVec 8 → Option (BitVec 32)) (a b : BitVec 8) (va vb : BitVec 32)
    (ha : m a = some va) (hb : m b = some vb) :
    CTriple (R mp.ptr m) (swap mp a b)
      (fun r => ⟪r = true⟫ ⋆ R mp.ptr (FMap.put (FMap.put m a vb) b va)) :=
  swap_spec (R := R) (mp := mp)
    (fun m => Table.contract_of_fresh (C := FnSpec (mapGetPre R m) (mapGetPost R m)) hgf getEnv
      (hg m))
    (fun m => Table.contract_of_fresh (C := FnSpec (mapPutPre R m) (mapPutPost R m)) hpf putEnv
      (hp m)) m a b va vb ha hb

end MapAdt
