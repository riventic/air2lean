import MapAdt.Gen
import ZigLean.Sep.Full.AutoAll
import ZigLean.Sep.Full.MapIface

/-!
# The clients of `map.zig`, for every implementation of the map contract (P04)

`swap` and `bump` use a map only through its interface: `Map.get` and `Map.put`, which call
`getFn` and `putFn`. A call through `getFn` is the program's dispatch over its `get` functions
(`Bits.get`, `Direct.get`) with the environment's (`Ext.call0`, premise EXT-05) for any other
pointer: `Table.callOr getTable getEnv`. Each theorem assumes only the library's map contract
(`ZigLean/Sep/Full/MapIface.lean`) of the two functions that the interface value `mp` reaches,
for a representation predicate `R` that is a parameter: the proofs see `R` as an opaque
assertion, so they hold for every implementation, of the program or of the environment, and for
every representation (the instances are in `Instances.lean`).
-/

namespace MapAdt
open Zig Zig.Full Zig.Full.FAssn Zig.Full.Auto

variable [Ext]

/-- The program's functions of `getFn`'s type, at their addresses in `mem0`. -/
def getTable : Table Tgt (Ptr × BitVec 8) (Option (BitVec 32)) :=
  [(⟨some 0, 0⟩, fun a => ConcM.liftMem (Bits_get a.1 a.2)),
   (⟨some 2, 0⟩, fun a => ConcM.liftMem (Direct_get a.1 a.2))]

/-- The environment's functions of `getFn`'s type: `Ext.call0`. -/
def getEnv : EnvFn Tgt (Ptr × BitVec 8) (Option (BitVec 32)) := fun f a => Ext.call0 f a.1 a.2

/-- The program's functions of `putFn`'s type, at their addresses in `mem0`. -/
def putTable : Table Tgt (Ptr × BitVec 8 × BitVec 32) Bool :=
  [(⟨some 1, 0⟩, fun a => ConcM.liftMem (Bits_put a.1 a.2.1 a.2.2)),
   (⟨some 3, 0⟩, fun a => ConcM.liftMem (Direct_put a.1 a.2.1 a.2.2))]

/-- The environment's functions of `putFn`'s type: `Ext.call1`. -/
def putEnv : EnvFn Tgt (Ptr × BitVec 8 × BitVec 32) Bool := fun f a => Ext.call1 f a.1 a.2.1 a.2.2

section Clients

variable {R : Ptr → (BitVec 8 → Option (BitVec 32)) → FAssn} {mp : Map}

set_option maxHeartbeats 2000000 in
/-- **`Map.get`** returns the key's value, for every implementation that `getFn` reaches. -/
theorem Map_get_spec (hg : ∀ m, FnSpec (mapGetPre R m) (mapGetPost R m) (Table.callOr getTable getEnv mp.getFn))
    (k : BitVec 8) (m : BitVec 8 → Option (BitVec 32)) :
    CTriple (R mp.ptr m) (Map_get mp k) (fun r => ⟪r = m k⟫ ⋆ R mp.ptr m) := by
  fsym [FnSpec.mapGet hg]

set_option maxHeartbeats 2000000 in
/-- **`Map.put`** stores the value or fails for an absent key, for every implementation that
`putFn` reaches. -/
theorem Map_put_spec (hp : ∀ m, FnSpec (mapPutPre R m) (mapPutPost R m) (Table.callOr putTable putEnv mp.putFn))
    (k : BitVec 8) (v : BitVec 32) (m : BitVec 8 → Option (BitVec 32)) :
    CTriple (R mp.ptr m) (Map_put mp k v)
      (fun r => if r then R mp.ptr (FMap.put m k v) else ⟪m k = none⟫ ⋆ R mp.ptr m) := by
  fsym [FnSpec.mapPut hp]

/-- `Map.get` of a key whose value the client knows (`Map_get_spec` at that value). -/
theorem Map_get_eq (hg : ∀ m, FnSpec (mapGetPre R m) (mapGetPost R m) (Table.callOr getTable getEnv mp.getFn))
    (k : BitVec 8) (m : BitVec 8 → Option (BitVec 32)) {o : Option (BitVec 32)} (hk : m k = o) :
    CTriple (R mp.ptr m) (Map_get mp k) (fun r => ⟪r = o⟫ ⋆ R mp.ptr m) := by
  subst hk
  exact Map_get_spec hg k m

set_option maxHeartbeats 2000000 in
/-- `Map.put` of a present key succeeds (`FnSpec.mapPut_present`). -/
theorem Map_put_present (hp : ∀ m, FnSpec (mapPutPre R m) (mapPutPost R m) (Table.callOr putTable putEnv mp.putFn))
    (k : BitVec 8) (v : BitVec 32) (m : BitVec 8 → Option (BitVec 32)) (hk : m k ≠ none) :
    CTriple (R mp.ptr m) (Map_put mp k v) (fun r => ⟪r = true⟫ ⋆ R mp.ptr (FMap.put m k v)) := by
  fsym [FnSpec.mapPut_present hp mp.ptr k v m hk]

set_option maxHeartbeats 2000000 in
/-- **`swap` of two present keys** exchanges their values and returns `true`: neither `put` can
fail, as both keys are present (the second one also after the first `put`). -/
theorem swap_spec (hg : ∀ m, FnSpec (mapGetPre R m) (mapGetPost R m) (Table.callOr getTable getEnv mp.getFn))
    (hp : ∀ m, FnSpec (mapPutPre R m) (mapPutPost R m) (Table.callOr putTable putEnv mp.putFn))
    (m : BitVec 8 → Option (BitVec 32)) (a b : BitVec 8) (va vb : BitVec 32)
    (ha : m a = some va) (hb : m b = some vb) :
    CTriple (R mp.ptr m) (swap mp a b)
      (fun r => ⟪r = true⟫ ⋆ R mp.ptr (FMap.put (FMap.put m a vb) b va)) := by
  have hb' : FMap.put m a vb b ≠ none := FMap.put_ne_none a vb (by simp [hb])
  fsym [Map_get_eq hg a m ha, Map_get_eq hg b m hb,
    Map_put_present hp a vb m (by simp [ha]), Map_put_present hp b va (FMap.put m a vb) hb']

set_option maxHeartbeats 2000000 in
/-- **`swap` with the first key absent** returns `false` and changes nothing. -/
theorem swap_absent_left (hg : ∀ m, FnSpec (mapGetPre R m) (mapGetPost R m) (Table.callOr getTable getEnv mp.getFn))
    (m : BitVec 8 → Option (BitVec 32)) (a b : BitVec 8) (ha : m a = none) :
    CTriple (R mp.ptr m) (swap mp a b) (fun r => ⟪r = false⟫ ⋆ R mp.ptr m) := by
  fsym [Map_get_eq hg a m ha]

set_option maxHeartbeats 2000000 in
/-- **`swap` with the second key absent** returns `false` and changes nothing. -/
theorem swap_absent_right (hg : ∀ m, FnSpec (mapGetPre R m) (mapGetPost R m) (Table.callOr getTable getEnv mp.getFn))
    (m : BitVec 8 → Option (BitVec 32)) (a b : BitVec 8) (va : BitVec 32) (ha : m a = some va)
    (hb : m b = none) :
    CTriple (R mp.ptr m) (swap mp a b) (fun r => ⟪r = false⟫ ⋆ R mp.ptr m) := by
  fsym [Map_get_eq hg a m ha, Map_get_eq hg b m hb]

set_option maxHeartbeats 2000000 in
/-- **`bump` of a present key** stores its value plus one (wrapping) and returns `true`. -/
theorem bump_present (hg : ∀ m, FnSpec (mapGetPre R m) (mapGetPost R m) (Table.callOr getTable getEnv mp.getFn))
    (hp : ∀ m, FnSpec (mapPutPre R m) (mapPutPost R m) (Table.callOr putTable putEnv mp.putFn))
    (m : BitVec 8 → Option (BitVec 32)) (k : BitVec 8) (w : BitVec 32) (hk : m k = some w) :
    CTriple (R mp.ptr m) (bump mp k)
      (fun r => ⟪r = true⟫ ⋆ R mp.ptr (FMap.put m k (addWrap w 1))) := by
  fsym [Map_get_eq hg k m hk, Map_put_present hp k (addWrap w 1) m (by simp [hk])]

set_option maxHeartbeats 2000000 in
/-- **`bump` of an absent key** counts it as 0: it stores 1 and returns `true`, or fails for lack
of room and changes nothing. -/
theorem bump_absent (hg : ∀ m, FnSpec (mapGetPre R m) (mapGetPost R m) (Table.callOr getTable getEnv mp.getFn))
    (hp : ∀ m, FnSpec (mapPutPre R m) (mapPutPost R m) (Table.callOr putTable putEnv mp.putFn))
    (m : BitVec 8 → Option (BitVec 32)) (k : BitVec 8) (hk : m k = none) :
    CTriple (R mp.ptr m) (bump mp k)
      (fun r => if r then R mp.ptr (FMap.put m k (addWrap 0 1)) else ⟪m k = none⟫ ⋆ R mp.ptr m) := by
  fsym [Map_get_eq hg k m hk, Map_put_spec hp]

end Clients

end MapAdt
