import ZigLean.Sep.Full.Dispatch

/-!
# A finite map behind an interface: one contract for every implementation (P04)

A map interface is a context pointer and two functions that the caller supplies (a callback pair
or vtable entries, `docs/interfaces.md`): `get (self, k)` returns the value of the key `k` or
`none`, and `put (self, k, v)` stores `v` at `k` and returns `true`, or returns `false` and
changes nothing. Its contract is stated here once, for every key type `K`, value type `V` and
implementation, in the one contract form of an interface function (`FnSpec`, `Dispatch.lean`):

* `R : Ptr → (K → Option V) → FAssn` is the implementation's **representation predicate**: the
  map at `self` holds the abstract map `m`. It is a parameter of the contract, so a client that
  is proved from the contract sees it only as an opaque assertion, and its proof holds for every
  implementation and every representation.
* `get`: `∀ m, FnSpec (mapGetPre R m) (mapGetPost R m) get`: the result is `m k`, the map
  unchanged.
* `put`: `∀ m, FnSpec (mapPutPre R m) (mapPutPost R m) put`: on `true` the map is
  `FMap.put m k v`; on
  `false` it is `m`, and `k` has no value. So a `put` may fail for lack of room, but never for a
  key that is present (the property a client needs to overwrite a value it has read).

A client calls the two functions through the program's dispatch, `Table.callOr t e f` (the
program's implementations `t`, the environment `e`, premise EXT-05) and assumes the contract of
the function that the call runs; an implementation of the program meets it by its translated
code, whatever the environment (`Table.contract_of_sel`). The steps `FnSpec.mapGet` and
`FnSpec.mapPut` are the two calls as `fsym` reads them (`fsym [FnSpec.mapGet hg, FnSpec.mapPut
hp]`). The instances are in `tests/roadmap/map-adt`.
-/

namespace Zig
namespace Full

/-- The abstract map `m` with the value `v` at the key `k`. -/
def FMap.put {K V : Type} [DecidableEq K] (m : K → Option V) (k : K) (v : V) : K → Option V :=
  fun j => if j = k then some v else m j

@[simp] theorem FMap.put_same {K V : Type} [DecidableEq K] (m : K → Option V) (k : K) (v : V) :
    FMap.put m k v k = some v := by
  simp [FMap.put]

@[simp] theorem FMap.put_other {K V : Type} [DecidableEq K] (m : K → Option V) {k j : K} (v : V)
    (h : j ≠ k) : FMap.put m k v j = m j := by
  simp [FMap.put, h]

/-- A put keeps every key present. -/
theorem FMap.put_ne_none {K V : Type} [DecidableEq K] {m : K → Option V} {j : K} (k : K) (v : V)
    (h : m j ≠ none) : FMap.put m k v j ≠ none := by
  unfold FMap.put
  split <;> simp_all

section MapIface

variable {Tgt K V : Type} [DecidableEq K]

/-- The precondition of `get` at the arguments `(self, k)`: the map at `self` holds `m`. -/
def mapGetPre (R : Ptr → (K → Option V) → FAssn) (m : K → Option V) (a : Ptr × K) : FAssn :=
  R a.1 m

/-- The postcondition of `get`: the value of `k` in `m`, and the map unchanged. -/
def mapGetPost (R : Ptr → (K → Option V) → FAssn) (m : K → Option V) (a : Ptr × K)
    (r : Option V) : FAssn :=
  ⟪r = m a.2⟫ ⋆ R a.1 m

/-- The precondition of `put` at the arguments `(self, k, v)`: the map at `self` holds `m`. -/
def mapPutPre (R : Ptr → (K → Option V) → FAssn) (m : K → Option V) (a : Ptr × K × V) : FAssn :=
  R a.1 m

/-- The postcondition of `put`: on `true` the map holds `m` with `v` at `k`; on `false` it holds
`m`, in which `k` has no value. -/
def mapPutPost (R : Ptr → (K → Option V) → FAssn) (m : K → Option V) (a : Ptr × K × V)
    (r : Bool) : FAssn :=
  if r then R a.1 (FMap.put m a.2.1 a.2.2) else ⟪m a.2.1 = none⟫ ⋆ R a.1 m

omit [DecidableEq K] in
/-- The `get` step of the map contract (an `fsym` rule: `fsym [FnSpec.mapGet h]`). -/
theorem FnSpec.mapGet {R : Ptr → (K → Option V) → FAssn} {g : Ptr × K → ConcM Tgt (Option V)}
    (h : ∀ m, FnSpec (mapGetPre R m) (mapGetPost R m) g) (self : Ptr) (k : K)
    (m : K → Option V) :
    CTriple (R self m) (g (self, k)) (fun r => ⟪r = m k⟫ ⋆ R self m) :=
  (h m).call (self, k)

/-- The `put` step of the map contract (an `fsym` rule: `fsym [FnSpec.mapPut h]`). -/
theorem FnSpec.mapPut {R : Ptr → (K → Option V) → FAssn} {p : Ptr × K × V → ConcM Tgt Bool}
    (h : ∀ m, FnSpec (mapPutPre R m) (mapPutPost R m) p) (self : Ptr) (k : K) (v : V)
    (m : K → Option V) :
    CTriple (R self m) (p (self, k, v))
      (fun r => if r then R self (FMap.put m k v) else ⟪m k = none⟫ ⋆ R self m) :=
  (h m).call (self, k, v)

/-- **A `put` of a present key succeeds**: the contract's `false` case needs the key absent. -/
theorem FnSpec.mapPut_present {R : Ptr → (K → Option V) → FAssn}
    {p : Ptr × K × V → ConcM Tgt Bool} (h : ∀ m, FnSpec (mapPutPre R m) (mapPutPost R m) p)
    (self : Ptr) (k : K) (v : V) (m : K → Option V) (hk : m k ≠ none) :
    CTriple (R self m) (p (self, k, v)) (fun r => ⟪r = true⟫ ⋆ R self (FMap.put m k v)) :=
  (FnSpec.mapPut h self k v m).post fun r s hs => by
    cases r
    · simp only [Bool.false_eq_true, ↓reduceIte] at hs
      exact absurd (sep_lift.mp hs).1 hk
    · simp only [↓reduceIte] at hs
      exact sep_lift.mpr ⟨rfl, hs⟩

end MapIface

end Full
end Zig
