import Air2Lean.SemArray
import Air2Lean.SemVec
import Air2Lean.SemLaneCast

/-!
# Lanes of vectors in certificates

* `item_ofVec`: a lane by an index of the run (`array_elem_val`), which both sides check as the index of an array.
* `evalPure_vectorInit`: a vector made of its lanes (`aggregate_init`), as an array of its items.
* `Vec.lit`: a vector given lane by lane, as an operand of a lane-wise operation (`lanes_items`), read by an index
  (`item_items`) or cast to an array (`laneCast_items`).
* The rules of `Air2Lean/SemVec.lean` that are stated per kind of lane, for a float: the simp set of a certificate
  matches the constructor of a lane's value. The laws of the values and of memory (`Typed.vec`, `Stored.vec`) and the
  steps of the lane-wise operations (`laneStep_map`) hold for every kind.
-/

namespace Air2Lean.Sem

/-- The vector of the lanes `xs`. The simp set of a certificate keeps a vector given lane by lane in this form: `simp`
reduces `Vec.lanes` of a constructor, and the laws of the lane-wise operations match `v.lanes`. -/
def Vec.lit {α : Type} {n : Nat} (xs : List α) (h : xs.toArray.size = n) : Zig.Vec α n := ⟨⟨xs.toArray, h⟩⟩

/-- The aggregate of the values `vs`, the lanes of a vector of `n` lanes with the encoding `enc`. -/
def Value.vecOf {α : Type} (_n : Nat) (_enc : α → Value) (_dec : Value → α) (vs : List Value) : Value := .ofList vs

namespace Cert

open Zig (Vec)

variable {n : Nat} {c : TyId} (fmt : Zig.FloatFmt)

@[air_sem] theorem item_ofVec {α : Type} {enc : α → Value} (v : Vec α n) (k : BitVec 64) :
    (Value.ofVec enc v).item k = enc <$> Zig.vindex v.lanes k := item_ofArr v.lanes k

/-- `aggregate_init` of a vector: its operands. -/
theorem evalPure_vectorInit {f : Func} {t : TyId} {env : Env} {id : InstId} {elems : List Val} {α : Type} (n : Nat)
    (enc : α → Value) (dec : Value → α) (s : List Value) (hn : (initCount? f t == some elems.length) = true)
    (hs : (sentinelValue? f t).toList = s) :
    evalPure f env ⟨id, t, .aggregateInit ⟨elems⟩⟩ =
      (do pure (.vecOf n enc dec ((← elems.mapM (operand f env)) ++ s))) := evalPure_arrayInit n enc dec s hn hs

@[air_sem] theorem vecOf_eq {α : Type} {enc : α → Value} {dec : Value → α} {vs : List Value}
    (h : (vs.map fun w => enc (dec w)) = vs) (hn : (vs.map dec).toArray.size = n) :
    Value.vecOf n enc dec vs = Value.ofVec enc (⟨⟨(vs.map dec).toArray, hn⟩⟩ : Vec α n) := arrOf_eq h hn

@[air_sem] theorem mk_lit {α : Type} (xs : List α) (h : xs.toArray.size = n) :
    (⟨⟨xs.toArray, h⟩⟩ : Vec α n) = Vec.lit xs h := rfl

@[air_sem] theorem ofVec_lit {α : Type} (enc : α → Value) (xs : List α) (h : xs.toArray.size = n) :
    Value.ofVec enc (Vec.lit xs h) = .ofList (xs.map enc) := rfl

/-- The lanes of an aggregate of encodings (`ofVec_lit`) are those of the vector that they decode to. -/
theorem lanes_items {α : Type} {enc : α → Value} {dec : Value → α} {w : Value} (hc : w.hasCount n = true)
    (h : EncodesItems enc dec w) (hn : ((w.items?.getD []).map dec).toArray.size = n) :
    w.lanes n = pure ((Vec.lit ((w.items?.getD []).map dec) hn).lanes.toList.map enc) := by
  have e := ofVec_toVec hc h
  rw [toVec_items hn] at e
  conv => lhs; rw [← e]
  exact lanes_ofVec _ _

/-- A lane by an index of the run (`item_ofVec`). -/
theorem item_items {α : Type} {enc : α → Value} {dec : Value → α} {w : Value} (k : BitVec 64)
    (hc : w.hasCount n = true) (h : EncodesItems enc dec w) (hn : ((w.items?.getD []).map dec).toArray.size = n) :
    w.item k = enc <$> Zig.vindex (⟨((w.items?.getD []).map dec).toArray, hn⟩ : Vector α n) k := by
  have e := ofVec_toVec hc h
  rw [toVec_items hn] at e
  conv => lhs; rw [← e]
  exact item_ofVec _ k

/-- The array of the lanes (`laneCast_vec`). -/
theorem laneCast_items {f : Func} {s t : TyId} {α : Type} {enc : α → Value} {dec : Value → α}
    (hs : tyOf f s = .vector n c) (ht : tyOf f t = .array n c false) (hl : vecLane f c = true) {w : Value}
    (hc : w.hasCount n = true) (h : EncodesItems enc dec w) (hn : ((w.items?.getD []).map dec).toArray.size = n) :
    laneCast f s t w = pure (.ofArr enc (⟨((w.items?.getD []).map dec).toArray, hn⟩ : Vector α n)) := by
  have e := ofVec_toVec hc h
  rw [toVec_items hn] at e
  conv => lhs; rw [← e]
  exact laneCast_vec enc hs ht hl _

@[air_sem] theorem vindex_lit {α : Type} (xs : List α) (h : xs.toArray.size = n) (k : BitVec 64) :
    Zig.vindex (Vec.lit xs h).lanes k = Zig.vindex (⟨xs.toArray, h⟩ : Vector α n) k := rfl

@[air_sem] theorem get_lit {α : Type} [Inhabited α] (xs : List α) (h : xs.toArray.size = n) (k : Nat) :
    (Vec.lit xs h).lanes[k]! = (⟨xs.toArray, h⟩ : Vector α n)[k]! := rfl

@[air_sem] theorem ofArr_lit {α : Type} (enc : α → Value) (xs : List α) (h : xs.toArray.size = n) :
    Value.ofArr enc (Vec.lit xs h).lanes = Value.ofArr enc (⟨xs.toArray, h⟩ : Vector α n) := rfl

section
variable {t : Value}
@[air_sem] theorem lanes_itemsInt {s : Bool} {w : Nat} {x : BitVec w}
    (hc : (Value.aggCons (.int s w x) t).hasCount n = true)
    (h : EncodesItems (.int s w) (Value.toBV w) (.aggCons (.int s w x) t))
    (hn : (((Value.aggCons (.int s w x) t).items?.getD []).map (Value.toBV w)).toArray.size = n) :
    (Value.aggCons (.int s w x) t).lanes n =
      pure ((Vec.lit _ hn).lanes.toList.map (.int s w)) := lanes_items hc h hn
@[air_sem] theorem lanes_itemsBool {x : Bool} (hc : (Value.aggCons (.bool x) t).hasCount n = true)
    (h : EncodesItems .bool Value.toBool (.aggCons (.bool x) t))
    (hn : (((Value.aggCons (.bool x) t).items?.getD []).map Value.toBool).toArray.size = n) :
    (Value.aggCons (.bool x) t).lanes n = pure ((Vec.lit _ hn).lanes.toList.map .bool) := lanes_items hc h hn
@[air_sem] theorem lanes_itemsFloat {x : Zig.Float fmt} (hc : (Value.aggCons (.float fmt x) t).hasCount n = true)
    (h : EncodesItems (.float fmt) (Value.toFloat fmt) (.aggCons (.float fmt x) t))
    (hn : (((Value.aggCons (.float fmt x) t).items?.getD []).map (Value.toFloat fmt)).toArray.size = n) :
    (Value.aggCons (.float fmt x) t).lanes n = pure ((Vec.lit _ hn).lanes.toList.map (.float fmt)) :=
  lanes_items hc h hn
end

@[air_sem] theorem toVec_float (v : Vec (Zig.Float fmt) n) :
    (Value.ofVec (.float fmt) v).toVec n (Value.toFloat fmt) = v :=
  toVec_ofVec (fun x => toFloat_float fmt x) v

@[air_sem ↓] theorem valOk_vecFloat (v : Vec (Zig.Float fmt) n) :
    valOk (.vector n c) (Value.ofVec (.float fmt) v) = true := valOk_ofVec (fun _ => rfl) v

@[air_sem] theorem splat_float (x : Zig.Float fmt) :
    Value.ofList (List.replicate n (.float fmt x)) = Value.ofVec (.float fmt) (Vec.splat x : Vec _ n) := by
  simp [Value.ofVec, Vec.splat]

@[air_sem] theorem lane_float (v : Vec (Zig.Float fmt) n) (i : Nat) (hi : i < n) :
    (v.lanes.toList.map (Value.float fmt))[i]? = some (.float fmt v.lanes[i]!) := by simp [hi]

end Cert

end Air2Lean.Sem
