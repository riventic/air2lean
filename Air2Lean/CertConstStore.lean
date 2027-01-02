import Air2Lean.SemStruct

/-!
# Stores of constants by their bytes, in certificates

A constant with an `undefined` part or a NaN has no value whose encoding is what the generated code stores, so both
sides store its bytes: the interpreter those of `Sem.constBytes`, the generated code the encoding of the constant with
filler in the undefined parts, over which it writes the undefined bytes and bits and the bits of the NaNs
(`FCtx.constStore?`). A `@memset` to a NaN does the same per item (`FCtx.nanMemset?`). Both are closed terms. One rule
for every type, nesting, version and target: the kernel evaluates the two to the same array.
-/

namespace Air2Lean.Sem.Cert

/-- A store of the constant `v` of the type `t` by its bytes, which are `bs`. -/
theorem storeConst_bytes {f : Func} {v : Val} {t : TyId} {bs : Array Zig.Byte}
    (h : constBytes f.noBody (globalBlock f) true t v = some bs) (p : Zig.Ptr) (al : Nat) :
    storeConst f (some t) p al v = Zig.storeBytes p al bs := by
  rw [storeConst, Option.bind_some, h]

/-- A `@memset` writes the size and the bytes of its item, and reads nothing else of the dictionary. -/
theorem memset_congr {α β : Type} {D : Zig.Enc α} {E : Zig.Enc β} {x : α} {y : β} (hs : D.size = E.size)
    (hb : D.encode x = E.encode y) (al : Nat) (p : Zig.Ptr) (n : BitVec 64) :
    @Zig.memset α D al p n (some x) = @Zig.memset β E al p n (some y) := by
  unfold Zig.memset
  simp only [hs, hb]

/-- The dictionary of the items of the type `t` (`itemEnc?`), as one term: a step has opened the `@memset`, and a fact
gives each of its parts. -/
@[instance_reducible] def itemDict (f : Func) (t : TyId) : Zig.Enc Value := (itemEnc? f t).getD ⟨0, 1, fun _ => #[], fun _ => none⟩

/-- The bytes of the constant `v` of the type `t` (`constBytes`). -/
def itemBytes (f : Func) (t : TyId) (v : Val) : Array Zig.Byte := (constBytes f.noBody (globalBlock f) true t v).getD #[]

theorem itemEnc_dict {f : Func} {t : TyId} (h : (itemEnc? f t).isSome = true) : itemEnc? f t = some (itemDict f t) := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 h
  rw [itemDict, he, Option.getD_some]

theorem constBytes_item {f : Func} {t : TyId} {v : Val} (h : (constBytes f.noBody (globalBlock f) true t v).isSome = true) :
    constBytes f.noBody (globalBlock f) true t v = some (itemBytes f t v) := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 h
  rw [itemBytes, he, Option.getD_some]

/-- A `@memset` to a NaN constant (`Sem.nanItem?`: the dictionary `D` of its type, with the constant's bytes `bs`) is one to
a value `x` with these bytes in a dictionary `E` of the same size. -/
theorem memset_bytes {β : Type} {E : Zig.Enc β} {x : β} {D : Zig.Enc Value} {bs : Array Zig.Byte} (hs : D.size = E.size)
    (hb : bs = E.encode x) (p : Zig.Ptr) (n : BitVec 64) (al : Nat) :
    @Zig.memset Value { D with encode := fun _ => bs } al p n (some .void) = @Zig.memset β E al p n (some x) :=
  memset_congr (D := { D with encode := fun _ => bs }) hs hb al p n

end Air2Lean.Sem.Cert
