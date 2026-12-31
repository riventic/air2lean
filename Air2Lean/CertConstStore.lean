import Air2Lean.Sem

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

/-- The item of a `@memset` to a NaN constant with the bytes `bs`. -/
theorem nanItem_float {f : Func} {t t' : TyId} {bits : Nat} {e : Zig.Enc Value} {bs : Array Zig.Byte}
    (hn : nanIn f.noBody (.float t' bits) = true) (he : itemEnc? f t = some e)
    (hb : constBytes f.noBody (globalBlock f) true t (.float t' bits) = some bs) :
    nanItem? f t (.float t' bits) = some { e with encode := fun _ => bs } := by
  rw [nanItem?, ite_eq_left hn, he, hb]

theorem memsetOp_item {β : Type} {E : Zig.Enc β} {x : β} {f : Func} {t : TyId} {v : Val} {D : Zig.Enc Value}
    (hi : nanItem? f t v = some D) (hs : D.size = E.size) (hb : D.encode .void = E.encode x)
    (env : Env) (p : Zig.Ptr) (n : BitVec 64) (al : Nat) :
    memsetOp f env t p n al v = @Zig.memset β E al p n (some x) := by
  rw [memsetOp, hi]
  exact memset_congr hs hb al p n

/-- `Sem.memsetOp`, which a step does not open. -/
def memsetElse : Func → Env → TyId → Zig.Ptr → BitVec 64 → Nat → Val → Zig.MemM Unit := memsetOp

/-- A `@memset` to a NaN constant is one to a value `x` with the constant's bytes in a dictionary `E` of the same size.
A step opens `memsetOp` before it knows the item type `u`, so the rule is for every `u`. -/
theorem memsetOp_bytes {β : Type} {E : Zig.Enc β} {x : β} {f : Func} {t t' : TyId} {bits : Nat}
    (hn : nanIn f.noBody (.float t' bits) = true) (hs : (itemEnc? f t).map (·.size) = some E.size)
    (hb : constBytes f.noBody (globalBlock f) true t (.float t' bits) = some (E.encode x))
    (env : Env) (u : TyId) (p : Zig.Ptr) (n : BitVec 64) (al : Nat) :
    memsetOp f env u p n al (.float t' bits) =
      if u = t then @Zig.memset β E al p n (some x) else memsetElse f env u p n al (.float t' bits) := by
  split
  · next h =>
    subst h
    obtain ⟨e, he, hs⟩ := Option.map_eq_some_iff.1 hs
    exact memsetOp_item (nanItem_float hn he hb) hs rfl env p n al
  · rfl

end Air2Lean.Sem.Cert
