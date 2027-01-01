import Air2Lean.SemStruct

/-!
# Model handles in certificates

A `std.Thread`, a `std.Io` and a `std.Io.Group` are handles of the model (`Value.handle`). The laws of their values
(`Typed`) and of their memory dictionaries (`Stored`) are those of any scalar, so that a struct, a tuple or an array
can hold one, and a load and a store move one.
-/

namespace Air2Lean.Sem

variable {f : Func} {n : Nat} {t : TyId}

theorem Typed.thread (h : f.types[t]? = some .thread) :
    Typed f (n + 1) t (fun tid => .handle (.thread tid)) Value.toThread :=
  .of_valOk (fun v => by simp only [valOkIn, h]) (fun _ => rfl) fun _ => valOk_thread

theorem Typed.io (h : f.types[t]? = some .io) :
    Typed f (n + 1) t (fun _ : Zig.Io => .handle .io) (fun _ => ⟨⟩) :=
  .of_valOk (fun v => by simp only [valOkIn, h]) (fun _ => rfl) fun _ => valOk_io

theorem valOk_ioGroup {v : Value} (h : valOk .ioGroup v = true) : v = .handle .ioGroup := by
  unfold valOk at h
  split at h <;> first | rfl | (simp_all; done)

theorem Typed.ioGroup (h : f.types[t]? = some .ioGroup) :
    Typed f (n + 1) t (fun _ : Zig.IoGroup => .handle .ioGroup) (fun _ => ⟨⟩) :=
  .of_valOk (fun v => by simp only [valOkIn, h]) (fun _ => rfl) fun _ => valOk_ioGroup

/-- A thread's handle has the size of a pointer. -/
theorem Stored.thread {w : Zig.PtrWidth} {e : Zig.Enc Zig.ThreadId} (h : f.types[t]? = some .thread)
    (hw : ptrWidth? f = some w) (he : Zig.threadEnc w = e) :
    Stored f (n + 1) t (fun tid => .handle (.thread tid)) e := by
  subst he
  exact .of_via (by simp only [encOf, h, hw, Option.map_some]; rfl) fun _ => rfl

theorem Stored.io (h : f.types[t]? = some .io) (hw : (f.dialect.ptrBytes == 8) = true) :
    Stored f (n + 1) t (fun _ : Zig.Io => .handle .io) (inferInstance : Zig.Enc Zig.Io) :=
  .of_via (by simp only [encOf, h, hw, ↓reduceIte]; rfl) fun _ => rfl

theorem Stored.ioGroup (h : f.types[t]? = some .ioGroup) (hw : (f.dialect.ptrBytes == 8) = true) :
    Stored f (n + 1) t (fun _ : Zig.IoGroup => .handle .ioGroup) (inferInstance : Zig.Enc Zig.IoGroup) :=
  .of_via (by simp only [encOf, h, hw, ↓reduceIte]; rfl) fun _ => rfl

theorem encFor_handle (hu : untaggedUnion f t = false) (hd : hasDicts f = true) (hk : handleTy f t = true) :
    Sem.encFor f t = encOf f.noBody (f.types.size + 1) t := by
  simp only [Sem.encFor, hu, hd, hk, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ite_self]

end Air2Lean.Sem
