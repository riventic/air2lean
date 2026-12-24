import ZigLean
/-! Regression of counterexample 1 of docs/architecture-audit/2026-12-08-libm-fold.md (fixed).

`same` is the translation of `same` in tests/roadmap/transcendental-probe/libm_fold.zig (Zig 0.17.1
patched export, `-OReleaseSafe -fno-error-tracing -target x86_64-linux -mcpu=baseline`, default
`ieee` mode), up to `end of the translation` as the translator writes it. For the operand
`0x3e2ecae1` the native -OReleaseSafe binary returns `false`: LLVM folds the second `@log` with the
compiler host's `(float)log((double)c)` (`0xbfe249a3`), the first calls `logf` (`0xbfe249a4`).

Before the fix both calls were one function of the operand, and `same_never_false` proved that the
model excludes the native result. Now each call picks its implementation by a word of the oracle. This
file must elaborate: the native result is a run of the model (`same_native`), so the old theorem is
false for every family with the two native results (`same_never_false_refuted`). -/

namespace LibmFold

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. The program reads arbitrary words: query `k` of a run answers `arbitrary[k]` (`Mem.arbitrary`). -/
def mem0 (σ : Zig.Placement) (arbitrary : Array (BitVec 64)) : Zig.Mem := { Zig.Mem.ofGlobals σ globals0 with arbitrary }

/-- What computes this profile's transcendental calls (premise MTH-02). -/
def libmImpl : Zig.LibmImpl := { key := "[\"0.17.1\",\"x86_64-linux.5.10...7.2-musl\",\"musl\",\"x86_64\",[\"64bit\",\"cmov\",\"cx8\",\"fxsr\",\"idivq_to_divl\",\"macrofusion\",\"mmx\",\"nopl\",\"slow_3ops_lea\",\"slow_incdec\",\"sse\",\"sse2\",\"vzeroupper\",\"x87\"],\"ReleaseSafe\",\"stage2_llvm\",false,\"static\"]", folds := true }

structure sameLocals where
  v : Zig.F32
  deriving Inhabited

inductive sameExit where
  | ret (v : Bool)

def same (p0 : Zig.F32) : Zig.MemM (Bool) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with v := (Zig.Float.ofBits (1043253985 : BitVec 32) : Zig.F32) })
    let i3 ← Zig.callM (Zig.Float.libmCall libmImpl .log p0)
    let i4 ← Zig.Float.toBits? i3
    let i5 ← pure ((← get).v)
    let i6 ← Zig.callM (Zig.Float.libmCall libmImpl .log i5)
    let i7 ← Zig.Float.toBits? i6
    let i8 ← pure (i4 == i7)
    pure (.ret i8)) : Zig.MM sameLocals sameExit).run' (default : sameLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] same

/-! end of the translation -/

end LibmFold

namespace Zig.LibmFold

open _root_.LibmFold

/-- The operand of the native run. -/
def operand : F32 := Float.ofBits 0x3e2ecae1#32

/-- The body of `same` over any call `log`. -/
def sameOf (log : F32 → MemM F32) (p0 : F32) : MemM Bool := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with v := operand })
    let i3 ← callM (log p0)
    let i4 ← Float.toBits? i3
    let i5 ← pure ((← get).v)
    let i6 ← callM (log i5)
    let i7 ← Float.toBits? i6
    let i8 ← pure (i4 == i7)
    pure (.ret i8)) : MM sameLocals sameExit).run' (default : sameLocals)
  match e with
  | .ret v => pure v

/-- `Float.libmCall libmImpl .log` over any family `f` in place of the opaque one. -/
def logOf (f : LibmBy → F32 → F32) (x : F32) : MemM F32 := do
  pure (f (libmImpl.pick (← arbitraryWord)) x)

theorem same_eq : same = sameOf (logOf fun s x => Float.libm libmImpl .log s x) := rfl

/-- The next two words pick the implementations of the two calls. -/
theorem sameOf_run (f : LibmBy → F32 → F32) (m : Mem) :
    (sameOf (logOf f) operand).run m = (do
      let a ← Float.toBits? (f (libmImpl.pick (m.arbitrary.getD m.arbitraryNext 0)) operand)
      let b ← Float.toBits? (f (libmImpl.pick (m.arbitrary.getD (m.arbitraryNext + 1) 0)) operand)
      pure (a == b, { m with arbitraryNext := m.arbitraryNext + 2 })) := by
  simp [sameOf, logOf, callM, arbitraryWord, StateT.run'_eq]

/-- **The native result is a run of the model**: `false`, whenever the linked routine and the compiler
give the recorded results. The first word picks the routine, the second the compiler. -/
theorem sameOf_native (f : LibmBy → F32 → F32)
    (hr : f (.linked 0) operand = Float.ofBits 0xbfe249a4#32)
    (hc : f (.compiler 0) operand = Float.ofBits 0xbfe249a3#32) :
    (sameOf (logOf f) operand).run (mem0 .fresh #[0, 1]) =
      pure (false, { mem0 .fresh #[0, 1] with arbitraryNext := 2 }) := by
  have ha : (Float.toBits? (Float.ofBits 0xbfe249a4#32 : F32) : Result _) = pure 0xbfe249a4#32 := by
    rw [Float.toBits?, show (Float.ofBits 0xbfe249a4#32 : F32).isNaN = false by decide +kernel]; rfl
  have hb : (Float.toBits? (Float.ofBits 0xbfe249a3#32 : F32) : Result _) = pure 0xbfe249a3#32 := by
    rw [Float.toBits?, show (Float.ofBits 0xbfe249a3#32 : F32).isNaN = false by decide +kernel]; rfl
  have h0 : libmImpl.pick ((mem0 .fresh #[0, 1]).arbitrary.getD 0 0) = .linked 0 := LibmImpl.pick_zero _
  have h1 : libmImpl.pick ((mem0 .fresh #[0, 1]).arbitrary.getD 1 0) = .compiler 0 := LibmImpl.pick_one rfl
  rw [sameOf_run]
  show (do
    let a ← Float.toBits? (f (libmImpl.pick ((mem0 .fresh #[0, 1]).arbitrary.getD 0 0)) operand)
    let b ← Float.toBits? (f (libmImpl.pick ((mem0 .fresh #[0, 1]).arbitrary.getD 1 0)) operand)
    pure (a == b, _)) = _
  rw [h0, h1, hr, hc, ha, hb]
  rfl

/-- The same for the translation itself. -/
theorem same_native (hr : Float.libm libmImpl .log (.linked 0) operand = Float.ofBits 0xbfe249a4#32)
    (hc : Float.libm libmImpl .log (.compiler 0) operand = Float.ofBits 0xbfe249a3#32) :
    (same operand).run (mem0 .fresh #[0, 1]) =
      pure (false, { mem0 .fresh #[0, 1] with arbitraryNext := 2 }) := by
  rw [same_eq]
  exact sameOf_native _ hr hc

/-- **The old theorem is false** for a family with the native results, so nothing proves it of the
opaque one without a fact that tells the opaque family from this one. -/
theorem same_never_false_refuted : ¬ ∀ (f : LibmBy → F32 → F32) (m m' : Mem),
    (sameOf (logOf f) operand).run m ≠ pure (false, m') :=
  fun h => h (fun
    | .linked _, _ => Float.ofBits 0xbfe249a4#32
    | .compiler _, _ => Float.ofBits 0xbfe249a3#32) _ _ (sameOf_native _ rfl rfl)

/-- A second use of one call: `bitcast`s of one result, compared. -/
def onceOf (log : F32 → MemM F32) (p0 : F32) : MemM Bool := do
  let i3 ← log p0
  let i4 ← Float.toBits? i3
  let i5 ← Float.toBits? i3
  pure (i4 == i5)

/-- **One call has one value at all its uses**, whatever the family and the oracle. -/
theorem once_never_false (f : LibmBy → F32 → F32) (x : F32) (m m' : Mem) :
    (onceOf (logOf f) x).run m ≠ pure (false, m') := by
  have h : (onceOf (logOf f) x).run m = (do
      let a ← Float.toBits? (f (libmImpl.pick (m.arbitrary.getD m.arbitraryNext 0)) x)
      let b ← Float.toBits? (f (libmImpl.pick (m.arbitrary.getD m.arbitraryNext 0)) x)
      pure (a == b, { m with arbitraryNext := m.arbitraryNext + 1 })) := by
    simp [onceOf, logOf, arbitraryWord]
  rw [h]
  generalize (Float.toBits? (f (libmImpl.pick (m.arbitrary.getD m.arbitraryNext 0)) x) : Result _) = r
  rcases r with _ | _ | b <;> intro e
  · cases e
  · cases e
  · have := congrArg Prod.fst (Except.ok.inj (Option.some.inj e))
    simp at this

end Zig.LibmFold
