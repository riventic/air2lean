import Air2Lean.CanonCertificate
import Air2Lean.Air.Normalize

/-!
The boundaries of `Raw.forwardReadOnlyCopies` (V02): what no theorem about it can say, each
kernel-checked for every program in which `canon.f` charges no stack frame and every call oracle
(or one named oracle, where the boundary needs a call).

A read-only copy is `%a = alloc; store(%a, %y); %b = bitcast(%a)` to a const pointer, read by
`load(%b)`. The rewrite drops the three and every such `load`, and reads `%y` instead.

* `copy_not_ub`: on today's `Sem` the rewrite is in none of the three relations (`=`, `⊑`, `≼`).
  The cast makes the copy a memory block (`Sem.regAlloc`), so a later `alloc` is another block and
  gets another address of the placement (SEM-07), which a comparison shows. This is the obstruction
  of `PlacementCounterexample.lean` on the rewrite's own input and output.
* `location_not_ub`: the copy's *value* is forwarded, not the place it was read from. With a write
  to that place between the copy and its use, reading the place again is another function.
* `freed_not_ub`: the same with a call that frees the place: the copy still has its value, and
  reading the place again is illegal.
* `escaped_not_ub`: a copy whose address is written through does not hold `%y` any more.
* `early_not_ub`: only the loads of the copy itself go. A `load` through the copied pointer stays
  where it is: moved up to the copy, it passes a write.

`main` (`lean --run`) checks that the rewrite leaves each function alone that differs from its
pattern in one of these conditions, volatile and atomic reads included (`Sem` gives neither a
value, so a theorem says nothing about them), and that the input and output above are its own.
-/

namespace CanonCopies

open Air2Lean Air2Lean.Sem

/-- Type 3 is `*u8`, 6 is `**u8`, 7 is `*const *u8`, 8 is `*const u8`, 9 is `*const volatile *u8`. -/
def types : Array Ty := #[
  .void, .noreturn, .int false 8, .ptr "one" false 2, .int false 64, .bool, .ptr "one" false 3,
  .ptr "one" true 3, .ptr "one" true 2, .ptr "one" true 3]

def ptrLayout : Layout := { size := some 8, align := some 8, ptrAlign := some 1 }

def layouts : Array Layout := #[
  { size := some 0, align := some 1 }, {}, { size := some 1, align := some 1 }, ptrLayout,
  { size := some 8, align := some 8 }, { size := some 1, align := some 1 },
  { ptrLayout with ptrAlign := some 8 }, { ptrLayout with ptrAlign := some 8 }, ptrLayout,
  { ptrLayout with ptrAlign := some 8, isVolatile := true }]

/-- The raw functions' profile (`rawFn`); the decoder records its libm key in every function. -/
def profile : BuildProfile :=
  { name := "abi64-le-v1", schema := 12, zigVersion := ZigVersion.v0_16_0.toString }

def fn (params : Array TyId) (ret : TyId) (body : Array Inst) : Func :=
  { dialect := .ofVersion .v0_16_0, name := "canon.f", params, ret, body, types, layouts,
    globals := #[], libmKey := profile.libmKey }

/-- What `x` returns on the memory `m`: stuck (`none`), an error, or its value. -/
def outcome (x : Zig.MemM Value) (m : Zig.Mem) : Option (Except Zig.Error Value) :=
  match (x.run m).run with
  | none => none
  | some (.error e) => some (.error e)
  | some (.ok (v, _)) => some (.ok v)

theorem outcome_ub {x y : Zig.MemM Value} (h : UbM x y) (m : Zig.Mem) :
    outcome x m = none ∨ outcome x m = some (.error .illegal) ∨ outcome x m = outcome y m := by
  rcases h m with h | h | h
  · exact .inl (by simp only [outcome, h])
  · exact .inr (.inl (by simp only [outcome, h]))
  · exact .inr (.inr (by simp only [outcome, h]))

/-- A value and any other outcome are in none of the three relations: `≼` is the weakest. -/
theorem not_ub {x y : Zig.MemM Value} {m : Zig.Mem} {v : Value} {w : Except Zig.Error Value}
    (hx : outcome x m = some (.ok v)) (hy : outcome y m = some w) (h : w ≠ .ok v) : ¬ UbM x y := by
  intro hu
  rcases outcome_ub hu m with h' | h' | h' <;> rw [hx] at h'
  · cases h'
  · cases h'
  · rw [hy] at h'; cases h'; exact h rfl

attribute [local air_sem] outcome execFunc fn types layouts ptrLayout

/-- One live block of the byte 7 at 8192. The placement puts block 1 high and block 2 low. -/
def mem : Zig.Mem :=
  { blocks := #[{ bytes := #[.int 7], align := 1, kind := .heap, live := true, addr := 8192 }],
    place := { propose := fun b => if b = 1 then some 65536 else if b = 2 then some 16 else none } }

/-- A pointer to block 0. -/
def ptrArgs : List Value := [.ptr ⟨some 0, 0⟩]

/-- `const p = &x; … p.* …` for a pointer `x`, then a local `q` whose address is compared:
`&q < x`. The rewrite's input. -/
def copyBefore : Func :=
  fn #[3] 5 #[⟨0, 3, .arg 0⟩, ⟨1, 6, .alloc⟩, ⟨2, 0, .store (.inst 1) (.inst 0)⟩,
    ⟨3, 7, .bitcast false (.inst 1)⟩, ⟨4, 3, .load (.inst 3)⟩, ⟨5, 3, .alloc⟩,
    ⟨6, 5, .cmp .lt (.inst 5) (.inst 4)⟩, ⟨7, 1, .ret (.inst 6)⟩]

/-- Its output. -/
def copyAfter : Func :=
  fn #[3] 5 #[⟨0, 3, .arg 0⟩, ⟨5, 3, .alloc⟩, ⟨6, 5, .cmp .lt (.inst 5) (.inst 0)⟩,
    ⟨7, 1, .ret (.inst 6)⟩]

theorem copy_before (prog : Prog) (o : Oracle) :
    outcome (execFunc prog o copyBefore ptrArgs) mem = some (.ok (.bool true)) := by
  cases ht : prog.entryTicked "canon.f" <;> cases hf : prog.framed "canon.f" <;>
    simp only [copyBefore, ptrArgs, argsOk, ht, hf, air_sem] <;>
    decide +kernel

theorem copy_after (prog : Prog) (o : Oracle) :
    outcome (execFunc prog o copyAfter ptrArgs) mem = some (.ok (.bool false)) := by
  cases ht : prog.entryTicked "canon.f" <;> cases hf : prog.framed "canon.f" <;>
    simp only [copyAfter, ptrArgs, argsOk, ht, hf, air_sem] <;>
    decide +kernel

/-- The rewrite's output is not related to its input on today's `Sem`. -/
theorem copy_not_ub (prog : Prog) (o : Oracle) :
    ¬ UbM (execFunc prog o copyBefore ptrArgs) (execFunc prog o copyAfter ptrArgs) :=
  not_ub (copy_before prog o) (copy_after prog o) (by simp)

/-- A copy of `x.*`, then `between`, then a read of the copy. -/
def readBefore (between : Inst) : Func :=
  fn #[3] 2 #[⟨0, 3, .arg 0⟩, ⟨1, 2, .load (.inst 0)⟩, ⟨2, 3, .alloc⟩,
    ⟨3, 0, .store (.inst 2) (.inst 1)⟩, ⟨4, 8, .bitcast false (.inst 2)⟩, between,
    ⟨6, 2, .load (.inst 4)⟩, ⟨7, 1, .ret (.inst 6)⟩]

/-- The rewrite's output on `readBefore`. -/
def readAfter (between : Inst) : Func :=
  fn #[3] 2 #[⟨0, 3, .arg 0⟩, ⟨1, 2, .load (.inst 0)⟩, between, ⟨7, 1, .ret (.inst 1)⟩]

/-- Not its output: the place is read again. -/
def readAgain (between : Inst) : Func :=
  fn #[3] 2 #[⟨0, 3, .arg 0⟩, between, ⟨6, 2, .load (.inst 0)⟩, ⟨7, 1, .ret (.inst 6)⟩]

/-- `x.* = 9`. -/
def write : Inst := ⟨5, 0, .store (.inst 0) (.int 2 9)⟩

/-- A call of `g`, and an oracle whose every call frees block 0. -/
def callG : Inst := ⟨5, 0, .call (.func "canon.g" false) #[]⟩

def frees : Oracle := fun _ _ => do
  modify fun m => { m with blocks := m.blocks.modify 0 fun b => { b with live := false } }
  pure .void

theorem location_before (prog : Prog) (o : Oracle) :
    outcome (execFunc prog o (readBefore write) ptrArgs) mem = some (.ok (.int false 8 7)) := by
  cases ht : prog.entryTicked "canon.f" <;> cases hf : prog.framed "canon.f" <;>
    simp only [readBefore, write, ptrArgs, argsOk, ht, hf, air_sem] <;>
    decide +kernel

theorem location_forwarded (prog : Prog) (o : Oracle) :
    outcome (execFunc prog o (readAfter write) ptrArgs) mem = some (.ok (.int false 8 7)) := by
  cases ht : prog.entryTicked "canon.f" <;> cases hf : prog.framed "canon.f" <;>
    simp only [readAfter, write, ptrArgs, argsOk, ht, hf, air_sem] <;>
    decide +kernel

theorem location_again (prog : Prog) (o : Oracle) :
    outcome (execFunc prog o (readAgain write) ptrArgs) mem = some (.ok (.int false 8 9)) := by
  cases ht : prog.entryTicked "canon.f" <;> cases hf : prog.framed "canon.f" <;>
    simp only [readAgain, write, ptrArgs, argsOk, ht, hf, air_sem] <;>
    decide +kernel

theorem location_not_ub (prog : Prog) (o : Oracle) :
    ¬ UbM (execFunc prog o (readBefore write) ptrArgs) (execFunc prog o (readAgain write) ptrArgs) :=
  not_ub (location_before prog o) (location_again prog o) (by simp)

theorem freed_before (prog : Prog) :
    outcome (execFunc prog frees (readBefore callG) ptrArgs) mem = some (.ok (.int false 8 7)) := by
  cases ht : prog.entryTicked "canon.f" <;> cases hf : prog.framed "canon.f" <;>
    simp only [readBefore, callG, ptrArgs, argsOk, ht, hf, air_sem] <;>
    decide +kernel

theorem freed_forwarded (prog : Prog) :
    outcome (execFunc prog frees (readAfter callG) ptrArgs) mem = some (.ok (.int false 8 7)) := by
  cases ht : prog.entryTicked "canon.f" <;> cases hf : prog.framed "canon.f" <;>
    simp only [readAfter, callG, ptrArgs, argsOk, ht, hf, air_sem] <;>
    decide +kernel

theorem freed_again (prog : Prog) :
    outcome (execFunc prog frees (readAgain callG) ptrArgs) mem = some (.error .illegal) := by
  cases ht : prog.entryTicked "canon.f" <;> cases hf : prog.framed "canon.f" <;>
    simp only [readAgain, callG, ptrArgs, argsOk, ht, hf, air_sem] <;>
    decide +kernel

theorem freed_not_ub (prog : Prog) :
    ¬ UbM (execFunc prog frees (readBefore callG) ptrArgs)
      (execFunc prog frees (readAgain callG) ptrArgs) :=
  not_ub (freed_before prog) (freed_again prog) (by simp)

/-- A copy of the argument whose address is also cast to the type `t` and written through. -/
def escapedBefore : Func :=
  fn #[2] 2 #[⟨0, 2, .arg 0⟩, ⟨1, 3, .alloc⟩, ⟨2, 0, .store (.inst 1) (.inst 0)⟩,
    ⟨3, 3, .bitcast false (.inst 1)⟩, ⟨4, 8, .bitcast false (.inst 1)⟩,
    ⟨5, 0, .store (.inst 3) (.int 2 9)⟩, ⟨6, 2, .load (.inst 4)⟩, ⟨7, 1, .ret (.inst 6)⟩]

/-- Not the rewrite's output: the argument in place of the read. -/
def escapedForwarded : Func := fn #[2] 2 #[⟨0, 2, .arg 0⟩, ⟨7, 1, .ret (.inst 0)⟩]

def intArgs : List Value := [.int false 8 7]

theorem escaped_before (prog : Prog) (o : Oracle) :
    outcome (execFunc prog o escapedBefore intArgs) mem = some (.ok (.int false 8 9)) := by
  cases ht : prog.entryTicked "canon.f" <;> cases hf : prog.framed "canon.f" <;>
    simp only [escapedBefore, intArgs, argsOk, ht, hf, air_sem] <;>
    decide +kernel

theorem escaped_forwarded (prog : Prog) (o : Oracle) :
    outcome (execFunc prog o escapedForwarded intArgs) mem = some (.ok (.int false 8 7)) := by
  cases ht : prog.entryTicked "canon.f" <;> cases hf : prog.framed "canon.f" <;>
    simp only [escapedForwarded, intArgs, argsOk, ht, hf, air_sem] <;>
    decide +kernel

theorem escaped_not_ub (prog : Prog) (o : Oracle) :
    ¬ UbM (execFunc prog o escapedBefore intArgs) (execFunc prog o escapedForwarded intArgs) :=
  not_ub (escaped_before prog o) (escaped_forwarded prog o) (by simp)

/-- A copy of a pointer, a write through that pointer, then a read through the copy. -/
def throughBefore : Func :=
  fn #[3] 2 #[⟨0, 3, .arg 0⟩, ⟨1, 6, .alloc⟩, ⟨2, 0, .store (.inst 1) (.inst 0)⟩,
    ⟨3, 7, .bitcast false (.inst 1)⟩, ⟨4, 3, .load (.inst 3)⟩, write, ⟨6, 2, .load (.inst 4)⟩,
    ⟨7, 1, .ret (.inst 6)⟩]

/-- The rewrite's output: the read through the pointer stays after the write. -/
def throughAfter : Func :=
  fn #[3] 2 #[⟨0, 3, .arg 0⟩, write, ⟨6, 2, .load (.inst 0)⟩, ⟨7, 1, .ret (.inst 6)⟩]

/-- Not its output: the read moved up to the copy. -/
def throughEarly : Func :=
  fn #[3] 2 #[⟨0, 3, .arg 0⟩, ⟨6, 2, .load (.inst 0)⟩, write, ⟨7, 1, .ret (.inst 6)⟩]

theorem through_before (prog : Prog) (o : Oracle) :
    outcome (execFunc prog o throughBefore ptrArgs) mem = some (.ok (.int false 8 9)) := by
  cases ht : prog.entryTicked "canon.f" <;> cases hf : prog.framed "canon.f" <;>
    simp only [throughBefore, write, ptrArgs, argsOk, ht, hf, air_sem] <;>
    decide +kernel

theorem through_early (prog : Prog) (o : Oracle) :
    outcome (execFunc prog o throughEarly ptrArgs) mem = some (.ok (.int false 8 7)) := by
  cases ht : prog.entryTicked "canon.f" <;> cases hf : prog.framed "canon.f" <;>
    simp only [throughEarly, write, ptrArgs, argsOk, ht, hf, air_sem] <;>
    decide +kernel

theorem early_not_ub (prog : Prog) (o : Oracle) :
    ¬ UbM (execFunc prog o throughBefore ptrArgs) (execFunc prog o throughEarly ptrArgs) :=
  not_ub (through_before prog o) (through_early prog o) (by simp)

/-! ## The rewrite itself -/

open Air2Lean.Raw

def inst (id : InstId) (tag : String) (ty : TyId) (args : Array Val := #[]) : RawInst :=
  { id, tag, ty := some ty, args, body := #[], thenBody := #[], elseBody := #[], cases := #[],
    target := none, param := none, callee := none, index := none, name := none, line := none,
    order := none, rmwOp := none, successOrder := none, failureOrder := none, op := none,
    mask := #[], asm := none, unsupported := false }

def arg (ty : TyId) : RawInst := { inst 0 "arg" ty with param := some 0 }

def rawFn (params : Array TyId) (ret : TyId) (body : Array RawInst) : RawFunc :=
  { schema := 12, version? := some .v0_16_0, profile, name := "canon.f", params, ret, body, types,
    layouts, globals := #[] }

/-- `copyBefore` as raw AIR. -/
def rawCopy : RawFunc :=
  rawFn #[3] 5 #[arg 3, inst 1 "alloc" 6, inst 2 "store" 0 #[.inst 1, .inst 0],
    inst 3 "bitcast" 7 #[.inst 1], inst 4 "load" 3 #[.inst 3], inst 5 "alloc" 3,
    inst 6 "cmp_lt" 5 #[.inst 5, .inst 4], inst 7 "ret" 1 #[.inst 6]]

def rawWrite : RawInst := inst 5 "store" 0 #[.inst 0, .int 2 9]
def rawCall : RawInst := { inst 5 "call" 0 with callee := some (.func "canon.g" false) }

/-- `readBefore` as raw AIR. -/
def rawRead (between : RawInst) : RawFunc :=
  rawFn #[3] 2 #[arg 3, inst 1 "load" 2 #[.inst 0], inst 2 "alloc" 3,
    inst 3 "store" 0 #[.inst 2, .inst 1], inst 4 "bitcast" 8 #[.inst 2], between,
    inst 6 "load" 2 #[.inst 4], inst 7 "ret" 1 #[.inst 6]]

/-- `throughBefore` as raw AIR. -/
def rawThrough : RawFunc :=
  rawFn #[3] 2 #[arg 3, inst 1 "alloc" 6, inst 2 "store" 0 #[.inst 1, .inst 0],
    inst 3 "bitcast" 7 #[.inst 1], inst 4 "load" 3 #[.inst 3], rawWrite,
    inst 6 "load" 2 #[.inst 4], inst 7 "ret" 1 #[.inst 6]]

/-- `escapedBefore` as raw AIR. -/
def rawEscaped : RawFunc :=
  rawFn #[2] 2 #[arg 2, inst 1 "alloc" 3, inst 2 "store" 0 #[.inst 1, .inst 0],
    inst 3 "bitcast" 3 #[.inst 1], inst 4 "bitcast" 8 #[.inst 1],
    inst 5 "store" 0 #[.inst 3, .int 2 9], inst 6 "load" 2 #[.inst 4], inst 7 "ret" 1 #[.inst 6]]

def decoded (raw : RawFunc) : Except String (Func × Func) := do
  pure (← normalizeCanonical raw, ← normalizeCanonical (Raw.forwardReadOnlyCopies raw))

/-- `rawCopy` with the instructions `is` after the store and `extra` before the return. -/
def rawWith (is : Array RawInst) (extra : Array RawInst := #[]) : RawFunc :=
  rawFn #[3] 3 (#[arg 3, inst 1 "alloc" 6, inst 2 "store" 0 #[.inst 1, .inst 0]] ++ is ++ extra ++
    #[inst 7 "ret" 1 #[.inst 4]])

def cast (ty : TyId) (id : InstId := 3) : RawInst := inst id "bitcast" ty #[.inst 1]
def read (tag : String := "load") : RawInst := inst 4 tag 3 #[.inst 3]

end CanonCopies

open Air2Lean CanonCopies

def main : IO Unit := do
  let expect (label : String) (want got : Bool) : IO Unit :=
    if want == got then IO.println s!"native-copy-forwarding: {label}"
    else throw (IO.userError s!"native copy forwarding: {label}: expected {want}")
  for (label, raw, pre, post) in [("a compared copy", rawCopy, copyBefore, copyAfter),
      ("a write between copy and read", rawRead rawWrite, readBefore write, readAfter write),
      ("a call between copy and read", rawRead rawCall, readBefore callG, readAfter callG),
      ("a read through the copied pointer", rawThrough, throughBefore, throughAfter),
      ("an address written through", rawEscaped, escapedBefore, escapedBefore)] do
    let (pre', post') ← IO.ofExcept (decoded raw)
    expect s!"{label} is the kernel-checked instance" true
      (CanonCertificate.sameFunction pre pre' && CanonCertificate.sameFunction post post')
  let fires (label : String) (want : Bool) (raw : Raw.RawFunc) : IO Unit :=
    expect label want (Raw.forwardReadOnlyCopies raw != raw)
  fires "a plain copy forwarded" true (rawWith #[cast 7, read])
  fires "a volatile read kept" false (rawWith #[cast 9, read])
  fires "an atomic read kept" false
    (rawWith #[cast 7, { read "atomic_load" with order := some "seq_cst" }])
  fires "a cast to a mutable pointer kept" false (rawWith #[cast 6, read])
  fires "a cast to another pointee kept" false (rawWith #[cast 8, read])
  fires "a second store kept" false
    (rawWith #[cast 7, inst 8 "store" 0 #[.inst 1, .inst 0], read])
  fires "an address passed to a call kept" false
    (rawWith #[cast 7, read] #[{ rawCall with args := #[.inst 3] }])
  fires "a compared address kept" false
    (rawWith #[cast 7, read] #[inst 8 "cmp_eq" 5 #[.inst 3, .inst 3]])
  fires "a stored address kept" false
    (rawWith #[cast 7, read] #[inst 8 "store" 0 #[.inst 0, .inst 3]])
