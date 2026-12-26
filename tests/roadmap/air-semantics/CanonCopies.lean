import Air2Lean.CanonCertificate
import Air2Lean.Air.Normalize

/-!
The relation of `Raw.forwardReadOnlyCopies` (V02, `Copies.execFunc_forward_le`) and its boundaries,
each kernel-checked for every program in which `canon.f` charges no stack frame and every call
oracle (or one named oracle, where the boundary needs a call).

A read-only copy is `%a = alloc; store(%a, %y); %b = bitcast(%a)` to a const pointer, read by
`load(%b)`, or by a `load` through constant projections of `%b` (a field of a struct or tuple, a
slice's length). The rewrite drops the three and every such `load`, reads `%y` instead, and turns
each projection into the field or length of that value.

* `copy_le`, `loop_le`, `beside_le`, `field_le`, `parts_le`: instances of the theorem, `⊑`. Such a copy
  is no block (`Sem.copyAlloc`), so it moves no later block.
* `copy_not_eq`: `=` is false. An oracle that returns a value of another type than the call's makes
  the function before stuck at the copy's store; the function after has no store.
* `item_not_ub`: where the rewrite reads a part of a slice's item (`s[i].f`), its output is in none of the
  three relations (`=`, `⊑`, `≼`): it reads the whole item, so it fails at an undefined byte of another
  field, which the function before does not read. The rewrite stays trusted there.
* `location_not_ub`: the copy's *value* is forwarded, not the place it was read from. With a write
  to that place between the copy and its use, reading the place again is another function.
* `freed_not_ub`: the same with a call that frees the place: the copy still has its value, and
  reading the place again is illegal.
* `escaped_not_ub`: a copy whose address is written through does not hold `%y` any more.
* `early_not_ub`: only the loads of the copy itself go. A `load` through the copied pointer stays
  where it is: moved up to the copy, it passes a write.

`main` (`lean --run`) checks that the rewrite leaves each function alone that differs from its
pattern in one of these conditions, volatile and atomic reads included (`Sem` gives neither a
value, so a theorem says nothing about them), that the input and output above are its own, and that
the native binding (`CanonCertificate.copyBound`) holds of the pairs that the theorem relates and of
none of the others.
-/

namespace CanonCopies

open Air2Lean Air2Lean.Sem Lean.Order

-- `simp` evaluates the class of every `alloc` (`regAlloc`, `copyAlloc`) instruction by instruction.
set_option maxHeartbeats 1600000

/-- Type 3 is `*u8`, 6 is `**u8`, 7 is `*const *u8`, 8 is `*const u8`, 9 is `*const volatile *u8`,
10 is `S = struct { p: *u8 }`, 11 is `*S`, 12 is `*const S`, 13 is `R = struct { q: *u8, s: []u8 }`, 14 is
`*R`, 15 is `*const R`, 16 is `[]u8`, 17 is `*const []u8`, 18 is `*const u64`, 19 is
`T = struct { x: u8, y: u8 }`, 20 is `[]T` and 21 is `*T`. -/
def types : Array Ty := #[
  .void, .noreturn, .int false 8, .ptr "one" false 2, .int false 64, .bool, .ptr "one" false 3,
  .ptr "one" true 3, .ptr "one" true 2, .ptr "one" true 3, .struct "S" "auto" #[("p", 3)],
  .ptr "one" false 10, .ptr "one" true 10, .struct "R" "auto" #[("q", 3), ("s", 16)], .ptr "one" false 13,
  .ptr "one" true 13, .ptr "slice" false 2, .ptr "one" true 16, .ptr "one" true 4,
  .struct "T" "auto" #[("x", 2), ("y", 2)], .ptr "slice" false 19, .ptr "one" false 19]

def ptrLayout : Layout := { size := some 8, align := some 8, ptrAlign := some 1 }

def layouts : Array Layout := #[
  { size := some 0, align := some 1 }, {}, { size := some 1, align := some 1 }, ptrLayout,
  { size := some 8, align := some 8 }, { size := some 1, align := some 1 },
  { ptrLayout with ptrAlign := some 8 }, { ptrLayout with ptrAlign := some 8 }, ptrLayout,
  { ptrLayout with ptrAlign := some 8, isVolatile := true },
  { size := some 8, align := some 8, offsets := #[0] }, { ptrLayout with ptrAlign := some 8 },
  { ptrLayout with ptrAlign := some 8 }, { size := some 24, align := some 8, offsets := #[0, 8] },
  { ptrLayout with ptrAlign := some 8 }, { ptrLayout with ptrAlign := some 8 },
  { ptrLayout with size := some 16 }, { ptrLayout with ptrAlign := some 8 },
  { ptrLayout with ptrAlign := some 8 }, { size := some 2, align := some 1, offsets := #[0, 1] },
  { ptrLayout with size := some 16 }, ptrLayout]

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
  rcases ubM_memM.mp h m with h | h | h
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

/-- The pointers of a slice's fields are 8 bytes apart. -/
theorem ptrBytes : (Dialect.ofVersion .v0_16_0).ptrBytes = 8 := rfl

attribute [local air_sem] ptrBytes outcome execFunc fn types layouts ptrLayout Env.hold Copies.fwdFunc Copies.sel
  Copies.keepsAlloc Copies.fwdBody Copies.fwdInst Copies.fwdCases Copies.okBody Copies.okInst
  Copies.okCases Copies.step Copies.turn Copies.ren Copies.use Copies.fresh Copies.Role.src Copies.lookup_cons
  List.lookup_nil Renumber.renFlat Renumber.renVal Renumber.topVals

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

/-- The copies that the output lacks, as `CanonCertificate.copyBound` finds them. -/
def gone (id : InstId) : Bool := id == 1

/-- The rewrite's output refines its input: the theorem's instance. -/
theorem copy_le (prog : Prog) (o : Oracle) (args : List Value) :
    execFunc prog o copyBefore args ⊑ execFunc prog o copyAfter args := by
  have h : Copies.fwdFunc gone copyBefore = copyAfter := by
    simp [copyBefore, copyAfter, gone, air_sem]
    rfl
  exact h ▸ Copies.execFunc_forward_le gone prog o copyBefore
    (by rw [Copies.fwdOk, h]; simp [copyBefore, copyAfter, gone, air_sem]) args

theorem copy_before (prog : Prog) (o : Oracle) :
    outcome (execFunc prog o copyBefore ptrArgs) mem = some (.ok (.bool false)) := by
  cases ht : prog.entryTicked "canon.f" <;> cases hf : prog.framed "canon.f" <;>
    simp only [copyBefore, ptrArgs, argsOk, ht, hf, air_sem,
      decide_true, decide_false, Bool.not_true, Bool.not_false, Nat.zero_add, Nat.add_zero, beq_self_eq_true] <;>
    decide +kernel

theorem copy_after (prog : Prog) (o : Oracle) :
    outcome (execFunc prog o copyAfter ptrArgs) mem = some (.ok (.bool false)) := by
  cases ht : prog.entryTicked "canon.f" <;> cases hf : prog.framed "canon.f" <;>
    simp only [copyAfter, ptrArgs, argsOk, ht, hf, air_sem] <;>
    decide +kernel

/-- A copy of what `g` returns, read back. -/
def calledBefore : Func :=
  fn #[] 2 #[⟨0, 2, .call (.func "canon.g" false) #[]⟩, ⟨1, 3, .alloc⟩, ⟨2, 0, .store (.inst 1) (.inst 0)⟩,
    ⟨3, 8, .bitcast false (.inst 1)⟩, ⟨4, 2, .load (.inst 3)⟩, ⟨5, 1, .ret (.inst 4)⟩]

/-- The rewrite's output. -/
def calledAfter : Func :=
  fn #[] 2 #[⟨0, 2, .call (.func "canon.g" false) #[]⟩, ⟨5, 1, .ret (.inst 0)⟩]

/-- An oracle whose every call returns `void`, for a call of the type `u8` too. -/
def voids : Oracle := fun _ _ => pure .void

theorem g_not_panic : panicOf? "canon.g" = none := by rfl
theorem g_unbound : threadFn? "canon.g" .std = none := (rfl)

theorem called_before (prog : Prog) : outcome (execFunc prog voids calledBefore []) mem = none := by
  cases ht : prog.entryTicked "canon.f" <;> cases hf : prog.framed "canon.f" <;>
    simp only [calledBefore, voids, argsOk, ht, hf, g_not_panic, g_unbound, air_sem,
      decide_true, decide_false, Bool.not_true, Bool.not_false, Nat.zero_add, Nat.add_zero, beq_self_eq_true] <;>
    decide +kernel

theorem called_after (prog : Prog) :
    outcome (execFunc prog voids calledAfter []) mem = some (.ok .void) := by
  cases ht : prog.entryTicked "canon.f" <;> cases hf : prog.framed "canon.f" <;>
    simp only [calledAfter, voids, argsOk, ht, hf, g_not_panic, g_unbound, air_sem] <;>
    decide +kernel

/-- `=` is false: the function before is stuck at the copy's store. -/
theorem copy_not_eq (prog : Prog) :
    execFunc prog voids calledBefore [] ≠ execFunc prog voids calledAfter [] := fun h => by
  have := called_after prog
  rw [← h, called_before] at this
  cases this

/-- `copyBefore` with the pointer in a struct, whose field is read through the copy. -/
def fieldBefore : Func :=
  fn #[10] 5 #[⟨0, 10, .arg 0⟩, ⟨1, 11, .alloc⟩, ⟨2, 0, .store (.inst 1) (.inst 0)⟩,
    ⟨3, 12, .bitcast false (.inst 1)⟩, ⟨8, 7, .fieldPtr (.inst 3) 0⟩, ⟨4, 3, .load (.inst 8)⟩, ⟨5, 3, .alloc⟩,
    ⟨6, 5, .cmp .lt (.inst 5) (.inst 4)⟩, ⟨7, 1, .ret (.inst 6)⟩]

/-- The rewrite's output. -/
def fieldAfter : Func :=
  fn #[10] 5 #[⟨0, 10, .arg 0⟩, ⟨8, 3, .structFieldVal (.inst 0) 0⟩, ⟨5, 3, .alloc⟩,
    ⟨6, 5, .cmp .lt (.inst 5) (.inst 8)⟩, ⟨7, 1, .ret (.inst 6)⟩]

def structArgs : List Value := [.ofList [.ptr ⟨some 0, 0⟩]]

theorem field_le (prog : Prog) (o : Oracle) (args : List Value) :
    execFunc prog o fieldBefore args ⊑ execFunc prog o fieldAfter args := by
  have h : Copies.fwdFunc gone fieldBefore = fieldAfter := by
    simp [fieldBefore, fieldAfter, gone, air_sem]
    rfl
  exact h ▸ Copies.execFunc_forward_le gone prog o fieldBefore
    (by rw [Copies.fwdOk, h]; simp [fieldBefore, fieldAfter, gone, air_sem]) args

/-- `const p = &x; return p.s.len` for `x: struct { q: *u8, s: []u8 }`: a projection of a projection. -/
def partsBefore : Func :=
  fn #[13] 4 #[⟨0, 13, .arg 0⟩, ⟨1, 14, .alloc⟩, ⟨2, 0, .store (.inst 1) (.inst 0)⟩,
    ⟨3, 15, .bitcast false (.inst 1)⟩, ⟨4, 17, .fieldPtr (.inst 3) 1⟩, ⟨5, 18, .sliceFieldPtr true (.inst 4)⟩,
    ⟨6, 4, .load (.inst 5)⟩, ⟨7, 1, .ret (.inst 6)⟩]

def partsArgs : List Value := [.ofList [.ptr ⟨some 0, 0⟩, .slice ⟨⟨some 0, 0⟩, 1⟩]]

/-- The rewrite's output. -/
def partsAfter : Func :=
  fn #[13] 4 #[⟨0, 13, .arg 0⟩, ⟨4, 16, .structFieldVal (.inst 0) 1⟩, ⟨5, 4, .sliceLen (.inst 4)⟩,
    ⟨7, 1, .ret (.inst 5)⟩]

theorem parts_le (prog : Prog) (o : Oracle) (args : List Value) :
    execFunc prog o partsBefore args ⊑ execFunc prog o partsAfter args := by
  have h : Copies.fwdFunc gone partsBefore = partsAfter := by
    simp [partsBefore, partsAfter, gone, air_sem]
    rfl
  exact h ▸ Copies.execFunc_forward_le gone prog o partsBefore
    (by rw [Copies.fwdOk, h]; simp [partsBefore, partsAfter, gone, air_sem]) args

/-- `return s[0].x` for `s: []T`, `T = struct { x: u8, y: u8 }`: the pointer to the item, to its field, the
`load`. -/
def itemBefore : Func :=
  fn #[20] 2 #[⟨0, 20, .arg 0⟩, ⟨1, 21, .elemPtr (.inst 0) (.int 4 0)⟩, ⟨2, 3, .fieldPtr (.inst 1) 0⟩,
    ⟨3, 2, .load (.inst 2)⟩, ⟨4, 1, .ret (.inst 3)⟩]

/-- The rewrite's output: the whole item, then its field. -/
def itemAfter : Func :=
  fn #[20] 2 #[⟨0, 20, .arg 0⟩, ⟨1, 19, .sliceElemVal (.inst 0) (.int 4 0)⟩,
    ⟨2, 2, .structFieldVal (.inst 1) 0⟩, ⟨4, 1, .ret (.inst 2)⟩]

/-- One live item whose field `y` is undefined, and a slice of it. -/
def halfMem : Zig.Mem :=
  { blocks := #[{ bytes := #[.int 7, .undef], align := 1, kind := .heap, live := true, addr := 8192 }] }
def itemArgs : List Value := [.slice ⟨⟨some 0, 0⟩, 1⟩]

theorem item_before (prog : Prog) (o : Oracle) :
    outcome (execFunc prog o itemBefore itemArgs) halfMem = some (.ok (.int false 8 7)) := by
  cases ht : prog.entryTicked "canon.f" <;> cases hf : prog.framed "canon.f" <;>
    simp only [itemBefore, itemArgs, argsOk, ht, hf, air_sem] <;>
    decide +kernel

theorem item_after (prog : Prog) (o : Oracle) :
    outcome (execFunc prog o itemAfter itemArgs) halfMem = some (.error .unspecified) := by
  cases ht : prog.entryTicked "canon.f" <;> cases hf : prog.framed "canon.f" <;>
    simp only [itemAfter, itemArgs, argsOk, ht, hf, air_sem] <;>
    decide +kernel

/-- The rewrite's output is not related to its input where it reads a whole item for one field. -/
theorem item_not_ub (prog : Prog) (o : Oracle) :
    ¬ UbM (execFunc prog o itemBefore itemArgs) (execFunc prog o itemAfter itemArgs) :=
  not_ub (item_before prog o) (item_after prog o) (by simp)

/-- `while (true) { const y = x.*; const p = &y; x.* = y +% 1; if (p.* == 8) return x.*; }`: the copy
of an iteration holds that iteration's `y`. -/
def loopBefore : Func :=
  fn #[3] 2 #[⟨0, 3, .arg 0⟩, ⟨1, 1, .loop #[⟨2, 2, .load (.inst 0)⟩, ⟨3, 3, .alloc⟩,
    ⟨4, 0, .store (.inst 3) (.inst 2)⟩, ⟨5, 8, .bitcast false (.inst 3)⟩,
    ⟨6, 2, .arith .add .wrap (.inst 2) (.int 2 1)⟩, ⟨7, 0, .store (.inst 0) (.inst 6)⟩,
    ⟨8, 2, .load (.inst 5)⟩, ⟨9, 5, .cmp .eq (.inst 8) (.int 2 8)⟩,
    ⟨10, 1, .condBr (.inst 9) #[⟨11, 2, .load (.inst 0)⟩, ⟨12, 1, .ret (.inst 11)⟩]
      #[⟨13, 1, .«repeat» 1⟩]⟩]⟩]

/-- The rewrite's output. -/
def loopAfter : Func :=
  fn #[3] 2 #[⟨0, 3, .arg 0⟩, ⟨1, 1, .loop #[⟨2, 2, .load (.inst 0)⟩,
    ⟨6, 2, .arith .add .wrap (.inst 2) (.int 2 1)⟩, ⟨7, 0, .store (.inst 0) (.inst 6)⟩,
    ⟨9, 5, .cmp .eq (.inst 2) (.int 2 8)⟩,
    ⟨10, 1, .condBr (.inst 9) #[⟨11, 2, .load (.inst 0)⟩, ⟨12, 1, .ret (.inst 11)⟩]
      #[⟨13, 1, .«repeat» 1⟩]⟩]⟩]

theorem loop_le (prog : Prog) (o : Oracle) (args : List Value) :
    execFunc prog o loopBefore args ⊑ execFunc prog o loopAfter args := by
  have h : Copies.fwdFunc (· == 3) loopBefore = loopAfter := by
    simp [loopBefore, loopAfter, air_sem]
    rfl
  exact h ▸ Copies.execFunc_forward_le (· == 3) prog o loopBefore
    (by rw [Copies.fwdOk, h]; simp [loopBefore, loopAfter, air_sem]) args

/-- A copy beside a call with an aggregate constant and inline assembly that reads the loaded value:
neither names the copy. -/
def besideBefore : Func :=
  fn #[2] 2 #[⟨0, 2, .arg 0⟩, ⟨1, 3, .alloc⟩, ⟨2, 0, .store (.inst 1) (.inst 0)⟩,
    ⟨3, 8, .bitcast false (.inst 1)⟩, ⟨4, 2, .load (.inst 3)⟩,
    ⟨5, 0, .call (.func "canon.g" false) #[.agg 10 #[.ptrInt 3 4096]]⟩,
    ⟨6, 0, .asm "nop" true #[] #[] #[⟨"r", "", some (.inst 4)⟩]⟩, ⟨7, 1, .ret (.inst 4)⟩]

/-- The rewrite's output. -/
def besideAfter : Func :=
  fn #[2] 2 #[⟨0, 2, .arg 0⟩, ⟨5, 0, .call (.func "canon.g" false) #[.agg 10 #[.ptrInt 3 4096]]⟩,
    ⟨6, 0, .asm "nop" true #[] #[] #[⟨"r", "", some (.inst 0)⟩]⟩, ⟨7, 1, .ret (.inst 0)⟩]

theorem beside_le (prog : Prog) (o : Oracle) (args : List Value) :
    execFunc prog o besideBefore args ⊑ execFunc prog o besideAfter args := by
  have h : Copies.fwdFunc (· == 1) besideBefore = besideAfter := by
    simp [besideBefore, besideAfter, air_sem]
    rfl
  exact h ▸ Copies.execFunc_forward_le (· == 1) prog o besideBefore
    (by rw [Copies.fwdOk, h]; simp [besideBefore, besideAfter, air_sem]) args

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
    simp only [readBefore, write, ptrArgs, argsOk, ht, hf, air_sem,
      decide_true, decide_false, Bool.not_true, Bool.not_false, Nat.zero_add, Nat.add_zero, beq_self_eq_true] <;>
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
    simp only [readBefore, callG, ptrArgs, argsOk, ht, hf, g_not_panic, g_unbound, air_sem,
      decide_true, decide_false, Bool.not_true, Bool.not_false, Nat.zero_add, Nat.add_zero, beq_self_eq_true] <;>
    decide +kernel

theorem freed_forwarded (prog : Prog) :
    outcome (execFunc prog frees (readAfter callG) ptrArgs) mem = some (.ok (.int false 8 7)) := by
  cases ht : prog.entryTicked "canon.f" <;> cases hf : prog.framed "canon.f" <;>
    simp only [readAfter, callG, ptrArgs, argsOk, ht, hf, g_not_panic, g_unbound, air_sem] <;>
    decide +kernel

theorem freed_again (prog : Prog) :
    outcome (execFunc prog frees (readAgain callG) ptrArgs) mem = some (.error .illegal) := by
  cases ht : prog.entryTicked "canon.f" <;> cases hf : prog.framed "canon.f" <;>
    simp only [readAgain, callG, ptrArgs, argsOk, ht, hf, g_not_panic, g_unbound, air_sem] <;>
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
    simp only [throughBefore, write, ptrArgs, argsOk, ht, hf, air_sem,
      decide_true, decide_false, Bool.not_true, Bool.not_false, Nat.zero_add, Nat.add_zero, beq_self_eq_true] <;>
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

/-- `calledBefore` as raw AIR. -/
def rawCalled : RawFunc :=
  rawFn #[] 2 #[{ inst 0 "call" 2 with callee := some (.func "canon.g" false) }, inst 1 "alloc" 3,
    inst 2 "store" 0 #[.inst 1, .inst 0], inst 3 "bitcast" 8 #[.inst 1], inst 4 "load" 2 #[.inst 3],
    inst 5 "ret" 1 #[.inst 4]]

/-- `fieldBefore` as raw AIR. -/
def rawField : RawFunc :=
  rawFn #[10] 5 #[arg 10, inst 1 "alloc" 11, inst 2 "store" 0 #[.inst 1, .inst 0],
    inst 3 "bitcast" 12 #[.inst 1], { inst 8 "struct_field_ptr" 7 #[.inst 3] with index := some 0 },
    inst 4 "load" 3 #[.inst 8], inst 5 "alloc" 3, inst 6 "cmp_lt" 5 #[.inst 5, .inst 4],
    inst 7 "ret" 1 #[.inst 6]]

/-- `partsBefore` as raw AIR. -/
def rawParts : RawFunc :=
  rawFn #[13] 4 #[arg 13, inst 1 "alloc" 14, inst 2 "store" 0 #[.inst 1, .inst 0],
    inst 3 "bitcast" 15 #[.inst 1], { inst 4 "struct_field_ptr" 17 #[.inst 3] with index := some 1 },
    inst 5 "ptr_slice_len_ptr" 18 #[.inst 4], inst 6 "load" 4 #[.inst 5], inst 7 "ret" 1 #[.inst 6]]

/-- `itemBefore` as raw AIR, and the read of the whole item. -/
def rawItem : RawFunc :=
  rawFn #[20] 2 #[arg 20, inst 1 "slice_elem_ptr" 21 #[.inst 0, .int 4 0],
    { inst 2 "struct_field_ptr" 3 #[.inst 1] with index := some 0 }, inst 3 "load" 2 #[.inst 2],
    inst 4 "ret" 1 #[.inst 3]]
def rawWhole : RawFunc :=
  rawFn #[20] 19 #[arg 20, inst 1 "slice_elem_ptr" 21 #[.inst 0, .int 4 0], inst 2 "load" 19 #[.inst 1],
    inst 3 "ret" 1 #[.inst 2]]

/-- `loopBefore` as raw AIR. -/
def rawLoop : RawFunc :=
  rawFn #[3] 2 #[arg 3, { inst 1 "loop" 1 with body := #[inst 2 "load" 2 #[.inst 0], inst 3 "alloc" 3,
    inst 4 "store" 0 #[.inst 3, .inst 2], inst 5 "bitcast" 8 #[.inst 3],
    inst 6 "add_wrap" 2 #[.inst 2, .int 2 1], inst 7 "store" 0 #[.inst 0, .inst 6],
    inst 8 "load" 2 #[.inst 5], inst 9 "cmp_eq" 5 #[.inst 8, .int 2 8],
    { inst 10 "cond_br" 1 #[.inst 9] with
      thenBody := #[inst 11 "load" 2 #[.inst 0], inst 12 "ret" 1 #[.inst 11]],
      elseBody := #[{ inst 13 "repeat" 1 with target := some 1 }] }] }]

/-- Inline assembly that reads `v`. -/
def rawAsm (id : InstId) (v : Val) : RawInst :=
  { inst id "assembly" 0 with
    asm := some { source := "nop", isVolatile := true, clobbers := #[], outputs := #[],
                  inputs := #[⟨"r", "", some v⟩] } }

/-- `besideBefore` as raw AIR. -/
def rawBeside : RawFunc :=
  rawFn #[2] 2 #[arg 2, inst 1 "alloc" 3, inst 2 "store" 0 #[.inst 1, .inst 0],
    inst 3 "bitcast" 8 #[.inst 1], inst 4 "load" 2 #[.inst 3],
    { inst 5 "call" 0 #[.agg 10 #[.ptrInt 3 4096]] with callee := some (.func "canon.g" false) },
    rawAsm 6 (.inst 4), inst 7 "ret" 1 #[.inst 4]]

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
  let pairs := [("a compared copy", rawCopy, copyBefore, copyAfter, true),
    ("a copied call result", rawCalled, calledBefore, calledAfter, true),
    ("a copy in a loop", rawLoop, loopBefore, loopAfter, true),
    ("a copy beside constants and inline assembly", rawBeside, besideBefore, besideAfter, true),
    ("a field read through the copy", rawField, fieldBefore, fieldAfter, true),
    ("a slice's length in a field of the copy", rawParts, partsBefore, partsAfter, true),
    ("a field read through an item pointer", rawItem, itemBefore, itemAfter, false),
    ("a write between copy and read", rawRead rawWrite, readBefore write, readAfter write, true),
    ("a call between copy and read", rawRead rawCall, readBefore callG, readAfter callG, true),
    ("a read through the copied pointer", rawThrough, throughBefore, throughAfter, true)]
  for (label, raw, pre, post, bound) in pairs do
    let (pre', post') ← IO.ofExcept (decoded raw)
    expect s!"{label} is the kernel-checked instance" true
      (CanonCertificate.sameFunction pre pre' && CanonCertificate.sameFunction post post')
    expect s!"{label}: the binding" bound (CanonCertificate.copyBound pre' post')
    expect s!"{label}: the relation" bound (CanonCertificate.boundRel pre' post' == some .le)
  let (escaped, kept) ← IO.ofExcept (decoded rawEscaped)
  expect "an address written through is the kernel-checked instance" true
    (CanonCertificate.sameFunction escapedBefore escaped && CanonCertificate.sameFunction escapedBefore kept)
  -- The functions that the counterexamples relate to the same inputs, but that are not the output.
  for (label, pre, post) in [("the place read again", readBefore write, readAgain write),
      ("the freed place read again", readBefore callG, readAgain callG),
      ("the argument for a written copy", escapedBefore, escapedForwarded),
      ("a read moved up to the copy", throughBefore, throughEarly),
      ("another function's output", copyBefore, loopAfter),
      ("a copy with its cast kept", copyBefore, { copyBefore with body := copyBefore.body.eraseIdx! 4 })] do
    expect s!"{label}: no binding" false (CanonCertificate.copyBound pre post)
  -- `⊑` says nothing of a stuck run: each side has a value. The local `q` of the field pair is block 1 on
  -- both sides.
  for (label, f, args, want) in [
      ("the loop before reads its own iteration's copy", loopBefore, ptrArgs, Sem.Value.int false 8 9),
      ("the loop after reads its own iteration's copy", loopAfter, ptrArgs, .int false 8 9),
      ("the field pair before", fieldBefore, structArgs, .bool false),
      ("the field pair after", fieldAfter, structArgs, .bool false),
      ("the length pair before", partsBefore, partsArgs, .int false 64 1),
      ("the length pair after", partsAfter, partsArgs, .int false 64 1)] do
    expect s!"{label}: its value" true
      (match outcome (Sem.execFunc { funcs := #[] } voids f args) mem with | some (.ok v) => v == want | _ => false)
  let fires (label : String) (want : Bool) (raw : Raw.RawFunc) : IO Unit :=
    expect label want (Raw.forwardReadOnlyCopies raw != raw)
  fires "a plain copy forwarded" true (rawWith #[cast 7, read])
  fires "a copy whose field pointer is passed to a call kept" false
    { rawField with body := rawField.body.push { rawCall with id := 9, args := #[.inst 8] } }
  fires "an item read as a whole left to itemReads" false rawWhole
  expect "and changed there" true (Raw.itemReads rawWhole != rawWhole)
  fires "a volatile read kept" false (rawWith #[cast 9, read])
  fires "an atomic read kept" false
    (rawWith #[cast 7, { read "atomic_load" with order := some "seq_cst" }])
  fires "a cast to a mutable pointer kept" false (rawWith #[cast 6, read])
  fires "a cast to another pointee kept" false (rawWith #[cast 8, read])
  fires "a second store kept" false
    (rawWith #[cast 7, inst 8 "store" 0 #[.inst 1, .inst 0], read])
  fires "an address passed to a call kept" false
    (rawWith #[cast 7, read] #[{ rawCall with args := #[.inst 3] }])
  fires "an address passed to inline assembly kept" false (rawWith #[cast 7, read] #[rawAsm 8 (.inst 3)])
  fires "a compared address kept" false
    (rawWith #[cast 7, read] #[inst 8 "cmp_eq" 5 #[.inst 3, .inst 3]])
  fires "a stored address kept" false
    (rawWith #[cast 7, read] #[inst 8 "store" 0 #[.inst 0, .inst 3]])
