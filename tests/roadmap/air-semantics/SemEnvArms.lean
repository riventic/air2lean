import Air2Lean.Census
import Air2Lean.SemTree

/-!
The interpreter's steps on the environment of a program (`ProgramEnv`: `Air2Lean/ProgramEnv.lean`, `Air2Lean/Sem.lean`
§Steps on the program's device, and the rows of the OS model that read `ProgramEnv.os`) on concrete inputs, as
SemArms.lean has them for the other arms (V01).

Each check runs `Sem.execFunc` on a hand-built function of a program with a declared device or an OS environment, and
compares the value and the whole trace of device events with a literal. A function with a meaning must be inside the
interpreter's coverage (`Census.semReasons` gives no reason), and one that is stuck must be outside.
tests/roadmap/volatile-effects/Interp.lean compares the same steps with the generated code on exports of the compiler.

`lean --run` prints one line per check and fails when any check failed. `env_mutations.py` requires each designated
mutant to fail the checks that it names.
-/

namespace SemEnvArms

open Air2Lean Air2Lean.Sem

inductive Outcome where
  | val (v : Value) (events : List Zig.DevEvent)
  | err (e : Zig.Error)
  | stuck
  deriving DecidableEq

/-! ## The device

Its answer to event `k` (from 0) on the address `a` is `100 k + a % 256`, and to a block `100 k + 7` plus its inputs. -/

def uart : DeviceContract where
  device := "uart"
  registers := #[
    { name := "status", address := 0x1000, bits := 32, access := .read },
    { name := "data", address := 0x1004, bits := 32, access := .write },
    { name := "bank0", address := 0x1008, bits := 32, access := .readWrite },
    { name := "bank1", address := 0x100C, bits := 32, access := .readWrite },
    { name := "byte", address := 0x1010, bits := 8, access := .readWrite }]
  asms := #[
    { template := "ticks", constraints := ["={rax}"], clobbers := ["cc"] },
    { template := "poke", constraints := ["{rdi}", "{rsi}"], clobbers := [] },
    { template := "ask", constraints := ["={rax}", "{rdi}"], clobbers := [] },
    { template := "wipe", constraints := ["={rax}"], clobbers := ["memory"] }]

def start : Zig.Mem :=
  { dev := {
      oracle := fun tr a bits => some (.ofNat bits (100 * tr.length + a % 256))
      asmOracle := fun tr _ ins bits => some (.ofNat bits (100 * tr.length + 7 + ins.sum)) } }

def outcome (x : Zig.MemM Value) : Outcome :=
  match (x.run start).run with
  | some (.ok (v, m)) => .val v m.dev.trace
  | some (.error e) => .err e
  | none => .stuck

/-! ## Types -/

def tVoid : TyId := 0
def tNoret : TyId := 1
def tU8 : TyId := 2
def tU32 : TyId := 3
def tU64 : TyId := 4
def tI32 : TyId := 5
def tBool : TyId := 6
/-- `extern struct { status: u32, data: u32, bank: [2]u32 }`, and `[2]u32`. -/
def tBank : TyId := 7
def tRegs : TyId := 8
/-- `*volatile u32`, `*volatile u8`, `[*]volatile u32`, `*volatile Regs`, `*volatile [2]u32`, `*volatile bool`, and
`*u32`. -/
def tV32 : TyId := 9
def tV8 : TyId := 10
def tVMany : TyId := 11
def tVRegs : TyId := 12
def tVBank : TyId := 13
def tVBool : TyId := 14
def tP32 : TyId := 15
/-- `[16]u64` (`cpu_set_t`), its pointer, `*u64`, and `u24`. -/
def tSet : TyId := 16
def tPSet : TyId := 17
def tP64 : TyId := 18
def tU24 : TyId := 19
def tV24 : TyId := 20

def types : Array Ty := #[
  .void, .noreturn, .int false 8, .int false 32, .int false 64, .int true 32, .bool,
  .array 2 tU32 false, .struct "Regs" "extern" #[("status", tU32), ("data", tU32), ("bank", tBank)],
  .ptr "one" false tU32, .ptr "one" false tU8, .ptr "many" false tU32, .ptr "one" false tRegs, .ptr "one" false tBank,
  .ptr "one" false tBool, .ptr "one" false tU32,
  .array 16 tU64 false, .ptr "one" false tSet, .ptr "one" false tU64, .int false 24, .ptr "one" false tU24]

def size (n align : Nat) : Layout := { size := some n, align := some align }
def ptr (align : Nat) (isVolatile : Bool := false) : Layout :=
  { size := some 8, align := some 8, ptrAlign := some align, isVolatile }

def layouts : Array Layout := #[
  size 0 1, {}, size 1 1, size 4 4, size 8 8, size 4 4, size 1 1,
  size 8 4, { size := some 16, align := some 4, offsets := #[0, 4, 8] },
  ptr 4 true, ptr 1 true, ptr 4 true, ptr 4 true, ptr 4 true, ptr 1 true, ptr 4,
  size 128 8, ptr 8, ptr 8, size 4 4, ptr 4 true]

def fn (params : Array TyId) (ret : TyId) (body : Array Inst) : Func :=
  { dialect := { Dialect.ofVersion .v0_17_1 with backend := Target.llvmBackend }, name := "env.f", params, ret, types
    layouts, globals := #[], targetOs := "linux"
    body := (params.mapIdx fun k t => (⟨k, t, .arg k⟩ : Inst)) ++ body }

def ret (id : InstId) (v : Val) : Inst := ⟨id, tNoret, .ret v⟩
def load (id : InstId) (t : TyId) (p : InstId) : Inst := ⟨id, t, .load (.inst p)⟩
def store (id p : InstId) (v : Val) : Inst := ⟨id, tVoid, .store (.inst p) v⟩
def idx (n : Int) : Val := .int tU64 n

/-! ## Values -/

def u8 (n : Nat) : Value := .int false 8 (.ofNat 8 n)
def u32 (n : Nat) : Value := .int false 32 (.ofNat 32 n)
def u64 (n : Nat) : Value := .int false 64 (.ofNat 64 n)
/-- A device address. -/
def at' (a : Int) : Value := .ptr ⟨none, a⟩

structure Check where
  name : String
  f : Func
  args : List Value
  want : Outcome
  env : ProgramEnv := { device := some uart }

def good (name : String) (f : Func) (args : List Value) (v : Value) (events : List Zig.DevEvent) : Check :=
  { name, f, args, want := .val v events }
def bad (name : String) (f : Func) (args : List Value) (e : Zig.Error := .unspecified) : Check :=
  { name, f, args, want := .err e }
def stuckOn (name : String) (f : Func) (args : List Value) (env : ProgramEnv := { device := some uart }) : Check :=
  { name, f, args, want := .stuck, env }

/-! ## Accesses -/

/-- `f(p) = p.*`. -/
def read (p : TyId := tV32) (t : TyId := tU32) : Func := fn #[p] t #[load 1 t 0, ret 2 (.inst 1)]
/-- `f(p, x) { p.* = x; }`. -/
def write (p : TyId := tV32) (t : TyId := tU32) : Func := fn #[p, t] tVoid #[store 2 0 (.inst 1), ret 3 .void]
/-- `f(p, i) = p[i]`. -/
def item (p : TyId := tVMany) : Func := fn #[p, tU64] tU32 #[⟨2, tU32, .ptrElemVal (.inst 0) (.inst 1)⟩, ret 3 (.inst 2)]
/-- `f(p, i) = p + i`, or `p - i`. -/
def add (sub : Bool) (r : TyId := tVMany) : Func :=
  fn #[tVMany, tU64] r #[⟨2, r, .ptrAdd sub (.inst 0) (.inst 1)⟩, ret 3 (.inst 2)]
/-- `f(p, i) = &p[i]`. -/
def elem (p : TyId := tVMany) (r : TyId := tV32) : Func :=
  fn #[p, tU64] r #[⟨2, r, .elemPtr (.inst 0) (.inst 1)⟩, ret 3 (.inst 2)]
/-- `f(p) = &p.field`. -/
def field (k : Nat) (r : TyId := tV32) : Func :=
  fn #[tVRegs] r #[⟨1, r, .fieldPtr (.inst 0) k⟩, ret 2 (.inst 1)]

def accessChecks : List Check := [
  good "load" (read) [at' 0x1000] (u32 0) [.read 0x1000 32 0],
  good "load.byte" (read tV8 tU8) [at' 0x1010] (u8 16) [.read 0x1010 8 16],
  -- Two reads are two events, with two answers.
  good "load.twice" (fn #[tV32] tU32 #[load 1 tU32 0, load 2 tU32 0, ⟨3, tU32, .arith .sub .wrap (.inst 2) (.inst 1)⟩,
    ret 4 (.inst 3)]) [at' 0x1000] (u32 100) [.read 0x1000 32 0, .read 0x1000 32 100],
  -- A read whose value nothing uses is an event.
  good "load.dropped" (fn #[tV32] tVoid #[load 1 tU32 0, ret 2 .void]) [at' 0x1000] .void [.read 0x1000 32 0],
  good "store" (write) [at' 0x1004, u32 42] .void [.write 0x1004 32 42],
  good "store.then.load" (fn #[tV32, tV32, tU32] tU32 #[store 3 0 (.inst 2), load 4 tU32 1, ret 5 (.inst 4)])
    [at' 0x1004, at' 0x1000, u32 9] (u32 100) [.write 0x1004 32 9, .read 0x1000 32 100],
  good "item" (item) [at' 0x1008, u64 1] (u32 12) [.read 0x100C 32 12],
  good "item.array" (item tVBank) [at' 0x1008, u64 1] (u32 12) [.read 0x100C 32 12],
  -- The count of an array is checked before the access.
  bad "item.array.past" (item tVBank) [at' 0x1000, u64 2] .illegal,
  -- What the contract does not declare: an address, a width, a direction, and a block of the memory.
  bad "load.address" (read) [at' 0x2000],
  bad "load.width" (read tV8 tU8) [at' 0x1000],
  bad "load.direction" (read) [at' 0x1004],
  bad "store.direction" (write) [at' 0x1000, u32 1],
  bad "load.block" (read) [.ptr ⟨some 0, 0⟩],
  -- The alignment is the pointer type's.
  bad "load.misaligned" (read) [at' 0x1002] .illegal,
  bad "store.misaligned" (write) [at' 0x1006, u32 1] .illegal,
  -- No integer of a register's width.
  stuckOn "load.bool" (read tVBool tBool) [at' 0x1010],
  stuckOn "load.u24" (read tV24 tU24) [at' 0x1000],
  stuckOn "load.struct" (fn #[tVRegs] tVoid #[load 1 tRegs 0, ret 2 .void]) [at' 0x1000],
  -- No contract.
  stuckOn "load.closed" (read) [at' 0x1000] {},
  stuckOn "store.closed" (write) [at' 0x1004, u32 1] {},
  stuckOn "item.closed" (item) [at' 0x1008, u64 1] {}]

def addressChecks : List Check := [
  -- An address inside the declared window is no event.
  good "field" (field 1) [at' 0x1000] (at' 0x1004) [],
  good "field.load" (fn #[tVRegs] tU32 #[⟨1, tVBank, .fieldPtr (.inst 0) 2⟩, ⟨2, tV32, .elemPtr (.inst 1) (idx 1)⟩,
    load 3 tU32 2, ret 4 (.inst 3)]) [at' 0x1000] (u32 12) [.read 0x100C 32 12],
  good "add" (add false) [at' 0x1008, u64 1] (at' 0x100C) [],
  good "sub" (add true) [at' 0x1008, u64 1] (at' 0x1004) [],
  good "elem" (elem) [at' 0x1008, u64 1] (at' 0x100C) [],
  good "elem.array" (elem tVBank) [at' 0x1008, u64 1] (at' 0x100C) [],
  bad "elem.array.past" (elem tVBank) [at' 0x1000, u64 2] .illegal,
  -- Outside the window it is any other pointer without a block.
  bad "field.outside" (field 1) [at' 0x2000] .illegal,
  bad "add.outside" (add false) [at' 0x1008, u64 64] .illegal,
  bad "elem.outside" (elem) [at' 0x1008, u64 64] .illegal,
  -- The result of a step on a device's address is one.
  stuckOn "field.plain" (field 1 tP32) [at' 0x1000],
  stuckOn "add.plain" (add false tP32) [at' 0x1008, u64 1],
  stuckOn "elem.plain" (elem (r := tP32)) [at' 0x1008, u64 1],
  stuckOn "field.closed" (field 1) [at' 0x1000] {},
  stuckOn "add.closed" (add false) [at' 0x1008, u64 1] {},
  stuckOn "elem.closed" (elem) [at' 0x1008, u64 1] {}]

/-- Under a contract an access through a plain pointer is one of the memory: no event. -/
def plainChecks : List Check := [
  good "plain" (fn #[tU32] tU32 #[⟨1, tP32, .alloc⟩, ⟨2, tP32, .bitcast false (.inst 1)⟩, store 3 2 (.inst 0),
    load 4 tU32 2, ret 5 (.inst 4)]) [u32 5] (u32 5) [],
  bad "plain.address" (read tP32) [at' 0x1000] .illegal]

/-! ## Declared assembly -/

def reg (constraint : String) (v : Val) : AsmOperand := ⟨constraint, "", some v⟩
def out (constraint : String) : AsmOperand := ⟨constraint, "", none⟩

def ticks (vol : Bool := true) (clobbers : Array String := #["cc"]) : Op := .asm "ticks" vol clobbers #[out "={rax}"] #[]
def one (op : Op) (t : TyId := tU64) : Func := fn #[] t #[⟨0, t, op⟩, ret 1 (.inst 0)]
def poke : Func := fn #[tU32, tU64] tVoid #[
  ⟨2, tVoid, .asm "poke" true #[] #[] #[reg "{rdi}" (.inst 0), reg "{rsi}" (.inst 1)]⟩, ret 3 .void]
def ask : Func := fn #[tU32] tU64 #[⟨1, tU64, .asm "ask" true #[] #[out "={rax}"] #[reg "{rdi}" (.inst 0)]⟩, ret 2 (.inst 1)]

def asmChecks : List Check := [
  good "asm" (one ticks) [] (u64 7) [.asm "ticks" [] 64 7],
  good "asm.width" (one ticks tU32) [] (u32 7) [.asm "ticks" [] 32 7],
  -- One order for the accesses and the blocks.
  good "asm.order" (fn #[tV32] tU64 #[load 1 tU32 0, ⟨2, tU64, ticks⟩, ret 3 (.inst 2)]) [at' 0x1000] (u64 107)
    [.read 0x1000 32 0, .asm "ticks" [] 64 107],
  -- The inputs are in the event, in their order.
  good "asm.effect" poke [u32 3, u64 4] .void [.asm "poke" [3, 4] 0 0],
  good "asm.input" ask [u32 3] (u64 10) [.asm "ask" [3] 64 10],
  -- What the contract does not declare exactly, and a declared block that is no event.
  stuckOn "asm.template" (one (.asm "tocks" true #["cc"] #[out "={rax}"] #[])) [],
  stuckOn "asm.constraint" (one (.asm "ticks" true #["cc"] #[out "={rdx}"] #[])) [],
  stuckOn "asm.clobbers" (one (ticks (clobbers := #[]))) [],
  stuckOn "asm.pure" (one (ticks (vol := false))) [],
  stuckOn "asm.memory" (one (.asm "wipe" true #["memory"] #[out "={rax}"] #[])) [],
  stuckOn "asm.result.bool" (one ticks tBool) [],
  stuckOn "asm.input.bool" (fn #[tBool] tU64 #[⟨1, tU64, .asm "ask" true #[] #[out "={rax}"] #[reg "{rdi}" (.inst 0)]⟩,
    ret 2 (.inst 1)]) [.bool true],
  stuckOn "asm.closed" (one ticks) [] {}]

/-! ## The answers of the operating system -/

/-- `extern fn sched_getaffinity(pid, size, set) c_int` on a new set, then `load` of the word `k` of the set or the
result. -/
def affinity (pid size : Int) (rest : Array Inst) (t : TyId) : Func :=
  fn #[] t (#[⟨0, tPSet, .alloc⟩, ⟨1, tPSet, .bitcast false (.inst 0)⟩,
    ⟨2, tI32, .call (.func "extern:sched_getaffinity" false) #[.int tI32 pid, idx size, .inst 1]⟩] ++ rest)
def word (k : Int) : Array Inst := #[⟨3, tP64, .elemPtr (.inst 1) (idx k)⟩, load 4 tU64 3, ret 5 (.inst 4)]

/-- The CPUs 0, 1, 3 and 65. -/
def os : Zig.Os.Env := { Zig.Os.Env.example with cpuMask := 0x2000000000000000B }

def osChecks : List Check :=
  let given (c : Check) : Check := { c with env := { os := some os } }
  [ given (good "affinity" (affinity 0 128 #[ret 3 (.inst 2)] tI32) [] (.int true 32 0) []),
    given (good "affinity.mask" (affinity 0 128 (word 0) tU64) [] (u64 11) []),
    given (good "affinity.mask.second" (affinity 0 128 (word 1) tU64) [] (u64 2) []),
    given (good "affinity.mask.rest" (affinity 0 128 (word 2) tU64) [] (u64 0) []),
    -- Another process, and a set below 1024 bits.
    given (bad "affinity.pid" (affinity 1 128 #[ret 3 (.inst 2)] tI32) []),
    given (bad "affinity.size" (affinity 0 120 #[ret 3 (.inst 2)] tI32) []),
    -- Without the answers of the operating system, also with a device.
    stuckOn "affinity.closed" (affinity 0 128 #[ret 3 (.inst 2)] tI32) [] {},
    stuckOn "affinity.device" (affinity 0 128 #[ret 3 (.inst 2)] tI32) [] ]

def checks : List Check := accessChecks ++ addressChecks ++ plainChecks ++ asmChecks ++ osChecks

/-- `execFunc` with its monad as a run-time argument. The compiler keeps copies of `Sem`'s functions for one monad in
the modules that use them (`evalOs` in `SemView`), and `env_mutations.py` builds only the mutated module again: this
call runs the code of `Sem` itself. -/
@[noinline, nospecialize]
def interpret {M : Type → Type} {Tgt : Type} [Monad M] [∀ α, Lean.Order.CCPO (M α)] [Lean.Order.MonoBind M]
    [BodyMonad M Tgt] (p : Program) (call : Oracle M) (f : Func) (args : List Value) : M Value :=
  execFunc p call f args

/-- The outcome is the wanted one, and the coverage says "outside" of exactly the stuck functions. -/
def Check.run (c : Check) : Bool × Bool :=
  let p : Program := { c.env with funcs := #[c.f] }
  let got := outcome (interpret p (fun _ _ => StateT.lift Sem.stuck) c.f c.args)
  let outside := !(Census.semReasons p c.f).isEmpty
  (decide (got = c.want), outside == decide (c.want = .stuck))

/-! ## The generated device, and concurrent bodies -/

/-- The declared device is the value that the emitter writes (`DeviceContract.emitDef`), here written out. -/
def zigUart : Zig.Device where
  name := "uart"
  regs := [
    { name := "status", addr := 0x1000, bits := 32, access := .read },
    { name := "data", addr := 0x1004, bits := 32, access := .write },
    { name := "bank0", addr := 0x1008, bits := 32, access := .readWrite },
    { name := "bank1", addr := 0x100C, bits := 32, access := .readWrite },
    { name := "byte", addr := 0x1010, bits := 8, access := .readWrite }]
  asms := ["ticks", "poke", "ask", "wipe"]

/-- Does the step of `i` run in a concurrent body as `x`, which has stopped first (`ConcM.shared`) or not
(`ConcM.liftMem`)? -/
def stops (i : Inst) (shared : Bool) : Bool :=
  let f := fn #[tVRegs] tVoid #[]
  let env : Env := (Env.set (fun _ => none) 0 tVRegs (at' 0x1000)).set 1 tV32 (at' 0x1000)
  match envStep? { device := some uart } f env i with
  | some (.event _) => shared
  | some (.address _) => !shared
  | none => false

def otherChecks : List (String × Bool) := [
  ("device", decide (uart.toDevice = zigUart)),
  -- A device is shared: an event stops a thread first, an address does not.
  ("shared.load", stops (load 2 tU32 1) true),
  ("shared.store", stops (store 2 1 (.int tU32 1)) true),
  ("shared.asm", stops ⟨2, tU64, ticks⟩ true),
  ("shared.field", stops ⟨2, tV32, .fieldPtr (.inst 0) 1⟩ false)]

/-- What a step runs in a concurrent body. -/
example {Tgt : Type} [SpawnTargets Tgt] (x : Zig.MemM Value) :
    ((EnvStep.event x).run : StateT Frame (Zig.ConcM Tgt) Value) = StateT.lift (Zig.ConcM.shared x) := rfl
example {Tgt : Type} [SpawnTargets Tgt] (x : Zig.MemM Value) :
    ((EnvStep.address x).run : StateT Frame (Zig.ConcM Tgt) Value) = StateT.lift (Zig.ConcM.liftMem x) := rfl

end SemEnvArms

def main : IO Unit := do
  let mut failed := 0
  let results := SemEnvArms.checks.flatMap (fun c =>
    let (value, coverage) := c.run
    [(s!"env.{c.name}", value), (s!"env.{c.name}.coverage", coverage)]) ++
    SemEnvArms.otherChecks.map fun (name, ok) => (s!"env.{name}", ok)
  for (name, passed) in results do
    if passed then IO.println s!"check ok {name}"
    else
      failed := failed + 1
      IO.println s!"check FAILED {name}"
  IO.println s!"checks: {results.length}, failed: {failed}"
  if failed != 0 then throw (IO.userError s!"{failed} interpreter-arm checks failed")
