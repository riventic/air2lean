import ZigLean.Sep.Full.AutoAll

/-!
# Device accesses by the library's rules (`ZigLean/Sep/Full/Device.lean`)

Handwritten programs in the shapes the translator emits under `--device-contract`, for **every**
declared device `d`, register and device state `D`: a statement names the register by the
contract's facts (`devAddr?`, `Device.readable`/`writable`, the declared template) and the
oracle's answers it relies on (premise DEV-01), and `fsym` walks the code with the device rules.
The generated UART driver and `rdtsc` client (`tests/roadmap/volatile-effects`) are instances.

* `twice_spec`: two reads are two events, and the second answer is the oracle's after the first.
* `write_read_spec`: the program order of a write and a read, through a pointer derived inside
  the register window.
* `asm_twice_spec`, `asm_effect_spec`: declared `asm volatile`, with and without an output.
* `framed_spec`: other resources stay (the rules are framed), also in a partial triple.
* `start_run`: the run from program start with a device state (`FTotalTriple.run_init_dev`).
* `trace_shape`, `trace_literal`, `trace_abbrev`, `trace_long`: a stored word known by its value
  only, with the trace in the state's shape, as one list, through an abbreviation, and longer
  than any fuel of the comparison (engine ledger `trace-eq-up-to-arith`); a trace with another
  value, or in another order, is rejected.
* Rejected: no `devOwn`, an answer that no premise names, an undeclared direction, a read
  dropped from the trace, two reads merged into one.
-/

namespace SepAuto.Device
open Zig Zig.Full Zig.Full.FAssn Zig.Full.Auto

variable {d : Zig.Device} {bits align addr : Nat} {p : Ptr} {D : DevState}

def twice (d : Zig.Device) (bits align : Nat) (p : Ptr) : MemM (BitVec bits × BitVec bits) := do
  let a ← Zig.vload d bits align p
  let b ← Zig.vload d bits align p
  pure (a, b)

theorem twice_spec {a b : BitVec bits} (hp : devAddr? p = some addr) (hal : addr % align = 0)
    (hr : d.readable addr bits = true) (ha : D.oracle D.trace addr bits = some a)
    (hb : D.oracle (D.trace ++ [.read addr bits a.toNat]) addr bits = some b) :
    FTotalTriple (devOwn D) (twice d bits align p)
      (fun r => ⟪r = (a, b)⟫ ⋆
        devOwn { D with trace := D.trace ++ [.read addr bits a.toNat, .read addr bits b.toNat] }) := by
  unfold twice
  fsym

/-- `reg.data = v; return reg.status;` with `&reg.data` derived from the block's pointer. -/
def writeRead (d : Zig.Device) (bits align : Nat) (p : Ptr) (k : Int) (v : BitVec bits) :
    MemM (BitVec bits) := do
  let q ← Zig.ptrProjectDevice d p (·.add k)
  Zig.vstore d bits align q v
  Zig.vload d bits align p

theorem write_read_spec {k : Int} {waddr : Nat} {v r : BitVec bits}
    (hp : devAddr? p = some addr) (hq : devAddr? (p.add k) = some waddr)
    (hin : d.inWindow addr = true) (hwin : d.inWindow waddr = true)
    (hal : addr % align = 0) (hwal : waddr % align = 0)
    (hr : d.readable addr bits = true) (hw : d.writable waddr bits = true)
    (ho : D.oracle (D.trace ++ [.write waddr bits v.toNat]) addr bits = some r) :
    FTotalTriple (devOwn D) (writeRead d bits align p k v)
      (fun x => ⟪x = r⟫ ⋆
        devOwn { D with trace := D.trace ++ [.write waddr bits v.toNat, .read addr bits r.toNat] }) := by
  unfold writeRead
  fsym

def asmTwice (d : Zig.Device) (t : String) (ins : List Nat) (bits : Nat) : MemM (BitVec bits) := do
  let a ← Zig.vasm d t ins bits
  let b ← Zig.vasm d t ins bits
  pure (b - a)

theorem asm_twice_spec {t : String} {ins : List Nat} {a b : BitVec bits}
    (hd : d.asms.contains t = true) (ha : D.asmOracle D.trace t ins bits = some a)
    (hb : D.asmOracle (D.trace ++ [.asm t ins bits a.toNat]) t ins bits = some b) :
    FTotalTriple (devOwn D) (asmTwice d t ins bits)
      (fun r => ⟪r = b - a⟫ ⋆
        devOwn { D with trace := D.trace ++ [.asm t ins bits a.toNat, .asm t ins bits b.toNat] }) := by
  unfold asmTwice
  fsym

def asmEffect (d : Zig.Device) (t : String) (ins : List Nat) : MemM Unit := do
  Zig.vasmEffect d t ins
  Zig.vasmEffect d t ins

theorem asm_effect_spec {t : String} {ins : List Nat} (hd : d.asms.contains t = true) :
    FTotalTriple (devOwn D) (asmEffect d t ins)
      (fun _ => devOwn { D with trace := D.trace ++ [.asm t ins 0 0, .asm t ins 0 0] }) := by
  unfold asmEffect
  fsym

/-- The rules are framed, and a partial triple takes them too. -/
theorem framed_spec (R : FAssn) {a : BitVec bits} (hp : devAddr? p = some addr)
    (hal : addr % align = 0) (hr : d.readable addr bits = true)
    (ha : D.oracle D.trace addr bits = some a) :
    FTriple (R ⋆ devOwn D) (Zig.vload d bits align p)
      (fun r => ⟪r = a⟫ ⋆ devOwn { D with trace := D.trace ++ [.read addr bits a.toNat] } ⋆ R) := by
  fsym

/-- **From program start**: the start memory with the device state `D` gives `devOwn D`, and the
final device state is read off the postcondition. -/
theorem start_run (σ : Placement) {a b : BitVec bits} (hp : devAddr? p = some addr)
    (hal : addr % align = 0) (hr : d.readable addr bits = true)
    (ha : D.oracle D.trace addr bits = some a)
    (hb : D.oracle (D.trace ++ [.read addr bits a.toNat]) addr bits = some b) :
    ∃ m', (twice d bits align p).run { Mem.ofGlobals σ [] with dev := D } = pure ((a, b), m') ∧
      m'.dev.trace = D.trace ++ [.read addr bits a.toNat, .read addr bits b.toNat] := by
  obtain ⟨v, m', r', hrun, hh, hq, -⟩ := FTotalTriple.run_init_dev σ [] (by decide) (by simp) D
    ((twice_spec hp hal hr ha hb).frame (R := globals []))
  obtain ⟨rfl, hd⟩ := sep_lift.mp (sep_assoc hq)
  exact ⟨m', hrun, by have h : m'.dev = _ := hh.env hd; rw [h]⟩

/-- **The run from a memory that holds resources** (`FTotalTriple.run_dev_val`): what the triple
says about a run; what it does not say is `SepAuto/DeviceRunCX.lean`. -/
theorem twice_run {m : Mem} {r rF : Res} (hh : Holds m r rF) (hs : m.FSeq)
    (h0 : ∀ X, (r.gh.add rF.gh).env ⟨.dev, X⟩ = 0) {a b : BitVec bits} (hp : devAddr? p = some addr)
    (hal : addr % align = 0) (hr : d.readable addr bits = true)
    (ha : m.dev.oracle m.dev.trace addr bits = some a)
    (hb : m.dev.oracle (m.dev.trace ++ [.read addr bits a.toNat]) addr bits = some b) :
    ∃ m', (twice d bits align p).run m = pure ((a, b), m') ∧
      m'.dev = { m.dev with
        trace := m.dev.trace ++ [.read addr bits a.toNat, .read addr bits b.toNat] } :=
  (twice_spec hp hal hr ha hb).run_dev_val hh hs h0

/-! ## A stored word known by its value (engine ledger `trace-eq-up-to-arith`)

A widened byte is an opaque word `w` with the fact `w.toNat = c.toNat`, so the write's event is
equal to the statement's only up to arithmetic. The statement's trace may have the state's shape
or another one, and name its events by abbreviations. -/

def storeByte (d : Zig.Device) (align : Nat) (p : Ptr) (c : BitVec 8) : MemM (BitVec 32) := do
  let w ← (Zig.intCast false false 32 c (safe := false) : Result (BitVec 32))
  Zig.vstore d 32 align p w
  Zig.vload d 32 align p

/-- A write event of a byte, as an abbreviation. -/
abbrev wr (addr : Nat) (c : BitVec 8) : DevEvent := .write addr 32 c.toNat

theorem trace_shape {c : BitVec 8} {v : BitVec 32} (hp : devAddr? p = some addr)
    (hal : addr % align = 0) (hr : d.readable addr 32 = true) (hw : d.writable addr 32 = true)
    (ho : D.oracle (D.trace ++ [.write addr 32 c.toNat]) addr 32 = some v) :
    FTotalTriple (devOwn D) (storeByte d align p c)
      (fun x => ⟪x = v⟫ ⋆
        devOwn { D with trace := D.trace ++ [.write addr 32 c.toNat] ++ [.read addr 32 v.toNat] }) := by
  unfold storeByte
  fsym

/-- The same trace as one list after `D.trace`: the two sides are compared in the normal form of
lists. -/
theorem trace_literal {c : BitVec 8} {v : BitVec 32} (hp : devAddr? p = some addr)
    (hal : addr % align = 0) (hr : d.readable addr 32 = true) (hw : d.writable addr 32 = true)
    (ho : D.oracle (D.trace ++ [.write addr 32 c.toNat]) addr 32 = some v) :
    FTotalTriple (devOwn D) (storeByte d align p c)
      (fun x => ⟪x = v⟫ ⋆
        devOwn { D with trace := D.trace ++ [.write addr 32 c.toNat, .read addr 32 v.toNat] }) := by
  unfold storeByte
  fsym

/-- The event named by the abbreviation `wr`, in the oracle's hypothesis and in the trace. -/
theorem trace_abbrev {c : BitVec 8} {v : BitVec 32} (hp : devAddr? p = some addr)
    (hal : addr % align = 0) (hr : d.readable addr 32 = true) (hw : d.writable addr 32 = true)
    (ho : D.oracle (D.trace ++ [wr addr c]) addr 32 = some v) :
    FTotalTriple (devOwn D) (storeByte d align p c)
      (fun x => ⟪x = v⟫ ⋆
        devOwn { D with trace := D.trace ++ [wr addr c, .read addr 32 v.toNat] }) := by
  unfold storeByte
  fsym

/-- Sixteen events, more than the comparison's fuel: a list's rest costs none. -/
def longTrace (a b : Nat) : List DevEvent :=
  [.write 0 32 a, .write 1 32 a, .write 2 32 a, .write 3 32 a, .write 4 32 a, .write 5 32 a,
    .write 6 32 a, .write 7 32 a, .write 8 32 a, .write 9 32 a, .write 10 32 a, .write 11 32 a,
    .write 12 32 a, .write 13 32 a, .write 14 32 a, .write 15 32 b]

theorem trace_long {c : BitVec 8} {w : BitVec 32} (h : w.toNat = c.toNat) :
    FTotalTriple (devOwn { D with trace := D.trace ++ longTrace w.toNat w.toNat }) (pure () : MemM Unit)
      (fun _ => devOwn { D with trace := D.trace ++ longTrace c.toNat c.toNat }) := by
  unfold longTrace
  fsym

/-! ## Rejected attempts -/

set_option linter.unusedVariables false

/-- The last of the sixteen events has another value. -/
example {c : BitVec 8} {w : BitVec 32} (h : w.toNat = c.toNat) : True := by
  fail_if_success
    have : FTotalTriple (devOwn { D with trace := D.trace ++ longTrace w.toNat w.toNat })
        (pure () : MemM Unit)
        (fun _ => devOwn { D with trace := D.trace ++ longTrace c.toNat (c.toNat + 1) }) := by
      unfold longTrace
      fsym
  trivial

/-- The stored byte's event with another value, and the two events in the other order. -/
example {c : BitVec 8} {v : BitVec 32} (hp : devAddr? p = some addr)
    (hal : addr % align = 0) (hr : d.readable addr 32 = true) (hw : d.writable addr 32 = true)
    (ho : D.oracle (D.trace ++ [wr addr c]) addr 32 = some v) : True := by
  fail_if_success
    have : FTotalTriple (devOwn D) (storeByte d align p c)
        (fun x => ⟪x = v⟫ ⋆ devOwn { D with trace :=
          D.trace ++ [.write addr 32 (c.toNat + 1), .read addr 32 v.toNat] }) := by
      unfold storeByte
      fsym
  fail_if_success
    have : FTotalTriple (devOwn D) (storeByte d align p c)
        (fun x => ⟪x = v⟫ ⋆
          devOwn { D with trace := D.trace ++ [.read addr 32 v.toNat, wr addr c] }) := by
      unfold storeByte
      fsym
  trivial

/-- The oracle's answer after another write, named by the same abbreviation. -/
example {c c' : BitVec 8} {v : BitVec 32} (hp : devAddr? p = some addr)
    (hal : addr % align = 0) (hr : d.readable addr 32 = true) (hw : d.writable addr 32 = true)
    (ho : D.oracle (D.trace ++ [wr addr c']) addr 32 = some v) : True := by
  fail_if_success
    have : FTotalTriple (devOwn D) (storeByte d align p c) (fun _ => FAssn.ex fun D' => devOwn D') := by
      unfold storeByte
      fsym
  trivial

/-- No `devOwn`: no rule applies (and no triple exists, `tests/roadmap/sep-full/DeviceCX.lean`). -/
example (R : FAssn) (hp : devAddr? p = some addr) (hal : addr % align = 0)
    (hr : d.readable addr bits = true) : True := by
  fail_if_success
    have : FTotalTriple R (Zig.vload d bits align p) (fun _ => R) := by
      fsym
  trivial

/-- An answer that no premise names: the read has no rule. -/
example (hp : devAddr? p = some addr) (hal : addr % align = 0)
    (hr : d.readable addr bits = true) : True := by
  fail_if_success
    have : FTotalTriple (devOwn D) (Zig.vload d bits align p) (fun _ => FAssn.ex fun D' => devOwn D') := by
      fsym
  trivial

/-- The second read's answer is the oracle's after the first event, not before it. -/
example {a b : BitVec bits} (hp : devAddr? p = some addr) (hal : addr % align = 0)
    (hr : d.readable addr bits = true) (ha : D.oracle D.trace addr bits = some a)
    (hb : D.oracle D.trace addr bits = some b) : True := by
  fail_if_success
    have : FTotalTriple (devOwn D) (twice d bits align p)
        (fun r => FAssn.ex fun D' => devOwn D') := by
      unfold twice
      fsym
  trivial

/-- A register declared write-only is not read. -/
example {a : BitVec bits} (hp : devAddr? p = some addr) (hal : addr % align = 0)
    (hw : d.writable addr bits = true) (ha : D.oracle D.trace addr bits = some a) : True := by
  fail_if_success
    have : FTotalTriple (devOwn D) (Zig.vload d bits align p) (fun _ => FAssn.ex fun D' => devOwn D') := by
      fsym
  trivial

/-- A read is an event: the trace without it is rejected. -/
example {a : BitVec bits} (hp : devAddr? p = some addr) (hal : addr % align = 0)
    (hr : d.readable addr bits = true) (ha : D.oracle D.trace addr bits = some a) : True := by
  fail_if_success
    have : FTotalTriple (devOwn D) (Zig.vload d bits align p) (fun _ => devOwn D) := by
      fsym
  trivial

/-- Two reads are never one: a trace with one event is rejected. -/
example {a b : BitVec bits} (hp : devAddr? p = some addr) (hal : addr % align = 0)
    (hr : d.readable addr bits = true) (ha : D.oracle D.trace addr bits = some a)
    (hb : D.oracle (D.trace ++ [.read addr bits a.toNat]) addr bits = some b) : True := by
  fail_if_success
    have : FTotalTriple (devOwn D) (twice d bits align p)
        (fun r => devOwn { D with trace := D.trace ++ [.read addr bits a.toNat] }) := by
      unfold twice
      fsym
  trivial

end SepAuto.Device
