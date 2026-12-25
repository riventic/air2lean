import ZigLean.Os.ClockKind

/-!
# The environment installed in `Zig.Mem` (E03)

The types that `Zig.Mem` carries for the bound OS primitives: handles, the operations record
`Ops`, request histories, boundary events and the installed `Host` (default: nothing open).
Data only, with no assumption: the contract that clients rely on (`Zig.Env.Contract`, premise
ENV-01) and the operations' meaning are in `ZigLean/Env.lean` and `ZigLean/Env/Linux.lean`. A
program or theorem that only carries the default host therefore depends on no environment
premise.
-/
namespace Zig.Env

abbrev Handle := Nat

/-- The enumerated environment error cases. A contract selects an allowed subset. -/
inductive IoError where
  | wouldBlock
  | brokenPipe
  | noSpaceLeft
  | accessDenied
  | inputOutput
  | connectionReset
  deriving DecidableEq, Repr

/-- One call of a function that the host supplies when it instantiates the program (a host import of
a wasm module): its name, its scalar arguments and the bytes that it reads. -/
structure ImportCall where
  name : String
  args : List Nat := []
  bytes : List UInt8 := []
  deriving DecidableEq, Repr

/-- Environment operations. Results depend only on the supplied state, which is arbitrary.
`clock s k` reads the clock `k` (nanoseconds; OSK-01's clocks) and is an operation like the
others: it returns the next state, so two adjacent reads may differ (premise ENV-02). -/
structure Ops (σ : Type) where
  clock : σ → Zig.Os.Clock → Nat × σ
  isOpen : σ → Handle → Bool
  /-- `.ok []` for a positive request means end of input. -/
  read : σ → Handle → Nat → Except IoError (List UInt8) × σ
  /-- `.ok n` reports that the first `n` bytes were accepted. -/
  write : σ → Handle → List UInt8 → Except IoError Nat × σ
  close : σ → Handle → σ
  /-- `true`: the host import returns. `false`: the host ends the activation, so the program that
  called it takes no further step (a JavaScript host that throws). -/
  call : σ → ImportCall → Bool × σ

/-- Observable boundary events, in order. -/
inductive Event where
  | wrote (h : Handle) (bytes : List UInt8)
  | failed (h : Handle) (e : IoError)
  | closed (h : Handle)
  /-- A read of `h` that returned `bytes` (`[]`: end of input). -/
  | received (h : Handle) (bytes : List UInt8)
  /-- A call of a host import. -/
  | called (c : ImportCall)
  deriving DecidableEq, Repr

/-- One environment request, as the replay records it. -/
inductive Req where
  | read (h : Handle) (max : Nat)
  | write (h : Handle) (bytes : List UInt8)
  | close (h : Handle)
  /-- A read of the clock `k`. -/
  | clock (k : Zig.Os.Clock)
  /-- A call of a host import. -/
  | call (c : ImportCall)
  deriving DecidableEq, Repr

abbrev Hist := List Req

/-- No handle is open; reads and writes fail with `inputOutput`; every clock reads 0; a call of a
host import ends the activation. The default host. -/
def Ops.closedAll : Ops Hist where
  clock hist _ := (0, hist)
  isOpen _ _ := false
  read hist _ _ := (.error .inputOutput, hist)
  write hist _ _ := (.error .inputOutput, hist)
  close hist _ := hist
  call hist _ := (false, hist)

/-- The environment installed in `Zig.Mem`: operations, current state, event log. -/
structure Host where
  ops : Ops Hist := Ops.closedAll
  env : Hist := []
  log : List Event := []

instance : Inhabited Host := ⟨{}⟩

/-- The operations are functions, so they are shown opaquely. -/
instance : Repr Host where
  reprPrec h _ := f!"\{ ops := <oracle>, env := {repr h.env}, log := {repr h.log} }"

end Zig.Env
