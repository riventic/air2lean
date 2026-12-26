import ZigLean.Env.Import

/-!
# The host imports `boxhub_log` and `boxhub_panic` (E03, ENV-04)

    extern "env" fn boxhub_log(level: u32, ptr: [*]const u8, len: usize) void;
    extern "env" fn boxhub_panic(ptr: [*]const u8, len: usize) void;

Two instances of the family of `ZigLean/Env/Import.lean`, at every pointer width. That a host
behaves as these models is premise ENV-04 (`docs/premises.md`), and it is all that a client may use:

* both read at most the `len` bytes at `ptr`, write no program memory and do not call back;
* `boxhub_log` returns (`LogResumes`);
* `boxhub_panic` returns, or ends the activation. Hosts of both kinds exist, so a client that needs
  the program to stop must stop it itself (`@trap()` after the call).

No other import has a model here: a program that calls one is rejected (`CALLEE_EXTERN_UNBOUND`).
-/
namespace Zig.Env.Boxhub
open Zig

/-- The host resumes the program after every call of `boxhub_log` (ENV-04). -/
def LogResumes (ops : Ops Hist) : Prop :=
  ∀ s args bytes, (ops.call s ⟨"boxhub_log", args, bytes⟩).1 = true

theorem LogResumes.answer {H : Host} (h : LogResumes H.ops) (args : List Nat) (bytes : List UInt8) :
    (H.ops.call H.env ⟨"boxhub_log", args, bytes⟩).1 = true := h _ _ _

abbrev LogArgs (w : PtrWidth) := BitVec 32 × Ptr × BitVec w.bits
abbrev PanicArgs (w : PtrWidth) := Ptr × BitVec w.bits

/-- `boxhub_log(level, ptr, len)`. -/
def log (w : PtrWidth) (a : LogArgs w) : MemM Unit :=
  Import.importCall "boxhub_log" [a.1.toNat] a.2.1 a.2.2.toNat

/-- `boxhub_panic(ptr, len)`. -/
def panic (w : PtrWidth) (a : PanicArgs w) : MemM Unit :=
  Import.importCall "boxhub_panic" [] a.1 a.2.toNat

def logContract (w : PtrWidth) : External.Contract (LogArgs w) Unit :=
  Import.contract "boxhub_log" (fun a => [a.1.toNat]) (fun a => a.2.1) (fun a => a.2.2.toNat)
    fun m => LogResumes m.host.ops

def panicContract (w : PtrWidth) : External.Contract (PanicArgs w) Unit :=
  Import.contract "boxhub_panic" (fun _ => []) (fun a => a.1) (fun a => a.2.toNat) fun _ => True

/-- The registry's footprint `{"reads": [1], "writes": []}`. -/
def logFootprint (w : PtrWidth) : External.Footprint (LogArgs w) where
  reads := fun a => [External.Region.block a.2.1]
  writes := fun _ => []

/-- The registry's footprint `{"reads": [0], "writes": []}`. -/
def panicFootprint (w : PtrWidth) : External.Footprint (PanicArgs w) where
  reads := fun a => [External.Region.block a.1]
  writes := fun _ => []

/-- Registry `proof` of `extern:boxhub_log`, at every width: for a host that returns from it. -/
theorem logEvidence (w : PtrWidth) :
    (logContract w).Holds .total [.illegal, .unspecified] .tracked (log w) ∧
      (logContract w).Respects (logFootprint w) :=
  ⟨Import.evidence_returns _ _ _ _ fun m hp _ _ => hp m.host.env _ _, Import.respects _ _ _ _ _⟩

/-- Registry `proof` of `extern:boxhub_panic`, at every width and for every host. -/
theorem panicEvidence (w : PtrWidth) :
    (panicContract w).Holds .total [.illegal, .unspecified, .trap] .tracked (panic w) ∧
      (panicContract w).Respects (panicFootprint w) :=
  ⟨Import.evidence _ _ _ _, Import.respects _ _ _ _ _⟩

end Zig.Env.Boxhub
