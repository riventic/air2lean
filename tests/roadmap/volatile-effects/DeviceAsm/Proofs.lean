import DeviceAsm.Gen
import ZigLean.Sep.Fsym.AutoAll

/-!
# Device asm proofs on the generated `rdtsc` client (L13)

`DeviceAsm/Gen.lean` is the unchanged translation of the real 0.16.0 export of
`device_asm.zig`'s `elapsed` with `--device-contract tsc.json`. Without the contract the same AIR
is rejected (`ASM_VOLATILE_EFFECT`): as an M21 `opaque`, the two `rdtsc` would be one repeatable
value and `elapsed` would provably return 0. Here each `rdtsc` is one `asm` event of the device
trace (`Zig.vasm`), and its value is the asm oracle's answer after every earlier event (premise
DEV-01).

The compositional statements are total triples of the full-state logic over the device state `devOwn D`
(`docs/sep-full-state.md` §Device state), for every device state `D` (its oracles and its trace
so far); `fsym` walks the generated code with the library's device rules
(`ZigLean/Sep/Mem/Device.lean`), of which the `cpu` contract is an instance.
-/

namespace DeviceAsmProofs
open Zig Zig.FAssn DeviceAsm

/-- The declared template (`tsc.json`). -/
abbrev tsc : String := "rdtsc\n\tshlq $32, %%rdx\n\torq %%rdx, %%rax"

/-- One `rdtsc` event with the value `v`. -/
abbrev tick (v : BitVec 64) : DevEvent := .asm tsc [] 64 v.toNat

/-- **Two `rdtsc` are two events, in order**: the second answer is the oracle's answer after the
first event, and `elapsed` returns their wrapping difference. The triple frames every other resource. -/
theorem elapsed_trace_total (D : DevState) (a b : BitVec 64)
    (ha : D.asmOracle D.trace tsc [] 64 = some a)
    (hb : D.asmOracle (D.trace ++ [tick a]) tsc [] 64 = some b) :
    FTotalTriple (devOwn D) elapsed
      (fun r => ⟪r = b - a⟫ ⋆ devOwn { D with trace := D.trace ++ [tick a, tick b] }) := by
  fsym

/-- **The run**, from every `Mem.FSeq` memory that holds a resource and a frame without a device
fragment (`FTotalTriple.run_dev_val`): `elapsed` returns the difference, and the final device
state is the memory's with the two events appended. -/
theorem elapsed_run {m : Mem} {r rF : Res} (hh : Holds m r rF) (hs : m.FSeq)
    (h0 : ∀ X, (r.gh.add rF.gh).env ⟨.dev, X⟩ = 0) (a b : BitVec 64)
    (ha : m.dev.asmOracle m.dev.trace tsc [] 64 = some a)
    (hb : m.dev.asmOracle (m.dev.trace ++ [tick a]) tsc [] 64 = some b) :
    ∃ m', elapsed.run m = pure (b - a, m') ∧
      m'.dev = { m.dev with trace := m.dev.trace ++ [tick a, tick b] } :=
  (elapsed_trace_total m.dev a b ha hb).run_dev_val hh hs h0

/-- **The run from program start**, with the environment's device state `D` in the start memory
(adequacy, `FTotalTriple.run_init_dev`): `elapsed` returns the difference, and the final device
state is `D` with the two events appended. -/
theorem elapsed_start (σ : Placement) (D : DevState) (a b : BitVec 64)
    (ha : D.asmOracle D.trace tsc [] 64 = some a)
    (hb : D.asmOracle (D.trace ++ [tick a]) tsc [] 64 = some b) :
    ∃ m', elapsed.run { mem0 σ with dev := D } = pure (b - a, m') ∧
      m'.dev = { D with trace := D.trace ++ [tick a, tick b] } := by
  obtain ⟨v, m', r', hr, hh, hq, -⟩ := FTotalTriple.run_init_dev σ [] (by decide) (by simp) D
    ((elapsed_trace_total D a b ha hb).frame (R := globals []))
  obtain ⟨rfl, hd⟩ := sep_lift.mp (sep_assoc hq)
  exact ⟨m', hr, hh.env hd⟩

/-- A counter that advances once per event. -/
def counter : AsmOracle := fun h _ _ n => some (BitVec.ofNat n h.length)

/-- **Never merged**: under a counter that advances on every event, `elapsed` returns 1. A
translation that made `rdtsc` one repeatable value would return `a - a = 0` for every device. -/
theorem elapsed_not_merged_total :
    FTotalTriple (devOwn { asmOracle := counter }) elapsed
      (fun r => ⟪r = 1⟫ ⋆ devOwn { asmOracle := counter, trace := [tick 0, tick 1] }) :=
  elapsed_trace_total { asmOracle := counter } 0 1 rfl rfl

theorem merged_is_zero (a : BitVec 64) : a - a = 0 := by simp

/-! ## Exact whole-memory equations

The triples preserve frames but cannot imply these equations for arbitrary memories.
See SepAuto/DeviceRunCX.lean for both counterexamples and the device-read-rules ledger row. -/

/-- The memory `m` after the device events `es`: the trace grows by `es`, and if there is an event
the current thread leaves the SC order (`Mem.scOff`, ORD-07). Nothing else changed. -/
def after (m : Mem) (es : List DevEvent) : Mem :=
  { m with scOff := m.scOffIf !es.isEmpty, dev := { m.dev with trace := m.dev.trace ++ es } }

theorem after_append (m : Mem) (es fs : List DevEvent) :
    after (after m es) fs = after m (es ++ fs) := by
  cases es <;> cases fs <;> by_cases h : m.current ∈ m.scOff <;>
    simp [after, Mem.scOffIf, Mem.onSc, h]

theorem declared : air2lean_device.asms.contains tsc = true := by decide

theorem tsc_run {m : Mem} {v : BitVec 64} (ho : m.dev.asmOracle m.dev.trace tsc [] 64 = some v) :
    (vasm air2lean_device tsc [] 64).run m = pure (v, after m [tick v]) :=
  vasm_run declared ho

/-- **Two `rdtsc` are two events, in order**: the second answer is the oracle's answer after the
first event, and `elapsed` returns their wrapping difference. -/
theorem elapsed_trace (m : Mem) (a b : BitVec 64)
    (ha : m.dev.asmOracle m.dev.trace tsc [] 64 = some a)
    (hb : m.dev.asmOracle (m.dev.trace ++ [tick a]) tsc [] 64 = some b) :
    elapsed.run m = pure (b - a, after m [tick a, tick b]) := by
  have h1 := tsc_run ha
  have h2 := tsc_run (m := after m [tick a]) (v := b) (by simpa [after] using hb)
  simp only [StateT.run, tsc] at h1 h2
  simp [elapsed, zig_unfold, h1, h2, Zig.subWrap, after_append]

/-- **Never merged**: under a counter that advances on every event, `elapsed` returns 1. A
translation that made `rdtsc` one repeatable value would return `a - a = 0` for every device. -/
theorem elapsed_not_merged :
    elapsed.run { dev := { asmOracle := counter } } =
      pure (1, after { dev := { asmOracle := counter } } [tick 0, tick 1]) :=
  elapsed_trace _ 0 1 rfl rfl

end DeviceAsmProofs
