import WasmCorrespondence.Floats

/-! T05: what differs between the Zig versions whose translations share `Proofs.lean`: 0.16.0. -/

namespace WasmCorrespondence.V0_16_0.Expected

/-- compiler_rt's `fmaf` in this version. -/
def fmaRoutine : FmaRule := .routine

end WasmCorrespondence.V0_16_0.Expected
