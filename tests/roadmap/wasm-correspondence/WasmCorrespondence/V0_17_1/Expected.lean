import WasmCorrespondence.Floats

/-! T05: what differs between the Zig versions whose translations share `Proofs.lean`: 0.17.1. -/

namespace WasmCorrespondence.V0_17_1.Expected

/-- compiler_rt's `fmaf` in this version. -/
def fmaRoutine : FmaRule := .routine017

end WasmCorrespondence.V0_17_1.Expected
