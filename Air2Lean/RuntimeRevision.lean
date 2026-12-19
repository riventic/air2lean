import Air2Lean.Revision
import ZigLean

/-!
The runtime fingerprint covers the same imports as a generated translation.
Elaborate it here so additional proof dependencies of the CLI's certificate
emitters cannot enter the runtime module list.
-/

namespace Air2Lean

/-- The runtime imported by generated code. -/
def runtime : Revision.Translator := runtime_revision%

end Air2Lean
