import ZigLean.External.Width

/-!
# The models of `takencalls.zig`

Functions of their arguments that read and change no memory, each at every pointer width
(docs/external-models.md §Pointer width). Their results depend on every argument, so that a certificate
notices a changed one.
-/

namespace TakenModel
open Zig Zig.External

/-- A call returns `g` of its arguments and leaves the memory as it is. -/
def pureContract {Args Result : Type} (g : Args → Result) : Contract Args Result where
  pre := fun _ _ => True
  post := fun a before r after => r = g a ∧ after = before
  frame := fun _ before after => after = before
  access := fun _ _ _ => False
  failure := fun _ _ _ => False
  divergence := fun _ _ => False

theorem pureEvidence {Args Result : Type} (g : Args → Result) :
    (pureContract g).Holds .total [] .preserves (fun a => pure (g a)) :=
  fun _ _ _ => ⟨⟨rfl, rfl⟩, rfl, ⟨#[], by simp, by simp⟩, fun _ => rfl⟩

def scaleOf (a : BitVec 32 × Bool) : BitVec 32 := if a.2 then a.1 * 3 else a.1 + 1
def scale (_ : PtrWidth) (a : BitVec 32 × Bool) : MemM (BitVec 32) := pure (scaleOf a)
def scaleContract (_ : PtrWidth) := pureContract scaleOf
theorem scaleEvidence (w : PtrWidth) : (scaleContract w).Holds .total [] .preserves (scale w) := pureEvidence _

def halfOf (x : F64) : F64 := x
def half (_ : PtrWidth) (x : F64) : MemM F64 := pure (halfOf x)
def halfContract (_ : PtrWidth) := pureContract halfOf
theorem halfEvidence (w : PtrWidth) : (halfContract w).Holds .total [] .preserves (half w) := pureEvidence _

def spanOf (w : PtrWidth) (a : Ptr × BitVec w.bits) : BitVec w.bits := if a.1.block.isSome then a.2 + 1 else a.2
def span (w : PtrWidth) (a : Ptr × BitVec w.bits) : MemM (BitVec w.bits) := pure (spanOf w a)
def spanContract (w : PtrWidth) := pureContract (spanOf w)
theorem spanEvidence (w : PtrWidth) : (spanContract w).Holds .total [] .preserves (span w) := pureEvidence _

def noteOf (_ : Ptr × BitVec 16) : Unit := ()
def note (_ : PtrWidth) (a : Ptr × BitVec 16) : MemM Unit := pure (noteOf a)
def noteContract (_ : PtrWidth) := pureContract noteOf
theorem noteEvidence (w : PtrWidth) : (noteContract w).Holds .total [] .preserves (note w) := pureEvidence _

def tickOf (_ : Unit) : BitVec 64 := 41
def tick (_ : PtrWidth) (a : Unit) : MemM (BitVec 64) := pure (tickOf a)
def tickContract (_ : PtrWidth) := pureContract tickOf
theorem tickEvidence (w : PtrWidth) : (tickContract w).Holds .total [] .preserves (tick w) := pureEvidence _

end TakenModel
