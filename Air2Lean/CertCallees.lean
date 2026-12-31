import Air2Lean.PolicyNames
import Air2Lean.Sem

/-!
# The callees of a certificate that are plain functions

For each name that a certified function calls, the certificate states that it is no panic handler (`Sem.panicOf?`)
and has no row of the thread or OS model (`boundStdFn?`). Both compare the name with every handler and model symbol,
and the kernel's work is nearly all in the bytes of those. So one evaluation (`plain`) states it for all names of the
program, and a name's two facts are its place in the list.
-/

namespace Air2Lean.Sem

/-- No name of the list is a panic handler or has a row of the thread or OS model. -/
def plain (io : IoModel) (names : List String) : Bool :=
  names.all fun n => (panicOf? n).isNone && !Eval.modelledK n io

theorem plain_at {io : IoModel} {names : List String} (h : plain io names = true) (i : Nat) {n : String}
    (hi : names[i]? = some n) : panicOf? n = none ∧ boundStdFn? n io = none := by
  have := List.all_eq_true.mp h n (List.mem_of_getElem? hi)
  rw [Bool.and_eq_true, Bool.not_eq_true'] at this
  exact ⟨Option.isNone_iff_eq_none.mp this.1, Eval.boundStdFn?_none this.2⟩

end Air2Lean.Sem
