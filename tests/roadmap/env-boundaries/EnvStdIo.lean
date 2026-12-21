import ZigLean.Env.Linux

/-!
# E03: lemmas about boundary event logs

Facts about the event logs of the proofs about translated std I/O: a log of writes to one handle
and the bytes it accepted. `StdIo.lean` (0.15.2) imports this module; `check.sh` compiles it.
-/

namespace EnvStdIo
open Zig Zig.Env

/-- Every event is a write to `h`. -/
def OnlyWrites (h : Handle) (evs : List Event) : Prop := ∀ ev ∈ evs, ∃ c, ev = .wrote h c

theorem OnlyWrites.append {h : Handle} {a b : List Event} (ha : OnlyWrites h a)
    (hb : OnlyWrites h b) : OnlyWrites h (a ++ b) := by
  intro ev hev
  rcases List.mem_append.mp hev with hev | hev
  · exact ha ev hev
  · exact hb ev hev

theorem written_append (a b : List Event) : written (a ++ b) = written a ++ written b := by
  induction a with
  | nil => rfl
  | cons ev rest ih => cases ev <;> simp [written, ih]

theorem OnlyWrites.not_closed {h : Handle} {evs : List Event} (hw : OnlyWrites h evs) :
    Event.closed h ∉ evs := by
  intro hm
  obtain ⟨_, hc⟩ := hw _ hm
  cases hc

end EnvStdIo
