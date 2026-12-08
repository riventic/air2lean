-- Appended by check.sh after RunnerHandles.lean to the FutureHandles translation of
-- `air-future/<version>` (future_handles.zig), in each allocator model.
private def m0 : Mem := FutureHandles.mem0 .fresh

private def unreadable {α : Type} (what : String) (x : ConcM FutureHandles.Tgt α) : IO Unit :=
  noValue what FutureHandles.dispatch m0 x

def main : IO Unit := do
  unreadable "any_future bytes" (FutureHandles.futBytes ⟨⟩ 5)
  unreadable "any_future null test" (FutureHandles.futPending ⟨⟩ 5)
  unreadable "the record" (FutureHandles.futRecord ⟨⟩ 5)
  unreadable "sibling field" (FutureHandles.futSibling ⟨⟩ 5)
  always "control" FutureHandles.dispatch m0 (FutureHandles.control ⟨⟩ 5) 25
  always "controlNested" FutureHandles.dispatch m0 (FutureHandles.controlNested ⟨⟩ 5) 26
  IO.println "future handle rows: 4 unreadable, 2 controls"
