-- Appended by check.sh after RunnerHandles.lean to the GroupHandles translation of
-- `air-group/<version>` (group_handles.zig): the rows that both allocator models translate.
private def m0 : Mem := GroupHandles.mem0 .fresh

private def unreadable {α : Type} (what : String) (x : ConcM GroupHandles.Tgt α) : IO Unit :=
  noValue what GroupHandles.dispatch m0 x

/-- The rows of the audit table that translate in both allocator models, and the controls. -/
def groupRows : IO Unit := do
  unreadable "null test of token" (GroupHandles.hasToken ⟨⟩)
  unreadable "integer of token" (GroupHandles.tokenInt ⟨⟩)
  unreadable "state" (GroupHandles.stateWord ⟨⟩)
  unreadable "pointer cast of the group" (GroupHandles.castWords ⟨⟩)
  unreadable "bytes of the group" (GroupHandles.asBytes ⟨⟩)
  unreadable "through the address" (GroupHandles.viaInt ⟨⟩)
  unreadable "sibling field, pointer arithmetic" (GroupHandles.sibling ⟨⟩)
  unreadable "sibling field, address" (GroupHandles.siblingInt ⟨⟩)
  always "control" GroupHandles.dispatch m0 (GroupHandles.control ⟨⟩) 7
  always "controlNested" GroupHandles.dispatch m0 (GroupHandles.controlNested ⟨⟩) 10
  always "controlPass" GroupHandles.dispatch m0 (GroupHandles.controlPass ⟨⟩) 7
  always "controlGlobal" GroupHandles.dispatch m0 (GroupHandles.controlGlobal ⟨⟩) 7
