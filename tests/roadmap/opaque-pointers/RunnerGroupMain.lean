-- Appended by check.sh after RunnerGroup.lean to the GroupHandles translation, in each allocator
-- model: also the recovery of a typed pointer from `*anyopaque`.
def main : IO Unit := do
  groupRows
  unreadable "dereference of token" (GroupHandles.peekGroup ⟨⟩)
  unreadable "through *anyopaque" (GroupHandles.viaOpaque ⟨⟩)
  IO.println "group handle rows: 10 unreadable, 4 controls"
