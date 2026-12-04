-- Appended by check.sh after RunnerGroup.lean to the GroupHandles translation under
-- `--allocator-model translated`: also the rows that only this model translates (the recovery
-- of a typed pointer from `*anyopaque`).
def main : IO Unit := do
  groupRows
  unreadable "dereference of token" (GroupHandles.peekGroup ⟨⟩)
  unreadable "through *anyopaque" (GroupHandles.viaOpaque ⟨⟩)
  IO.println "group handle rows (translated allocator model): 10 unreadable, 4 controls"
