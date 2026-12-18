-- Appended by check.sh after RunnerGroup.lean to the GroupHandles translation in the default
-- allocator model.
def main : IO Unit := do
  groupRows
  IO.println "group handle rows: 8 unreadable, 4 controls"
