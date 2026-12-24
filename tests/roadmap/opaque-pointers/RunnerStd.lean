-- Appended by check.sh after RunnerHandles.lean to the StdHandles translation of
-- `air-std/<version>` (std_handles.zig), in each allocator model: `Io.AnyFuture` is an opaque type
-- like any other, and the record of the hand-modelled `Io.Future` behind it is never its value.
private def m0 : Mem := StdHandles.mem0 .fresh

def main : IO Unit := do
  noValue "peek" StdHandles.dispatch m0 (StdHandles.peek ⟨⟩ 5)
  noValue "pending" StdHandles.dispatch m0 (StdHandles.pending ⟨⟩ 5)
  always "isNull" StdHandles.dispatch m0 (ConcM.liftMem (StdHandles.isNull none)) true
  always "isNull of a pointer" StdHandles.dispatch m0
    (ConcM.liftMem (StdHandles.isNull (some ⟨some 0, 0⟩))) false
  IO.println "std handle rows: 2 unreadable, 2 values"
