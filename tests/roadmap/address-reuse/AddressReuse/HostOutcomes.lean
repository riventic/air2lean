import AddressReuse.Host
import ZigLean.Conc.Outcomes

/-!
# A registry model in a concurrent program: exhaustive outcome sets

`host.zig`, translated: two threads read one descriptor of the host `HostModel.counting`, by a direct
call of `os.linux.read`, through a function pointer, and in a spawn target without a sync op of its
own. In `query` a thread asks the host how often it was read, through a model that changes nothing
(`effects: preserves`). No race check covers the host's state (premise EXT-04 claims memory only), so
the call of every registry model is a step on shared state (`concFunctions`, `FCtx.sharedMName`):
a stop comes before it.

`run` compares the results of each client under **every** schedule with the exact expected set.
`check.sh` also builds the mutant `model-call-no-stop`, the same translation without the stop before a
model's call, and `runNoStop` shows the result that each client loses: the one in which the other
thread moved right before the call.
-/

open Zig

namespace AddressReuse.HostOutcomes

/-- The program's start memory, on the host whose reads return 1, 2, 3, …. -/
def start : Mem := { Host.mem0 .fresh with host := HostModel.counting }

structure Client where
  name : String
  main : BitVec 32 → ConcM Host.Tgt (BitVec 32)
  all : List String
  /-- The results without the stop before a model's call. -/
  noStop : List String

def clients : List Client := [
  { name := "direct", main := Host.host_direct, all := ["0", "1", "2"], noStop := ["0", "2"] },
  { name := "indirect", main := Host.host_indirect, all := ["0", "1", "2"], noStop := ["0", "2"] },
  { name := "twice", main := Host.host_twice, all := ["1", "2", "3"], noStop := ["1"] },
  { name := "query", main := Host.host_query, all := ["0", "1"], noStop := ["0"] }]

def expect (want : Client → List String) : IO Unit := do
  for c in clients do
    let (got, runs) ← Sched.outcomes ⟨.any, .available⟩ Host.dispatch (toString ·.toNat) (c.main 3) start
    IO.println s!"{c.name}: {got} ({runs} schedules)"
    unless got == want c do throw (IO.userError s!"{c.name}: expected {want c}")

def run : IO Unit := expect (·.all)

def runNoStop : IO Unit := expect (·.noStop)

end AddressReuse.HostOutcomes
