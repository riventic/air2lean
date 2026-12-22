import ZigLean.Sep.Full.Auto
import ZigLean.Sep.Full.AutoPrim
import ZigLean.Sep.Full.AutoClaims
import ZigLean.Sep.Full.AutoWP
import ZigLean.Sep.Full.WPSteps
import ZigLean.Sep.Full.Const
import ZigLean.Sep.Full.Arr
import ZigLean.Sep.Full.ArrMove
import ZigLean.Sep.Full.Prefix
import ZigLean.Sep.Full.Typed
import ZigLean.Sep.Full.Share
import ZigLean.Sep.Full.Try
import ZigLean.Sep.Full.TryPayload
import ZigLean.Sep.Full.EncViews
import ZigLean.Sep.Full.Region
import ZigLean.Sep.Full.Slice
import ZigLean.Sep.Full.IntSteps
import ZigLean.Sep.Full.Wrappers
import ZigLean.Sep.Full.Block
import ZigLean.Sep.Full.Stack
import ZigLean.Sep.Full.StackPart
import ZigLean.Sep.Full.Room
import ZigLean.Sep.Full.Malloc
import ZigLean.Sep.Full.Mmap
import ZigLean.Sep.Full.Abi
import ZigLean.Sep.Full.Loop
import ZigLean.Sep.Full.ThreadLoop
import ZigLean.Sep.Full.ThreadTls
import ZigLean.Sep.Full.Init
import ZigLean.Sep.Full.Witness
import ZigLean.Sep.Full.Tick
import ZigLean.Sep.Full.ResetLedger
import ZigLean.Sep.Full.OsFutex
import ZigLean.Sep.Full.Device
import ZigLean.Sep.Full.EnvHost
import ZigLean.Sep.Full.TSum
import ZigLean.Sep.Full.ListSeg
import ZigLean.Sep.Full.MapIface
import ZigLean.Sep.Full.WriterIface
import ZigLean.VecMem
import ZigLean.ReprCast
import ZigLean.Sep.Full.WPSolo
import ZigLean.Conc.Progress
import ZigLean.Conc.Detach

/-!
# The proof framework in one import (`docs/proof-framework.md`)

A proof of generated code in the full-state logic imports this module and nothing else from the
library: `fsym` (`Auto`) with every `@[fsym]`, `@[fsym_facts]`, `@[fsym_plan]`, `@[fsym_drop]` and
provider rule of the library (primitive commands, byte-range claims, `const` globals, arrays,
the items a loop moves down an array (`ArrMove`), typed values and fields, loads of shared values (`Share`), error unions and optionals through pointers, regions, slices, the
`std.mem.Allocator` wrappers, the checked integer divisions, remainders, negations and shifts
(`IntSteps`), blocks, the stack pushes of a budget (`Stack`), a caller part's stack blocks
(`StackPart`), the stack room of a contract in both stack modes (`Room`), the page-mapping
primitives), the loop and recursion rules (`Loop`, a thread's `ThreadLoop`), the
thread-local lifetime and lookup rules (`ThreadTls`), start memory (`Init`),
the full-state witnesses of claims (`Witness`), the step ticks
(`Tick`), the reset ledger's opaque atoms (`ResetLedger`), the OS futex rows (`OsFutex`:
`futex_4arg`/`futex_3arg`, `__ulock_wait2`/`__ulock_wake`), the host requests over `hostOwn`
(`EnvHost`: `Env.Linux.write`/`read`/`close`), declared device accesses (`Device`), the library sum's arithmetic
(`TSum`), the library list family (`ListSeg`), Writer calls through a vtable (`WriterIface`),
the size of a float's encoding (`ReprCast`), a value's bytes at another element type (`EncViews`),
the payload of an error union or optional as a cell of its own (`TryPayload`) and the WP-walk stops
for the spin hint (`Conc.Progress`) and a detach (`Conc.Detach`).

A module of the library that declares a rule is imported here (directly or through another);
`tests/roadmap/one-logic/check.sh` fails otherwise, so a proof never misses a rule because of
its imports.
-/
