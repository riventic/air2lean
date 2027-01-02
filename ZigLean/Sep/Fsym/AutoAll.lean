import ZigLean.Sep.Fsym.Auto
import ZigLean.Sep.Fsym.AutoPrim
import ZigLean.Sep.Fsym.AutoClaims
import ZigLean.Sep.Fsym.FastFloat
import ZigLean.Sep.Fsym.AutoWP
import ZigLean.Sep.Fsym.SoloRun
import ZigLean.Sep.Thread.WPSteps
import ZigLean.Sep.Core.Const
import ZigLean.Sep.Mem.Arr
import ZigLean.Sep.Mem.ArrVec
import ZigLean.Sep.Inv.ArrFlip
import ZigLean.Sep.Inv.ArrMove
import ZigLean.Sep.Inv.Prefix
import ZigLean.Sep.Inv.Fill
import ZigLean.Sep.Inv.Sift
import ZigLean.Sep.Inv.Contents
import ZigLean.Sep.Inv.Switch
import ZigLean.Sep.Mem.Typed
import ZigLean.Sep.Thread.Share
import ZigLean.Sep.Mem.Try
import ZigLean.Sep.Mem.TryPayload
import ZigLean.Sep.Mem.TryWidth
import ZigLean.Sep.Mem.ReadsBack
import ZigLean.Sep.Mem.StructSize
import ZigLean.Sep.Mem.EncViews
import ZigLean.Sep.Alloc.Region
import ZigLean.Sep.Atomic.AtomicBytes
import ZigLean.Sep.Mem.Items
import ZigLean.Sep.Mem.ItemCells
import ZigLean.Sep.Mem.ItemCopy
import ZigLean.Sep.Alloc.TryRegion
import ZigLean.Sep.Mem.RegionRead
import ZigLean.Sep.Mem.Slice
import ZigLean.Sep.Mem.IntSteps
import ZigLean.Sep.Alloc.Wrappers
import ZigLean.Sep.Alloc.WrappersWidth
import ZigLean.Sep.Mem.Block
import ZigLean.Sep.Core.Stack
import ZigLean.Sep.Thread.StackPart
import ZigLean.Sep.Core.Room
import ZigLean.Sep.Os.Malloc
import ZigLean.Sep.Os.Mmap
import ZigLean.Sep.Mem.Abi
import ZigLean.Sep.Core.Loop
import ZigLean.Sep.Thread.ThreadLoop
import ZigLean.Sep.Thread.ThreadTls
import ZigLean.Sep.Core.Init
import ZigLean.Sep.Core.Witness
import ZigLean.Sep.Core.Tick
import ZigLean.Sep.Core.Turns
import ZigLean.Sep.Alloc.ResetLedger
import ZigLean.Sep.Alloc.GrantFields
import ZigLean.Sep.Os.OsFutex
import ZigLean.Sep.Mem.Device
import ZigLean.Sep.Os.EnvHost
import ZigLean.Sep.Os.EnvHostThread
import ZigLean.Sep.Os.EnvFiles
import ZigLean.Sep.Os.EnvImport
import ZigLean.Sep.Os.EnvIovec
import ZigLean.Sep.Os.EnvClock
import ZigLean.Sep.Inv.TSum
import ZigLean.Sep.Inv.ListSeg
import ZigLean.Sep.Inv.Offer
import ZigLean.Sep.Inv.Slot
import ZigLean.Sep.Inv.Swept
import ZigLean.Sep.Inv.Bump
import ZigLean.Sep.Inv.NodeBump
import ZigLean.Sep.Inv.NodeList
import ZigLean.Sep.Inv.Tally
import ZigLean.Sep.Inv.SlotPool
import ZigLean.Sep.Iface.MapIface
import ZigLean.Sep.Iface.WriterIface
import ZigLean.Sep.Iface.FileIface
import ZigLean.Sep.Iface.ClockIface
import ZigLean.Sep.Iface.Userdata
import ZigLean.Sep.Iface.Replay
import ZigLean.VecMem
import ZigLean.ReprCast
import ZigLean.VecCast
import ZigLean.Sep.Thread.WPSolo
import ZigLean.Sep.Thread.AllOnSc
import ZigLean.Conc.Progress
import ZigLean.Conc.Detach

/-!
# The proof framework in one import (`docs/proof-framework.md`)

A proof of generated code in the full-state logic imports this module and nothing else from the
library: `fsym` (`Auto`) with every `@[fsym]`, `@[fsym_facts]`, `@[fsym_plan]`, `@[fsym_drop]` and
provider rule of the library (primitive commands, byte-range claims, `const` globals, arrays,
the items a loop moves down an array (`ArrMove`), typed values and fields, loads of shared values (`Share`), error unions and optionals through pointers, regions, slices, the
`std.mem.Allocator` wrappers (at any pointer width: `WrappersWidth`), the checked integer divisions, remainders, negations and shifts
(`IntSteps`), flagged float operations (`FastFloat`), blocks, the stack pushes of a budget (`Stack`),
a caller part's stack blocks
(`StackPart`), the stack room of a contract in both stack modes (`Room`), the page-mapping
primitives), the loop and recursion rules (`Loop`, a thread's `ThreadLoop`), the
thread-local lifetime and lookup rules (`ThreadTls`), start memory (`Init`),
the full-state witnesses of claims (`Witness`), the step ticks
(`Tick`), the reset ledger's opaque atoms (`ResetLedger`), the OS futex rows (`OsFutex`:
`futex_4arg`/`futex_3arg`, `__ulock_wait2`/`__ulock_wake`), the host requests over `hostOwn`
(`EnvHost`: `Env.Linux.write`/`read`/`close`; in every thread of a concurrent program, with the
claim of their footprint: `EnvHostThread`; the closes of a host shared between its files:
`EnvFiles`; the host imports of a wasm module: `EnvImport`; the vectored reads and writes of an open
file: `EnvIovec`), a read of a clock over `clockOwn` or `clockAtLeast`
(`EnvClock`), declared device accesses (`Device`),
the library sum's arithmetic (`TSum`), the library list family (`ListSeg`), the bump-ledger family with its
registered ghost updates (`Bump`) and its instance over the nodes of a child allocator (`NodeBump`), the
lists of such nodes (`NodeList`), the count of the bytes that an allocator over a child has out
(`Tally`), with the loads of a packed field of an owned word (`AtomicBits`), the atomic loads and stores
of every width at plain owned bytes and regions (`AtomicBytes`), the items that a counted
loop has handled (`Swept`), the order of a binary heap (`Sift`) and the contents of a stack or a heap (`Contents`),
Writer calls through a vtable (`WriterIface`), the returning runs of contracted calls from any memory (`Replay`),
the size of a float's encoding (`ReprCast`), a value's bytes at another element type (`EncViews`),
the payload of an error union or optional as a cell of its own (`TryPayload`), error unions at
every error width (`TryWidth`) and in granted bytes (`TryRegion`), the read of a slice's items
from a region and the order of a pointer and an integer address (`RegionRead`), the run facts that
keep every thread on the SC order (`AllOnSc`), the in-thread run of a concurrent call (`SoloRun`) and the WP-walk stops for the spin hint
(`Conc.Progress`) and a detach (`Conc.Detach`).

A module of the library that declares a rule is imported here (directly or through another);
`tests/roadmap/one-logic/check.sh` fails otherwise, so a proof never misses a rule because of
its imports.
-/
