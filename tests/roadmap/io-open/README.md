# `std.Io` as an open interface

`ioslot.zig` under `--io-model translated` ([interfaces.md](../../../docs/interfaces.md#stdio)):
`std.Io` is the std struct `{userdata, vtable}`, and a call through its vtable is a call through
an open interface, proved against the slot's library contract.

* `roll(io)` reads one byte through `io.random`, the vtable's `random` slot, whose contract is
  the `std.Random` fill contract (`randomFillPre`/`randomFillPost`). `IoOpen/IoSlotSpec.lean`
  proves the die roll in 1..6 for every `Io` whose `random` slot holds a function that meets the
  contract (`roll_spec`).
* `clock(io)` reads the clock through the `now` slot. Its contract (`clockReadPre`/`clockReadPost`)
  says for every clock that the call returns some timestamp and touches only the implementation's
  own state (`clock_spec`). `Toy.now` meets it (`toyNow_clock`, `clockToy_spec`). `awakeOnly` does
  not: it reads one clock only (`awakeOnly_no_clock`).
* `Toy` implements the two slots with a counter in its userdata. Its vtable is `Io.failing`'s with
  `random` and `now` replaced. `toyRandom_fill` proves that the translated `Toy.random` meets the contract,
  `toy_dispatch` that the dispatch at its address does for every environment, and `rollToy_spec`
  is the roll over the toy's `Io`. The slots without a contract hold std's failing functions.
  The closure cut leaves them out (`exports.json`, `io_vtable_cut` in
  `scripts/fixture-exports.py`), so they have no AIR.
* Streaming file I/O (`iofile.zig`, `IoOpen/IoFileSpec.lean`) goes through the slots `operate` and
  `fileClose`, whose contracts (`ZigLean/Sep/Iface/FileIface.lean`) state partial progress, the
  enumerated errors, and a handle that is open or closed. For every `Io` whose slots meet them, the
  spec proves std's `Io.operate` at a write of any header and slices (`operate_write_spec`) and at a
  read into any buffers (`operate_read_spec`), std's `File.close` (`close_spec`), and the client
  `offer`, one write and then `close` on every path (`offer_spec`). `Halted`, whose operations are
  all canceled, meets the three contracts (`haltedOperate_write`, `haltedOperate_read`,
  `haltedClose`, `offerHalted_spec`). `closeOne` closes one file only and meets no close contract
  (`closeOne_no_close`). The clients of `IoOpen/IoFileNeg.lean` must fail: two claim that a write
  accepts every byte (one of them through `writeStreaming`), one closes a closed handle. std's
  wrappers `writeStreaming` and `readStreaming` are proved for every such `Io` (`writeStreaming_spec`,
  `readStreaming_spec`): they store the slot's result, a tagged union in an error union, in a stack
  slot and read back the arm and its own error union. std's `writeStreamingAll` is proved for every
  such `Io` (`IoOpen/IoFileAll.lean`, `writeStreamingAll_spec`): on success all bytes are appended to the
  file's log, on an error a prefix. The invariant of its loop is generated (`IoOpen/IoFileInv.lean`,
  the offer family of [invariant-synthesis.md](../../../docs/invariant-synthesis.md)) from the
  contract of one write (`writeStreaming_one`). The claim is of partial correctness, because a slot
  may accept no byte.
* The futex slots, whose contract is `IoFutexImpl`. `IoOpen/IoFutexSpec.lean` proves std's own
  `Io.Mutex.lockUncancelable` and `unlock` (the closure of `mutexCounter` of `examples/sync`) for
  every `Io` whose slots meet it (`lock_spec`, `unlock_spec`), and `IoOpen/IoParkSpec.lean` std's
  cancelable wait with no timeout (`iopark.zig`, `park_spec`). `hand_slots` and `hand_slot` are
  environments that meet the contract.
* What the futex contract excludes: a wake that wakes nobody (`lost_no_slots`, by a run that
  deadlocks) and a wait that returns another error than `Canceled` (`wrong_error_no_slot`).
* std's `Io.Mutex` as a `MutexImpl` (`ioMutex`, `IoOpen/IoFutexSpec.lean`) for every implementation
  of the futex contract. Its environment says that the `Io`'s futex slots meet the contract. A
  memory without the vtable does not have it (`empty_no_env`, `null_no_env`), and the code needs it
  (`needs_env`, `IoOpen/IoFutexCx.lean`).
* std's `Io.Event`, `Io.Condition`, `Io.Semaphore` and `Io.RwLock` as an `EventImpl`, `CondImpl`,
  `SemImpl` and `RwLockImpl` for the same `Io` values (`ioEvent`, `ioCond`, `ioSem`, `ioRwLock` in
  `IoOpen/IoEventSpec.lean`, `IoOpen/IoCondSpec.lean`, `IoOpen/IoSemSpec.lean`,
  `IoOpen/IoRwLockSpec.lean`). The condition has its own file for 0.16.0
  (`IoOpen/V0_16_0/IoCondSpec.lean`), whose `waitUncancelable` calls `waitInner`. The functions of
  the four are closure roots of the `air-futex` export.
  `IoOpen/IoPrimRuns.lean` computes one run of each in which a thread sleeps: it completes, deadlocks
  over a wake that wakes nobody (`lost_deadlocks`) and is illegal without the vtable
  (`no_vtable_illegal`). `mutations.py` breaks the operation that wakes the sleeper, one mutant per
  primitive. Its contract instance and its run must both fail.
* The program `mutexCounter` over the mutex (`IoOpen/IoMutexCounter.lean`): 4 under every schedule
  (`mutexCounter_spec`) and no error (`mutexCounter_safe`), for every start memory with the
  environment. A `const` global with an `Io.VTable` gives it (`env_of_global`). Mutants: no vtable
  (`no_vtable_illegal`), a wake that wakes nobody (`lost_deadlocks`, `lost_no_env`), no lock
  (`no_lock_races`).
* Negatives: `resolution(io)` calls through `clockResolution`, a slot without a contract. Its
  translation and its diagnostics fail with `no contract for std.Io.clockResolution`
  (`test_cli.py`). `resolutionPassed(io)` passes that slot's function to `callResolution`, whose
  call sees no slot. It is rejected by the function type of the slot. `IoOpen/IoSlotNeg.lean`
  states `roll_spec` with a client that knows only another slot, and `roll_spec` and `clock_spec`
  with a claim beyond the contract. All must fail at their obstruction.

`check.sh` translates the 0.16.0 and 0.17.1 exports with `registry.json` and `registry-futex.json`
(which open the slot types of `Io.VTable` for the environment, premise EXT-05). It checks the
proofs over both translations with only the standard axioms, compares the 0.17.1 translations with
the retained `IoSlot.lean`, `IoFile.lean`, `IoFutex.lean` and `IoPark.lean`, and runs the negatives.
