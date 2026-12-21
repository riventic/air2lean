# `std.Io` as an open interface

`ioslot.zig` under `--io-model translated` ([interfaces.md](../../../docs/interfaces.md#stdio)):
`std.Io` is the std struct `{userdata, vtable}`, and a call through its vtable is a call through
an open interface, proved against the slot's library contract.

* `roll(io)` reads one byte through `io.random`, the vtable's `random` slot, whose contract is
  the `std.Random` fill contract (`randomFillPre`/`randomFillPost`). `IoOpen/IoSlotSpec.lean`
  proves the die roll in 1..6 for every `Io` whose `random` slot holds a function that meets the
  contract (`roll_spec`).
* `Toy` implements the slot with a counter in its userdata. Its vtable is `Io.failing`'s with
  `random` replaced. `toyRandom_fill` proves that the translated `Toy.random` meets the contract,
  `toy_dispatch` that the dispatch at its address does for every environment, and `rollToy_spec`
  is the roll over the toy's `Io`. The slots without a contract hold std's failing functions.
  The closure cut leaves them out (`exports.json`, `io_vtable_cut` in
  `scripts/fixture-exports.py`), so they have no AIR.
* Negatives: `clock(io)` calls through `now`, a slot without a contract. Its translation and its
  diagnostics fail with `no contract for std.Io.now` (`test_cli.py`). `clockPassed(io)` passes
  that slot's function to `callNow`, whose call sees no slot. It is rejected by the function
  type of the slot. `IoOpen/IoSlotNeg.lean`
  states `roll_spec` with a client that knows only another slot, and with a claim beyond the
  contract. Both must fail at their obstruction.

`check.sh` translates the 0.16.0 and 0.17.1 exports with `registry.json` (which opens the slot
types of `Io.VTable` for the environment, premise EXT-05). It checks the proofs over both
translations with only the standard axioms, compares the 0.17.1 translation with the retained
`IoOpen/IoSlot.lean`, and runs the negatives.
