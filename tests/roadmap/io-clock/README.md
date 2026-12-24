# E03: std's clock slot over the OS

`Io.Threaded.now` is std's own implementation of the slot `now` of `std.Io`. `ioclock.zig` takes it from
the vtable that `Io.Threaded.io` returns and is translated with `--io-model translated`
(`IoClock/<version>/Gen.lean`, retained; Zig 0.17.1 and 0.16.0, x86_64-linux). The call goes through
`nowPosix` to `os.linux.clock_gettime`, whose meaning is premise OSK-01.

## Files

- `Clock.lean`: the slot meets the clock contract with order (`now_slot`,
  `ZigLean/Sep/Iface/ClockIface.lean`). Clients of every `Io` that meets it: the time between two reads
  of a monotone clock is not negative (`elapsed_spec`, `elapsedRaw_spec`), and on any clock only its
  range is known (`elapsed_any`). `elapsedThreaded_spec` is the client over the vtable of
  `Io.Threaded.io`.
- `Runs.lean`: kernel-computed runs in an OS whose wall clock is set back.
- `Limits.lean`: the start memory of the runs has the slot's state (`start`). `wallNow`, a slot that answers with the wall clock, meets no contract with
  order (`wall_no_clock`), and the client then gives a negative duration
  (`Runs.lean`, `elapsed_wall`).
  `Io.Threaded.now` meets no contract that includes a CPU clock (`cpu_no_clock`).
- `Neg.lean`: two claims beyond the contract, which have no proof.
- `Expected.lean`: the addresses of one version's translation.
- `mutations.py`: six changes of the translated code, each with another outcome of a run, and one change of
  the clock rule, which breaks its proofs.

`Clock.lean`, `Runs.lean` and `Limits.lean` are written for 0.17.1. The 0.16.0 files are them renamed
(`scripts/fixtures.py instance ... --subst V0_17_1=V0_16_0 --write` after an edit).

## Limits

- The premises on the OS are arguments of the theorems: the monotone clocks do not go back
  (`Env.ClockMono`), and every reading fits a `timespec`.
- One thread at a time holds the clocks' state (`clockOwn`).
- The clients' triples are partial: they push stack blocks (STK-01).
- `cpu_process` and `cpu_thread` are outside OSK-01. `clockResolution` has no contract, and a call
  through it is rejected.
- Only x86_64-linux is translated here.

```sh
lake build air2lean
bash tests/roadmap/io-clock/check.sh
python3 -B scripts/fixture-exports.py verify io-clock    # needs the patched compilers
```
