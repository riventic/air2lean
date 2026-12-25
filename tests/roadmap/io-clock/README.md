# E03: std's clock slot over the OS

`Io.Threaded.now` is std's own implementation of the slot `now` of `std.Io`. `ioclock.zig` takes it from
the vtable that `Io.Threaded.io` returns and is translated with `--io-model translated` for Zig 0.17.1
and 0.16.0 on x86_64-linux (`air/`; `IoClock/<version>/Gen.lean`, retained), aarch64-linux (`air-a64/`)
and aarch64-macos (`air-macos/`). The call goes through `nowPosix` to `os.linux.clock_gettime`, or to
libc's `clock_gettime` on macOS, whose meaning is premise OSK-01. std reads other clock ids on macOS
(`UPTIME_RAW` for `awake`, `MONOTONIC_RAW` for `boot`).

## Files

- `Clock.lean`: the slot meets the clock contract with order (`now_slot`,
  `ZigLean/Sep/Iface/ClockIface.lean`). Clients of every `Io` that meets it: the time between two reads
  of a monotone clock is not negative (`elapsed_spec`, `elapsedRaw_spec`), and on any clock only its
  range is known (`elapsed_any`). `elapsedThreaded_spec` is the client over the vtable of
  `Io.Threaded.io`. `threaded_state`: a slot that holds `Io.Threaded.now` is a clock slot as std's waits
  with a timeout ask for one (`IoClockSlot`, `ZigLean/Sep/Std/IoTimeout.lean`), at the clocks of OSK-01.
  `duration_ok`: those waits accept every duration up to 2^94 ns on such a clock.
- `Runs.lean`: kernel-computed runs in an OS whose wall clock is set back.
- `Limits.lean`: the start memory of the runs has the slot's state (`start`). `wallNow`, a slot that
  answers with the wall clock, meets no contract with order (`wall_no_clock`), and the client then
  gives a negative duration (`Runs.lean`, `elapsed_wall`). `Io.Threaded.now` meets no contract that
  includes a CPU clock (`cpu_no_clock`, `cpu_no_slot`).
- `Neg.lean`: two claims beyond the contract, which have no proof.
- `Expected.lean`: the addresses of one version's translation, the same on every target.
- `mutations.py`: six changes of the translated code, each with another outcome of a run, and one change of
  the clock rule, which breaks its proofs.

`Clock.lean`, `Runs.lean` and `Limits.lean` are written for 0.17.1. The 0.16.0 files are them renamed
(`scripts/fixtures.py instance ... --subst V0_17_1=V0_16_0 --write` after an edit). No file names a
target: `check.sh` compiles each version's files over the translation of each target in turn.

## Limits

- The premises on the OS are arguments of the theorems: the monotone clocks do not go back
  (`Env.ClockMono`), and every reading fits a `timespec`.
- One thread at a time holds the clocks' state (`clockOwn`).
- The clients' triples are partial: they push stack blocks (STK-01).
- `cpu_process` and `cpu_thread` are outside OSK-01. `clockResolution` has no contract, and a call
  through it is rejected.
- `Neg.lean` and the mutants are over the 0.17.1 x86_64-linux translation only.

```sh
lake build air2lean
bash tests/roadmap/io-clock/check.sh
python3 -B scripts/fixture-exports.py verify io-clock    # needs the patched compilers
```
