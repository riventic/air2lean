# compiler_rt's software float routines (Q02)

`--float-semantics compiler-rt` states what compiler_rt computes on x86_64-linux at the baseline
CPU, bit for bit ([docs/floats.md](../../../docs/floats.md)). A baseline build has no FMA instruction, so it
calls compiler_rt whatever CPU it runs on; the native rows and the mutants need no special host.

- `cases.txt`: `f128` `*`, `/` and `@sqrt`; `@mulAdd` in every format; `f80` `@rem`, `@floor`, `@ceil`
  and `@floatCast` to `f16`. Most rows are inputs where compiler_rt is not correctly rounded or
  differs between Zig versions, chosen from 11100 random ones.
- `rt_floats.zig`, `expected/<version>.txt`: the native results of stock Zig 0.14.1, 0.15.2, 0.16.0 and
  0.17.1, equal in Debug and ReleaseSafe.
- `RtFloats.lean`: rendered from them; the model function of each version gives the native result, by
  `decide +kernel`.
- `mutations.py`: mutants of each port (`ZigLean/Float/CompilerRt.lean`, `Ops.lean`): the correctly rounded
  operation, the other version's rule, a bound off by one. Each fails RtFloats.lean in a row of its
  operation.

Finding: 0.17.1's `fma` returns an addend that is a power of two although the product changes the
rounded sum ([upstream draft](../../../docs/upstream/compiler-rt-fma-power-of-two-addend.md)).

```sh
bash tests/roadmap/compiler-rt-floats/check.sh                                  # under build-guard
# Repeat the native rows, on x86_64-linux or on the Mac through Docker (docs/rosetta.md):
AIR2LEAN_ROSETTA=1 bash -c '. scripts/rosetta.sh; python3 -B tests/roadmap/compiler-rt-floats/rt_floats.py native <stock zig>'
```
