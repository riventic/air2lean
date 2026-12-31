# Host imports of a wasm module (E03, ENV-04)

`host_imports.zig` calls two of the three functions that the host of our production wasm module
supplies, `boxhub_log` and `boxhub_panic` (the third, `boxhub_rule_decide`, has no contract and is
rejected), the way that module does: a log sink that puts a scope before the
message, and a panic handler that hands the message to the host and then traps. The registry binds
both to `ZigLean/Env/Boxhub.lean` under premise [ENV-04](../../../docs/premises.md), at 32-bit
pointers. The boundary is described in
[env-boundaries.md](../../../docs/env-boundaries.md#host-imports-of-a-wasm-module).

`check.sh` translates the committed wasm32 AIR of Zig 0.17.1, 0.16.0, 0.15.2 and 0.14.1 and checks one
proof text over each translation:

* `HostProofs.lean`: `logRecord_spec`, `fail_spec`, `logShort_spec` and `logShort_long`, for every host
  that meets ENV-04;
* `Neg.lean`: other wordings of the premise, each refuted with a host.

What must fail:

* `test_cli.py`: a call without its row; a row of another import module; `rule_import.zig`, which also
  calls a host import that ENV-04 does not name; `python_call.zig`, which calls CPython's C API;
* `mutations.py`: a model that changes the module's memory, the 64-bit rows, and callers that drop the
  message, the `@trap()`, the limit or the record.

The AIR is made by `python3 -B scripts/fixture-exports.py export host-imports`.
