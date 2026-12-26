# Registry models at the target's pointer width (E01, E03)

A registry row states its implementation, contract and evidence as families over `Zig.PtrWidth`
(`"pointer_width": "target"`, [docs/external-models.md](../../../docs/external-models.md) §Pointer
width), and the translation takes them at the width of its profile. `registry_width.zig` calls two
functions without AIR:

* `extern fn fill_bytes(ptr: [*]u8, len: usize, byte: u8) usize`: a pointer, a length and a result
  that is a length (`extern:fill_bytes`, premise EXT-03);
* `filler.fill(buf: []u8, byte: u8) void`: a slice (`filler.fill`).

`FillModel.lean` has the two models, each proved once for every width. `check.sh` translates the
committed AIR for wasm32-freestanding and x86_64-linux of Zig 0.17.1, 0.16.0, 0.15.2 and 0.14.1 with
these models and proves the clients `clearTail` and `clearAll` over each of the eight translations by
one text (`WidthProofs.lean`, `fsym`).

What must fail:

* `test_cli.py`: a row of the other width, a row of the 64-bit model on wasm32, a 64-bit length or
  result in a wasm32 row, and `host_import.zig`, a wasm32 module that calls a function of its host
  without a row (`CALLEE_EXTERN_UNBOUND`);
* `mutations.py`: a binding at the 64-bit width in a wasm32 translation, a model that writes one byte
  less than its contract says, and a caller that passes the length of the whole buffer.

`fill_bytes` is a symbol that the linker resolves, not a function that a WASM host supplies at
instantiation. Premise ENV-04 covers two of those, by name
([host-imports](../host-imports/README.md)); every other one is rejected. The AIR is made by `python3 -B scripts/fixture-exports.py export
registry-width`.
