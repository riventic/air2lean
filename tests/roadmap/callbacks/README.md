# Callback and function-pointer contracts (E02)

`callbacks.zig` declares `extern fn ext_visit` and takes its address, in a vtable
(`ext_ops`) and as a callback; `async_cb.zig` calls a callback from a spawned thread.
`observers.zig` has the loops of P09: an exit at the
callback's answer with a value, two calls in an iteration, a function pointer loaded again at every item,
and two that are refused (`ignores` for a callback that may ask to stop, `counts`).
`air/<version>`, `air-async/<version>` and `air-observers/<version>` are their patched-compiler exports for Zig 0.17.1,
0.16.0, 0.15.2 and 0.14.1, declared in `exports.json` and pinned by `exports.lock.json`
(`scripts/fixture-exports.py`). `registry-<version>.json` and
`registry-async-<version>.json` bind `extern:ext_visit` to `CallbackModel.lean`'s opaque
`visit` with the contract `contract` (assumed evidence, EXT-02/EXT-03; the async registry adds
the footprint that EXT-04 requires): given a writable `u32` context, a call fails only with a
stack overflow and its memory is a `u32` store to the context, up to the access log; given any
other context, it may throw `.illegal`. The proofs use the weaker callback contract
`visitCallback` that every target of the type meets (`contract_weaker`).

No proof states a loop invariant: a walk is over the replayed program (`Zig.replay`,
`ZigLean/Sep/Iface/Replay.lean`), so it speaks of every returning run from every memory, and the invariant of
a loop of contracted calls is the library's. `ObserverProofs.lean` uses `askCallback`, the weaker contract
whose callback may ask to stop.

`check.sh` translates every version, keeps the 0.17.1 translations as `Callbacks/Gen.lean`,
`Callbacks/Async.lean` and `Callbacks/Observers.lean`, checks `Callbacks/Proofs.lean` and
`Callbacks/ObserverProofs.lean` against every version's translations, checks `Callbacks/Proofs.lean` and `Callbacks/AsyncProofs.lean` against
them, requires the contract evidence to be the only assumption, and runs `test_cli.py`
(unbound address, template, signature and library mismatches, the footprint requirement in a
concurrent program, a signature whose result differs from the binding). It also runs the AIR
interpreter beside the generated code on every version (`Interp.lean`), with `VisitModel.visit` as the
model: a call through the model's address, a function's and four other ones. See docs/external-models.md §Binding call sites to contracts.

Re-export (every version; `verify` compares a fresh export without writing):

```sh
python3 -B scripts/fixture-exports.py export callbacks
```
