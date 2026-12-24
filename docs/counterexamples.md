# Counterexample bundles (P08)

`scripts/counterexample.py` turns a failing schedule execution or differential case into a self-contained bundle (schema 1, `qualified: false`). It also separates a reproduced failure from an outcome that automation could not decide.

```sh
# Enumerate, select the first complete failing execution, replay it, write the bundle (+ .receipt.json).
python3 scripts/counterexample.py search --example atomics --function mpRelaxed --node-cap 64 --output cx.json
# Bundle an execution of an existing scripts/schedules.py enumeration receipt.
python3 scripts/counterexample.py from-receipt --receipt schedules.json [--execution-index 2] --replay --output cx.json
# Bundle a case from a diff-report summary (replays only a case with an observed schedule witness).
python3 scripts/counterexample.py from-case --summary tests/diff/out/report.json \
  --example atomics --function mpRelaxed --input-index 1 --replay --output cx.json
# One-command replay of a bundle: exit 0 reproduced, 1 not reproduced, 2 unsolved, 3 setup/stale.
python3 scripts/counterexample.py replay --bundle cx.json
```

### Without Zig

```sh
# Search small inputs for a violation of a stated postcondition by evaluating the generated Lean.
python3 scripts/counterexample.py goal-search --example loops --function sumUpTo \
  --pre 'p0.toNat < 1000' --spec 'r = .ok (BitVec.ofNat 32 (p0.toNat * (p0.toNat - 1) / 2))' \
  --gen Gen.lean --output goal.json
# Replay a schedule bundle through the Lean interpreter (needs `lake build Concurrent ScheduleSearch` in tests/diff once).
python3 scripts/counterexample.py replay --bundle cx.json --interpret
```

`goal-search` appends a driver to a copy of `Gen.lean` and runs `lake env lean --run`: no native toolchain, no libm archive. `--spec` is a decidable Lean proposition over the parameter names (`p0`, `p1`, ...) and `r : Except Zig.Error T`; `--pre` filters inputs; both are elaborated with the example's namespace open, so they name its types and constructors (`{ x := p0.y, y := p0.x }`, `.red`, `Level.toBits p0`). Candidates are boundary values, a seeded cross product and a seeded sample (`--max-inputs`, `--seed`), smallest first. The first violation of a sampled domain is then minimized (below) and replayed in a fresh Lean process; only then is it a `counterexample` (contract `postcondition`).

**Value kinds.** Supported functions are sequential `Zig.Result` and `Zig.MemM` functions (the latter run from the program's start memory, `mem0 .fresh`, with distinct words that are not 0 if it reads the oracle, `scripts/start_memory.py`) whose parameters and result are values. `scripts/lean-eval.py` has one class per value kind the translator emits: integers of any width and signedness, `bool`, `void`, enums (exhaustive, with signed or sparse tag values, and non-exhaustive), structs, tagged unions, optionals, error unions, read-only slices (`[]const T` of a function that uses no memory, which the translator passes as `Array T`), floats of every width (`f16`, `f32`, `f64`, `f80`, `f128`) and vectors, nested in any way. A type is resolved by walking the generated Lean type and the function's AIR type table (`--air-dir`, default `tests/golden/<ex>/air`) together: the Lean declaration gives the names, the AIR gives signedness, tag values, error names and the slice item type, and a declaration that does not line up with its AIR type is rejected. Each class supplies the enumeration of its values, the row encoding and its Lean decoder, the Lean renderer, the Zig literal and the reader of a native result, so a nested type needs no code of its own. A value is written as the native harness renders it (`tests/diff/common.zig`): an integer, an enum's tag value, `{"field":…}`, `{"<active field>":…}`, `null` or the payload, `{"err":"Name"}` or the payload, a JSON array (also for a vector), a float as its bits (`"0x3f800000"`; `"nan"` reads as the canonical quiet NaN). Everything else is `unsolved: unsupported` with the reason in `source.detail`, never a guess: a pointer or slice result (a place, not a value), a place inside an optional, union, error union, slice or vector, a slice or `[*]T` of items holding places, a sentinel, `volatile` or `allowzero` pointer, an item type with its own storage dictionary, a slice result of a value function, an extern or packed union, a tuple, an untagged union, a type whose rendering would be ambiguous (`??T`, an error union of a struct with a field `err`), a concurrent function (`Zig.ConcM`), a function with an environment instance argument, and a named type without an AIR type table. Without an AIR type table only `BitVec n` (assumed unsigned, `signedness: assumed_unsigned`) and `Bool` resolve.

**Floats and vectors.** A float is compared by its bits, so `-0` and `+0` differ and a postcondition states `r = .ok ⟨0x3f800000#32⟩` or uses `Zig.Float` operations (`p0.isNaN`). The candidates of a float are the special values of its format (both zeros, the smallest subnormal and normal, `0.5`, `1`, `1.5`, `2`, the largest finite, infinity, a quiet and a signalling NaN) and seeded bit patterns. A NaN payload is never evidence: an input whose result or places hold a float is evaluated again with every NaN in the result and in the contents of the places replaced by other payloads (`A2LEval.nanVar`; the model holds a NaN stored in memory with its bits undefined, [floats.md](floats.md) §NaN in memory), and when the postcondition does not decide all of them alike the input is `unspecified`, not a violation; so is an input whose result the model leaves `.unspecified`. A search that finds only such inputs is `unsolved: unspecified_result`. On the native side a NaN result is read as the canonical quiet NaN, so the same rule applies there. A vector is a JSON array of its lanes.

**Places.** A function over places in memory (`*T`, `*const T`, `[]T`, `[]const T` of a `Zig.MemM` function, `[*]T` with its item count, and structs holding them; `T` a value kind without a place) runs on one input frame: a list of buffers and, per parameter, a value or a place `{"buf":i,"off":o}` (`"len":n` for a slice), the memory row format of the differential tests (`{"bufs":[...],"args":[...]}`). A buffer is either raw bytes or a list of items (`{"items":[...]}`) of the place's item kind. A `[*]T` parameter needs `--len PTR=COUNT` naming the integer parameter that holds its item count (`--len p0=p1`); without it, or for a `[*]T` reached through a struct, it is rejected. Several `[*]T` may share one count parameter. A place in a byte buffer (a differential row) must be aligned and inside it. Candidates cover the aliasing of the input domain: places in disjoint buffers (adjacent or with a slack byte), the same place, and overlapping windows of one buffer, smallest first. The driver allocates each buffer as one stack block after the globals (as `tests/diff/Diff.lean` `memOf` does), reads every place before the call and again after it, and binds them in the postcondition: `p0` is the contents before (an item value for `*T`, an `Array` of items for a slice or `[*]T`; a struct parameter `p0` gives `p0_data` for its field `data`) and `p0'` the contents after. `r` is the result. A function whose read of a place gives `.unspecified` (an undefined byte) leaves the input `unspecified`. The native replay builds the same buffers (aligned to 16, `forkCallBufs`), calls the function and reads back every buffer, and the postcondition is decided on the native result and buffers as on the model's.

**Places held in memory.** The item of a `*T` may itself hold places: a struct holding a slice or a pointer (a queue header `*Ring` holding its buffer `items: []u32`), a `*[]T`, a `*const *T`, at any depth. Each place an item holds is a place of the frame: it is named after its holder (`p0_items` for the field `items` of `p0`'s item, `p0_at` for the place a `*[]T` points to), chosen with its own item type (so the buffer of a queue and a `[]const u32` argument may be the same, overlapping or disjoint), and read through the holder's current item: `p0_items` is the contents of the place `p0`'s item points to before the call, `p0_items'` of the place it points to after it. An item holding places is the only item of its buffer, so no item of the input holds a place that was not chosen. The observation lists where each place stored in the buffers points (`"ptrs":[[buffer, offset], …]`, `null` for an address outside the buffers or an undefined pointer). On the native side the harness reports the address of every buffer; a stored pointer is relocated to `[buffer, offset]` (an address inside a buffer, or one past its end), the outcome agrees with the model's when the relocated places equal the model's and every other byte agrees (a stored word that points outside the buffers on both sides is compared as bytes, so it cannot agree with a model pointer), and the postcondition is decided on the native buffers with their places stored back as pointers. A native place outside the input buffers has no model value: the native postcondition is `undecided`, never a confirmation. A slice or `[*]T` of items holding places (one family of places per item), a held `[*]T`, a held place in a buffer of bytes (a differential row) and a pointer that is not a 64-bit word are rejected with the reason. A function declared inside a type (`Ring.push`, the Lean `Ring_push`) is found by its AIR name (`queue.Ring.push.json`) and called natively as `target.Ring.push`.

**Minimal input.** Rows are ordered by the size of their values (the magnitude of a number, the items and length of a slice, the fields of a struct), then by their encoding. When the whole domain was enumerated the first violation is the smallest (`source.minimization.status = smallest_of_domain`). Otherwise the search tried a sample, and the violation is shrunk: each round evaluates the inputs one step simpler (a number moved toward zero by a power of two, an optional set to `null`, a slice without one item, one field or item shrunk) and moves to the smallest that still violates the postcondition, until none does (`locally_minimal`: no input one shrink step below the reported one violates) or a round cap or a failed evaluation stops it (`round_cap`, `stopped_*`; the input reached so far is still an observed violation). A domain fully enumerated without a violation is `no_failure`; a bounded search without one is `unsolved: search_exhausted`, as are a timeout (`timeout`), a no-result (fuel) input (`bounded_no_result`) and a precondition no input satisfies. An elaboration error of the driver or spec is `setup_failure: lean_error`. Sequential `from-case` bundles of supported functions replay the same way (`replay.kind = lean_sequential`); that confirms the model side only, and the native line stays recorded evidence. `replay --interpret` runs `tests/diff/Schedules.lean` through the interpreter with the recorded schedule prefix as the oracle.

### With the Zig side

```sh
# Also run the native program on the violating input and compare (stock zig; $AIR2LEAN_ZIG or zig by default).
python3 scripts/counterexample.py goal-search --example loops --function scale --spec 'r.toBool = true' \
  --gen Gen.lean --zig-source loops.zig --native-zig /path/to/stock/zig --output goal.json
python3 scripts/counterexample.py replay --bundle goal.json --native-zig /path/to/stock/zig
```

`--zig-source` (on `goal-search` and `from-case`) adds `replay.zig_native` to a sequential bundle: the Zig file and its SHA-256. The Zig file must define `--function` as exactly one `export fn` or `pub fn`; an `export fn` takes integers, `bool`, floats and vectors of them only (it is called through its C-ABI declaration), any other value kind and every place needs `pub fn`. The replay re-derives the value kinds from the hashed `Gen.lean` and AIR document of the Lean request, writes each argument as a Zig literal of its kind (typed by the function's own parameter types, `std.meta.ArgsTuple`), builds `tests/diff/common.zig` plus that harness with `zig build-exe -OReleaseSafe -mcpu=baseline`, runs `forkCall` in a child process (as `scripts/diff.sh` does) and compares the outcome line with the Lean one by the differential rules: equal values, or a native panic kind and its `Zig.Error` constructor from `scripts/panic-policy.tsv` (`integerOverflow` and `overflow`). Both sides must reproduce for `replay.status = verified`. A native outcome that disagrees is `not_reproduced` (`unsolved: replay_not_reproduced`: a model, translation or host difference, never program-bug evidence); a failed native build or missing `zig` is `setup_failure: replay_error`; a changed Zig file, `Gen.lean` or AIR document is stale (`error`). `replay` exits 0/1/2/3 by the combined status.

**The postcondition on the native outcome.** When the request states a postcondition, agreement of the two outcome lines is not the last check. The native line is read as a value of the result type (or, for a panic, as the `Zig.Error` constructor of its kind) and bound to `r` in a fresh Lean process that does not call the model; the postcondition is decided on it (`replay.zig_native.postcondition.status`: `violated`, `holds`, or `undecided` when the line is no value of the type). The replay is `verified` only when the native program's own outcome violates the postcondition as the model's did; otherwise it is `not_reproduced`, so the case stays unsolved. `replay` prints `native_postcondition=…`.

`from-case --spec '<Prop>' [--pre '<Prop>']` states a postcondition for a sequential differential row of a function within the value kinds above. The model decides it on the row; a violation is the failure of the case (contract `postcondition`, `source.postcondition = violated`) and replays as above, with `--zig-source` also on the native outcome. A postcondition that holds leaves the differential verdict of the row, and one the row does not decide (a NaN, unspecified contents) is `unsolved: unspecified_result`, never a counterexample. A memory row (`{"bufs":…,"args":…}`) of a function over places is read as its input frame, so `p` and `p'` name the contents of its places before and after the call, and the native replay decides the postcondition on the native buffers too. For a function outside these kinds (allocators, an environment instance) `--spec` is refused with the reason; such rows, and memory rows without `--spec` or `--zig-source`, keep the row replay below, which confirms the differential outcomes only.

### Any sequential shape: row replay

`from-case --replay` of a sequential differential case over memory buffers without `--spec` or `--zig-source`, or of a function the Lean goal search cannot express (allocators, an environment instance), uses `replay.kind = diff_row`. It reruns the example's production runners on exactly the recorded input row: the example's own `tests/diff/<ex>/harness.zig` built with `zig build-exe -OReleaseSafe -mcpu=baseline` (stock zig, `--native-zig`) and the Lean runner `tests/diff/.lake/build/bin/difftest` (`--difftest`; `(cd tests/diff && lake build difftest)`), in a scratch directory where the row is the only input (every other function of the example gets an empty input file). `replay.status = verified` only when both fresh output lines equal the lines the differential run recorded, byte for byte; a fresh line that differs (a float bit, a libm result, a race) is `not_reproduced` and the case is `unsolved: replay_not_reproduced`, never program-bug evidence. A missing runner is `unavailable` (a `candidate`, exit 3), a failed build or a source or input row that changed since the bundle was written is `error`. Nothing is generated or re-derived, so exactly the shapes the differential test supports are covered, with its own panic-kind and value rendering; the check is that both sides reproduce the recorded outcomes, and that the model line is not a stale record. Concurrent cases keep the schedule replay (`--binary`/`--interpret`).

All builder commands exit 0 once a bundle is written, whatever its classification, and 3 on invalid or stale evidence. Read `classification` from the bundle or the `COUNTEREXAMPLE:` line.

## Bundle contents

| Field | Content |
| --- | --- |
| `input`, `input_sha256`, `input_index` | The decoded input row and the SHA-256 of its exact bytes |
| `schedule` | Full choice `prefix`, `options`, `choice_count`, `fuel` and execution index (a witness prefix padded with the oracle's default zeros) |
| `observed` / `native` | Typed model observation (`kind`, wire `line`); for differential cases also the native one |
| `contract` | Violated contract: `no_illegal_behaviour`, `no_deadlock`, `no_safety_panic` (schedule failures, by model kind) or `native_correspondence` (differential mismatch) |
| `location` | Root function, AIR files, callees and spawned workers (`comptime_fn`, at most 64), and `candidate_sites` (at most 200) |
| `replay` | Embedded replay `request` (no `expected`; the CLI compares kind, line and options itself), `expected`, `command`, `status` |
| `sources_sha256` | Digest of the runner/runtime source fingerprints. A stale bundle is refused before the model runs |

### Localization limits

The model reports only the `Zig.Error` constructor, not the faulting instruction, so `candidate_sites` is a candidate set, not an exact fault site. Each site and function carries `source_span` and `source_span_status` in the exporter-provenance format of [diagnostics.md](diagnostics.md): `statement` (nearest preceding `dbg_stmt` in the instruction's own inline scope; `{file, module, line, column}`), `declaration` (function-level, or before any `dbg_stmt`; `column: null`) or `unavailable_in_AIR` (`source_span: null`: older exports without `src`, or an inlined body without its callee's `src`). `location.source_map` is `exact_statement` when any visited function exports `src`, else `unavailable_in_AIR`. Spans are statement-granular, not a source-correspondence claim. A site inside an inlined call is exact when the callee exports its own `src`: `source_span` and `zig_line` are the callee's statement and `zig_file` is the callee's file. Every inlined site also lists `inline_chain` (each enclosing inline block, outermost first: `call_site`, the span of the statement that holds the call, its `call_site_status`, and `callee_span`, the callee's declaration) and `call_site_span` (the innermost call site), so a site whose own span is `unavailable_in_AIR` (a nested inline block without `src`) is still placed at where it is reached from. Without `src`, the old approximation below remains. `candidate_sites` lists every instruction that could raise the observed failure:

- `illegal`: memory accesses (plain, atomic, `memcpy`/`memset`), `rem`/`mod`, and `free`/`destroy` calls.
- `deadlock`: calls to `join`/`wait`/`timedWait`/`lock`/`lockShared`.
- `model_panic`: noreturn panic-handler calls whose `scripts/panic-policy.tsv` constructor matches, plus the matching checked arithmetic.

A differential value mismatch is `function_only`. A goal-search violation is `function_only`, unless the violating run is itself an `illegal` or `model_panic` outcome: then the sites of that failure are listed (a postcondition that fails because `a * b` overflows names the `mul_safe` statement). `zig_line` is the span line for an uninlined `statement` site; otherwise it is `fn` declaration line + `dbg_stmt` line − 1 (nearest preceding statement), so it is approximate. Inside a `dbg_inline_block` the call-site line is kept and the site is marked `inlined`. Std functions have no Zig line.

## Residual goals

A goal that `fsym` leaves is an unsolved proof obligation, not a counterexample. Its origin in the
`fsym` report (`set_option fsym.report true in fsym`, [proof-automation.md](proof-automation.md))
names the AIR instruction of the command it stopped at (`origin.air`, ledger row
`residual-air-site`), and `scripts/residual-sites.py` maps it to the Zig line:

```sh
air2lean <air-dir> -o Gen.lean --source-map-json Gen.source-map.json …   # the walked translation
python3 scripts/residual-sites.py lean-output.txt Gen.source-map.json Gen.lean [--json]
```

The sidecar must belong to that translation (`semantic-fingerprints.py`'s check of the profile
header and declarations); a stale one is rejected, since its IDs could name other instructions.

The carrier is the generated code itself. The translator binds every command's result to `i<id>`
(`_i<id>` when nothing reads it, as a store's or a local's `modify`), the canonical ID of its
AIR instruction. The program normal form keeps these names where it rebinds a continuation (`runBindNaming`, `liftBindNaming`,
`bindAssocNaming`, `bindMapNaming` and `mapBindNaming` in `ZigLean/Sep/Fsym/AutoRules.lean`).
`Report.record` reads the binder of the stopped command's continuation on the walk's head
(`inst`) and, from the same step, the locals structure its value is packed with (`pure (i<id>,
s)`, the step `StateT.run` makes of the command; `locals`, which names the function, and so the
ID space of an inlined callee or a loop body). The sidecar's `locals` and `sites` (`air2lean-source-map-v4`,
[stable-generation.md](stable-generation.md)) give the AIR function and the instruction's
location after the translator's rewrites (`Diagnostics.siteTable`, the spans of
[diagnostics.md](diagnostics.md)).

A command that ends its block has no binder, so it carries its ID itself. The error of a panic
call, `unreach` or `trap` is `Zig.Error.site <fn>Locals <id> e`, which is `e` (reducible: the
rules about `throw e` pass it through), and a loop's body is the definition `<fn>.loop<id>`. So
the residual of a reachable panic (`panic_not_refuted`) names the panic's line, and that of a
loop without an invariant the loop's.

Every step fails closed: it reports no instruction with a reason, never another instruction.

| Case | Report |
| --- | --- |
| another command that ends its block (hand-written: no continuation) | `air.reason: no_continuation` |
| the binder is not generated: a hand-written command, or a rewrite that did not keep the name | `air.reason: unnamed_binder`, `air.binder` the name found |
| the step does not pack the value with a locals structure (a `Zig.Result` function has none, so its instruction IDs name no function; a continuation normalized further) | `air.reason: unknown_function` |
| a function or ID that the sidecar does not hold (another translation) | `function_not_in_sidecar`, `instruction_not_in_sidecar` |
| an export without `src` (schema 11) | the instruction, `unavailable_in_AIR` and the AIR's `nearest_dbg_line` (relative to the declaration of its inline scope); no absolute line |

Exports without `src` get no line from a search of the Zig source for the declaration (as the
older bundle approximation does): spans come from `src` only. The goldens are schema 12; the
fixtures that are not are in engine-ledger row `golden-schema-12`.

## Classification

`verdict()` is the only mapping from outcome to verdict. It is kept in one function so that it can move to the V06 outcome taxonomy:

| `classification` | When |
| --- | --- |
| `counterexample` | A failure kind (`illegal`, `deadlock`, `model_panic`, differential `mismatch`/`illegal_exclusion`) that a fresh replay of the recorded prefix reproduced exactly. Only this sets `is_program_bug_evidence` |
| `candidate` | A failure was observed but not replayed: `--no-replay`, binary missing, or a sequential differential case (`replay.command` reruns `scripts/diff.sh` and needs Zig) |
| `unsolved` | `timeout`, `replay_timeout`, `replay_not_reproduced`, `search_cap`, `enumeration_truncated`, `prefix_cap` (incomplete failing trace), `bounded_no_result` (fuel), `unspecified_result`, `host_difference`, `unsupported` |
| `no_failure` | A matching differential status, or a complete, untruncated bounded tree without a failing or no-result execution. It is bounded evidence only, not a proof |
| `setup_failure` | Input or native-harness failure, or a replay process error |

A timeout or cap is never a program bug, even when the receipt recorded a failure before the limit was hit: the replay must reproduce the failure. An observed failure is still a counterexample when the surrounding tree was truncated, because coverage limits do not weaken a reproduced execution.

## Validation

```sh
python3 -I -B tests/roadmap/counterexamples/test_counterexample.py
# Goal search and Zig-free replay (the seeded-loop class needs `lake build ZigLean air2lean`; no Zig). With
# AIR2LEAN_ZIG_AIR and AIR2LEAN_ZIG_NATIVE (as below) also the value-kind fixture native/shapes.zig:
python3 -I -B tests/roadmap/counterexamples/test_goal.py
# Real export (I05 spans) and the native Zig replay. Needs a patched zig that carries the I05 exporter,
# a stock zig, and `lake build ZigLean air2lean`; skipped otherwise:
AIR2LEAN_ZIG_AIR=/path/to/zig-air/bin/zig AIR2LEAN_ZIG_NATIVE=/path/to/stock/zig \
  python3 -I -B tests/roadmap/counterexamples/test_real_export.py
# After `(cd tests/diff && lake build schedules)`:
python3 -I -B tests/roadmap/counterexamples/test_e2e.py [path/to/schedules]
```

The unit suite mocks the model process. Positive controls cover a replayed race with prefix, contract and Zig-line sites, panic and deadlock site selection, and replay exit statuses. Negative controls cover a search timeout, a replay timeout, an unreproduced replay, truncated and no-result trees, prefix-capped failures, a replay error, the verdict table, capped and stale differential cases, and an unreplayed sequential mismatch.

The end-to-end test runs the real atomics model. `mpRelaxed`'s relaxed message-passing data race replays as an `illegal` counterexample, with candidate sites at `atomics.zig:43` (reader) and `:20` (writer). `mpRelAcq` is `no_failure`; `--fuel 2`, `--node-cap 1` and a 1 s timeout on `stackPush` (which takes more than 2 minutes at node cap 2000) are `unsolved`, and their bundles do not replay successfully.

`test_real_export.py` exports `tests/roadmap/counterexamples/native/loops.zig` with the patched compiler (`native/export.sh`, a compiler without the I05 change fails it on purpose), translates it, and checks the reports against the real file: the off-by-one `sumUpTo` counterexample (`input = [1]`) carries the declaration span of `export fn sumUpTo`, and the overflowing `scale` counterexample carries the `mul_safe` statement span at the line and column of `*` in `return a * b;`, with the headline naming `loops.zig:<line>`. In both, the native program built from the same file gives the same outcome (`{"ok":1}`; `integerOverflow` against `Zig.Error.overflow`). A native source that disagrees leaves the violation unsolved. The unit class `NativeReplay` in `test_goal.py` covers the comparison and failure mapping with a fake `zig`. Sequential only: schedule bundles keep the `schedules` binary replay.

`test_goal.py` also covers the value kinds. `Kinds` checks the type model without Lean: one resolution for every kind and nesting, the reason of every rejection, the row encoding, Zig literals, native-result reading, finite and unbounded domains, and the shrinking. `Shapes` runs `native/shapes.zig` end to end (patched compiler, `air2lean`, Lean, stock zig): per kind (struct, optional result and parameter, error union, enum, enum with signed tag values, slice, tagged union, a nested struct in the memory monad, an `f32`, a `@Vector(4, u8)`, two `*u8` that may alias, a written `[]u8`, a `[*]u8` with its count, a struct holding a slice) a function with a seeded bug yields a counterexample at its smallest violating input, no input one shrink step below violates, and the native program returns the same value and itself violates the postcondition; the correct twin of each reports none (`no_failure` for an exhausted domain, else `unsolved: search_exhausted`); a native source without the bug leaves the violation unsolved; a NaN result is never a counterexample; a pointer result is rejected with the reason. `Kinds` also checks the input frames (the aliasing candidates, the memory row encoding, the native harness) and that the float and buffer renderers of the driver equal those of `tests/diff/Diff.lean`.

**A failed queue check.** `Queue` (same requirements as `Shapes`) exports the queue of `tests/roadmap/queue-adt/queue.zig` (P04/P06; every operation takes a header `*Ring` or `*Shift` holding its buffer) and one Zig counterpart of each seeded mutant of `tests/roadmap/queue-adt/mutants.sh` whose proof fails because the program is wrong (`ring-push-no-wrap`, `ring-pop-no-wrap`, `shift-pop-no-move`). The postcondition is the queue contract `Zig.QueueImpl` (`Pushed`, `Popped`) stated over the window of the buffer that the header describes (`QueueAdt.ring`; the first `len` cells for `Shift`), under the representation's invariant as the precondition. Each mutant yields a counterexample at a locally minimal queue that the native program reproduces and itself violates; the correct queue yields none (`unsolved: search_exhausted`). The statement mutant `pushall-capacity-premise-dropped` has its counterexample too: without room for every item, `pushAll` does not push them all; with the premise there is none. Kinds checks held places without Lean (`test_places_held_in_memory`: names, candidates, the harness's buffer order and addresses, the driver's reads through the holder; `test_native_places_are_relocated`).

`test_row.py` (`RealPostcondition`, and `from-case --spec` with stand-ins) decides stated postconditions on rows of the committed `basic`, `variants`, `options`, `errors`, `floats`, `vectors`, `slices` and `pointers` examples (memory rows with aliased pointers and a struct behind a pointer), on the model and on the native outcome. It also covers the row replay: stand-in `zig` and `difftest` programs drive the request shapes, the scratch inputs (only the selected function has a row), every failure mapping, staleness and the `from-case` integration, and a real class runs the committed `slices` (memory buffers, a safety panic) and `basic` harnesses with the built `difftest` (skipped without them; a forged model line is `not_reproduced`).
