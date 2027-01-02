# User external models and contracts

`--model-registry registry.json` binds selected direct external calls to project-supplied
Lean models. The API admits acyclic, fully checked signatures and uses `Zig.MemM` for every
external model, including models that preserve memory. Unknown calls still fail. A binding may
also be reached through a function pointer (`&ext_visit` in a vtable or passed as a callback)
and from a concurrent program when it declares a footprint; both are described in "Callback
contracts (E02)" below. Calls through an interface value that the caller supplies are opened by
the registry's `interfaces` array ("Open interfaces (EXT-05)" below). Noreturn calls and comptime worker targets stay outside the API. Built-in allocator/thread/clock recognition is
one typed table, `stdModels` in `Air2Lean/StdModels.lean`: each row is a qualified std name,
its typed model (or rejection reason), its Zig-version qualification and its semantic
dependencies (the `ZigLean` declarations its emitted term may use). The checker, emitter,
memory/concurrency analysis, diagnostics and this registry all consult that table; adding a
built-in model is one row plus its typed signature and emission cases, not a new name test.
This API cannot override those models or translated AIR, and a translated AIR function that
reuses a built-in std model name is rejected.

A project cannot hand-model other std code either (W4 of the
[models audit](architecture-audit/models.md)). A binding whose symbol starts with a top-level
`lib/std` namespace (`mem.`, `heap.`, `fmt.`, `Io.`, `posix.`, ...; `Identity.stdNamespaces`) is
rejected unless it is one of the OS primitives in `osPrimitiveBindings` (`os.linux.read`,
`write`, `close`, `readv`, `writev`, `mmap`, `munmap`, `mremap`, `clock_gettime`, the futex calls,
`sched_yield`, and `posix.mmap`/`munmap`/`mremap`): everything above them is translated from
its source or is a reviewed `stdModels` row. The template does not offer such a symbol. The
match uses the callee's module identity (B1, `Air2Lean/Air/Identity.lean`): a binding is std
code exactly when its module is `std`, so a user module named like a std namespace
(`posix.zig`) may be bound, under its key `root:posix.helper` (docs/air-json.md §Identity). A legacy export without module identity falls back to the first
name component and refuses such a user module too (`projectStdBinding?`).

Generate an authoring template from checked AIR first:

```sh
air2lean AIR_DIR -o registry.json --namespace My.Program --model-registry-template
```

The template records each missing direct symbol, its complete normalized profile, and
canonical argument/return shapes. Shapes include signedness, recursive child types, named
aggregate fields, error sets, ABI sizes/alignments/offsets, pointer alignment and pointer
flags. Local type IDs do not determine identity. The `type` string is the normalized Lean
`Ty` representation in registry schema 1; regenerate templates after changing that format.
No accepted implementation or contract is supplied by a template: fill every missing field.

Registry JSON uses the shared strict parser: duplicate decoded keys, oversized numbers or
exponents, more than 528 nested registry JSON containers and inputs over 64 MiB are rejected. AIR retains
its 128-container default. The CLI
bounds registry-file reads before constructing a UTF-8 string.

Schema 1 deliberately retains expanded tree-shaped JSON. Completed type memoization avoids
revisiting shared children, while expanded-cost accounting rejects more than 65,536 JSON
nodes or 1,048,576 UTF-8 bytes and nesting beyond 256 type nodes along any expanded path. Repeated DAG edges count
again toward serialized cost. These limits and the cycle check apply to every type that the
argument and return types of a binding (or of a template entry) reach, at every call site. A
binding whose signature reaches a recursive type (`*Node` with `Node = struct { next: *Node }`) is
rejected before output, with a diagnostic that names the calling function and the model. Every
other type of the program is outside the registry: a program may use recursive types that no
binding reaches, as it may without a registry. This is a bounded extension interface, not a
general V05 fix for all translator traversals.

Each entry must add these fields:

```json
{
  "import": "My.Models",
  "implementation": "My.Models.identity",
  "contract": "My.Models.identityContract",
  "trust": "proved",
  "proof": "My.Models.identityEvidence",
  "termination": "total",
  "errors": [],
  "effects": "preserves",
  "dependencies": []
}
```

Keep the template's `symbol`, `signature` and `profile`. Profiles use the AIR parser and must
match all input facts and the Zig version exactly. Legacy AIR requires the complete explicit
`legacy-abi64-le` normalized record; a legacy binding is only qualified for that reference
model, with its unavailable target facts still unverified. No wildcard names, versions,
layouts or profiles exist. Duplicate/unused bindings, missing fields, invalid Lean identifiers,
unknown policy values and incompatible same-name signatures are rejected before writing output.

A known byte sentinel is part of the exact signature layout (`sentinel_byte` as a JSON
number). A binding for `[:0]u8` cannot be reused for `[:42]u8` or missing byte metadata.
Legacy signatures with no byte value retain their old serialized shape; newly exported
known values require a fresh checked template. Runtime pointer/slice representations remain
shared, so imported contracts still supply the actual memory and sentinel invariants.

Models receive a right-associated tuple of arguments (one argument stays its own type;
zero arguments use `Unit`) and return `Zig.MemM Result`. The imported contract has type
`Zig.External.Contract Args Result`. Generated aliases check those types; generated evidence
checks `contract.Holds termination errors effects implementation`. `errors` names allowed
`Zig.Error` safety failures. Returned Zig errors are values (`Except Zig.ErrName Payload`) and
must be constrained by `post`; divergence is separate. `total` excludes divergence within
`pre`; `partial` requires the contract's divergence predicate. Every successful step proves
`post`, the declared state frame, preservation of the existing access log, and permission for
every new `FootprintEntry`. `preserves` additionally requires equality of the entire before
and after state. `tracked` requires the explicit access and frame predicates; it never
manufactures empty effects. The frame predicate must state allocation/lifetime and other
observable state requirements for the chosen model.

Memory on failure is erased by the existing `StateT Mem Result` runtime. Failure predicates
therefore see the initial memory and safety error, not a fabricated final state. Contracts
cannot use this interface to claim failure-state mutation/ownership preservation. Models of
real foreign libraries, devices, clocks or operating systems need separate correspondence
and environment premises; no shipping-binary theorem follows from registering a Lean model.

`trust: "proved"` requires an imported proof identifier and emits a theorem obligation.
`trust: "assumed"` forbids a proof field and emits a named explicit axiom with the same complete
typed obligation. When bindings are present, the generated `-- air2lean-models:` JSON marker reports these assumptions
separately from selected runtime semantics and preserves semantic dependencies, profile and
signature. Without bindings, output has only the existing profile header before the Lean body. A proved entry is reported as `proved-obligation` until the generated source is
kernel checked. Kernel elaboration checks the obligation's type; imported axioms/dependencies
must still be audited (for example with `#print axioms`) before claiming implementation
verification. `dependencies` is the project's explicit semantic dependency inventory, not an
automatically inferred proof-dependency closure. Each entry must be unique and name another
binding in the same registry, a modelled built-in std model qualified for the binding's Zig
version (for example `Thread.join`; `os.linux.futex_4arg` needs 0.15.2 or later), or
a Lean identifier. A rejected std name (`Io.futexWaitTimeout`) and any cycle between bindings,
including a self-dependency, are rejected before output is written.

## Memory footprints (E01)

An entry may add an optional `footprint`, bound to the same exact symbol and signature:

```json
"footprint": {"reads": [], "writes": [0]}
```

Each list holds zero-based parameter indices; every listed parameter must be a pointer or
slice at every call site. Indices must be in range, unique, and not both read and written.
`preserves` bindings cannot list any index. Unknown footprint keys are rejected. A declared
footprint becomes part of the generated obligation:

```lean
def air2lean_model_0_footprint : Zig.External.Footprint (Args) where
  reads := fun _ => []
  writes := fun args => [Zig.External.Region.block args.1]
theorem air2lean_model_0_evidence :
    air2lean_model_0_contract.Holds ... ∧ air2lean_model_0_contract.Respects air2lean_model_0_footprint
```

`Contract.Respects` (in `ZigLean.External`) requires two things. Every access the contract
permits must fall in a written region, or be a non-write access to a read region. The
contract's frame must also leave every block outside the written regions unchanged. A
footprint therefore excludes allocating or freeing other blocks; models that allocate or
free declare no footprint. Clients use `Contract.frame_outside` (blocks outside the writes
stay unchanged) and `Contract.accesses_within`. A `proof` must prove the conjunction.
`assumed` bindings emit it as one axiom. The report's `footprint` field is `null` when
none is declared.

**Recorded footprints (EXT-04).** No parameter names the bytes that `readv` accesses: the iovecs in
memory do. Such a model declares

```json
"footprint": "recorded"
```

and its `proof` proves `contract.Holds ... ∧ Zig.External.Contract.Recorded implementation`
(`ZigLean/External/Recorded.lean`, the exact statement in [EXT-04](premises.md#ext-04)): the entries
that the model itself adds to the access log name every byte that it changes and every byte that its
result depends on, except the bytes of `const` globals, which nothing writes. The entries are plain
reads and writes of bytes that the thread may access. A model that asks the host or changes it leaves
the SC order (`Mem.leaveSc`, ORD-07). A run that ends with an error other than `.illegal`, or never,
depends on no byte without a race check either. The lemmas `RecordedRun.load`, `loadBytes`,
`loadDiscardBytes`, `storeBytes`, `claimRange`, `hostStep`, `ofView` and `bind` assemble the proof
from the model's steps. In a concurrent program the generated call then claims nothing. The registry
rejects the field with `trust: "assumed"`, because nothing else checks the model's accesses.
`tests/roadmap/models/Recorded.lean` shows models without such a proof: one that reads or changes a
byte without an entry, frees a block, adds an unchecked or atomic entry or one on a dead block or
another thread's `errno` cell, waits for ever on a byte that it did not record, asks the host on the SC
order, or depends on state that no entry names. A volatile parameter still needs `footprint.writes`, so it excludes `recorded`.

**Volatile parameters (L13).** A binding is the only declared contract for a device access
([volatile-effects.md](volatile-effects.md)). Every direct volatile pointer parameter must be
listed in `footprint.writes`, because a device read can change device state. A volatile pointer
nested inside a parameter (a field, a payload or a pointee) is rejected. Volatile pointers in the
return type are allowed; the caller's accesses through them are checked.

`tests/roadmap/models/Fill.lean` defines `fill(buf: []u8, value: u8)` with footprint
`writes: [0]`, together with its proved evidence. Its client `client_fills_both` calls fill on
two separate buffers. Using only the contract and footprint, it proves both buffers are
filled: the first stays filled because the second call writes only its own block. The
registry test generates `fillClient` from a registered binding and proves the same fact
through the generated obligation (`FillGenerated.lean`). An assumed variant
(`FillAssumedGenerated.lean`) also checks, but its theorem rests on the binding axiom.

## Pointer width

The signature in a row is that of the row's target: a `usize` is `Ty.int false 32` with 4 bytes on
wasm32, a pointer has 4 bytes, a slice 8. The Lean declarations say for which pointer width they are
stated with the optional field `pointer_width`:

| `pointer_width` | The row's `implementation`, `contract` and `proof` | Accepted on |
|---|---|---|
| absent, or `64` | declarations of the 64-bit model | 64-bit targets |
| `"target"` | families over `Zig.PtrWidth` (first explicit argument) | every target |

A family is taken at the profile's width: the generated wasm32 module has
`_root_.My.fillContract Zig.PtrWidth.w32`, the x86_64 one `… Zig.PtrWidth.w64`. In it a `usize` is
`BitVec w.bits`, a pointer in memory is encoded by `ptrEnc w`, and a slice parameter is
`Zig.External.SliceAt w` (`Slice32` or `Slice`):

```lean
def fillBytesContract (w : Zig.PtrWidth) :
    Zig.External.Contract (Zig.Ptr × BitVec w.bits × BitVec 8) (BitVec w.bits) where …
```

A 32-bit target accepts only a family, and the template for one writes the field. A 64-bit
declaration would often fail there by its type (`BitVec 64` for a length of 32 bits), but not always:
a model with only pointer parameters has the same type at both widths, and one that loads a pointer
through its parameter would read 8 bytes where the program has 4. Rejected before output is written:
a row without `"target"` on a 32-bit target, a row whose profile has another pointer width than the
program, a signature with a `usize` or a pointer of another size (the diagnostic names the
parameter), another value of the field, a std OS primitive on a 32-bit target, and a semantic
dependency on a std model that is stated for 64 bits only.

The translator does not check that a family uses its argument. `fun _ => c` over a 64-bit contract
`c` with only pointer parameters is accepted, and the row then claims that contract at 32 bits. As
for every row, the author answers for what the contract says about the target.

`tests/roadmap/registry-width` binds an extern function of a pointer and a length, and a function
that takes a slice, on wasm32-freestanding and x86_64-linux for all four Zig versions: one model
file, one proof text by `fsym`.

## Extern functions

A call to an extern function (`docs/air-json.md` §Extern calls) has the callee
`extern:<symbol>`: its linker symbol, never the name of a Zig declaration. A registry entry
binds it only with that `symbol` and an `extern` object:

```json
"symbol": "extern:abs",
"extern": {"library": "c", "premise": "EXT-03"}
```

`library` must equal the declared library (`extern "c" fn` gives `"c"`, a plain `extern fn`
`null`) at every call site. `premise` names the premise (`docs/premises.md`, for example
EXT-03 or an OS-specific one) under which the model stands for the real primitive; the
registry report and the `-- air2lean-models:` header carry it. The `extern` object is required
for an `extern:` symbol and forbidden for any other. A symbol that the AIR set also defines
(`export fn`) cannot be bound to a model, since the linker resolves it to that definition; without either the program is rejected with
`CALLEE_EXTERN_UNBOUND`. The template (`--model-registry-template`) lists each unbound extern
call with its library filled in and no premise. `tests/roadmap/extern-calls` binds
`extern "c" fn abs` this way (`registry.json`, `ExternModel.lean`).

## Callback contracts (E02)

`ZigLean.External.Callback` extends the contract layer to function-pointer parameters. A
callback is the model `Ptr × Args → MemM Result`. The first component is the captured context
pointer, which is always passed explicitly. A `CallbackContract Args Result` holds these fields:

- `contract`: a `Contract (Ptr × Args) Result` with pre/post, frame, access, failure and
  divergence over the context and the arguments, plus `termination`, `errors` and `effects`.
- `reads`: blocks the callback may read but not write.
- `reentrancy` and `reentry`. A `.forbidden` callback never calls back into its caller. An
  `.allowed` one lists in `reentry` the caller-owned blocks that a nested call may write.
- `cancellation` and `stop`. `stop` marks the results that ask the caller to stop, for example
  `false` or a returned Zig error. A `.never` callback returns no such result.

Its footprint is fixed: it writes the context block and the `reentry` blocks, and reads `reads`.
`CallbackContract.WellFormed` checks the rules that do not depend on an implementation:

- a forbidden callback lists no re-entry blocks;
- a never-cancelling callback's postcondition excludes every `stop` result;
- the context is borrowed: a call that starts with the context live leaves it live;
- `contract.Respects footprint` holds.

`CallbackContract.Holds cc impl` adds `contract.Holds` for the implementation. Clients use
`CallbackContract.call`, which gives the postcondition, a context that stays live, and every
block outside the context and the re-entry blocks unchanged. `call_forbidden` and
`call_continues` are the non-re-entrant and never-cancelling special cases.
`Contract.comap` adapts an E01 contract to a callback's argument shape.

A call through a function pointer is modelled by `dispatch`. It tries the known targets in
order and throws `.illegal` for any other pointer. This mirrors the emitted indirect call, whose
fallback arm is the same throw (`applyTwice_illegal` in `Proofs/Layout/Proofs.lean`); the
correspondence is by inspection in general, not a theorem about the emitter. By `dispatch_ok`, a
successful call ran a known target. `dispatch_unknown` shows that a pointer with no known
target and no contract never succeeds, so no effects can be assumed for it, empty ones
included. `resolve table s impl` selects the targets of signature `s` from the program's
callable-address table; `resolve_complete`, `resolve_incompatible` and `resolve_unknown` show
that every declared target of `s` is reachable and that a target of another signature or an
unknown address throws `.illegal`. `tests/roadmap/indirect-calls/Bridge.lean` proves that a
fresh emitted indirect call equals `dispatchIn (resolve …)` for every pointer.

### Binding call sites to contracts

A translated function-pointer call site binds to registry contracts through the same callable-
address table, with no per-site annotation:

- The address of an `extern fn` (`&ext_visit`; a named `extern` global of function type in the
  AIR) becomes the function block of the extern callee `extern:<symbol>`
  (`Air2Lean/Air/Normalize.lean`'s `externCodeGlobal`). `resolveExterns` binds it exactly as a
  direct extern call: to the program's `export fn` of that symbol, or to a registry model of
  that symbol, else the program is rejected (`CALLEE_EXTERN_UNBOUND`, "its address is taken").
  The AIR global carries no library: an `externs` entry of the same symbol gives it, else the
  binding's library is not checked.
- A model at a code address is checked at every call site that can reach it: its direct calls
  and every call through a pointer of a function type at which the program takes its address
  (`ModelRegistry.modelCallIndex`). The template (`--model-registry-template`) offers such a
  symbol with the signature of its first call through a pointer.
- The emitted call through a pointer of that type has one more arm: the model's block runs the
  model (`air2lean_model_<i>`), translated targets run themselves, every other pointer throws
  `.illegal`.

If every target of a signature satisfies one contract, the call site satisfies it at every
pointer: `Contract.Holds.dispatch` and `CallbackContract.Holds.dispatch` (the unknown-address
arm is the contract's `.illegal` failure). A client then needs no callback body.
`tests/roadmap/callbacks` (fresh 0.17.1, 0.16.0, 0.15.2 and 0.14.1 exports of `callbacks.zig`)
binds the foreign `ext_visit` to an assumed contract (`CallbackModel.contract`: given a writable
`u32` context, only a stack overflow fails and the memory after is a `u32` store to the context;
`contract_weaker` gives the callback contract `visitCallback` of the type, which every target
meets and which lets a call fail with any error) and proves on the 0.17.1
translation: `sumVisit_holds` (the translated target meets the same contract), `site_holds`,
`evaluate_spec` (the evaluator, for every pointer), `callOps_spec` (a vtable field loaded from
memory), `forEach_spec` (the observer loop: a run that returns gives `true`, keeps the context
live and changes no other block; partial, since the contract lets the callback fail or not return;
the loop invariant is the library's, [invariant-synthesis.md](invariant-synthesis.md), "Loops of contracted
calls"; `observers.zig` has more such loops, also with a callback that may ask to stop) and `runExternal_spec` (the vtable `ext_ops = .{ .visit = &ext_visit }`). The
contract evidence is the only reported assumption (`scripts/external-contracts.py`).

### Asynchronous callbacks

A binding may be used by a concurrent program, for example a callback that a spawned thread
calls, only with a declared `footprint` (premise EXT-04). The model call is one step with a
stop before it (`Zig.callSharedC`), so another thread can run between it and the operation before it.
This holds for every binding, also one with `effects: preserves`: the model can read or change state
that the program's threads share outside its memory, such as the host (`Mem.host`), and no race check
covers that state. A function that calls a model is a concurrent function where concurrent code
reaches it. In a sequential program the call is a plain step. The generated binding first
claims the whole block of each footprint parameter (`Zig.External.claim`, a recorded read or write
access): a conflicting access of another thread without synchronization is then a race,
`.illegal`, before or after the call, even if the model records no access itself. A claim of a dead
block or of another thread's `errno` cell is `.illegal` too (`Block.Open`,
`tests/roadmap/models/Claim.lean`). A `recorded` model is not claimed: its evidence says that it
records its accesses itself ([Memory footprints](#memory-footprints-e01)).
`tests/roadmap/callbacks/air-async` (`async_cb.zig`: a thread and the caller each call the
callback on their own context) translates on all four versions; `AsyncProofs.lean` proves
`worker_spec` (in any thread, from whatever memory the other threads left at the stop, a call keeps
the context live and changes no other block). `tests/roadmap/address-reuse` (`host.zig`,
`AddressReuse/HostOutcomes.lean`) has the exact results of two threads that share the host through
models, over every schedule.

`tests/roadmap/models/Callback.lean` proves two clients from the contract alone:

- the observer `forEach(xs, ctx, cb)` (`forEach_spec`, `forEach_frame`);
- the evaluator `evaluate(cb, ctx, x)` (`evaluate_spec`).

`forEach_spec` takes a caller invariant. It proves that the invariant holds at the end, a live
context stays live, and every block outside the context and the re-entry blocks is unchanged,
which includes the caller's own buffer. A never-cancelling callback runs to the end. The concrete
callback `mark` stores a byte at its context through the E01 `fill` model. Its contract
`markCallback` is checked (`mark_evidence`), and `forEach_mark` proves that the context holds
the last element and that every other block is unchanged.

Negative tests:

- `uncontracted_not_effect_free`: no theorem makes every callback effect-free.
- `uncontracted_forEach_frame_fails`: an uncontracted callback that frees memory breaks the
  observer's context-liveness fact.
- `havoc_not_empty`, `clobber_havoc`: a contract whose frame allows any change does not respect
  the empty footprint, and that freeing callback satisfies it.
- `havoc_not_callback`: such a contract is not a well-formed non-re-entrant callback contract.
- `unknown_call_fails`: a dispatch with no known target always fails.

The model gate checks this file after the Fill model (`callback.log`).

### Open interfaces (EXT-05)

A binding names one foreign symbol. An interface value that the caller passes in
(`std.mem.Allocator`, `std.Random`, a user vtable struct, a bare callback type) has no symbol:
its implementation is whatever the caller supplies. The registry's optional `interfaces` array
opens such calls ([interfaces.md](interfaces.md)):

```json
"interfaces": [{"interface": "std.mem.Allocator", "struct": "mem.Allocator.VTable",
                "contract": "Zig.CAllocSpec", "premise": "EXT-05"}]
```

`struct` opens the type of every function-pointer field of that struct; `function` (exactly one
of the two) opens one function type. A call through a pointer of an open type keeps its arms
for the closure's own functions and ends in the environment's call (`Zig.extCall (Ext.call<i> f
args)`, a field of the generated `class Ext`) instead of `throw .illegal`; every type that no
entry opens keeps the closed arm byte for byte. `contract` is a Lean identifier recorded in the
`-- air2lean-interfaces:` header for the report; the theorem that uses the call takes it as a
hypothesis, and the claim lists premise EXT-05 (the only accepted `premise`). An entry that
opens no call of the program, a struct without function-pointer fields, a type opened twice and
`--proof-api` with an open interface are rejected. `tests/roadmap/interfaces` translates
`examples/lists/lists.zig` (every allocator), a program mixing a closure allocator with the
environment, and a `std.Random` client on all four Zig versions.

## Contract assumption report

```sh
lake env python3 scripts/external-contracts.py --check Generated.lean [...]
```

The script reads each file's `-- air2lean-models:` marker. It kernel checks the file with
`#print axioms` on every `air2lean_model_<i>_evidence` and lists each used contract. A
contract is `verified` only if its trust is `proved-obligation`, the file checks, and its
evidence uses only `propext`, `Classical.choice` and `Quot.sound`. Every other contract is
listed under `assumptions`, with a reason. That covers assumed axioms, unchecked runs
(no `--check`), failed checks, and proofs that reach `sorryAx` or a project axiom.
`--expect-assumptions=a,b` fails unless the assumption set is exactly that list. The model
gate requires an empty list for the proved fill client and `project.fill` for the assumed one.
A verified status still covers only the Lean model. Correspondence to the real foreign
function remains EXT-01's environment premise.

Compile project model modules and the generated output before treating the translation as
usable proof evidence. Clients use `Contract.success` under the declared precondition and
`Contract.terminates` for total contracts. Changing a binding/profile requires regeneration
and checking again. Contracts do not automatically prove a client's preconditions or loops.

The focused regression example defines a proved identity model and proves a generated
client's returned value from its declared postcondition, plus a tuple-and-scalar client that
checks argument grouping. Under the serialized compiler guard:

```sh
AIR2LEAN_MODEL_EVIDENCE="$RUNNER_TEMP/model-contracts" scripts/model-contracts.sh
```

The CLI driver exercises exact signature/layout/profile checks, proved versus assumed
obligations, mandatory fields, missing models and preservation of existing output on errors.
Template mode produces JSON authoring data and intentionally does not certify program calls.
`tests/roadmap/models/StdModels.lean` checks the built-in table (unique names, every typed
model has a row, anonymous-instance lookup), rejection of a std call with an incompatible
runtime signature, of an unqualified Zig version (every modelled row lists its reviewed
versions; 0.17.1 is unreviewed), of a translated function or project binding reusing a std
name, of a project binding that hand-models std code (and acceptance of the OS-primitive
allowlist and of user-module names), of a same-name project binding with a different second
call site, and the semantic dependency rules. `tests/roadmap/models/StdDependencies.lean` elaborates against the
`ZigLean` umbrella and fails if any row's dependency is not a declaration there.

The gate explicitly builds the `ZigLean` umbrella imported by generated source, compiles the
fixture model into an isolated module search path, and retains generated source, the binding
manifest and all compiler/CLI logs in the evidence directory. CI runs it once on its 0.16.0
non-mutation row. Without `RUNNER_TEMP`, local runs use the temporary directory; override
`AIR2LEAN_MODEL_EVIDENCE` to retain a separate run. No new CI artifact upload is introduced.
