# Volatile and device effects (L13)

The memory model (`ZigLean/Mem`) has ordinary, repeatable memory only: a read of an
unchanged block returns the same bytes, and nothing outside the program observes a
store. A `volatile` access is the opposite: each read or write is an observable effect
that may read or change device state, and it may not be merged, repeated, reordered
with other volatile accesses or removed. By default the translator therefore **rejects** every
volatile memory access. There are two ways to give one meaning, both explicit and declared by the
project: a model registry binding (below), or a device contract (`--device-contract`, §Device
contract) that makes each volatile integer access an event of an observable trace.

## Exporter audit

Volatility is a property of the pointer type in Zig AIR; `load`, `store`, the atomics,
`memcpy`/`memset` and the item/projection tags have no separate volatile flag. The shared
exporter (`zig-patch/air-json/json.zig`, used unchanged by 0.14.1, 0.15.2 and 0.16.0)
writes `volatile: bool` in every `ptr` type entry (`writeTypeEntry`, from
`ptrInfo().flags.is_volatile`). Every operand's type is in the file, so a volatile access
is distinguishable in exported AIR for all three versions; the exporter does not drop the flag.

| Evidence | Result |
| --- | --- |
| `ptr` type entries in committed AIR (goldens, roadmap exports; 474 files, schemas 11–12, all three versions) | 5507 entries, every one with an explicit boolean `volatile` |
| real export with `volatile: true` | `tests/golden/0.16.0/layout/air/layout.asVolatile.json` (0.16.0, `@volatileCast` to `*volatile u32`, no access): still accepted, translation unchanged |
| pointer constants (`resolvePtr`) | a volatile *leaf* is already exported `unsupported: "payload_volatile"`; a parent's volatile bit is address metadata |
| inline asm | `assembly` carries `volatile: bool` (schema 8) |
| `@prefetch` | the `prefetch` tag is exported only as the unsupported marker (`coverage/*.json`: `rejected-exporter-unsupported`) |

The decoder (`Json.parseLayout`) still reads a missing `volatile` as `false`, so that older
synthetic fixtures keep decoding. No real export lacks the field. A producer that omitted it
would bypass this check (see Residuals).

## Checker contract

`CheckCtx.checkVolatile` (`Air2Lean/Check.lean`) runs before every instruction check, in
both ordinary translation and `--diagnostics-json`. It rejects:

* a load, store, atomic load/store/RMW/`cmpxchg`, `ptr_elem_val`, `slice_elem_val`,
  `@memset`, either side of `@memcpy`, `ret_load`, a pointer-state test or set
  (`is_null_ptr`, `is_err_ptr`, payload-pointer `_set`, `unwrap_errunion_err_ptr`,
  `try_ptr`, `set_union_tag`) and an asm lvalue output, through a volatile pointer;
* a derivation that drops the qualifier (`@volatileCast` away, `@intFromPtr`, or a
  projection to a non-volatile pointer), so later accesses cannot look ordinary;
* a built-in std model call with an argument that contains a volatile pointer: no std
  model has a volatile contract.

Forming a volatile pointer, casting to one, comparing, storing, passing to translated
functions and returning one stays accepted. These are address metadata, not accesses. A callee
that accesses the pointer is checked itself.

Canonicalization runs first. `forwardReadOnlyCopies` leaves every pointer to a slice item in
place, and it never forwards a local copy read through a volatile pointer, so
`var x = 5; (&x as *const volatile u32).*` stays a load and reaches the checker.
The item-read rewrites keep the volatile pointer operand, and the checker rejects the result.

Diagnostics use the stable code `VOLATILE_ACCESS`, phase `check`, category
`unsupported_semantics`, with a canonical instruction anchor and guidance. That
instruction's generic `INSTRUCTION_FAILURE` check is skipped. Ordinary translation fails with the
same message and leaves its output unchanged.

## Declared contract: model registry

A device access becomes translatable only via a project model registry binding
([external-models.md](external-models.md)). `ModelRegistry.check` requires:

* each direct volatile pointer parameter to be listed in `footprint.writes`. A device read
  can change device state, so a read-only footprint or a `preserves` binding is rejected.
  The binding is then `tracked`, and its `contract` states the observable effect;
* no nested volatile pointer in any parameter, so a model cannot receive a device
  capability that its footprint does not name.

Return values may contain volatile pointers: the caller's accesses are checked. As for
every binding, an `assumed` contract is reported as an assumption, not as evidence.

## Device contract

`--device-contract <json>` (translation and `--diagnostics-json`) declares one device for the
program: its register map. Without the flag nothing changes: every check above applies and the
output is byte-identical (§Inline asm adds the asm rules that apply with and without it).

```json
{"schema": 1, "device": "uart", "registers": [
  {"name": "status", "address": 268435456, "bits": 32, "access": "read"},
  {"name": "data", "address": 268435460, "bits": 32, "access": "write"}]}
```

`asm` (optional, §Inline asm) lists the `asm volatile` that are device events; `registers` may
then be empty. Every other field is required and no other field is accepted. Names are identifiers; `bits` is 8, 16,
32 or 64; `access` is `read`, `write` or `read-write`; an address is nonzero, naturally aligned
and inside the 64-bit space; registers do not overlap and have distinct names
(`Air2Lean/Device.lean`).

**Checker.** With a contract, `CheckCtx.checkDeviceAccess` admits exactly these volatile accesses:
a `load`, `ptr_elem_val`/`slice_elem_val` (an item of a volatile slice or many-pointer; 0.14.1
and 0.15.2 canonicalize a volatile item read to it) and `store` of an 8/16/32/64-bit integer,
through a byte (not bit) pointer that is not a local place, and not a store of `undefined`. Every
other volatile access keeps its `VOLATILE_ACCESS` rejection: atomics, `@memcpy`/`@memset`,
pointer-state tests, asm lvalue outputs, a non-integer or odd-width pointee, a local
(`*const volatile` of a `var`), a qualifier-dropping derivation and a std model argument.

**Emission.** The output's header records the contract (`-- air2lean-device: {...}`), and the
namespace gets `def air2lean_device : Zig.Device` with the register map. A volatile load becomes
`Zig.vload air2lean_device bits align p` (an unused load is still emitted, bound to `_iN`), a
store `Zig.vstore air2lean_device bits align p v`. The source map records the contract under
`options.device`.

**Semantics** (`ZigLean/Mem/Device.lean`, premise [DEV-01](premises.md#dev-01)). `Mem.dev` holds
the environment's oracle and the trace:

* `Mem.dev.oracle : List DevEvent → Nat → (bits : Nat) → Option (BitVec bits)` answers a read of
  `bits` bits at an address, given every event so far. It is arbitrary; a theorem quantifies
  over it or states which answers it needs. The default oracle answers nothing.
* `Mem.dev.trace : List DevEvent` lists the events, oldest first: `.read addr bits value` and
  `.write addr bits value`.
* A device register is reached through a pointer without a block: `@ptrFromInt` of an address
  that no model block covers, or a pointer parameter whose value is `⟨none, addr⟩`. `vload`
  appends `.read addr bits v` with the oracle's answer `v`; `vstore` appends `.write addr bits v`.
  Neither touches a block, the footprint or the race state.
* A volatile access through a pointer into a model block, or to an address, width or direction
  that the register map does not declare, or a read the oracle does not answer, throws
  `.unspecified` (no modelled meaning; a proof of "never throws" shows it unreachable). A
  misaligned address throws `.illegal`.

So a device read is never a repeatable memory read: two reads are two events, and the second
answer may depend on the first read (`statusTwice_not_merged_total` below).

**Ordering guarantee.** The trace contains every executed volatile access of the program exactly
once, in program order (the order in which the model executes the AIR instructions, across calls
and loop iterations). Volatile accesses are therefore totally ordered among themselves, and none
is merged, duplicated, removed or reordered. Ordinary (non-volatile) memory accesses are not
events, and the model claims nothing about their order relative to device events. This matches
Zig's/LLVM's rule (volatile operations keep their number and order relative to each other; the
optimizer may move ordinary accesses across them), and it is sound only because DEV-01 assumes
that the device neither reads nor writes model memory (no DMA, no aliasing of model blocks).
Interrupts, other bus masters, timing and multi-threaded device access are not modelled; the
qualified claim is single-threaded. (A concurrent function has a stop before each event, so a run
can order the events of two threads either way.) The compiled program is trusted to keep the AIR's volatile
order (TRU-03).

**Real-export evidence** (`tests/roadmap/volatile-effects`). `device_effects.zig` is a UART-style
driver over `*volatile Uart` (`extern struct { status: u32, data: u32 }`): `putc` polls the status
register until bit 0 is set, then writes the byte to the data register; `writeAll` calls it per
byte; `statusTwice` reads status twice; `clearStatus` discards a status read; `sendThenStatus`
writes then reads. The patched 0.16.0, 0.15.2 and 0.14.1 compilers export it; the three
translations are identical except for the profile header, and the 0.16.0 one is committed
(`DeviceEffects/Gen.lean`). `DeviceEffects/Proofs.lean` proves on that unchanged generated code,
as total triples of the full-state logic over the device state `devOwn D`, for every device
state `D` (its oracles and its trace so far), walked by `fsym` with the device rules below:

* `putc_trace_total`: for every oracle satisfying the polling contract `Answers` (busy answers `vs`,
  then a ready answer `r`), `putc uart c` takes `devOwn D ⋆ credits (vs.length + 1)` to `devOwn`
  of `D` with exactly one status read per poll appended, in order, then one data write of `c`,
  and `spent (vs.length + 1)`: one step per poll, paid by credits. The loop's credit-mode
  invariant (`DeviceEffects/Inv.lean`) is generated from `status_poll`, what one status read does under the contract
  ([invariant-synthesis.md](invariant-synthesis.md), "the wait"), so the proof writes none. `putc_steps`: the run from program
  start with the device state `D` returns with the step count `vs.length + 1`.
  `putc_eventually_total`: every oracle that reports ready within finitely many polls satisfies such a
  contract.
* `statusTwice_trace_total`, `statusTwice_not_merged_total`: two read events; under a counting device the
  result is `0 ^^^ 1 = 1`, which a merged read (`a ^^^ a = 0`) can never give.
* `clearStatus_trace_total`: an unused read is still one event.
* `sendThenStatus_trace_total`: the write precedes the read, and the oracle answers the read after
  seeing the write.

Each triple preserves framed resources. The exact run equations also fix every other memory field.

`check-device.sh` requires the committed translation, the default rejection of the same AIR, the
proofs (no `sorry`/`axiom`/`native_decide`) and four semantic mutants of the generated code, each
of which Lean must reject in the targeted theorems: merging the two reads, moving the read before
the write, dropping the unused read, and an ordinary repeatable `Zig.load` for the status poll.
`check-device.sh --export DIR` re-exports with `$AIR2LEAN_ZIG_AIR` and requires the same
translation. `writeAll` is translated and pinned, but has no theorem.

**Device rules** (`ZigLean/Sep/Mem/Device.lean`, `@[fsym]`; `docs/sep-full-state.md` §Environment
fragments). In the full-state logic the device state is an exclusive ghost component (maintainer
decision 2026-11-25): `devOwn D` says the memory's device state (oracles and trace) is `D`, and
only a device step changes it. The rules are stated once, for every declared device `d`, register
and device state; a program's `air2lean_device` is an instance:

| Rule | Premises | Pre | Post |
| --- | --- | --- | --- |
| `FTotalTriple.vload` | `devAddr? p = some addr`, `addr % align = 0`, `d.readable addr bits`, the oracle's answer `D.oracle D.trace addr bits = some v` | `devOwn D` | `⟪x = v⟫ ⋆ devOwn { D with trace := D.trace ++ [.read addr bits v.toNat] }` |
| `FTotalTriple.vstore` | `devAddr? p = some addr`, `addr % align = 0`, `d.writable addr bits` | `devOwn D` | `devOwn { D with trace := D.trace ++ [.write addr bits v.toNat] }` |
| `FTotalTriple.vasm` | `d.asms.contains t`, the asm oracle's answer `D.asmOracle D.trace t ins bits = some v` | `devOwn D` | `⟪x = v⟫ ⋆ devOwn { D with trace := D.trace ++ [.asm t ins bits v.toNat] }` |
| `FTotalTriple.vasmEffect` | `d.asms.contains t` | `devOwn D` | `devOwn { D with trace := D.trace ++ [.asm t ins 0 0] }` |
| `FTotalTriple.ptrProjectDevice` | `devAddr? p = some a`, `devAddr? (project p) = some b`, both in `d`'s window | any `P` | `⟪q = project p⟫ ⋆ P` |

The oracle's answer is a premise of the rule (the environment's side of DEV-01): a statement
names the answers it relies on as hypotheses, and `fsym` closes the rule's premise by them. The
register's facts (`devAddr?`) are hypotheses too; the declared directions, templates and the
window are decided on the contract. Fail closed: a read whose answer no hypothesis names, an
undeclared register, direction or template and a pointer into a model block have no rule, and
without `devOwn` no triple of a read exists (`tests/roadmap/sep-full/DeviceCX.lean`). There is no
thread rule: a device access of a spawned thread is not modelled. A run gets `devOwn D` from the
start memory with the device state `D` (`FTotalTriple.run_init_dev`, `initRes_holds_dev`,
`ZigLean/Sep/Core/Init.lean`); `Holds.env` reads the final device state off the postcondition
(`DeviceAsm/Proofs.lean`, `elapsed_start`). Library regression for every device:
`tests/roadmap/sep-auto/SepAuto/Device.lean`. The run equations of `ZigLean/Mem/Device.lean` stay
as run-level lemmas (the rules are proved from them).

**What a triple says about a run.** From every `Mem.FSeq` memory that holds a resource and a
frame without a device fragment, a device triple gives the returned value and the final device
state (`FTotalTriple.run_dev`, `run_dev_val`, `ZigLean/Sep/Mem/Device.lean`) and, with credits,
the exact step count (`FTotalTriple.run_dev_ticks`, `run_dev_steps`, `ZigLean/Sep/Core/Cost.lean`).
The fixture states these as `elapsed_run`, `statusTwice_run`, `clearStatus_run`,
`sendThenStatus_run`, `putc_run` and `putc_eventually_run`. A triple does not give a run equation
over every memory that fixes the whole final memory: it says nothing about a memory that is not
`Mem.FSeq`, and it does not fix the fields that no resource reads
(`tests/roadmap/sep-auto/SepAuto/DeviceRunCX.lean`: `not_every_memory`, `not_exact`,
kernel-checked). The original whole-memory theorems remain alongside the `_total` theorems.
The six mutants must break both proof paths.

## Inline asm

An input-determined asm operation uses the instruction model when covered, or an M21
`opaque` function otherwise. Two executions with equal inputs are equal in Lean.
That is sound only for an instruction whose outputs depend only on its inputs.
It was unsound for `rdtsc`, `rdrand`, port I/O or an output-less effect: a proof could show that
two counter reads are equal. The checker now accepts inline asm only in these two forms
(`CheckCtx.checkAsmEffect`):

1. **Reviewed allowlist.** The asm matches exactly one entry of `Air2Lean/AsmAllowlist.lean`,
   the single reviewed data file: template, ordered constraints (outputs, then inputs), clobbers
   and target architecture. A legacy profile without a target is the x86_64 reference model
   (PRF-01). Each entry records its reason and a reviewer note naming the fixture that needs it.
   The CPU features that an entry's instructions need are checked against the profile
   ([CPU features](#cpu-features) below).

   On aarch64 a block needs no entry when the instruction model covers each of its instructions
   and operands ([ASM-07](premises.md#asm-07), aarch64 half): the block is then the function that
   the model defines, whichever template it is, also when a device contract declares it (as for a
   reviewed entry). A block of `mrs` and hints alone is an environment read (ASM-05) if every register
   is reviewed (`asmA64EnvRegs`) and the target system lets a program read it (macOS raises SIGILL for
   `ctr_el0` and the ID registers). A block that is not covered is reported with the first instruction
   or operand that is not, and can still be a declared device event.

   | Template | Constraints | Clobbers | Target | Semantics | Faults | Fixture |
   | --- | --- | --- | --- | --- | --- | --- |
   | `bswap %[ret]` | `=r`, `0` | none | x86_64 | ASM-07 | never | `asm.bswap32` |
   | `xorl %%edx, %%edx` / `divl %[b]` | `={eax}`, `=&{edx}`, `{eax}`, `r` | none | x86_64 | ASM-07 | `b = 0` (#DE) | `asm.divmod` |
   | `lzcnt %[x], %[ret]` | `=r`, `r` | `cc` | x86_64 | ASM-07 | never | `asm.lzcnt64` (volatile) |
   | `popcnt %[x], %[ret]` | `=r`, `r` | none | x86_64 | ASM-07 | never | `asm.popcnt64` |
   | `rdtsc` / `shlq $32, %%rdx` / `orq %%rdx, %%rax` | `={rax}` | `cc`, `rdx` | x86_64 | A01 environment read (ASM-05) | never | `asm_env.ticks`, `device_asm.elapsed`, `device_asm.ticksPlain` |
   | `rdrand %[ret]` | `=r` | `cc` | x86_64 | A01 environment read (ASM-05) | never | `asm_env.random`, `device_asm.random` |
   | `rdrand %[v]` / `setc %[ok]` | `=r`, `=r` | `cc` | x86_64 | A01 environment read (ASM-05) | never | `asm_env.rand64` |
   | `movq %[x], %[ret]` | `=r`, `m` | none | x86_64 | opaque (A01 memory input) | never | `asm_env.loadm` |
   | `rep stosb` | `+{rdi}`, `+{rcx}`, `{al}` | `memory` | x86_64 | defined string block (A02, ASM-07) + write region (ASM-06) | never | `asm_env.fill` |
   | `rep movsb` | `+{rdi}`, `+{rsi}`, `+{rcx}` | `memory` | x86_64 | defined string block (A02, ASM-07) + read and write regions (ASM-06) | never | `asm_env.copy` |
   | `pause` | none | none | x86_64 | C03 spin hint | never | `progress.idle` |
   | `isb` | none | none | aarch64 | C03 spin hint | never | `docs/progress-hints.md` |
   | `incl %[x]`, `incl %[y]` | `+m` | `cc` | x86_64 | opaque (A01 effect contract) | never | `asm_effects.incm`, `asm_effects.incLocal` |
   | `movq %[v], %[x]` | `=m`, `r` | none | x86_64 | opaque (A01 effect contract) | never | `asm_effects.setm` |
   | `movl %[a], %%eax` / `xchgl %%eax, %[b]` / `movl %%eax, %[a]` | `+m`, `+m` | `rax` | x86_64 | opaque (A01 effect contract) | never | `asm_effects.swapm` |
   | `addq %[v], %[x]` | `+r`, `r` | `cc` | x86_64 | opaque (A01 effect contract) | never | `asm_effects.addr` |
   | (empty) | none | none | x86_64 | opaque (no instruction) | never | A01 `asm-effects/test_cli.py` (`plain`) |
   | (empty) | none | `memory` | x86_64 | A01 compiler barrier (`asmPureRegistry`) | never | `asm_effects.barrier`, `device_asm.barrier` |

   A01's read-write and memory operands (`docs/generated-code.md` §Effect contract) are a
   repeatable opaque of the inputs and the old values, so they need an entry as well: the
   effect contract (ASM-03) fixes where the wrapper writes, the allowlist that the values are
   input-determined. The empty `volatile` block with only a `memory` clobber is A01's reviewed
   compiler barrier: it executes no instruction, so it has no effect in a model that runs
   accesses in program order. Every other `memory` clobber stays rejected.

   **Faults (S7).** An opaque is a total function, so the model of a trapping instruction would
   return a value: `Asm.divmod a 0 = pure …` was provable although `divl` by zero is #DE
   (SIGFPE). Each entry therefore states its fault condition (`AsmFault`: `never`, or
   `zeroInput k`), and `Emit.lean` guards the opaque with `Zig.asmTrap (cond) (airAsm_N …)`,
   which throws `Zig.Error.trap` exactly when the condition holds. `never` is emitted as before
   (`pure (airAsm_N …)`). `divl` follows `xorl %edx, %edx`, so its dividend is below 2^32 and
   the quotient always fits: the zero divisor is its only fault. Premise
   [ASM-04](premises.md#asm-04) states that each condition is the instruction's whole fault
   set; `scripts/claims.py` lists it for every no-panic or guaranteed-return goal over an asm
   opaque. A block that the target's instruction model covers (A02, premise
   [ASM-07](premises.md#asm-07)) is a definition instead, and the wrapper guards it with the
   block's own fault function (`Zig.Asm.isaFault (airIsa_N_fault …) (airIsa_N …)`, `div`'s #DE);
   the translator rejects an entry whose `AsmFault` disagrees with the model on whether the
   block can fault. The differential test runs `divmod` on zero divisors too: native SIGFPE against the
   model's `trap` is a `trap_match` ([outcome-taxonomy.md](outcome-taxonomy.md)).

2. **Declared device event.** With `--device-contract`, an `asm` entry
   (`{"template", "constraints", "clobbers"}`, matched exactly) makes a `volatile` asm with at most
   one output, the expression's result, one event of the device trace:
   `Zig.vasm air2lean_device template inputs bits` appends `.asm template inputs bits value` with
   the value from `Mem.dev.asmOracle` (the trace so far, the template, the inputs). An output-less
   asm is `Zig.vasmEffect`. These events share the program order with `vload`/`vstore`. A
   `memory` clobber stays rejected even in a contract (the parser and the checker reject it),
   because DEV-01 says the device does not touch model memory. A non-volatile asm cannot be an
   event, because the compiler may merge or delete it.

   An environment read (A01, [ASM-05](premises.md#asm-05)) is not an opaque: each output is a
   fresh query of the oracle `Mem.arbitrary` (`Zig.Asm.envWord`), so two counter reads are two
   answers. This holds for non-volatile asm too: a run in which the compiler merged two reads is
   one of the oracle's answer sequences. When the device contract declares the same template,
   the device event takes precedence (the device rules then apply: `volatile`, one result).

In both forms every operand reference of the template (`%[name]`, `%[name:modifier]`) must name
exactly one operand of the block, as the Zig compiler resolves it (`codegen/llvm/FuncGen.zig`
`airAssembly`): a name that no operand has, `_`, two operands with one name and an unclosed
`%[` are rejected (`checkAsmOperandNames`, `Air2Lean/AsmContract.lean`). The compiler only finds
these at code generation, after the AIR is exported, and both forms match the template text,
not the names: without the check, `rdrand %[ret]` with an output named `foo`, a program that
does not compile, matched its entry.

Every other asm is `ASM_VOLATILE_EFFECT` (phase `check`, category `unsupported_semantics`, with
guidance). This covers `cpuid`, port I/O, fences, output-less asm, every `memory` clobber other
than A01's empty barrier and its memory-region entries, an allowlisted template with other
constraints or clobbers, and non-volatile asm off the list.

### CPU features

An instruction's encoding on a CPU without its feature is another instruction or a fault. The
documented case: `lzcnt` is `F3 0F BD`, and a CPU without LZCNT ignores the `F3` prefix and
executes `bsr` (Intel SDM vol. 2A, LZCNT; AMD APM vol. 3, LZCNT). `lzcnt(1)` is 63 and
`bsr(1)` is 0 (`tests/roadmap/asm-semantics/expected_x86_64.txt` records both instructions on
a CPU with LZCNT; no CPU without it was available for a run, so the difference on such a CPU
is the manuals' statement). A theorem that uses 63 for the opaque `lzcnt64 1` would be false
there. `tzcnt` without BMI1 executes as `bsf`; `popcnt` and `rdrand` are #UD (SIGILL), where
the model returns a value.

So every asm block that the checker accepts, by the allowlist or as a device event, is checked
against the profile it is translated for (`checkAsmCpuFeatures`, maintainer decision
2026-11-24, A02 D1):

* `Air2Lean/AsmFeatures.lean` is the one table from a mnemonic to the CPU features it needs,
  for x86_64 (AT&T syntax, with operand-size suffixes and the `rep`/`lock` prefixes) and
  aarch64, under the names of `profile.features` (Zig's `std.Target` feature names, which are
  LLVM's). Its x86_64 rows are the feature column of the Zig compiler's encoding table
  (`src/codegen/x86_64/encodings.zon`), without the x86-64 base that every 64-bit CPU has
  (CMOV, CX8, MMX, SSE, SSE2, TSC: psABI level x86-64-v1) and with `cmpxchg16b` needing `cx16`.
  `air2lean --print-asm-feature-table` prints it with the instructions of every allowlist
  entry, and `tests/roadmap/asm-semantics/check-feature-table.sh` compares it with the pinned
  Zig 0.17.1 sources.
* `profile.features` are the features of the CPU the compiler targeted (the exporter writes
  `target.cpu.features`): the baseline `x86_64` has none of `lzcnt`, `popcnt`, `rdrnd`, and
  `-mcpu=x86_64+rdrnd` or `-mcpu=x86_64_v3` adds them. The legacy profile lists no feature.
* A block with an instruction whose feature the profile lacks is rejected, with the
  instruction and the feature in the message. A block with an instruction that is not in the
  table (a vector or system instruction, `rdtscp`, a directive, a label) is rejected too: an
  unknown instruction is never taken as needing no feature. So is a template that could hide or
  change an instruction: statements end at a newline, a carriage return or `;`; a mnemonic
  followed by `:` or `=` is a label or an assignment (`nop : popcnt …`); a prefix stands only
  before the instructions it is defined for (`rep bsf` would be `tzcnt` on a CPU with BMI1) and
  never ends a template (it would prefix the compiler's next instruction); an aarch64 template
  with `%%` is rejected (a statement separator on Apple targets). A device contract does not
  exempt a block: it states what the instruction does, not that the CPU has it.
* `--assume-asm-cpu-features lzcnt,popcnt` admits exactly the named features: the CPU that
  runs the program has them although the profile does not list them (premise
  [ASM-09](premises.md#asm-09)). The header records `"admission":"asm-cpu-features"` and
  `"asm_cpu_features":["lzcnt","popcnt"]`, and `scripts/claims.py` lists ASM-09 for every
  theorem over the module. A name outside the table is a usage error. Check-only mode
  (`--diagnostics-json`) takes the same flag and reports the same rejection (`MODEL_FAILURE`).

The assembler backend must also be qualified for each modelled instruction
(`Air2Lean/AsmBackends.lean`). Even with an explicit CPU feature assumption, the
legacy profile's unverified backend cannot establish how it encodes `lzcnt`.

The `examples/asm/translate.args` file passes `--assume-asm-cpu-features lzcnt,popcnt`
for its profiled goldens. The `asm_env` export uses `-mcpu=x86_64+rdrnd`, so `rdrand`
needs no admission there. The function `device_asm.random` (`rdrand` at the
baseline CPU) passes its function check and is rejected by this check when translated. Every
other committed asm fixture uses base instructions only.

**Non-volatile asm.** Before L13, non-volatile asm with outputs was also a repeatable opaque. Zig
lowers it to an LLVM `call asm` without `sideeffect` and without memory attributes
(`codegen/llvm/FuncGen.zig`, `airAssembly`). Zig and LLVM then *may* merge two such calls or delete
an unused one. They are not *required* to, so a native run can still execute both and observe two
different `rdtsc` values. A model that makes them equal would therefore under-approximate the
legal executions, and that is unsound for a proof about the program. Being legal to CSE is not
enough. So the allowlist applies to non-volatile asm too (`ticksPlain`). The committed goldens
`bswap32`, `divmod` and `popcnt64` are non-volatile but input-determined, so they are on the list.

**Goldens.** Every committed asm fixture is on the list and translates byte-identically: the four
`examples/asm` goldens (also re-exported with the patched 0.16.0 and 0.15.2 compilers) and the C03
`progress.idle` spin hint. A default translation of every AIR directory committed before L13
(72) with the previous and the new translator is identical (the new device fixtures differ only
in the rejection message, which now names `--device-contract`).

**Real-export evidence.** `device_asm.zig` (0.15.2/0.16.0 syntax; the committed export is 0.16.0
in `air-asm/`) has `elapsed` (two `rdtsc`), `random` (`rdrand`), `fence` (output-less `mfence`),
`barrier` (A01's empty `memory`-clobber compiler barrier) and `ticksPlain` (non-volatile `rdtsc`).
The default rejected every one of them except `barrier` with `ASM_VOLATILE_EFFECT` until A01's
environment-read entries: `elapsed`, `random` and `ticksPlain` are now accepted as environment
reads, `fence` stays rejected. Under `tsc.json`, which declares only the `rdtsc` template, `elapsed`
translates to two `Zig.vasm` (`DeviceAsm/Gen.lean`) and the others stay rejected. (The source
comments of `device_asm.zig` predate A01's barrier entry; the source is pinned by `provenance.json`.)
`DeviceAsm/Proofs.lean` proves `elapsed_trace_total` (a total triple over `devOwn D`, walked by `fsym`
with `FTotalTriple.vasm`: two `asm` events in order, the second answered
after the first; the result is their difference), `elapsed_run` (the run from a memory that holds
resources), `elapsed_start` (the run from program start with
the device state `D`) and `elapsed_not_merged_total` (under a counter oracle
the result is 1, and a merged value gives `a - a = 0`). The `merge_asm` and `repeatable_asm`
mutants (an M21 opaque constant for both reads) are rejected by `elapsed_trace_total`.
`test_cli.py` repeats these rejections on exporter-schema fixtures for 0.14.1, 0.15.2 and 0.16.0.

## Residuals

* **Inline asm.** Only the reviewed allowlist and declared device events are accepted (§Inline
  asm). Device asm supports at most one output, the result, and no memory operands; `cpuid` or a
  two-output `rdtsc` must be written with one result register. Lvalue outputs of device asm are
  rejected.
* **Missing flag.** A producer that omits `volatile` is read as non-volatile. The patched
  exporter always writes it; a third-party producer must too.
* **Device contract scope.** Only integer loads, item reads and stores are events. Fixed MMIO
  addresses written as pointer *constants* (`const r: *volatile u32 = @ptrFromInt(0x4000_0000)`)
  stay outside the subset: the exporter writes an integer pointer constant as unsupported
  (`mmioFixed`), so a driver takes its register block as a parameter or converts a runtime
  integer. Volatile atomics, bulk memory, `packed struct` registers, interrupts and
  multi-threaded device access are not modelled. The default stays rejection.
* **Real-export qualification.** The fresh exports of `volatile_effects.zig` and
  `device_effects.zig` were run with the patched 0.16.0, 0.15.2 and 0.14.1 compilers (commands
  below); CI repeats them for 0.16.0.

## Commands

```sh
lake build air2lean
python3 tests/roadmap/volatile-effects/test_cli.py --self-test
python3 tests/roadmap/volatile-effects/test_cli.py "$PWD/.lake/build/bin/air2lean"
# Real-export qualification (needs zig-patch/build.sh <version>; repeat per version):
air=$(mktemp -d)
ZIG_AIR_JSON_DIR="$air" ZIG_AIR_JSON_FILTER=volatile_effects. zig-air-0.16.0/bin/zig \
  build-obj -fno-emit-bin -OReleaseSafe -fno-error-tracing \
  tests/roadmap/volatile-effects/volatile_effects.zig
python3 tests/roadmap/volatile-effects/test_cli.py --export-dir "$air" "$PWD/.lake/build/bin/air2lean"
# Device contract: translation pin, default rejection, proofs and mutants; then a fresh export.
bash tests/roadmap/volatile-effects/check-device.sh
AIR2LEAN_ZIG_AIR=zig-air-0.16.0/bin/zig bash tests/roadmap/volatile-effects/check-device.sh --export "$(mktemp -d)"
```
