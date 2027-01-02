#!/usr/bin/env python3
"""Retranslate every committed generated Lean module from its committed AIR.

A generated module holds only translator output: theorems about it are theorems about
generated code. This gate finds every tracked generated module (a file named `Gen.lean` or
`Gen-<os>.lean`, or any `.lean` file whose first line is an `-- air2lean-profile:` record), maps
it to the committed AIR and translator arguments of its own check, runs the current translator
and requires the committed file to equal the fresh output:

- `exact`: byte-identical, for a fixture translated straight from one committed AIR directory;
- `body`: identical after the first-line `-- air2lean-profile:` record, for a fixture whose
  committed AIR predates schema 12 or whose check validates that record on a fresh export;
- `golden`: an example's translation (scripts/check.sh) from its golden overlays
  tests/golden/<ex>/air, then tests/golden/<v>/<ex>/air, then tests/golden/<v>/<ex>/air-<os>,
  compared as `body`: goldens recorded by several versions/schemas carry no single profile, so
  check.sh validates the record against fresh AIR instead (docs/generated-code.md). A golden
  case's file is Gen-<os>.lean, else <v>/<ex>/Gen.lean, else Proofs/<Ex>/Gen.lean.

A tracked generated module that no rule covers fails. EXCEPTIONS lists each reviewed file
that is not current translator output, with its reason; no Lean module may import one.

The comparison sees a Canon rewrite only through a function it changes, so every translation
also writes its Canon trace (`--canon-trace-json`) and `check` without `--only` fails on a
rewrite of the translator that changes no function of any case (`canon_coverage_errors`).

`attest [PATH ...]` (default: every tracked generated module) is the check for evidence
consumers (proof receipts, theorem inventory records): each file must equal (as above) a fresh
translation of one of its own cases. Verification never replaces a committed module
(scripts/check.sh builds another version's translation in a check tree), so no other
translation is accepted. It prints one JSON record per file (sha256 and the matching cases) and
fails on any file without a match.

`write` replaces each failing module by the fresh translation (scripts/regen.sh): the whole file
for `exact` cases; for `body` and `golden` cases the fresh body after the committed first-line
profile record, which these checks compare only for its float semantics (a record that names
other ones than the translation is replaced by the fresh one). A module whose cases disagree is not written.

`invgen` checks the generated loop invariants (`Inv.lean`, the TARGETS of scripts/invgen.py)
without a translator or Lean: each target's first line is an `-- air2lean-invgen:` record of its
module and namespace that names the generator revision of the checkout (its Lean version and the
SHA-256 of each of its modules, `translator_revision%`), the current SHA-256 of the input it read
(the translated module's source) and the SHA-256 of the rest of the file (no hand edit), and each
loop it lists names the function that runs it with that function's semantic fingerprint
(`scripts/invgen.py check` names the functions whose fingerprints changed); no other tracked file
has such a record. The generator is deterministic, so equal hashes mean the file is
current; otherwise `scripts/invgen.py write` regenerates it. The runtime is not an input here
(docs/invariant-synthesis.md): `scripts/invgen.py check` reruns the generator.

Usage: gen-integrity.py check  [--translator PATH] [--only SUBSTRING]
       gen-integrity.py write  [--translator PATH] [--only SUBSTRING]
       gen-integrity.py attest [--translator PATH] [PATH ...]
       gen-integrity.py certify [--translator PATH] [--only SUBSTRING] [--work-dir PATH]
       gen-integrity.py list   (each case and its inputs; no translation)
       gen-integrity.py invgen (the records of the generated loop invariants; no translation)
       gen-integrity.py instances (check marked case declarations: Threadsync, Sync, Atomics, Threads, Floatops, the Open cases,
                        the arena's translations)
       gen-integrity.py write-instances (refresh them from the public Lean modules, and write
                        the section of a missing case: `missing_section`)

`certify` checks every case's private debug-ID certificate, binds both complete actual
normalized functions and every per-function proof root, and freshly replays the batch
with Assurance. The official full build runs it under its existing build guard. Ordinary
check/write/attest verify generated-code identity; they do not claim semantic certification.
"""
import argparse
import contextlib
import dataclasses
import functools
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent.parent
# Host keys of the golden overlays (scripts/check.sh): `uname -s` in lower case, then
# `<os>-<uname -m>` for a host whose AIR or translation differs from its OS's (aarch64-linux).
PROFILE_PREFIX = b"-- air2lean-profile: "
GOLDEN_HOST = re.compile(r"[a-z0-9_]+(?:-[a-z0-9_]+)*")
# The compiler-identity marker that check.sh's overlay normalization rewrites to `__<kind>_N`.
IDENTITY = runpy.run_path(str(Path(__file__).with_name("normalize-air.py")))["IDENTITY_MARKER"]
# The retranslations of the clients of the generated loop invariants (scripts/invgen.py).
INVGEN_VARIANTS = runpy.run_path(str(Path(__file__).with_name("invgen.py")))["VARIANTS"]
sys.path.insert(0, str(Path(__file__).resolve().parent))
from example_args import translation_args  # noqa: E402
import premise_markers  # noqa: E402
import canon_certification  # noqa: E402

# `std.mem.Allocator` as an open interface (docs/interfaces.md): its vtable's entries are the
# environment's.
OPEN_ALLOCATOR = ["--model-registry", "tests/roadmap/interfaces/registry-alloc.json"]

# Direct fixtures: (generated file, committed AIR dir, translator arguments, comparison), with
# the arguments of the fixture's own check script.
FIXTURES = [
    ("tests/roadmap/aggregate-casts/AggregateCasts/Gen.lean", "tests/roadmap/aggregate-casts/air/0.16.0",
     ["--namespace", "AggregateCasts", "--prefix", "aggregate_casts."], "exact"),
    ("tests/roadmap/aggregate-casts/AggregateCasts/OptPointers.lean",
     "tests/roadmap/aggregate-casts/air-opt/0.17.1",
     ["--namespace", "AggregateCasts.OptPointers", "--prefix", "opt_pointers."], "exact"),
    # Retained qualification artifact (its manifest.json pins the hash).
    ("tests/roadmap/bitops/qualified/0.16.0/Gen.lean", "tests/roadmap/bitops/qualified/0.16.0/air",
     ["--namespace", "Bitops", "--prefix", "bitops."], "exact"),
    ("tests/roadmap/global-init/GlobalInit/Gen.lean", "tests/roadmap/global-init/air/0.16.0",
     ["--namespace", "GlobalInit", "--prefix", "global_init."], "exact"),
    ("tests/roadmap/idle-loops/IdleLoop/Gen.lean", "tests/roadmap/idle-loops/air",
     ["--namespace", "IdleLoop", "--prefix", "progress."], "exact"),
    ("tests/roadmap/packed-fields/PackedFields/Gen.lean", "tests/roadmap/packed-fields/air/0.16.0",
     ["--namespace", "PackedFields", "--prefix", "packed_fields."], "exact"),
    ("tests/roadmap/packed-fields/PackedFieldsFresh/Gen.lean", "tests/roadmap/packed-fields/air-fresh/0.16.0/llvm",
     ["--namespace", "PackedFieldsFresh", "--prefix", "packed_fields."], "exact"),
    ("tests/roadmap/packed-fields/PackedFieldsX86/Gen.lean", "tests/roadmap/packed-fields/air-fresh/0.16.0/x86_64",
     ["--namespace", "PackedFieldsX86", "--prefix", "packed_fields.", "--allow-unqualified-build-mode"], "exact"),
    ("tests/roadmap/spawn-failure/SpawnFailure/Gen.lean", "tests/roadmap/spawn-failure/air/0.16.0",
     ["--namespace", "SpawnFailure", "--prefix", "spawn_failure.", "--spawn-policy", "fallible"], "exact"),
    # Its check.sh compares with normalize-generated.py compare (body only): the 0.17.1 and
    # 0.16.0 exports translate to the same body.
    ("tests/roadmap/thread-tuples/ThreadTuples/Gen.lean", "tests/roadmap/thread-tuples/air/0.17.1",
     ["--namespace", "ThreadTuples", "--prefix", "thread_tuples."], "body"),
    ("tests/roadmap/thread-tuples/ThreadTuples/Gen.lean", "tests/roadmap/thread-tuples/air/0.16.0",
     ["--namespace", "ThreadTuples", "--prefix", "thread_tuples."], "body"),
    ("tests/roadmap/try-pointers/TryPointers/Gen.lean", "tests/roadmap/try-pointers/air-fresh/0.16.0",
     ["--namespace", "TryPointers", "--prefix", "try_pointers."], "exact"),
    ("tests/roadmap/try-pointers/aliases/TryAliases/Gen.lean", "tests/roadmap/try-pointers/aliases/air-fresh/0.16.0",
     ["--namespace", "TryAliases", "--prefix", "try_aliases."], "exact"),
    # The only committed AIR whose functions `sinkPastChecks` and `errTraces` rewrite
    # (`canon_coverage_errors`).
    ("tests/roadmap/null-pointers/NullableNative/Gen.lean", "tests/roadmap/null-pointers/air/0.17.1",
     ["--namespace", "NullableNative", "--prefix", "nullpointers."], "exact"),
    ("tests/roadmap/error-tracing/ErrorTracing/Gen.lean", "tests/roadmap/error-tracing/air/0.17.1",
     ["--namespace", "ErrorTracing"], "exact"),
    ("tests/roadmap/undef-locals/UndefLocals/Gen.lean", "tests/roadmap/undef-locals/air/0.16.0",
     ["--namespace", "UndefLocals", "--prefix", "undef_locals."], "exact"),
    ("tests/roadmap/undef-operands/UndefOperands/Gen.lean", "tests/roadmap/undef-operands/air/0.16.0",
     ["--namespace", "UndefOperands", "--prefix", "undef_operands."], "exact"),
    # scripts/flow-time.sh: the committed AIR is its schema-12 export.
    ("case-studies/flow-time/FlowTime/Gen.lean", "case-studies/flow-time/air",
     ["--namespace", "FlowTime", "--prefix", "flow_time.", "--profile", "abi64-le-v1",
      "--float-semantics", "ieee"], "exact"),
    ("tests/roadmap/bitcast-017/BitCastReal/Gen.lean", "tests/roadmap/bitcast-017/air/0.17.1",
     ["--namespace", "BitCastReal", "--prefix", "bitcast017."], "exact"),
    ("tests/roadmap/zig017/divceil/DivCeil/Gen.lean", "tests/roadmap/zig017/divceil/air/0.17.1",
     ["--namespace", "DivCeil", "--prefix", "divceil."], "body"),  # committed without the host header
    ("tests/roadmap/zig017/tovec/ToVec/Gen.lean", "tests/roadmap/zig017/tovec/air/0.17.1",
     ["--namespace", "ToVec", "--prefix", "tovec."], "body"),  # committed without the host header
    ("tests/roadmap/noreturn-variants/NoreturnVariants/Gen.lean", "tests/roadmap/noreturn-variants/air/0.16.0",
     ["--namespace", "NoreturnVariants", "--prefix", "noreturn_variants."], "exact"),
    ("Proofs/Provenance/Gen.lean", "assurance/provenance/air",
     ["--namespace", "Provenance", "--prefix", "provenance."], "exact"),
    ("Proofs/ProvenanceGap/Gen.lean", "assurance/provenance-gap/air",
     ["--namespace", "ProvenanceGap", "--prefix", "gap."], "exact"),
    ("tests/roadmap/asm-effects/AsmEffects/Gen.lean", "tests/roadmap/asm-effects/air/0.16.0",
     ["--namespace", "AsmEffects", "--prefix", "asm_effects.", "--profile", "abi64-le-v1",
      "--allow-unqualified-build-mode"], "exact"),
    ("tests/roadmap/const-bases/ConstBases/Gen.lean", "tests/roadmap/const-bases/air/0.16.0",
     ["--namespace", "ConstBases", "--prefix", "const_bases.", "--allow-unqualified-build-mode"], "exact"),
    ("tests/roadmap/union-bases/UnionBases/Gen.lean", "tests/roadmap/union-bases/air/0.16.0",
     ["--namespace", "UnionBases", "--prefix", "union_bases.", "--allow-unqualified-build-mode"], "exact"),
    ("tests/roadmap/illegal-behavior/Gen.lean", "tests/roadmap/illegal-behavior/air",
     ["--namespace", "IllegalBehavior", "--prefix", "ib."], "exact"),
    ("tests/roadmap/noalias/Gen.lean", "tests/roadmap/noalias/air",
     ["--namespace", "Noalias", "--prefix", "na."], "exact"),
    ("tests/roadmap/const-locals/ConstLocals/Gen.lean", "tests/roadmap/const-locals/air/0.16.0",
     ["--namespace", "ConstLocals", "--prefix", "const_locals."], "exact"),
    ("tests/roadmap/const-locals/FuzzS19/Gen.lean", "tests/roadmap/const-locals/air-fuzz_s19/0.16.0",
     ["--namespace", "FuzzS19", "--prefix", "fuzz_s19."], "exact"),
    # G1 extern calls: the 0.16.0 translation (check.sh) and the trusted-base binding.
    ("tests/roadmap/extern-calls/ExternCalls/Gen.lean", "tests/roadmap/extern-calls/air/0.16.0",
     ["--namespace", "ExternCalls", "--prefix", "extern_calls."], "exact"),
    ("tests/roadmap/extern-calls/ExternCalls/Trusted.lean", "tests/roadmap/extern-calls/air/0.16.0-trusted",
     ["--namespace", "ExternCalls.Trusted", "--prefix", "trusted.", "--model-registry",
      "tests/roadmap/extern-calls/registry.json"], "exact"),
    # X01 the C-ABI conversion at a bound extern call (translate-c declarations, Zig's libc).
    ("tests/roadmap/extern-abi/ExternAbi/Gen.lean", "tests/roadmap/extern-abi/air/0.17.1",
     ["--assume-weak-exports", "--namespace", "ExternAbi",
      "--prefix", "abi."], "exact"),
    ("tests/roadmap/extern-abi/ExternAbi/Order.lean", "tests/roadmap/extern-abi/air-order/0.17.1",
     ["--assume-weak-exports", "--namespace", "ExternAbi.Order",
      "--prefix", "order."], "exact"),
    # X01 libc calls run on their definitions in the program's compilation (compiler_rt, zigc).
    ("tests/roadmap/c-libc/CLibc/Gen.lean", "tests/roadmap/c-libc/air/0.17.1",
     ["--assume-weak-exports", "--namespace", "CLibc",
      "--prefix", "strfns."], "exact"),
    # X01 the signed item offsets of C pointers (translate-c's Zig; its proofs are CPtrArith.Proofs).
    ("tests/roadmap/c-ptr-arith/CPtrArith/Gen.lean", "tests/roadmap/c-ptr-arith/air/0.17.1/cursor",
     ["--namespace", "CPtrArith", "--prefix", "cursor."], "exact"),
    # tests/roadmap/byte-sentinel/check.sh: the open translation behind its observations.
    ("tests/roadmap/byte-sentinel/ByteSentinel/Gen.lean", "tests/roadmap/byte-sentinel/air/0.17.1",
     ["--namespace", "ByteSentinel.Gen", "--prefix", "source.", "--profile", "abi64-le-v1",
      *OPEN_ALLOCATOR], "exact"),
    # Open interfaces (docs/interfaces.md): fresh 0.17.1 translations. The lists one is the
    # program of the full-state list proofs (Proofs/Lists), for every allocator.
    ("Proofs/Lists/Open.lean", "tests/roadmap/interfaces/air/0.17.1/lists",
     ["--namespace", "Lists.Open", "--prefix", "lists.", "--profile", "abi64-le-v1",
      "--model-registry", "tests/roadmap/interfaces/registry-alloc.json"], "exact"),
    ("tests/roadmap/interfaces/Interfaces/Mix.lean", "tests/roadmap/interfaces/air/0.17.1/mix",
     ["--namespace", "Interfaces.Mix", "--prefix", "mix.", "--profile", "abi64-le-v1",
      "--model-registry", "tests/roadmap/interfaces/registry-alloc.json"], "exact"),
    ("tests/roadmap/interfaces/Interfaces/Pair.lean", "tests/roadmap/interfaces/air/0.17.1/pair",
     ["--namespace", "Interfaces.Pair", "--prefix", "pair.", "--profile", "abi64-le-v1",
      "--model-registry", "tests/roadmap/interfaces/registry-alloc.json"], "exact"),
    ("tests/roadmap/interfaces/Interfaces/Sentinel.lean", "tests/roadmap/interfaces/air/0.17.1/sentinel",
     ["--namespace", "Interfaces.Sentinel", "--prefix", "source.", "--profile", "abi64-le-v1",
      "--model-registry", "tests/roadmap/interfaces/registry-alloc.json"], "exact"),
    ("tests/roadmap/interfaces/Interfaces/Wide.lean", "tests/roadmap/interfaces/air/0.17.1/wide",
     ["--namespace", "Interfaces.Wide", "--prefix", "wide.", "--profile", "abi64-le-v1",
      "--model-registry", "tests/roadmap/interfaces/registry-alloc.json"], "exact"),
    ("tests/roadmap/interfaces/Interfaces/Kinds.lean", "tests/roadmap/interfaces/air/0.17.1/kinds",
     ["--namespace", "Interfaces.Kinds", "--prefix", "kinds.", "--profile", "abi64-le-v1",
      "--model-registry", "tests/roadmap/interfaces/registry-alloc.json", "--name-bool-enc"], "exact"),
    ("tests/roadmap/interfaces/Interfaces/Scalars.lean", "tests/roadmap/interfaces/air/0.17.1/scalars",
     ["--namespace", "Interfaces.Scalars", "--prefix", "scalars.", "--profile", "abi64-le-v1",
      "--model-registry", "tests/roadmap/interfaces/registry-alloc.json"], "exact"),
    ("tests/roadmap/interfaces/Interfaces/Grow.lean", "tests/roadmap/interfaces/air/0.17.1/grow",
     ["--namespace", "Interfaces.Grow", "--prefix", "grow.", "--profile", "abi64-le-v1",
      "--model-registry", "tests/roadmap/interfaces/registry-alloc.json"], "exact"),
    ("tests/roadmap/interfaces/Interfaces/Raw.lean", "tests/roadmap/interfaces/air/0.17.1/raw",
     ["--namespace", "Interfaces.Raw", "--prefix", "raw.", "--profile", "abi64-le-v1",
      "--model-registry", "tests/roadmap/interfaces/registry-alloc.json"], "exact"),
    ("tests/roadmap/interfaces/Interfaces/Rnd.lean", "tests/roadmap/interfaces/air/0.17.1/rnd",
     ["--namespace", "Interfaces.Rnd", "--prefix", "rnd.", "--profile", "abi64-le-v1",
      "--model-registry", "tests/roadmap/interfaces/registry-random.json"], "exact"),
    ("tests/roadmap/io-open/IoOpen/IoSlot.lean", "tests/roadmap/io-open/air/0.17.1",
     ["--namespace", "IoOpen.IoSlot", "--prefix", "ioslot.", "--profile", "abi64-le-v1",
      "--model-registry", "tests/roadmap/io-open/registry.json", "--io-model", "translated"], "exact"),
    ("tests/roadmap/io-open/IoOpen/IoFile.lean", "tests/roadmap/io-open/air-file/0.17.1",
     ["--namespace", "IoOpen.IoFile", "--prefix", "iofile.", "--profile", "abi64-le-v1",
      "--model-registry", "tests/roadmap/io-open/registry.json", "--io-model", "translated"], "exact"),
    ("tests/roadmap/io-open/IoOpen/IoFutex.lean", "tests/roadmap/io-open/air-futex/0.17.1",
     ["--namespace", "IoOpen.IoFutex", "--prefix", "sync.", "--profile", "abi64-le-v1",
      "--model-registry", "tests/roadmap/io-open/registry-futex.json", "--io-model", "translated"], "exact"),
    ("tests/roadmap/io-open/IoOpen/IoPark.lean", "tests/roadmap/io-open/air-park/0.17.1",
     ["--namespace", "IoOpen.IoPark", "--prefix", "iopark.", "--profile", "abi64-le-v1",
      "--model-registry", "tests/roadmap/io-open/registry-futex.json", "--io-model", "translated"], "exact"),
    ("tests/roadmap/pointer-bytes/PtrBytes/Gen.lean", "tests/roadmap/pointer-bytes/air/0.17.1",
     ["--namespace", "PtrBytes", "--prefix", "ptrbytes.", "--profile", "abi64-le-v1"], "exact"),
    ("tests/roadmap/opaque-pointers/Roundtrip/Gen.lean", "tests/roadmap/opaque-pointers/air-roundtrip/0.17.1",
     ["--namespace", "Roundtrip", "--prefix", "roundtrip.", "--profile", "abi64-le-v1"], "exact"),
    ("tests/roadmap/unfair-lock/UnfairLock/Gen.lean", "tests/roadmap/unfair-lock/air/0.17.1",
     ["--namespace", "UnfairLock", "--prefix", "unfair_lock."], "exact"),
    ("tests/roadmap/unfair-lock/UnfairMutex/Gen.lean", "tests/roadmap/unfair-lock/air-mutex/0.15.2",
     ["--namespace", "UnfairMutex", "--prefix", "unfair_mutex."], "exact"),
    ("tests/roadmap/deadline-budget/DeadlineBudget/Gen.lean", "tests/roadmap/deadline-budget/air/0.17.1",
     ["--namespace", "DeadlineBudget", "--prefix", "deadline_budget.",
      "--model-registry", "tests/roadmap/deadline-budget/registry.json", "--io-model", "translated"], "exact"),
    ("tests/roadmap/io-clock/IoClock/V0_17_1/Gen.lean", "tests/roadmap/io-clock/air/0.17.1",
     ["--namespace", "IoClock.V0_17_1", "--prefix", "ioclock.", "--profile", "abi64-le-v1",
      "--model-registry", "tests/roadmap/io-open/registry.json", "--io-model", "translated"], "exact"),
    ("tests/roadmap/io-clock/IoClock/V0_16_0/Gen.lean", "tests/roadmap/io-clock/air/0.16.0",
     ["--namespace", "IoClock.V0_16_0", "--prefix", "ioclock.", "--profile", "abi64-le-v1",
      "--model-registry", "tests/roadmap/io-open/registry.json", "--io-model", "translated"], "exact"),
    ("tests/roadmap/cond-cancel/CondCancel/Gen.lean", "tests/roadmap/cond-cancel/air/0.16.0",
     ["--namespace", "CondCancel", "--prefix", "cond_cancel."], "exact"),
    ("tests/roadmap/cond-cancel/CondCancel/Receive.lean", "tests/roadmap/cond-cancel/air-receive/0.17.1",
     ["--namespace", "CondCancel.Receive", "--prefix", "receive.", "--profile", "abi64-le-v1",
      "--model-registry", "tests/roadmap/io-open/registry-futex.json", "--io-model", "translated"], "exact"),
    ("tests/roadmap/cond-timeout/CondTimeout/Gen.lean", "tests/roadmap/cond-timeout/air/0.17.1",
     ["--namespace", "CondTimeout", "--prefix", "cond_timeout.", "--profile", "abi64-le-v1",
      "--model-registry", "tests/roadmap/io-open/registry-futex.json", "--io-model", "translated"], "exact"),
    ("tests/roadmap/event-reuse/EventReuse/Gen.lean", "tests/roadmap/event-reuse/air/0.17.1",
     ["--namespace", "EventReuse", "--prefix", "event_reuse.", "--profile", "abi64-le-v1",
      "--model-registry", "tests/roadmap/event-reuse/registry.json", "--io-model", "translated"], "exact"),
    ("tests/roadmap/cond-late/CondLate/Gen.lean", "tests/roadmap/cond-late/air/0.17.1",
     ["--namespace", "CondLate", "--prefix", "cond_late.", "--profile", "abi64-le-v1",
      "--model-registry", "tests/roadmap/io-open/registry-futex.json", "--io-model", "translated"], "exact"),
    ("tests/roadmap/event-timed/EventTimed/Gen.lean", "tests/roadmap/event-timed/air/0.15.2",
     ["--namespace", "EventTimed", "--prefix", "event_timed."], "exact"),
    ("tests/roadmap/cond-timed/CondTimed/Gen.lean", "tests/roadmap/cond-timed/air/0.15.2",
     ["--namespace", "CondTimed", "--prefix", "cond_timed."], "exact"),
    ("tests/roadmap/thread-rwlock/ThreadRwLock/Gen.lean", "tests/roadmap/thread-rwlock/air/0.15.2",
     ["--namespace", "ThreadRwLock", "--prefix", "thread_rwlock."], "exact"),
    # What stands in for a translation that a gate makes (`like` in assurance/premises.json).
    ("tests/roadmap/io-threaded/Retained/Slots.lean", "tests/roadmap/io-threaded/air-linux/0.17.1",
     ["--namespace", "IoThreaded.Slots", "--profile", "abi64-le-v1", "--io-model", "translated"], "exact"),
    ("tests/roadmap/vector-layouts/Retained/StridedMem.lean", "tests/roadmap/vector-layouts/air-strided/0.17.1",
     ["--namespace", "StridedMem", "--prefix", "strided_mem.", "--allow-unqualified-build-mode"], "exact"),
    ("tests/roadmap/vector-layouts/Retained/StridedLanes.lean", "tests/roadmap/vector-layouts/air-strided-lanes/0.17.1",
     ["--namespace", "StridedLanes", "--prefix", "strided_lanes.", "--allow-unqualified-build-mode"], "exact"),
    ("tests/roadmap/vector-layouts/Retained/StridedRuntime.lean", "tests/roadmap/vector-layouts/air-strided-runtime/0.15.2",
     ["--namespace", "StridedRuntime", "--prefix", "strided_runtime.", "--allow-unqualified-build-mode"], "exact"),
    ("tests/roadmap/vector-layouts/Retained/StridedAvx.lean", "tests/roadmap/vector-layouts/air-strided-avx/x86_64_v4/0.17.1",
     ["--namespace", "StridedAvx", "--prefix", "strided_avx.", "--allow-unqualified-build-mode"], "exact"),
    ("tests/roadmap/vector-layouts/Retained/CMem.lean", "tests/roadmap/vector-layouts/air-c/0.17.1",
     ["--namespace", "CMem", "--prefix", "c_mem.", "--allow-unqualified-build-mode"], "exact"),
    ("tests/roadmap/interfaces/Interfaces/Callbacks.lean", "tests/roadmap/callbacks/air/0.17.1",
     ["--namespace", "Interfaces.Callbacks", "--prefix", "callbacks.", "--profile", "abi64-le-v1",
      "--model-registry", "tests/roadmap/interfaces/registry-callbacks-0.17.1.json"], "exact"),
    # E02 callback contracts and A01 environment/region asm: fresh 0.17.1 translations.
    ("tests/roadmap/callbacks/Callbacks/Gen.lean", "tests/roadmap/callbacks/air/0.17.1",
     ["--namespace", "Callbacks", "--prefix", "callbacks.", "--profile", "abi64-le-v1",
      "--model-registry", "tests/roadmap/callbacks/registry-0.17.1.json"], "exact"),
    ("tests/roadmap/callbacks/Callbacks/Async.lean", "tests/roadmap/callbacks/air-async/0.17.1",
     ["--namespace", "Callbacks.Async", "--prefix", "async_cb.", "--profile", "abi64-le-v1",
      "--model-registry", "tests/roadmap/callbacks/registry-async-0.17.1.json"], "exact"),
    ("tests/roadmap/asm-effects/AsmEnv/Gen.lean", "tests/roadmap/asm-effects/air-env/0.17.1",
     ["--namespace", "AsmEnv", "--prefix", "asm_env.", "--profile", "abi64-le-v1"], "exact"),
    ("tests/roadmap/std-sha2/StdSha2/Gen.lean", "tests/roadmap/std-sha2/air/linux/0.17.1",
     ["--namespace", "StdSha2", "--prefix", "sha2.", "--profile", "abi64-le-v1"], "exact"),
    ("tests/roadmap/asm-a64/Limbs/Gen.lean", "tests/roadmap/asm-a64/air/linux/0.17.1",
     ["--namespace", "Limbs", "--prefix", "limbs.", "--profile", "abi64-le-v1"], "exact"),
    ("tests/roadmap/asm-crc32/Crc32/Gen.lean", "tests/roadmap/asm-crc32/air/linux/0.17.1",
     ["--namespace", "Crc32", "--prefix", "crc32.", "--profile", "abi64-le-v1"], "exact"),
    ("tests/roadmap/asm-identity/Pack/Gen.lean", "tests/roadmap/asm-identity/air/pack/0.17.1",
     ["--namespace", "Pack", "--prefix", "pack.", "--profile", "abi64-le-v1"], "exact"),
    ("tests/roadmap/asm-identity/Divide/Gen.lean", "tests/roadmap/asm-identity/air/divide/0.17.1",
     ["--namespace", "Divide", "--prefix", "divide.", "--profile", "abi64-le-v1"], "exact"),
    ("tests/roadmap/asm-a64/Env/Gen.lean", "tests/roadmap/asm-a64/air/env/0.17.1",
     ["--namespace", "Env", "--prefix", "env.", "--profile", "abi64-le-v1"], "exact"),
    ("tests/roadmap/futures/Futures/Gen.lean", "tests/roadmap/futures/air/0.17.1",
     ["--namespace", "Futures", "--prefix", "futures."], "exact"),
    ("tests/roadmap/futures/FuturesEnv17/Gen.lean", "tests/roadmap/futures/air-env/0.17.1",
     ["--namespace", "FuturesEnv17", "--prefix", "futures_env.", "--model-registry",
      "tests/roadmap/futures/registry-env-0.17.1.json"], "exact"),
    ("tests/roadmap/loop-tactics/nested/Nested/Gen.lean", "tests/roadmap/loop-tactics/nested/air",
     ["--namespace", "Nested", "--prefix", "nested."], "exact"),
    ("tests/roadmap/loop-tactics/counted/Counted/Gen.lean", "tests/roadmap/loop-tactics/counted/air",
     ["--namespace", "Counted", "--prefix", "counted."], "exact"),
    ("tests/roadmap/loop-tactics/search/Search/Gen.lean", "tests/roadmap/loop-tactics/search/air",
     ["--namespace", "Search", "--prefix", "search."], "exact"),
    ("tests/roadmap/loop-tactics/offer/Offer/Gen.lean", "tests/roadmap/loop-tactics/offer/air",
     ["--namespace", "Offer", "--prefix", "offer."], "exact"),
    ("tests/roadmap/loop-tactics/fill/Fill/Gen.lean", "tests/roadmap/loop-tactics/fill/air",
     ["--namespace", "Fill", "--prefix", "fill."], "exact"),
    ("tests/roadmap/loop-tactics/keep/Keep/Gen.lean", "tests/roadmap/loop-tactics/keep/air",
     ["--namespace", "Keep", "--prefix", "keep."], "exact"),
    ("tests/roadmap/loop-tactics/sweep/Sweep/Gen.lean", "tests/roadmap/loop-tactics/sweep/air",
     ["--namespace", "Sweep", "--prefix", "sweep."], "exact"),
    ("tests/roadmap/loop-tactics/items/Items/Gen.lean", "tests/roadmap/loop-tactics/items/air",
     ["--namespace", "Items", "--prefix", "items."], "exact"),
    ("tests/roadmap/loop-tactics/indexed/Indexed/Gen.lean", "tests/roadmap/loop-tactics/indexed/air",
     ["--namespace", "Indexed", "--prefix", "indexed."], "exact"),
    ("tests/roadmap/loop-tactics/sift/Sift/Gen.lean", "tests/roadmap/loop-tactics/sift/air",
     ["--namespace", "Sift", "--prefix", "sift."], "exact"),
    ("tests/roadmap/loop-tactics/switch/Switch/Gen.lean", "tests/roadmap/loop-tactics/switch/air",
     ["--namespace", "Switch", "--prefix", "switch."], "exact"),
    ("tests/roadmap/loop-tactics/moves/Moves/Gen.lean", "tests/roadmap/loop-tactics/moves/air",
     ["--namespace", "Moves", "--prefix", "moves."], "exact"),
    ("tests/roadmap/dispatch-templates/Tok/Gen.lean", "tests/roadmap/dispatch-templates/air",
     ["--namespace", "Tok", "--prefix", "source."], "exact"),
    # dispatch/check.sh: the hand-written AIR of a nested machine (Emitter.lean).
    ("tests/roadmap/dispatch/Countdown/Gen.lean", "tests/roadmap/dispatch/air", ["--namespace", "Dispatch"], "exact"),
    ("tests/roadmap/loop-tactics/digest/Digest/Gen.lean", "tests/roadmap/loop-tactics/digest/air",
     ["--namespace", "Digest", "--prefix", "digest."], "exact"),
    ("tests/roadmap/loop-tactics/blocks/Blocks/Gen.lean", "tests/roadmap/loop-tactics/blocks/air",
     ["--namespace", "Blocks", "--prefix", "blocks."], "exact"),
    ("tests/roadmap/loop-tactics/partial/Partial/Gen.lean", "tests/roadmap/loop-tactics/partial/air",
     ["--namespace", "Partial", "--prefix", "partial."], "exact"),
    ("tests/roadmap/loop-tactics/upto/Upto/Gen.lean", "tests/roadmap/loop-tactics/upto/air",
     ["--namespace", "Upto", "--prefix", "upto."], "exact"),
    ("tests/roadmap/loop-tactics/wait/Wait/Gen.lean", "tests/roadmap/loop-tactics/wait/air",
     ["--namespace", "Wait", "--prefix", "wait."], "exact"),
    ("tests/roadmap/loop-tactics/joins/Joins/Gen.lean", "tests/roadmap/loop-tactics/joins/air",
     ["--namespace", "Joins", "--prefix", "joins."], "exact"),
    ("tests/roadmap/loop-tactics/retry/Retry/Gen.lean", "tests/roadmap/loop-tactics/retry/air",
     ["--namespace", "Retry", "--prefix", "retry."], "exact"),
    ("tests/roadmap/loop-tactics/consume/Consume/Gen.lean", "tests/roadmap/loop-tactics/consume/air",
     ["--namespace", "Consume", "--prefix", "consume."], "exact"),
    ("tests/roadmap/loop-tactics/fold/Fold/Gen.lean", "tests/roadmap/loop-tactics/fold/air",
     ["--namespace", "Fold", "--prefix", "fold."], "exact"),
    ("tests/roadmap/loop-tactics/branch/Branch/Gen.lean", "tests/roadmap/loop-tactics/branch/air",
     ["--namespace", "Branch", "--prefix", "branch."], "exact"),
    ("tests/roadmap/loop-tactics/swap/Swap/Gen.lean", "tests/roadmap/loop-tactics/swap/air",
     ["--namespace", "Swap", "--prefix", "swap."], "exact"),
    # P09 retranslations (docs/invariant-synthesis.md, "Retranslation"): the same sources by other
    # Zig versions, and the lists with permuted `Node` fields, each under its own root with the
    # module names of the first translation (the variants of scripts/invgen.py VARIANTS;
    # tests/roadmap/loop-tactics/check-variants.sh).
    *[(f"{directory}/{version}/{namespace}/Gen.lean", f"{directory}/{version}/air",
       ["--namespace", namespace, "--prefix", prefix], "exact")
      for root, namespace, prefix in [("tests/roadmap/loop-tactics/counted", "Counted", "counted."),
                                      ("tests/roadmap/loop-tactics/nested", "Nested", "nested."),
                                      ("tests/roadmap/loop-tactics/search", "Search", "search."),
                                      ("tests/roadmap/loop-tactics/offer", "Offer", "offer."),
                                      ("tests/roadmap/loop-tactics/fill", "Fill", "fill."),
                                      ("tests/roadmap/loop-tactics/keep", "Keep", "keep."),
                                      ("tests/roadmap/loop-tactics/sweep", "Sweep", "sweep."),
                                      ("tests/roadmap/loop-tactics/items", "Items", "items."),
                                      ("tests/roadmap/loop-tactics/indexed", "Indexed", "indexed."),
                                      ("tests/roadmap/loop-tactics/sift", "Sift", "sift."),
                                      ("tests/roadmap/loop-tactics/switch", "Switch", "switch."),
                                      ("tests/roadmap/loop-tactics/moves", "Moves", "moves."),
                                      ("tests/roadmap/dispatch-templates", "Tok", "source."),
                                      ("tests/roadmap/loop-tactics/digest", "Digest", "digest."),
                                      ("tests/roadmap/loop-tactics/blocks", "Blocks", "blocks."),
                                      ("tests/roadmap/loop-tactics/partial", "Partial", "partial."),
                                      ("tests/roadmap/loop-tactics/retry", "Retry", "retry."),
                                      ("tests/roadmap/loop-tactics/upto", "Upto", "upto."),
                                      ("tests/roadmap/loop-tactics/joins", "Joins", "joins."),
                                      ("tests/roadmap/loop-tactics/wait", "Wait", "wait."),
                                      ("tests/roadmap/loop-tactics/consume", "Consume", "consume.")]
      for directory, versions in [INVGEN_VARIANTS[root]] for version in versions],
    # (the list's other Zig versions: the AIR of tests/roadmap/interfaces; a variant with a source
    # of its own has its export in its root)
    *[(f"{directory}/{variant}/Proofs/Lists/Open.lean",
       f"tests/roadmap/interfaces/air/{variant}/lists" if variant[0].isdigit() else f"{directory}/{variant}/air",
       ["--namespace", "Lists.Open", "--prefix", "lists.", "--profile", "abi64-le-v1",
        "--model-registry", "tests/roadmap/interfaces/registry-alloc.json"], "exact")
      for directory, variants in [INVGEN_VARIANTS["."]] for variant in variants],
    # P04/P06: the ring-buffer queue (0.17.1; queue-adt/check.sh).
    ("tests/roadmap/queue-adt/QueueAdt/Gen.lean", "tests/roadmap/queue-adt/air/0.17.1",
     ["--namespace", "QueueAdt", "--prefix", "queue."], "exact"),
    # P04: the finite maps behind an interface (0.17.1; map-adt/check.sh).
    ("tests/roadmap/map-adt/MapAdt/Gen.lean", "tests/roadmap/map-adt/air/0.17.1",
     ["--namespace", "MapAdt", "--prefix", "map.", "--profile", "abi64-le-v1",
      "--name-bool-enc", "--model-registry", "tests/roadmap/map-adt/registry-map.json"], "exact"),
    ("tests/roadmap/thread-locals/ThreadLocals/Gen.lean", "tests/roadmap/thread-locals/air/0.16.0",
     ["--namespace", "ThreadLocals", "--prefix", "thread_locals."], "exact"),
    ("tests/roadmap/vector-layouts/Lanes/Gen.lean", "tests/roadmap/vector-layouts/air/0.16.0",
     ["--namespace", "Lanes", "--prefix", "lanes."], "exact"),
    ("tests/roadmap/volatile-effects/DeviceEffects/Gen.lean", "tests/roadmap/volatile-effects/air/0.16.0",
     ["--namespace", "DeviceEffects", "--prefix", "device_effects.",
      "--device-contract", str(ROOT / "tests/roadmap/volatile-effects/uart.json")], "exact"),
    # check-device.sh translates only `elapsed` (the declared rdtsc device event).
    ("tests/roadmap/volatile-effects/DeviceAsm/Gen.lean",
     "tests/roadmap/volatile-effects/air-asm/0.16.0/device_asm.elapsed.json",
     ["--namespace", "DeviceAsm", "--prefix", "device_asm.",
      "--device-contract", str(ROOT / "tests/roadmap/volatile-effects/tsc.json")], "exact"),
    # tests/roadmap/alloc-fba/check.sh: the Zig 0.17.1 translation (0.16.0's is checked in a check tree).
    ("tests/roadmap/alloc-fba/AllocFba/Gen.lean", "tests/roadmap/alloc-fba/air/0.17.1/client-linux",
     ["--namespace", "AllocFba.Gen", "--prefix", "client."], "exact"),
    # tests/roadmap/alloc-budget/check.sh: a program's own allocator over an open child.
    ("tests/roadmap/alloc-budget/AllocBudget/Gen.lean", "tests/roadmap/alloc-budget/air/0.17.1/budget-linux",
     ["--namespace", "AllocBudget.Gen", "--prefix", "budget.",
      "--model-registry", "tests/roadmap/interfaces/registry-alloc.json"], "exact"),
    # tests/roadmap/alloc-slots/check.sh: a program's own allocator with no child.
    ("tests/roadmap/alloc-slots/AllocSlots/Gen.lean", "tests/roadmap/alloc-slots/air/0.17.1/slots-linux",
     ["--namespace", "AllocSlots.Gen", "--prefix", "slots.",
      "--model-registry", "tests/roadmap/interfaces/registry-alloc.json"], "exact"),
    # tests/roadmap/alloc-pools/check.sh: other slot pools, for the generated state family.
    ("tests/roadmap/alloc-pools/AllocPools/Gen.lean", "tests/roadmap/alloc-pools/air/0.17.1/pools-linux",
     ["--namespace", "AllocPools.Gen", "--prefix", "pools.",
      "--model-registry", "tests/roadmap/interfaces/registry-alloc.json"], "exact"),
    # tests/roadmap/alloc-wrappers/check.sh: other wrappers of one child, for the generated state family.
    ("tests/roadmap/alloc-wrappers/AllocWrappers/Gen.lean", "tests/roadmap/alloc-wrappers/air/0.17.1/wrappers-linux",
     ["--namespace", "AllocWrappers.Gen", "--prefix", "wrappers.",
      "--model-registry", "tests/roadmap/interfaces/registry-alloc.json"], "exact"),
] + [
    # tests/roadmap/libm-contract/check.sh: compiler_rt's `@exp` and `@cos` (no libc) at every version, and
    # the platform's `@exp`, whose contract is premise MTH-08.
    (f"tests/roadmap/libm-contract/LibmClient/V{v.replace('.', '_')}/{module}/Gen.lean",
     f"tests/roadmap/libm-contract/air/{v}/{export}",
     ["--namespace", f"LibmClient.V{v.replace('.', '_')}.{module}", "--prefix",
      "hann." if module == "Hann" else "logistic.", *extra], "exact")
    for v, module, export, extra in (
        *((v, "Hann", "hann-x86_64-linux", []) for v in ("0.14.1", "0.15.2", "0.16.0", "0.17.1")),
        ("0.14.1", "X64", "x86_64-linux", []), ("0.15.2", "X64", "x86_64-linux", []),
        ("0.16.0", "X64", "x86_64-linux", []), ("0.17.1", "X64", "x86_64-linux", []),
        ("0.14.1", "Musl", "x86_64-linux-musl",
         ["--allow-unqualified-build-mode", "--assume-platform-libm"]),
        ("0.15.2", "Macos", "aarch64-macos",
         ["--allow-unqualified-build-mode", "--assume-platform-libm"]))
] + [
    # tests/roadmap/fast-math/check.sh: the flagged dot product (premise MTH-09) at every version.
    (f"tests/roadmap/fast-math/FastMath/V{v.replace('.', '_')}/Gen.lean", f"tests/roadmap/fast-math/air/dot/{v}",
     ["--namespace", f"FastMath.V{v.replace('.', '_')}", "--prefix", "regions.dot."], "exact")
    for v in ("0.14.1", "0.15.2", "0.16.0", "0.17.1")
] + [
    # tests/roadmap/alloc-fba/check.sh: the wasm32-wasi translations (32-bit pointer width).
    (f"tests/roadmap/alloc-fba/AllocFba/Wasm32/V{v.replace('.', '_')}/Gen.lean",
     f"tests/roadmap/alloc-fba/air/{v}/client-wasm32",
     ["--namespace", f"AllocFba.Wasm32.V{v.replace('.', '_')}.Gen", "--prefix", "client."], "exact")
    for v in ("0.16.0", "0.17.1")
] + [
    # tests/roadmap/alloc-translated/check.sh: the Zig 0.17.1 translations (0.16.0's are checked in
    # a check tree).
    (f"tests/roadmap/alloc-translated/AllocTranslated/{prog.title()}{target.title()}.lean",
     f"tests/roadmap/alloc-translated/air/0.17.1/{prog}-{target}",
     ["--namespace", f"AllocTranslated.{prog.title()}{target.title()}", "--prefix", f"{prog}."], "exact")
    for prog in ("page", "seq", "fba", "arena") for target in ("linux", "macos")
] + [
    # tests/roadmap/address-reuse/check.sh: workers that free through a function without a sync op.
    ("tests/roadmap/address-reuse/AddressReuse/Release.lean", "tests/roadmap/address-reuse/air/0.17.1",
     ["--namespace", "AddressReuse.Release", "--prefix", "release."],
     "exact"),
    # The same check: threads that share the host's state through registry models.
    ("tests/roadmap/address-reuse/AddressReuse/Host.lean", "tests/roadmap/address-reuse/air-host/0.17.1",
     ["--namespace", "AddressReuse.Host", "--prefix", "host.",
      "--model-registry", str(ROOT / "tests/roadmap/address-reuse/registry-host.json")], "exact"),
] + [
    # tests/roadmap/allocation-policy/check.sh: the Zig 0.17.1 translations (0.16.0's are checked
    # in a check tree).
    (f"tests/roadmap/allocation-policy/AllocPolicy/{module}.lean",
     f"tests/roadmap/allocation-policy/air/0.17.1/{prog}-linux",
     ["--namespace", f"AllocPolicy.{module}", "--prefix", f"{prog}."], "exact")
    for prog, module in (("policy", "PolicyLinux"), ("lp", "LpLinux"))
] + [
    # The same check: the lists differential's TestAllocator (tests/diff/lists/environment.zig).
    ("tests/diff/ListsEnvironment.lean", "tests/roadmap/allocation-policy/air/0.17.1/environment-linux",
     ["--namespace", "DiffTest.ListsEnvironment", "--prefix", "environment."], "exact"),
] + [
    # tests/roadmap/detached-threads/check.sh: Thread.detach (STD-03), Zig 0.17.1.
    ("tests/roadmap/detached-threads/Detached/Gen.lean", "tests/roadmap/detached-threads/air/0.17.1",
     ["--namespace", "Detached", "--prefix", "detached."], "exact"),
    # The same check: moved join handles (handles.zig), Zig 0.17.1.
    ("tests/roadmap/detached-threads/Handles/Gen.lean", "tests/roadmap/detached-threads/air-handles/0.17.1",
     ["--namespace", "Handles", "--prefix", "handles."], "exact"),
] + [
    # tests/roadmap/alloc-arena/check.sh: the stock arena (both targets) and the patched one.
    (f"tests/roadmap/alloc-arena/AllocArena/{module}.lean", f"tests/roadmap/alloc-arena/air/0.16.0/{d}",
     ["--namespace", f"AllocArena.{module}", "--prefix", "arena."], "exact")
    for d, module in (("arena-linux", "ArenaLinux"), ("arena-macos", "ArenaMacos"),
                      ("arena-fixed-linux", "ArenaFixedLinux"))
] + [
    # T03 check.sh: big_endian.zig per Zig version and target.
    (f"tests/roadmap/big-endian/BigEndian/V{v.replace('.', '_')}/{ns}/Gen.lean",
     f"tests/roadmap/big-endian/air/{v}/{target}",
     ["--namespace", f"BigEndian.V{v.replace('.', '_')}.{ns}", "--prefix", "big_endian."], "exact")
    for v in ("0.14.1", "0.15.2", "0.16.0", "0.17.1")
    for ns, target in (("S390x", "s390x-linux"), ("Mips64", "mips64-linux"), ("X64", "x86_64-linux"))
] + [
    # T05 wasm-correspondence/check.sh: kernels.zig per Zig version and target.
    (f"tests/roadmap/wasm-correspondence/WasmCorrespondence/V{v.replace('.', '_')}/{ns}/Gen.lean",
     f"tests/roadmap/wasm-correspondence/air/{v}/{target}",
     ["--float-semantics", "compiler-rt", "--namespace", f"WasmCorrespondence.V{v.replace('.', '_')}.{ns}",
      "--prefix", "kernels."], "exact")
    for v in ("0.16.0", "0.17.1")
    for ns, target in (("X64", "x86_64-linux"), ("A64", "aarch64-macos"), ("Wasm32", "wasm32-freestanding"),
                       ("Wasi", "wasm32-wasi"))
] + [
    # T03 concurrency.sh: concurrency.zig per Zig version and target.
    (f"tests/roadmap/big-endian/BigEndian/Conc/V{v.replace('.', '_')}/{ns}/Gen.lean",
     f"tests/roadmap/big-endian/air/{v}/concurrency/{target}",
     ["--namespace", f"BigEndian.Conc.V{v.replace('.', '_')}.{ns}", "--prefix", "concurrency."], "exact")
    for v in ("0.14.1", "0.15.2", "0.17.1")
    for target, ns in (("s390x-linux", "S390x"), ("mips64-linux", "Mips64"), ("x86_64-linux", "X64"))
] + [
    # T03 check.sh: names.zig (`@tagName`, `@errorName`), packed_bits.zig (packed unions, packed
    # structs with a float field), padded_packed.zig (packed types with padding bytes),
    # vector_lanes.zig (vectors in memory), wide_align.zig (the targets' alignment caps),
    # agg_bytes.zig (the bytes of aggregates), f80.zig (`f80` in memory), heap_word.zig (an atomic
    # word from any allocator) and heap_word_run.zig (from the translated FixedBufferAllocator)
    # per Zig version and target.
    (f"tests/roadmap/big-endian/BigEndian/{lib}/V{v.replace('.', '_')}/{ns}/Gen.lean",
     f"tests/roadmap/big-endian/air/{v}/{src}/{target}",
     ["--namespace", f"BigEndian.{lib}.V{v.replace('.', '_')}.{ns}", "--prefix", f"{src}.", *mode],
     "exact")
    for lib, src, mode in (("Names", "names", []), ("PackedBits", "packed_bits", []),
                           ("PaddedPacked", "padded_packed", []),
                           ("VectorLanes", "vector_lanes", []), ("WideAlign", "wide_align", []),
                           ("AggBytes", "agg_bytes", []), ("F80", "f80", []),
                           ("HeapWord", "heap_word", OPEN_ALLOCATOR),
                           ("HeapWordRun", "heap_word_run", []))
    for v in ("0.14.1", "0.15.2", "0.16.0", "0.17.1")
    for target, ns in (("s390x-linux", "S390x"), ("mips64-linux", "Mips64"), ("x86_64-linux", "X64"))
] + [
    # T03 check.sh: err_casts.zig (error storage in a `@bitCast`), which later versions reject.
    (f"tests/roadmap/big-endian/BigEndian/ErrCasts/V{v.replace('.', '_')}/{ns}/Gen.lean",
     f"tests/roadmap/big-endian/air/{v}/err_casts/{target}",
     ["--namespace", f"BigEndian.ErrCasts.V{v.replace('.', '_')}.{ns}", "--prefix", "err_casts."], "exact")
    for v in ("0.14.1", "0.15.2")
    for target, ns in (("s390x-linux", "S390x"), ("mips64-linux", "Mips64"), ("x86_64-linux", "X64"))
] + [
    # L07/L08 packed-casts/check.sh: one translation per source and version.
    (f"tests/roadmap/packed-casts/PackedCasts/V{v.replace('.', '_')}/{ns}.lean",
     f"tests/roadmap/packed-casts/air/{v}/{src}",
     ["--namespace", f"PackedCasts.V{v.replace('.', '_')}.{ns}", "--prefix", f"{src}."], "exact")
    for src, ns, versions in (
        ("packed_casts", "PackedCasts", ("0.14.1", "0.15.2", "0.16.0", "0.17.1")),
        ("logical017", "Logical017", ("0.17.1",)),
        ("vector_fields", "VectorFields", ("0.14.1", "0.15.2")),
        ("auto_items", "AutoItems", ("0.14.1", "0.15.2")),
        ("opt_items", "OptItems", ("0.14.1", "0.15.2")),
        ("tuple_items", "TupleItems", ("0.14.1", "0.15.2")),
        ("error_items", "ErrorItems", ("0.14.1", "0.15.2")),
        ("tuple_fields", "TupleFields", ("0.14.1", "0.15.2")),
        ("struct_fields", "StructFields", ("0.14.1", "0.15.2")),
        ("union_payloads", "UnionPayloads", ("0.14.1", "0.15.2")),
        ("sentinel_arrays", "SentinelArrays", ("0.14.1", "0.15.2", "0.16.0")),
        ("void_casts", "VoidCasts", ("0.14.1", "0.15.2", "0.16.0", "0.17.1")),
        ("void017", "Void017", ("0.17.1",)),
        ("packed_eq", "PackedEq", ("0.14.1", "0.15.2", "0.16.0", "0.17.1")),
        ("packed_eq016", "PackedEq016", ("0.16.0", "0.17.1")),
        ("packed_const016", "PackedConst016", ("0.16.0", "0.17.1")),
        ("zero_bits", "ZeroBits", ("0.15.2", "0.16.0", "0.17.1")))
    for v in versions
] + [
    # packed-casts/check.sh: the hand-written `bitcast` of zero-bit types (no compiler emits it).
    (f"tests/roadmap/packed-casts/PackedCasts/V{v.replace('.', '_')}/VoidCast.lean",
     f"tests/roadmap/packed-casts/air-handwritten/{v}/void_cast",
     ["--namespace", f"PackedCasts.V{v.replace('.', '_')}.VoidCast", "--prefix", "void_cast."], "exact")
    for v in ("0.16.0", "0.17.1")
] + [
    # packed-casts/check.sh: opt_items.zig and tuple_items.zig for the self-hosted x86_64
    # backend (opt-in mode).
    (f"tests/roadmap/packed-casts/PackedCasts/V{v.replace('.', '_')}/{ns}.lean",
     f"tests/roadmap/packed-casts/air/{v}/{src}_x64",
     ["--namespace", f"PackedCasts.V{v.replace('.', '_')}.{ns}", "--prefix", f"{src}.",
      "--allow-unqualified-build-mode"], "exact")
    for src, ns in (("opt_items", "OptItemsX64"), ("tuple_items", "TupleItemsX64"))
    for v in ("0.14.1", "0.15.2")
] + [
    # nan-bits/check.sh (docs/architecture-audit/nan-bits.md): one translation per version.
    (f"tests/roadmap/nan-bits/NanBits/V{v.replace('.', '_')}/Gen.lean", f"tests/roadmap/nan-bits/air/{v}/nan_bits",
     ["--namespace", f"NanBits.V{v.replace('.', '_')}", "--prefix", "nan_bits."], "exact")
    for v in ("0.14.1", "0.15.2", "0.16.0", "0.17.1")
] + [
    # tuple-memory/check.sh (L07, docs/aggregate-casts.md §Tuples in memory): one translation per
    # source and version.
    (f"tests/roadmap/tuple-memory/TupleMemory/V{v.replace('.', '_')}/{module}.lean",
     f"tests/roadmap/tuple-memory/air/{v}/{src}",
     ["--namespace", f"TupleMemory.V{v.replace('.', '_')}{ns}", "--prefix", f"{src}."], "exact")
    for v in ("0.14.1", "0.15.2", "0.16.0", "0.17.1")
    for module, src, ns in (("Gen", "tuple_memory", ""), ("Fields", "tuple_fields", ".Fields"))
] + [
    # union-field-write/check.sh (docs/architecture-audit/2026-12-17-union-field-write-default.md):
    # one translation per version.
    (f"tests/roadmap/union-field-write/UnionFieldWrite/V{v.replace('.', '_')}/Gen.lean",
     f"tests/roadmap/union-field-write/air/{v}/union_field_write",
     ["--namespace", f"UnionFieldWrite.V{v.replace('.', '_')}", "--prefix", "union_field_write."], "exact")
    for v in ("0.14.1", "0.15.2", "0.16.0", "0.17.1")
] + [
    # two-locks/check.sh (ledger #two-lock-product): one translation per version, and its mutants.
    (f"tests/roadmap/two-locks/TwoLocks/V{v.replace('.', '_')}/Gen.lean", f"tests/roadmap/two-locks/air/{v}",
     ["--namespace", f"TwoLocks.V{v.replace('.', '_')}", "--prefix", "two_locks."], "exact")
    for v in ("0.16.0", "0.17.1")
] + [
    (f"tests/roadmap/two-locks/TwoLocks/Mutant/{module}/Gen.lean", f"tests/roadmap/two-locks/mutants/air/{name}",
     ["--namespace", f"TwoLocks.Mutant.{module}", "--prefix", f"{name}."], "exact")
    for name, module in (("wrong_release", "WrongRelease"), ("other_resource", "OtherResource"),
                         ("lock_order", "LockOrder"))
] + [
    # sc-order/check-store-buffer.sh (C10): one translation per version, and its mutants.
    (f"tests/roadmap/sc-order/StoreBuffer/V{v.replace('.', '_')}/Gen.lean", f"tests/roadmap/sc-order/air/{v}",
     ["--namespace", f"StoreBuffer.V{v.replace('.', '_')}", "--prefix", "store_buffer."], "exact")
    for v in ("0.14.1", "0.15.2", "0.16.0", "0.17.1")
] + [
    (f"tests/roadmap/sc-order/StoreBuffer/Mutant/{module}/Gen.lean", f"tests/roadmap/sc-order/mutants/air/{name}",
     ["--namespace", f"StoreBuffer.Mutant.{module}", "--prefix", f"{name}."], "exact")
    for name, module in (("monotonic", "Monotonic"), ("release_acquire", "ReleaseAcquire"),
                         ("acquire_load", "AcquireLoad"), ("release_store", "ReleaseStore"),
                         ("early_read", "EarlyRead"))
] + [
    # pointer-atomics/check-publish.sh (C09, M01): publish.zig over an open allocator, its closed run
    # and the run of each mutant.
    (f"tests/roadmap/pointer-atomics/Publish/V{v.replace('.', '_')}/Gen.lean",
     f"tests/roadmap/pointer-atomics/air/{v}/publish",
     ["--namespace", f"Publish.V{v.replace('.', '_')}", "--prefix", "publish.",
      "--model-registry", "tests/roadmap/interfaces/registry-alloc.json"], "exact")
    for v in ("0.14.1", "0.15.2", "0.16.0", "0.17.1")
] + [
    (f"tests/roadmap/pointer-atomics/Publish/{module}/Gen.lean", f"tests/roadmap/pointer-atomics/{air}",
     ["--namespace", f"Publish.{module.replace('/', '.')}", "--prefix", "publish_run."], "exact")
    for air, module in (("air/0.17.1/publish_run", "Run"),
                        ("mutants/air/relaxed_publish_run", "Mutant/RelaxedPublish"),
                        ("mutants/air/free_before_join_run", "Mutant/FreeBeforeJoin"))
] + [
    # enc-exactness/check.sh (docs/architecture-audit/enc-exactness.md): three sources per version.
    (f"tests/roadmap/enc-exactness/EncExactness/V{v.replace('.', '_')}/{out}.lean",
     f"tests/roadmap/enc-exactness/air/{v}/{src}",
     ["--namespace", f"EncExactness.V{v.replace('.', '_')}{ns}", "--prefix", f"{src}.", *flags], "exact")
    for src, out, ns, flags in (("enc_exactness", "Gen", "", ()),
                                ("opaque_bytes", "Opaque", ".Opaque", ()),
                                ("union_padding", "UnionPadding", ".UnionPadding", ()))
    for v in ("0.14.1", "0.15.2", "0.16.0", "0.17.1")
] + [
    # enc-exactness opt_error.zig (BUG-3): translated up to 0.16.0, rejected for 0.17.1 (check.sh).
    (f"tests/roadmap/enc-exactness/EncExactness/V{v.replace('.', '_')}/OptError.lean",
     f"tests/roadmap/enc-exactness/air/{v}/opt_error",
     ["--namespace", f"EncExactness.V{v.replace('.', '_')}.OptError", "--prefix", "opt_error."], "exact")
    for v in ("0.14.1", "0.15.2", "0.16.0")
] + [
    # L04 try-pointers/lifetimes/check.sh: five exports per version, the heap one with the
    # allocator as an open interface.
    (f"tests/roadmap/try-pointers/lifetimes/TryLifetimes/V{v.replace('.', '_')}/{out}.lean",
     f"tests/roadmap/try-pointers/lifetimes/{air.format(v)}",
     ["--namespace", f"TryLifetimes.V{v.replace('.', '_')}{ns}", "--prefix", f"{src}.", *flags],
     "exact")
    for src, out, air, ns, flags in (
        ("try_lifetimes", "Gen", "air/{}", "", ()),
        ("try_lifetimes", "HeapGen", "air-heap/{}", ".Heap",
         ("--profile", "abi64-le-v1", "--model-registry", "tests/roadmap/interfaces/registry-alloc.json")),
        ("try_payloads", "PayloadsGen", "air-payloads/{}", ".Payloads", ()),
        ("try_widths", "Bits10Gen", "air-width/{}/bits10", ".Bits10", ()),
        ("try_widths", "Bits17Gen", "air-width/{}/bits17", ".Bits17", ()))
    for v in ("0.14.1", "0.15.2", "0.16.0", "0.17.1")
] + [
    (f"tests/roadmap/pointer-width/PointerWidth/{ns}/Gen.lean", f"tests/roadmap/pointer-width/air/0.16.0/{target}",
     ["--namespace", f"PointerWidth.{ns}", "--prefix", "pointer_width.", *OPEN_ALLOCATOR], "exact")
    for ns, target in (("Wasm32", "wasm32-freestanding"), ("Wasi", "wasm32-wasi"), ("X64", "x86_64-linux"))
] + [
    # T02 check.sh: pointer_width.zig exported by Zig 0.17.1, 0.15.2 and 0.14.1.
    (f"tests/roadmap/pointer-width/PointerWidth/V{v.replace('.', '_')}/{ns}/Gen.lean",
     f"tests/roadmap/pointer-width/air/{v}/pointer_width/{target}",
     ["--namespace", f"PointerWidth.V{v.replace('.', '_')}.{ns}", "--prefix", "pointer_width.", *OPEN_ALLOCATOR],
     "exact")
    for v in ("0.14.1", "0.15.2", "0.17.1")
    for ns, target in (("Wasm32", "wasm32-freestanding"), ("Wasi", "wasm32-wasi"), ("X64", "x86_64-linux"))
] + [
    # T02 check.sh: names.zig (`@tagName`, `@errorName`) and c_ints.zig (the C integer types,
    # `isize`, extern structs) per Zig version and target.
    (f"tests/roadmap/pointer-width/PointerWidth/{d}/V{v.replace('.', '_')}/{ns}/Gen.lean",
     f"tests/roadmap/pointer-width/air/{v}/{stem}/{target}",
     ["--namespace", f"PointerWidth.{d}.V{v.replace('.', '_')}.{ns}", "--prefix", f"{stem}."], "exact")
    for stem, d in (("names", "Names"), ("c_ints", "CInts"))
    for v in ("0.14.1", "0.15.2", "0.16.0", "0.17.1")
    for ns, target in (("Wasm32", "wasm32-freestanding"), ("Wasi", "wasm32-wasi"), ("X64", "x86_64-linux"))
] + [
    # T02 check.sh: handles.zig (a `std.Thread` handle in memory) per Zig version, for the targets
    # with threads.
    (f"tests/roadmap/pointer-width/PointerWidth/Handles/V{v.replace('.', '_')}/{ns}/Gen.lean",
     f"tests/roadmap/pointer-width/air/{v}/handles/{target}",
     ["--namespace", f"PointerWidth.Handles.V{v.replace('.', '_')}.{ns}", "--prefix", "handles."], "exact")
    for v in ("0.14.1", "0.15.2", "0.16.0", "0.17.1")
    for ns, target in (("Wasi", "wasm32-wasi"), ("X64", "x86_64-linux"))
] + [
    # T02 check.sh: atomics.zig (atomic operations), vectors.zig (vectors in memory),
    # vectors_runtime.zig (runtime-index lane stores) and cptrs.zig (C and allowzero pointers as
    # values) at both pointer widths, per Zig version and target.
    (f"tests/roadmap/pointer-width/PointerWidth/{d}/V{v.replace('.', '_')}/{ns}/Gen.lean",
     f"tests/roadmap/pointer-width/air/{v}/{stem}/{target}",
     ["--namespace", f"PointerWidth.{d}.V{v.replace('.', '_')}.{ns}", "--prefix", f"{stem}."], "exact")
    for stem, d, versions in (("atomics", "Atomics", ("0.14.1", "0.15.2", "0.16.0", "0.17.1")),
                              ("vectors", "Vectors", ("0.14.1", "0.15.2", "0.16.0", "0.17.1")),
                              ("vectors_runtime", "VectorsRuntime", ("0.14.1", "0.15.2")),
                              ("cptrs", "CPtrs", ("0.14.1", "0.15.2", "0.16.0", "0.17.1")))
    for v in versions
    for ns, target in (("Wasm32", "wasm32-freestanding"), ("Wasi", "wasm32-wasi"), ("X64", "x86_64-linux"))
] + [
    # T02 check.sh: c_char.zig (`c_char` under each C ABI, unsigned on aarch64-linux).
    (f"tests/roadmap/pointer-width/PointerWidth/CChar/V{v.replace('.', '_')}/{ns}/Gen.lean",
     f"tests/roadmap/pointer-width/air/{v}/c_char/{target}",
     ["--namespace", f"PointerWidth.CChar.V{v.replace('.', '_')}.{ns}", "--prefix", "c_char."], "exact")
    for v in ("0.14.1", "0.15.2", "0.16.0", "0.17.1")
    for ns, target in (("Wasm32", "wasm32-freestanding"), ("Wasi", "wasm32-wasi"), ("X64", "x86_64-linux"),
                       ("A64", "aarch64-linux"))
] + [
    # tests/roadmap/env-boundaries/translate.sh: the committed ENV-03 registry binds the OS primitives
    # (std I/O and writev/readv, x86_64-linux and aarch64-linux; its `namespaces` table).
    (f"tests/roadmap/env-boundaries/{path}", f"tests/roadmap/env-boundaries/{air}",
     ["--namespace", ns, "--prefix", f"{src}.",
      "--model-registry", str(ROOT / f"tests/roadmap/env-boundaries/registry/{reg}.json")], "exact")
    for ns, air, src, reg in (
        ("EnvStd14", "air/0.14.1", "std_io15", "std14"),
        ("EnvStd15", "air/0.15.2", "std_io15", "std15"),
        ("EnvStd16", "air/0.16.0", "std_io16", "std16"),
        ("EnvStd17", "air/0.17.1", "std_io16", "std17"),
        ("EnvStdA64v14", "air-a64/0.14.1", "std_io15", "a64-std14"),
        ("EnvStdA64v15", "air-a64/0.15.2", "std_io15", "a64-std15"),
        ("EnvStdA64v16", "air-a64/0.16.0", "std_io16", "a64-std16"),
        ("EnvStdA64v17", "air-a64/0.17.1", "std_io16", "a64-std17"),
        ("EnvIov15", "air-iov/0.15.2", "std_iov", "iov15"),
        ("EnvIov16", "air-iov/0.16.0", "std_iov", "iov16"),
        ("EnvIov17", "air-iov/0.17.1", "std_iov", "iov17"),
        ("EnvIovA64v15", "air-iov-a64/0.15.2", "std_iov", "a64-iov15"),
        ("EnvIovA64v16", "air-iov-a64/0.16.0", "std_iov", "a64-iov16"),
        ("EnvIovA64v17", "air-iov-a64/0.17.1", "std_iov", "a64-iov17"))
    # (a program with generated invariants is a module of its own: scripts/invgen.py)
    for path in [f"{ns}/Gen.lean" if src in ("std_io15", "std_io16") else f"expected/{ns}.lean"]
] + [
    # The slot `fileClose` of `Io.Threaded` (translate.sh's `threaded` table).
    (f"tests/roadmap/env-boundaries/{ns}/Gen.lean", f"tests/roadmap/env-boundaries/{air}",
     ["--namespace", ns, "--prefix", "std_thrfile.", "--io-model", "translated",
      "--model-registry", str(ROOT / f"tests/roadmap/env-boundaries/registry/{reg}.json")], "exact")
    for ns, air, reg in (
        ("EnvThr16", "air-thr/0.16.0", "thr16"),
        ("EnvThr17", "air-thr/0.17.1", "thr17"),
        ("EnvThrA64v16", "air-thr-a64/0.16.0", "a64-thr16"),
        ("EnvThrA64v17", "air-thr-a64/0.17.1", "a64-thr17"),
        ("EnvThrConc16", "air-thrconc/0.16.0", "thr16"),
        ("EnvThrConc17", "air-thrconc/0.17.1", "thr17"),
        ("EnvThrConcA64v16", "air-thrconc-a64/0.16.0", "a64-thr16"),
        ("EnvThrConcA64v17", "air-thrconc-a64/0.17.1", "a64-thr17"))
] + [
    # The `Io.Writer` client of translate.sh, `Io.Writer.VTable` opened (EXT-05).
    (f"tests/roadmap/env-boundaries/expected/EnvWriter{v}.lean", f"tests/roadmap/env-boundaries/air-writer/{zv}",
     ["--namespace", f"EnvWriter{v}", "--prefix", "std_writer.",
      "--model-registry", str(ROOT / "tests/roadmap/env-boundaries/registry-writer.json")], "exact")
    for v, zv in (("16", "0.16.0"), ("17", "0.17.1"))
] + [
    # Its implementation `Io.Writer.Discarding.drain` (translate.sh).
    (f"tests/roadmap/env-boundaries/expected/EnvDiscard{v}.lean",
     f"tests/roadmap/env-boundaries/air-discard/{zv}",
     ["--namespace", f"EnvDiscard{v}", "--prefix", "Io.Writer.Discarding."], "exact")
    for v, zv in (("16", "0.16.0"), ("17", "0.17.1"))
] + [
    (f"tests/roadmap/error-width/expected/ErrorWidth{bits}.lean", f"tests/roadmap/error-width/air/bits{bits}",
     ["--namespace", f"ErrorWidth{bits}", "--prefix", "error_width."], "exact")
    for bits in (8, 10, 16, 17)
] + [
    # tests/roadmap/lang-long-tail/check.sh: the base translation (LangLongTail/<Key>.lean: 0.16.0,
    # or the newest version that compiles the source) and a version's own where it differs.
    (f"tests/roadmap/lang-long-tail/LangLongTail/{key}{'' if v == base else '-' + v}.lean",
     f"tests/roadmap/lang-long-tail/air/{stem}/{v}", ["--namespace", ns, "--prefix", prefix], "exact")
    for stem, ns, key, prefix, base, versions in (
        ("error_params", "ErrorParams", "ErrorParams", "error_params.", "0.16.0", ("0.16.0",)),
        ("vector_casts", "VectorCasts", "VectorCasts", "vector_casts.", "0.16.0",
         ("0.16.0", "0.17.1", "0.15.2", "0.14.1")),
        ("tls_pointers", "TlsPointers", "TlsPointers", "tls_pointers.", "0.16.0", ("0.16.0", "0.15.2")),
        ("extern_storage", "ExternStorage", "ExternStorage", "extern_storage.", "0.16.0",
         ("0.16.0", "0.15.2", "0.14.1")),
        ("error_ints", "ErrorInts", "ErrorInts", "error_ints.", "0.16.0", ("0.16.0", "0.17.1", "0.15.2", "0.14.1")),
        ("error_ints_w8", "ErrorInts", "ErrorIntsW8", "error_ints.", "0.16.0", ("0.16.0", "0.17.1", "0.15.2")),
        ("runtime_lanes", "RuntimeLanes", "RuntimeLanes", "runtime_lanes.", "0.15.2", ("0.15.2",)),
        ("float_lanes", "FloatLanes", "FloatLanes", "float_lanes.", "0.16.0", ("0.16.0", "0.15.2", "0.14.1")),
        ("float_lanes_aarch64", "FloatLanes", "FloatLanesArray", "float_lanes.", "0.17.1", ("0.17.1",)),
        ("float_bits", "FloatBits", "FloatBits", "float_bits.", "0.16.0", ("0.16.0",)),
        ("lane_shapes", "LaneShapes", "LaneShapes", "lane_shapes.", "0.16.0",
         ("0.16.0", "0.17.1", "0.15.2", "0.14.1")),
        ("bool_casts", "BoolCasts", "BoolCasts", "bool_casts.", "0.16.0",
         ("0.16.0", "0.17.1")),
        ("lane_values", "LaneValues", "LaneValues", "lane_values.", "0.16.0",
         ("0.16.0", "0.17.1", "0.15.2", "0.14.1")),
        ("ptr_values", "PtrValues", "PtrValues", "ptr_values.", "0.16.0", ("0.16.0", "0.15.2", "0.14.1")))
    for v in versions
]

# Reviewed generated-looking files that are not current translator output.
EXCEPTIONS = {
    "tests/roadmap/architecture-audit/claims/AuditClaims/Gen.lean":
        "hand-written stand-in for a translation in the architecture-audit claim counterexamples "
        "(docs/architecture-audit/claims.md); only those untrusted fixtures import it",
}
# Exceptions that counterexample fixtures import on purpose; assurance/premises.json keeps those
# fixtures out of the theorem universe.
STAND_INS = {"tests/roadmap/architecture-audit/claims/AuditClaims/Gen.lean"}


@dataclasses.dataclass
class Case:
    path: str
    dirs: list
    args: list
    mode: str
    label: str
    version: str | None = None
    family: str | None = None
    host: str | None = None
    namespaced: bool = False
    stream: str = "Gen"


def git_files(*patterns):
    out = subprocess.run(["git", "-C", str(ROOT), "ls-files", "-z", "--", *patterns],
                         check=True, capture_output=True).stdout
    return [p for p in out.decode().split("\0") if p]


INVGEN_PREFIX = b"-- air2lean-invgen: "


@functools.cache
def sibling(script):
    """The globals of the sibling script `script` (run once)."""
    return runpy.run_path(str(Path(__file__).with_name(script)))


def invgen_record(path, *, header_only=False):
    """The record on the first line of the generated invariants `path` and the SHA-256 of the
    text after it (`header_only`: None, the rest unread); ValueError if there is no record,
    OSError if there is no file."""
    with open(ROOT / path, "rb") as f:
        first = f.readline()
        if not first.startswith(INVGEN_PREFIX):
            raise ValueError("no air2lean-invgen record on its first line")
        if header_only:
            return None
        body = f.read()
    return json.loads(first[len(INVGEN_PREFIX):]), hashlib.sha256(body).hexdigest()


def invgen_errors(targets=None, contracts=None):
    """The `invgen` command: each target of scripts/invgen.py (`targets`: its TARGETS, `contracts`:
    its CONTRACTS) has a record that matches it and the checkout, and no other tracked file has
    one."""
    invgen = sibling("invgen.py")
    valid_revision = sibling("semantic-fingerprints.py")["valid_translator"]
    targets = invgen["TARGETS"] if targets is None else targets
    contracts_of = invgen["CONTRACTS"] if contracts is None else contracts
    toolchain = (ROOT / "lean-toolchain").read_text().strip()

    @functools.cache
    def sha256_file(path):
        return hashlib.sha256(path.read_bytes()).hexdigest() if path.is_file() else None

    errors = []
    known = {target[0] for target in targets}
    for path in git_files("*.lean"):
        if path not in known:
            with contextlib.suppress(OSError, ValueError):
                invgen_record(path, header_only=True)
                errors.append(f"{path}: an air2lean-invgen record that is not a target of scripts/invgen.py")
    for path, root, module, namespace in targets:
        # (a target generated with contracts also reads the module that states them)
        spec, contracts = contracts_of.get(path, (None, []))
        sources = [invgen["source"](root, module)] + ([invgen["spec_source"](root, spec)] if spec else [])
        try:
            record, body = invgen_record(path)
            generator, inputs = record["generator"], [(name, digest) for name, digest in record["inputs"]]
            if record["version"] != 3 or not valid_revision(generator):
                raise ValueError("not a version 3 record with a consistent generator revision")
            # each loop names the function that runs it (an allocator state: the one that makes it)
            # and that function's semantic fingerprint
            if not all(isinstance(e.get("function"), str) and e["function"] and
                       re.fullmatch(r"[0-9a-f]{64}", str(e.get("fingerprint")))
                       for e in record["loops"] + record.get("states", []) + record.get("joins", [])):
                raise ValueError("a loop, allocator state or function with joins without its function's semantic fingerprint")
            if not {"Air2Lean.InvGen", "Air2Lean.InvGenMain"} <= {m for m, _ in generator["modules"]}:
                raise ValueError("a revision that is not the generator's (no Air2Lean.InvGen, Air2Lean.InvGenMain)")
            if (record["module"], record["namespace"], [name for name, _ in inputs]) != (module, namespace, sources):
                raise ValueError(f"not the record of {module} (namespace {namespace}) read from {', '.join(sources)}")
            if (record.get("specs", []), record.get("contracts", [])) != ([spec] if spec else [], contracts):
                raise ValueError(f"not the record of the contracts {contracts} of {spec}")
            if [e["statement"] for e in record.get("joins", [])] != invgen["JOINS"].get(path, []):
                raise ValueError("not the record of the target's statements (scripts/invgen.py, JOINS)")
        except (OSError, ValueError, KeyError, TypeError) as error:
            errors.append(f"{path}: no valid air2lean-invgen record ({error}); "
                          "regenerate it with scripts/invgen.py write")
            continue
        if body != record.get("output"):
            errors.append(f"{path}: its text is not the generator's output (edited by hand?); "
                          "regenerate it with scripts/invgen.py write")
            continue
        stale = [] if toolchain.rpartition(":")[2] == "v" + generator["lean"] else \
            [f"Lean {generator['lean']} (lean-toolchain {toolchain})"]
        stale += [f"generator module {m}" for m, d in generator["modules"]
                  if sha256_file(premise_markers.module_path(ROOT, m)) != d]
        stale += [f"input {name}" for name, digest in inputs if sha256_file(ROOT / name) != digest]
        if stale:
            errors.append(f"{path} is stale ({'; '.join(stale)} changed); regenerate it with scripts/invgen.py write")
    return errors


def tracked_generated():
    """Every tracked generated module (`premise_markers.is_generated`, which the assurance audit
    also uses to classify generated declarations; architecture-audit counterexamples are untrusted
    by design and excluded from the premise index and from this gate alike)."""
    found = set()
    for path in git_files("*.lean"):
        if not (ROOT / path).is_file():
            continue  # A tracked file removed from the working tree has no declarations.
        with open(ROOT / path, "rb") as stream:
            first = stream.read(len(PROFILE_PREFIX)).decode(errors="replace")
        if premise_markers.is_generated(path, first):
            found.add(path)
    return sorted(found)


def golden_profiles(families=None, root=None):
    """Golden identities from source metadata, independent of the generated case modules."""
    root = ROOT if root is None else root
    files = {p.relative_to(root).as_posix() for directory in ("examples", "tests/golden")
             for p in (root / directory).rglob("*") if p.is_file()}
    read_text = lambda path: (root / path).read_text()
    examples, recorded = set(), {}
    for path in files:
        parts = path.split("/")
        if len(parts) == 3 and parts[0] == "examples" and parts[2] == parts[1] + ".zig":
            examples.add(parts[1])
        elif len(parts) >= 5 and parts[:2] == ["tests", "golden"]:
            hosts = recorded.setdefault(parts[3], {}).setdefault(parts[2], {"linux"})
            if len(parts) > 5 and parts[4].startswith("air-"):
                hosts.add(parts[4][4:])
            elif len(parts) == 5 and parts[4].startswith("Gen-") and parts[4].endswith(".lean"):
                hosts.add(parts[4][4:-5])
    for ex in sorted(examples if families is None else examples & families):
        args = ["--namespace", ex[0].upper() + ex[1:], "--prefix", ex + "."]
        versions_path = f"examples/{ex}/zig-versions"
        listed = (read_text(versions_path).split() if versions_path in files else
                  [v["version"] for v in json.loads(read_text("compatibility.json"))["zig"]["versions"]])
        versions = recorded.get(ex, {})
        for version in listed + sorted(versions.keys() - set(listed)):
            for os_name in sorted(versions.get(version, {"linux"})):
                yield ex, version, os_name, args + translation_args(ex, os_name, files.__contains__, read_text)


def golden_cases(root=None):
    """Each (version, OS) translation that scripts/check.sh compares, with its expected file (the
    coverage denominator of the case modules here and of the case theorems in
    scripts/theorem-inventory.py)."""
    root = ROOT if root is None else root
    for ex, version, os_name, args in golden_profiles(root=root):
        Ex = ex[0].upper() + ex[1:]
        golden = root / "tests/golden" / version / ex
        os_dir, os_gen = golden / f"air-{os_name}", golden / f"Gen-{os_name}.lean"
        # An <os>-<arch> host also takes its OS's overlay (check.sh's order).
        base_os = os_name.split("-")[0]
        base_dir, base_gen = golden / f"air-{base_os}", golden / f"Gen-{base_os}.lean"
        expected = next((g for g in (os_gen, base_gen, golden / "Gen.lean", root / "Proofs" / Ex / "Gen.lean")
                         if g.is_file()), None)
        if expected is None:
            raise ValueError(f"{ex} {version} {os_name}: no golden translation and no Proofs/{Ex}/Gen.lean")
        overlays = (base_dir, os_dir) if base_os != os_name else (os_dir,)
        dirs = [d for d in (root / "tests/golden" / ex / "air", golden / "air", *overlays) if d.is_dir()]
        yield Case(str(expected.relative_to(root)), dirs, args, "golden",
                   f"{ex} {version} {os_name}", version, ex, os_name)


def case_families():
    """Every example family (`examples/<ex>/<ex>.zig`, as `golden_profiles`): each of its golden
    translations is a case with its own namespaced module (`case_api`)."""
    families = {p.parent.name for p in (ROOT / "examples").glob("*/*.zig") if p.stem == p.parent.name}
    namespaces = {}
    for family in sorted(families):
        if not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", family):
            raise ValueError(f"examples/{family}: a case family needs an identifier name")
        namespace = family[0].upper() + family[1:]
        if namespace in namespaces:
            raise ValueError(f"case families {namespaces[namespace]} and {family} share namespace {namespace}")
        namespaces[namespace] = family
    return families


def case_api(family, version, host, stream="Gen"):
    label = f"{family} {version} {host}"
    if not re.fullmatch(r"[0-9]+\.[0-9]+\.[0-9]+", version or ""):
        raise ValueError(f"{label}: unsupported version spelling")
    if not GOLDEN_HOST.fullmatch(host or ""):
        raise ValueError(f"{label}: unsupported golden host spelling")
    # Encoding every host byte is injective, including '-' versus '_' and architecture keys.
    host = "H_" + host.encode("ascii").hex()
    version = "V" + version.replace(".", "_")
    family = family[0].upper() + family[1:]
    return f"Proofs/{family}/{stream}/{version}/{host}/Gen.lean", f"{family}.{stream}.{version}.{host}"


def open_module(family):
    return f"Proofs/{family[0].upper() + family[1:]}/Open.lean"


def open_profiles(families):
    """A public Open module makes the interface export of every supported compiler a case.
    Derive the inputs independently of the outputs and the available AIR directories."""
    for family in sorted(families):
        public = open_module(family)
        if (ROOT / public).is_file():
            for v in json.loads((ROOT / "compatibility.json").read_text())["zig"]["versions"]:
                yield family, v["version"], "linux", public


def open_cases(families):
    for family, version, host, public in open_profiles(families):
        rules = [(air, args) for path, air, args, mode in FIXTURES if path == public and mode == "exact"]
        if len(rules) != 1:
            raise ValueError(f"{public}: expected one exact public interface rule")
        air, args = rules[0]
        base = ROOT / "tests/roadmap/interfaces/air"
        if (ROOT / air).parent.parent != base or Path(air).name != family:
            raise ValueError(f"{public}: expected versioned interface AIR for {family}")
        yield Case(public, [base / version / family], args, "exact",
                   f"{family} {version} {host} Open", version, family, host, stream="Open")


def namespaced_cases(goldens):
    """Every golden and open interface case, through its original translator rule."""
    outputs = set()
    for case in [*goldens, *open_cases(case_families())]:
        path, namespace = case_api(case.family, case.version, case.host, case.stream)
        if path in outputs:
            raise ValueError(f"{case.label}: duplicate namespaced case output {path}")
        outputs.add(path)
        if case.args.count("--namespace") != 1:
            raise ValueError(f"{case.label}: case arguments must have one namespace")
        args = list(case.args)
        args[args.index("--namespace") + 1] = namespace
        yield dataclasses.replace(case, path=path, args=args, mode="exact", namespaced=True,
                                  label=case.label + " namespaced")


def case_aggregates(paths):
    imports = {}
    for path in paths:
        aggregate = "Proofs/" + Path(path).parts[1] + "/Cases.lean"
        imports.setdefault(aggregate, []).append(path[:-5].replace("/", "."))
    return {path: ("-- Generated by scripts/gen-integrity.py; do not edit.\n" +
                   "".join(f"import {module}\n" for module in sorted(modules))).encode()
            for path, modules in imports.items()}


def case_coverage_errors(cases):
    """M/O and golden output/import coverage: every golden and Open case (M) has its namespaced
    retranslation rule, output and aggregate import, and every case output (O) is in M."""
    errors, families = [], case_families()
    expected = {}
    for family, version, host, _ in golden_profiles():
        path, _ = case_api(family, version, host)
        if path in expected:
            raise ValueError(f"{family} {version} {host}: duplicate namespaced case output {path}")
        expected[path] = (family, version, host)
    for family, version, host, _ in open_profiles(families):
        path, _ = case_api(family, version, host, "Open")
        expected[path] = (family, version, host, "Open")
    mapped = {}
    for case in cases:
        if case.namespaced:
            if case.path in mapped:
                errors.append(f"{case.path}: duplicate namespaced retranslation rule")
            mapped[case.path] = case
    for path in sorted(mapped.keys() - expected.keys()):
        errors.append(f"{path}: namespaced retranslation rule has no supported golden case")
    aggregates = case_aggregates(expected)
    present = {p.relative_to(ROOT).as_posix()
               for stream in ("Gen", "Open")
               for p in (ROOT / "Proofs").glob(f"*/{stream}/**/*.lean") if p.is_file()}
    present.update(p.relative_to(ROOT).as_posix()
                   for p in (ROOT / "Proofs").glob("*/Cases.lean") if p.is_file())
    for path in sorted(present - expected.keys() - aggregates.keys()):
        errors.append(f"{path}: orphan or extra case-family output (O must be contained in M)")
    for path, identity in expected.items():
        label = " ".join(identity) + " namespaced"
        case = mapped.get(path)
        if case is None:
            errors.append(f"{path} [{label}]: supported golden case has no namespaced retranslation rule")
        elif (case.family, case.version, case.host) != identity[:3] or case.stream != Path(path).parts[2]:
            errors.append(f"{path} [{label}]: retranslation rule has a different golden identity")
        if not (ROOT / path).is_file() or (case is not None and
                (not case.dirs or any(not d.is_dir() for d in case.dirs))):
            errors.append(f"{path} [{label}]: namespaced case or AIR input missing")
    for path, data in aggregates.items():
        actual = (ROOT / path).read_bytes() if (ROOT / path).is_file() else b""
        if actual != data:
            lines = set(actual.splitlines())
            missing = [" ".join(identity) + " namespaced" for case_path, identity in expected.items()
                       if Path(case_path).parts[1] == Path(path).parts[1] and
                       ("import " + case_path[:-5].replace("/", ".")).encode() not in lines]
            detail = ", ".join(missing) if missing else "aggregate differs from its canonical imports"
            errors.append(f"{path}: missing or changed complete case imports: {detail}")
    return errors


def all_cases():
    cases = [Case(path, [ROOT / air], args, mode, path) for path, air, args, mode in FIXTURES]
    goldens = list(golden_cases())
    return cases + goldens + list(namespaced_cases(goldens))


def strip_identities(value, root=True):
    """`value` without the module identity keys of the current exporter (`module` of the file,
    of a function reference, of a named type or global; `comptime_fn_module`)."""
    if isinstance(value, list):
        return [strip_identities(v, False) for v in value]
    if not isinstance(value, dict):
        return value
    named = root or "func" in value or "name" in value
    return {k: strip_identities(v, False) for k, v in value.items()
            if k != "comptime_fn_module" and not (k == "module" and named)}


# The architecture of a golden host named by its OS alone: `linux` is the x86_64-linux
# reference host (aarch64-linux is `linux-aarch64`, check.sh's `air-<os>-<arch>`), `darwin` the
# aarch64 Mac.
HOST_ARCH = {"linux": "x86_64", "darwin": "aarch64"}


def host_target(host):
    """(arch, os) of the target a golden host exports, or None for an unknown host."""
    if not isinstance(host, str) or not GOLDEN_HOST.fullmatch(host):
        return None
    host_os, _, host_arch = host.partition("-")
    host_arch = {"arm64": "aarch64", "amd64": "x86_64"}.get(host_arch, host_arch) or HOST_ARCH.get(host_os)
    return (host_arch, {"darwin": "macos"}.get(host_os, host_os)) if host_arch else None


def triple_target(triple):
    """(arch, os) of a target triple (`aarch64-macos.27.0.1...27.0.1-none`), or None for a
    profile that records no target (the legacy `unverified`)."""
    parts = triple.split("-") if isinstance(triple, str) else []
    return (parts[0], parts[1].split(".")[0]) if len(parts) == 3 else None


def overlay(dirs):
    """The golden overlay of `dirs` as scripts/check.sh applies it: a later directory replaces
    every file whose normalized function name it provides. `{name: [(path, document)]}`."""
    chosen = {}
    for directory in dirs:
        layer = {}
        for path in sorted(directory.glob("*.json")):
            doc = json.loads(path.read_text(encoding="utf-8"))
            layer.setdefault(IDENTITY.sub(r"__\1_N", doc["name"]), []).append((path, doc))
        chosen.update(layer)
    return chosen


def compose(dirs, destination, version, *, require_profile=False, host=None):
    """Write the overlay of `dirs`. Profile metadata is dropped (schema 12 is the
    schema-11 payload plus that record) and `zig_version` is the checked version, which check.sh
    does not compare, so that goldens recorded by several versions form one input."""
    chosen = overlay(dirs)
    # A non-Linux host's own export (`air-<os>`) that replaces every function keeps its
    # schema-12 profile: its translation depends on the target (aarch64 floats, fix-target-floats),
    # as check.sh's does on that host. So does a set that is one export of this version (one
    # profile; `layout`): its translation depends on the backend (integers with padding bits,
    # which a profile without a backend rejects; docs/architecture-audit/enc-exactness.md).
    docs = [doc for entries in chosen.values() for _, doc in entries]
    last = dirs[-1].name if dirs else ""
    uniform = (docs and all(doc.get("schema") == 12 for doc in docs)
               and len({json.dumps(doc.get("profile"), sort_keys=True) for doc in docs}) == 1)
    if require_profile and (not uniform or not isinstance(docs[0].get("profile"), dict) or
                            docs[0]["profile"].get("zig_version") != version or
                            any(doc.get("zig_version") != version for doc in docs)):
        raise ValueError("namespaced golden case requires one complete schema-12 profile of its actual Zig version; legacy downgrade refused")
    if require_profile and (not isinstance(host, str) or not GOLDEN_HOST.fullmatch(host)):
        raise ValueError("namespaced golden case requires its explicit valid golden host identity")
    own_os = (last.startswith("air-") and last != "air-linux"
              and set(chosen) == {IDENTITY.sub(r"__\1_N", json.loads(p.read_text(encoding="utf-8"))["name"])
                                  for p in dirs[-1].glob("*.json")})
    keep = require_profile or (uniform and (own_os or docs[0]["profile"].get("zig_version") == version))
    if keep:
        # A kept profile is the target the translation claims: it must be the golden host's
        # (docs/architecture-audit/golden-host.md).
        target = triple_target(generated_helpers()["profile_for_air"](docs[0])["target_triple"])
        expected = host_target(host)
        if target is None or expected != target:
            raise ValueError(f"golden case {version} {host}: actual profile "
                             f"{docs[0]['profile'].get('target_triple')} does not match golden host "
                             f"{host} ({'-'.join(expected or ('?', '?'))}); export it on that host")
        for entries in chosen.values():
            for path, doc in entries:
                (destination / path.name).write_text(json.dumps(doc), encoding="utf-8")
        return
    for entries in chosen.values():
        for path, doc in entries:
            doc = {k: v for k, v in doc.items() if k != "profile"}
            doc.update(zig_version=version, schema=min(doc["schema"], 11))
            # A legacy (schema-11) program names no modules (docs/air-json.md §Identity): the
            # identities of a schema-12 overlay go with its profile.
            doc = strip_identities(doc)
            (destination / path.name).write_text(json.dumps(doc), encoding="utf-8")


@functools.cache
def generated_helpers():
    return runpy.run_path(str(Path(__file__).with_name("normalize-generated.py")))


def split_generated():
    return generated_helpers()["split_generated"]


def comparable(data, mode):
    """The compared bytes: all of them (`exact`), else the body after the profile record."""
    if mode == "exact":
        return data
    first, _, rest = data.partition(b"\n")
    return rest if first.startswith(PROFILE_PREFIX) else data


def owns_record(case, path):
    """Whether `case` is the one whose target the profile record of `path` names: a golden
    `Gen-<host>.lean` is its host's, any other golden module the `linux` reference host's (a host
    whose translation has the same body shares it, check.sh's fallback); a fixture's is its own."""
    if case.mode != "golden":
        return True
    name = Path(path).name
    return case.host == (name[4:-5] if name.startswith("Gen-") else "linux")


def header_error(committed, fresh, own=True):
    """A committed profile record must be valid (not ignorable metadata) and name the float
    semantics the translation used, and for its owning case (`owns_record`) the target:
    consumers attach it to the generated module."""
    if not committed.startswith(PROFILE_PREFIX):
        return None
    mine = split_generated()(committed, required=True)[0]
    theirs = split_generated()(fresh)[0] if fresh.startswith(PROFILE_PREFIX) else None
    if theirs and mine["float_semantics"] != theirs["float_semantics"]:
        return f"profile record says float_semantics {mine['float_semantics']!r}, translation used {theirs['float_semantics']!r}"
    # `scripts/premises.py profile_target` binds target-qualified premises to the record's target.
    # A legacy translation records no target and keeps the committed record (its body is checked).
    targets = [triple_target(record["profile"].get("target_triple")) for record in (mine, theirs) if record]
    if own and len(targets) == 2 and None not in targets and targets[0] != targets[1]:
        return (f"profile record says target {mine['profile'].get('target_triple')}, "
                f"translation used {theirs['profile'].get('target_triple')}")
    # The binding also reads the recorded CPU features that a qualification entry's condition
    # names (`premises.py condition_problem`, wasm32's `atomics`): those must be the translation's.
    if own and len(targets) == 2 and None not in targets:
        named = condition_features()
        mine_f, theirs_f = (named & set(f) if isinstance(f := r["profile"].get("features"), list) else None
                            for r in (mine, theirs))
        if mine_f != theirs_f:
            return (f"profile record's CPU features {sorted(mine_f) if mine_f is not None else None} differ from the "
                    f"translation's {sorted(theirs_f) if theirs_f is not None else None} in a feature a "
                    "qualification condition names")
    return None


@functools.cache
def condition_features():
    """Every CPU feature a target entry's condition names (assurance/premises.json
    `target_qualified` records, `condition.absent_cpu_features`)."""
    premises = runpy.run_path(str(Path(__file__).with_name("premises.py")))
    return premises["condition_features"](premises["load_config"](premises["ROOT"] / premises["CONFIG"]))


def first_difference(committed, fresh):
    a, b = committed.decode(errors="replace").splitlines(), fresh.decode(errors="replace").splitlines()
    for i, (x, y) in enumerate(zip(a, b)):
        if x != y:
            return f"line {i + 1}: committed {x[:100]!r}, fresh {y[:100]!r}"
    return f"committed {len(a)} lines, fresh {len(b)} lines"


def stage(case, air):
    """Write the AIR input of `case` to the directory `air`; the profile arguments it needs."""
    if case.namespaced or case.mode == "golden":
        compose(case.dirs, air, case.version, require_profile=case.namespaced, host=case.host)
        if case.stream == "Open":
            for src in case.dirs[0].glob("*-table.air2lean"):
                shutil.copyfile(src, air / src.name)
    else:
        # A fixture's AIR is a directory, or the one file its check translates.
        source = case.dirs[0]
        # With the compilation's tables: its error numbering (`error-table.air2lean`,
        # L10) and its export records (`export-table.air2lean`).
        for src in (sorted([*source.glob("*.json"), *source.glob("*-table.air2lean")])
                    if source.is_dir() else [source]):
            shutil.copyfile(src, air / src.name)
    # Schema-11 (legacy) AIR translates only with the explicit legacy profile opt-in
    # (docs/profiles.md), as each fixture's own check passes it.
    return ["--profile", "legacy-abi64-le"] if "--profile" not in case.args and all(
        json.loads(f.read_bytes()).get("schema", 0) < 12 for f in air.glob("*.json")) else []


class Translator:
    """Fresh translations, each made once per case."""
    def __init__(self, binary, work, *, certify=False):
        self.binary, self.work, self.done = binary, Path(work), {}
        self.certify = certify
        self.bindings = {}
        # Per case: the translator's Canon rewrite list and the rewrites that changed a function
        # (`--canon-trace-json`), for `canon_coverage_errors`.
        self.canon = {}

    def prefetch(self, indexed):
        """One worker per case index. The caller still compares, reports and publishes in order."""
        jobs = max(1, int(os.environ.get("AIR2LEAN_JOBS") or 1))
        if jobs == 1:
            return
        pending = {i: case for i, case in indexed if i not in self.done}
        if len(pending) < 2:
            return
        from concurrent.futures import ThreadPoolExecutor

        def translate(index):
            try:
                self.output(index, pending[index])
            except ValueError as error:
                # Surface the failure at its ordinary position, including malformed trace data.
                self.done[index] = error

        with ThreadPoolExecutor(min(jobs, len(pending))) as pool:
            list(pool.map(translate, pending))

    def output(self, index, case):
        """The fresh output bytes, or raise ValueError with the translator's message."""
        if index not in self.done:
            air = self.work / f"air{index}"
            air.mkdir()
            try:
                legacy = stage(case, air)
            except ValueError as error:
                self.done[index] = error
                raise
            out = self.work / f"Gen{index}.lean"
            arguments = [str(air), "-o", str(out), *legacy, *case.args]
            if self.certify:
                # The evidence and program must describe the very same translation.
                # Split only the first newline. Preserve all remaining bytes verbatim.
                result = subprocess.run([self.binary, *arguments, "--canon-certificate-with-source"],
                                        capture_output=True)
                if result.returncode:
                    message = result.stderr.decode(errors="replace").strip()
                    raise ValueError(f"AIR native binding does not translate: {message[:300]}")
                binding, _, program = result.stdout.partition(b"\n")
                if not binding or not program:
                    raise ValueError("translator did not emit native canonicalization binding evidence and source")
                self.bindings[index] = binding
                out.write_bytes(program)
                self.done[index] = program
                return program
            trace = self.work / f"canon{index}.json"
            result = subprocess.run([self.binary, *arguments, "--canon-trace-json", str(trace)],
                                    capture_output=True, text=True)
            if result.returncode != 0 or not out.is_file():
                message = result.stderr.strip() or result.stdout.strip() or f"exit {result.returncode}"
                self.done[index] = ValueError(f"AIR does not translate: {message.splitlines()[0][:300]}")
            else:
                record = json.loads(trace.read_bytes())
                self.canon[index] = (tuple(record["rewrites"]),
                                     {name for function in record["functions"] for name in function["fired"]})
                self.done[index] = out.read_bytes()
        if isinstance(self.done[index], ValueError):
            raise self.done[index]
        return self.done[index]

    def certificate(self, index, case):
        self.output(index, case)
        return self.bindings[index]

    def matches(self, index, case, path):
        """None if `path` equals the fresh output of `case`, else the difference."""
        fresh = self.output(index, case)
        committed = (ROOT / path).read_bytes()
        if case.mode != "exact" and (error := header_error(committed, fresh, owns_record(case, path))):
            return error
        mine, theirs = comparable(committed, case.mode), comparable(fresh, case.mode)
        return None if mine == theirs else first_difference(mine, theirs)

def coverage_errors(cases):
    errors = case_coverage_errors(cases)
    covered = {case.path for case in cases}
    for path in tracked_generated():
        if path not in covered and path not in EXCEPTIONS:
            errors.append(f"{path}: tracked generated module with no retranslation rule")
    for case in cases:
        if not (ROOT / case.path).is_file() or not case.dirs or any(not d.exists() for d in case.dirs):
            errors.append(f"{case.path} [{case.label}]: generated file or AIR input missing")
    lean = git_files("*.lean")
    for path in EXCEPTIONS:
        if not (ROOT / path).is_file():
            errors.append(f"{path}: listed exception no longer exists; remove it from EXCEPTIONS")
            continue
        if path in STAND_INS:
            continue
        # An importer resolves `<Dir>.Gen` against its own `-R` root: only a module below the
        # exception's package root can import it.
        package = Path(path).parent.parent
        module = ".".join(Path(path).relative_to(package).with_suffix("").parts)
        pattern = re.compile(rf"^import\s+(.*\s)?{re.escape(module)}(\s|$)", re.M)
        for importer in lean:
            if Path(importer).is_relative_to(package) and importer != path and \
                    pattern.search((ROOT / importer).read_text(errors="replace")):
                errors.append(f"{importer}: imports the non-generated exception {path}")
    return errors


def run_check(translator, cases, only, case_only=False):
    errors = case_coverage_errors(cases) if case_only else coverage_errors(cases)
    selected = []
    for index, case in enumerate(cases):
        if case_only and not case.namespaced:
            continue
        if only and only not in case.path and only not in case.label:
            continue
        if not (ROOT / case.path).is_file() or any(not d.exists() for d in case.dirs):
            continue  # Reported by coverage_errors.
        selected.append((index, case))
    translator.prefetch(selected)
    for index, case in selected:
        try:
            difference = translator.matches(index, case, case.path)
        except ValueError as error:
            difference = str(error)
        if difference:
            errors.append(f"{case.path} [{case.label}]: not the fresh translation ({difference})")
        else:
            print(f"ok {case.label}: {case.path}", file=sys.stderr)
    if not only and not case_only:
        errors += canon_coverage_errors(translator.canon.values())
    return errors


def canon_coverage_errors(traces):
    """A Canon rewrite of the translator that changes no function of any case is reported: the
    comparison cannot see a change to it. (Changing a function is necessary, not sufficient: the
    emitted Lean may not depend on what the rewrite changed.)"""
    traces = list(traces)
    if not traces:
        return ["no case translated: Canon rewrite coverage unknown"]
    rewrites = {names for names, _ in traces}
    if len(rewrites) != 1:
        return [f"the cases' translations list different Canon rewrites: {sorted(rewrites)}"]
    fired = set().union(*(names for _, names in traces))
    return [f"Canon rewrite {name} changes no function of a retranslated case, so this check cannot "
            "see a change to it: enroll a translation whose AIR it rewrites"
            for name in next(iter(rewrites)) if name not in fired]


def run_write(translator, cases, only):
    """Rewrite each module whose cases all translate to one body that differs from it."""
    errors = []
    by_path = {}
    for index, case in enumerate(cases):
        if (not only or only in case.path or only in case.label) and ((ROOT / case.path).is_file() or case.namespaced) \
                and all(d.exists() for d in case.dirs):
            by_path.setdefault(case.path, []).append((index, case))
    translator.prefetch(item for members in by_path.values() for item in members)
    for path, members in sorted(by_path.items()):
        try:
            if (ROOT / path).is_file() and all(translator.matches(index, case, path) is None for index, case in members):
                continue
            committed = (ROOT / path).read_bytes() if (ROOT / path).is_file() else b""
            fresh = {}
            outs = [(case, translator.output(index, case)) for index, case in members]
            # The committed profile record, unless it is stale for a case (`header_error`): then
            # that case's fresh one (the owning case's first), for every case of the module.
            record = next((out for case, out in sorted(outs, key=lambda item: not owns_record(item[0], path))
                           if case.mode != "exact" and header_error(committed, out, owns_record(case, path))),
                          committed)
            first, sep, _ = record.partition(b"\n")
            header = first + sep if first.startswith(PROFILE_PREFIX) else b""
            for case, out in outs:
                fresh[case.label] = out if case.mode == "exact" else header + comparable(out, case.mode)
        except ValueError as error:
            errors.append(f"{path}: {error}")
            continue
        if len(set(fresh.values())) != 1:
            errors.append(f"{path}: its cases translate differently ({', '.join(sorted(fresh))}); not written")
            continue
        staged = ROOT / (path + ".partial")
        staged.parent.mkdir(parents=True, exist_ok=True)
        staged.write_bytes(next(iter(fresh.values())))
        os.replace(staged, ROOT / path)
        print(f"wrote {path}", file=sys.stderr)
    families = {case.family for case in cases if case.namespaced and
                (not only or only in case.path or only in case.label)}
    for path, data in case_aggregates(c.path for c in cases if c.namespaced and c.family in families).items():
        if not (ROOT / path).is_file() or (ROOT / path).read_bytes() != data:
            staged = ROOT / (path + ".partial")
            staged.parent.mkdir(parents=True, exist_ok=True)
            staged.write_bytes(data)
            os.replace(staged, ROOT / path)
    return errors + run_check(translator, cases, only)


def run_attest(translator, cases, paths):
    errors = coverage_errors(cases)
    records = []
    for path in paths or tracked_generated():
        if path in EXCEPTIONS:
            records.append(dict(path=path, sha256=hashlib.sha256((ROOT / path).read_bytes()).hexdigest(),
                                exception=EXCEPTIONS[path]))
            continue
        matched = []
        for index, case in enumerate(cases):
            if case.path == path:
                try:
                    if translator.matches(index, case, path) is None:
                        matched.append(case.label)
                except ValueError:
                    pass
        if not matched:
            errors.append(f"{path}: not a fresh translation of its committed AIR")
        records.append(dict(path=path, sha256=hashlib.sha256((ROOT / path).read_bytes()).hexdigest(),
                            fresh_translation_of=matched))
    print(json.dumps(dict(format="air2lean-gen-integrity-v1", files=records), indent=2, sort_keys=True))
    return errors


# A nonempty map renames declarations from the public module's checked blocks.
# A different code shape can come from a named case verbatim. Lean checks each copy against its Gen.
INSTANCE_NAMES = {
    "Mutex": dict(threadMutex="mutex", mutexOf="mutexCode.mutexOf"),
    "Cond": dict(threadMutex="mutex", threadCond="cond"),
    "Futex": dict(wakeCode="Futex.wakeCode", waitCode="Futex.waitCode", futexWait="Futex.futexWait",
                  timedCode="Futex.timedCode", futexTimed="Futex.futexTimed"),
    "DeadlineInit": dict(dl0="Threadsync.dl0", dinit_timeout="Threadsync.dinit_timeout"),
    "Event": dict(resetEvent="event"),
    "Handoff": dict(threadMutex="mutex", mutexOf="mutexCode.mutexOf", threadCond="cond", resetEvent="event",
                    code="handoffCode", allCode="handoffAllCode"),
    "WaitGroup": dict(threadMutex="mutex", mutexOf="mutexCode.mutexOf", resetEvent="event",
                      ThreadWaitGroupCode="Threadsync.WG.ThreadWaitGroupCode"),
}

# These contracts cover every golden profile. Their required identities must
# survive deletion of a section (or of a whole case module).
COMPLETE_INSTANCES = {"Futex", "DeadlineInit", "Event"}
# Only shapes absent from the public declarations have a case-owned source.
CASE_SOURCES = {"Mutex": {"unfairLock"}, "Cond": {"condition"},
                "Futex": {"darwin"}}
# Case-owned sources whose code differs from a public block's only in some fields, by module: the
# source, the public block and the fields the case owns (`variant_block`). Zig 0.14.1's
# `Thread.Condition` unwraps the payload after a successful `Deadline.wait` and `FutexImpl.wait`
# (`pay`, `payW`: `callRC (unwrapPayload x)`); 0.15.2's code has no unwrap there.
CASE_VARIANTS = {"Cond": {"condition": ("publicCondition", ("pay", "payW"))}}
# Modules whose case file also takes the blocks of other public modules, unrenamed: the code
# structure's instance stated once over the public translation (`derive_names` fits it to each case).
CODE_PUBLICS = {"Mutex": ("ThreadMutex",)}
# The mutex and its clients cover every golden profile. The suffixes are the
# namespaces where theorem-inventory expects to find their public statements.
MUTEX_INSTANCES = {"Mutex": ("", ".MutexCounter"), "Cond": ("",),
                   "Handoff": (".HO",), "WaitGroup": (".WG",)}
# Modules of other families whose case blocks are their public block verbatim: the generated
# code has the same shape and names in every case, so the same text names each case's own
# translation (the case namespace opens it). Lean checks each copy against its Gen.
VERBATIM_INSTANCES = {"Atomics": ("MessagePassing", "Relaxed", "Proofs"),
                      "Threads": ("Counter", "Disjoint", "Proofs"), "Variants": ("Proofs",)}
# Modules of other families whose case blocks rename public blocks: per module, the renames and
# the public modules whose blocks it copies (several, each block with a distinct `source NAME`).
RENAMED_INSTANCES = {"Sync": {
    "Mutex": (dict(ioMutexS="states", ioMutexCode="code", ioMutex="mutex"), ("IoMutex", "Mutex")),
    "SnapshotCache": (dict(ioMutex="mutex"), ("SnapshotCache",)),
}}
# Modules of other families whose instances cover every golden case, by family and
# module: the public block verbatim, and the sources a case owns (a code shape the public
# translation lacks, e.g. Floatops' aarch64 `f80` and the macOS names of Threadsync's timer).
COMPLETE_FAMILY_INSTANCES = {"Floatops": {"Proofs": {"op80a64"}},
                             "Threadsync": {"Timer": {"darwin"}, "DeadlineTimed": set()}}


def instance_block(text, path):
    start, end = "-- BEGIN case instances", "-- END case instances"
    if text.count(start) != 1 or text.count(end) != 1:
        raise ValueError(f"{path}: expected one delimited case instance block")
    header = re.search(r"^-- BEGIN case instances(?: (source|from) (\w+))?\n", text, re.M)
    footer = re.search(r"^-- END case instances\n", text, re.M)
    if not header or not footer or header.end() >= footer.start():
        raise ValueError(f"{path}: invalid case instance block")
    return header.end(), footer.start(), *header.groups()


@dataclasses.dataclass
class InstanceJob:
    """A module whose case file derives its instances: `<root>/<module>.lean` (the public blocks,
    read when `public`, with `names` renamed; `publics` names other public modules to read instead)
    and `<root>/<module>Cases.lean`, one block per case namespace `<family>.<contracts>.…`.
    `missing`: the case namespaces that must all be present, each with the translation it opens
    (`<family>.<stream>.…`), or None. `local_sources`: the sources a case owns."""
    root: Path
    module: str
    names: dict
    public: bool
    family: str = "Threadsync"
    contracts: str = "CaseContracts"
    stream: str = "Gen"
    missing: dict | None = None
    local_sources: set = dataclasses.field(default_factory=set)
    publics: tuple = ()
    # Per public module, renames that replace `names` for its blocks.
    public_names: dict = dataclasses.field(default_factory=dict)
    # Per case-owned variant source, its public block and the fields it owns (`CASE_VARIANTS`).
    variants: dict = dataclasses.field(default_factory=dict)
    # Per version component of a case namespace (`V0_14_1`), std's other names (`STD_NAMES`).
    std_names: dict = dataclasses.field(default_factory=dict)


# The Open interface families (`open_profiles`) whose case files derive their instances from the
# public module unchanged: by family, the namespace word of its case theorems (`case_api`) and,
# per module, the suffix of its namespace in each case and the Zig versions without that API.
# Every other Open case is required, and each version named must have an Open case.
OPEN_INSTANCES = {"lists": ("OpenContracts", {"Linked": (".Linked", ()), "Bounded": (".Linked", ()),
                                              "AllocNode": (".Alloc", ()),
                                              "Alloc": (".Alloc", ()),
                                              "Client": (".Client", ()),
                                              "Append": (".Append", ()),
                                              "Policy": (".Append", ()),
                                              "Container": (".Container", ())})}

# What a version's std names differently from the public translation's, by family and version: the
# generated name (or its part before `_` or `.`) in the public translation and in that version's.
# `derive_names` renames a name only through this table and only onto a name that the target has;
# Lean checks the renamed proof over the target's code. Zig 0.15 renamed `ArrayListAlignedUnmanaged`
# to `array_list.Aligned` and gave `alignedAlloc` an `?Alignment` parameter (its instance's hash).
STD_NAMES = {"lists": {"0.14.1": {
    "array_list_Aligned_u32_null": "array_list_ArrayListAlignedUnmanaged_u32_null",
    "mem_Allocator_alignedAlloc__anon_0b20c0554625": "mem_Allocator_alignedAlloc__anon_867b1b77a8ed",
}}}


def std_name(name, std_names):
    """`name` as a version's std spells it (`std_names`: `STD_NAMES` of that version), else `name`."""
    return next((new + name[len(old):] for old, new in std_names.items()
                 if re.fullmatch(re.escape(old) + r"(?:[_.].*)?", name)), name)


def instance_jobs():
    """Each module with derived case instances (`InstanceJob`): Threadsync's tables above, the
    `VERBATIM_INSTANCES`, the `RENAMED_INSTANCES` and the `COMPLETE_FAMILY_INSTANCES`, then the
    modules of `OPEN_INSTANCES` of each family with Open cases."""
    jobs = []
    expected_cases = {}
    if (COMPLETE_INSTANCES | MUTEX_INSTANCES.keys()) & INSTANCE_NAMES.keys():
        for family, version, host, _ in golden_profiles(families={"threadsync"}):
            namespace = case_api(family, version, host, "CaseContracts")[1]
            expected_cases[namespace] = case_api(family, version, host)[1]
        if not expected_cases:
            raise ValueError("no Threadsync golden cases")
    for module, names in INSTANCE_NAMES.items():
        missing = expected_cases.copy() if module in COMPLETE_INSTANCES else None
        if module in MUTEX_INSTANCES:
            missing = {ns + suffix: gen for ns, gen in expected_cases.items()
                       for suffix in MUTEX_INSTANCES[module]}
        code = CODE_PUBLICS.get(module, ())
        jobs.append(InstanceJob(ROOT / "Proofs/Threadsync", module, names, bool(names), missing=missing,
                                local_sources=set(CASE_SOURCES.get(module, ())),
                                publics=(module, *code) if code else (), public_names={public: {} for public in code},
                                variants=CASE_VARIANTS.get(module, {})))
    jobs += [InstanceJob(ROOT / "Proofs" / family, module, {}, True, family)
             for family, verbatim in VERBATIM_INSTANCES.items() for module in verbatim]
    jobs += [InstanceJob(ROOT / "Proofs" / family, module, names, True, family, publics=publics)
             for family, renamed in RENAMED_INSTANCES.items()
             for module, (names, publics) in renamed.items()]
    for family, modules in COMPLETE_FAMILY_INSTANCES.items():
        example = family[0].lower() + family[1:]  # the inverse of case_api's namespace
        cases = {case_api(ex, version, host, "CaseContracts")[1]: case_api(ex, version, host)[1]
                 for ex, version, host, _ in golden_profiles(families={example})}
        if not cases:
            if any((ROOT / "Proofs" / family / f"{module}Cases.lean").exists() for module in modules):
                raise ValueError(f"no {family} golden cases for its case instance modules")
            continue
        jobs += [InstanceJob(ROOT / "Proofs" / family, module, {}, True, family, missing=cases,
                             local_sources=set(sources)) for module, sources in modules.items()]
    for family, (contracts, modules) in OPEN_INSTANCES.items():
        cases = {case_api(family, version, host, contracts)[1]: (version, case_api(family, version, host, "Open")[1])
                 for _, version, host, _ in open_profiles({family})}
        name = family[0].upper() + family[1:]
        if not cases:
            if any((ROOT / "Proofs" / name / f"{module}Cases.lean").exists() for module in modules):
                raise ValueError(f"no {name} Open cases for its case instance modules")
            continue
        for module, (suffix, without) in modules.items():
            if unknown := sorted(set(without) - {version for version, _ in cases.values()}):
                raise ValueError(f"Proofs/{name}/{module}Cases.lean: no {name} Open case for Zig {', '.join(unknown)}")
            jobs.append(InstanceJob(ROOT / "Proofs" / name, module, {}, True, name, contracts, "Open",
                                    {ns + suffix: gen for ns, (version, gen) in cases.items()
                                     if version not in without},
                                    std_names={"V" + version.replace(".", "_"): names
                                               for version, names in STD_NAMES.get(family, {}).items()}))
    return jobs


# The generated names that carry an AIR instruction number (`Air2Lean/Emit.lean`): a function's
# exits `br<n>` and `rep<n>` and its loop helpers `<fn>.loop<n>` and `<fn>.again<n>`. The numbers
# move whenever code before them changes, so a block checked over one translation names another
# translation's code through a correspondence derived from the two translations: an exit at the
# same position of an exit type of the same shape, a helper at the same index among its function's
# helpers of its kind. Every other generated name a block uses is the same in both.
NUMBERED_EXIT = re.compile(r"(?:br|rep)\d+")
NUMBERED_HELPER = re.compile(r"(.+)\.(loop|again)\d+")
# A Lean name with its namespaces, or a constructor `.c` whose type Lean infers.
LEAN_NAME = re.compile(r"(?<![\w'?!.])\.?[^\W\d][\w'?!]*(?:\.[^\W\d][\w'?!]*)*")
GEN_DECL = re.compile(r"(def|abbrev|structure|inductive|theorem|opaque|class) ([^\s(:\[]+)")


@dataclasses.dataclass
class Translation:
    """The declarations of a translation's `Gen.lean`: every name (constructors as `I.c`), each
    inductive's constructors (name, payload) in order, and the numbered helpers of each function by
    kind (`(fn, "loop")`), in order."""
    path: Path
    names: set
    inductives: dict
    helpers: dict

    @classmethod
    def read(cls, path):
        names, inductives, helpers, inductive = set(), {}, {}, None
        for line in path.read_text().splitlines():
            constructor = re.match(r"  \| (\S+)(.*)$", line) if inductive else None
            if constructor:
                inductives[inductive].append(constructor.groups())
                names.add(f"{inductive}.{constructor[1]}")
                continue
            inductive = None
            decl = GEN_DECL.match(line)
            if decl:
                kind, name = decl.groups()
                names.add(name)
                if kind == "inductive":
                    inductive, inductives[name] = name, []
                if helper := NUMBERED_HELPER.fullmatch(name):
                    helpers.setdefault(helper.groups(), []).append(name)
        return cls(path, names, inductives, helpers)


def translation_file(namespace):
    """The `Gen.lean` of a translation namespace (`case_api`'s inverse), if it exists."""
    path = ROOT / "Proofs" / Path(*namespace.split(".")) / "Gen.lean"
    return path if path.is_file() else None


def derive_names(block, source, target, where, std_names={}):
    """`block`, checked over the translation `source`, made to name the same code in the
    translation `target` (`NUMBERED_EXIT` above; `std_names`: `STD_NAMES` of the target's version).
    Fails closed: a generated name that `target` lacks under both names, an exit type or helper family of another shape, or an exit `.c` whose type the block does not name
    (or names several of, with different counterparts) is an error, never a guess."""
    if source.path == target.path:
        return block
    tokens = set(LEAN_NAME.findall(block))

    def shape(constructors):
        return [(c.rstrip("0123456789") if NUMBERED_EXIT.fullmatch(c) else c, payload)
                for c, payload in constructors]

    def exits(inductive):
        old, new = source.inductives[inductive], target.inductives.get(inductive)
        if new is None or shape(old) != shape(new):
            raise ValueError(f"{where}: {inductive} has another shape in {target.path.relative_to(ROOT)}; "
                             "the case needs its own source")
        return {o: n for (o, _), (n, _) in zip(old, new)}

    # The exit types the block names: directly, or as the exit `<fn>Exit` of a function it names
    # (or of a loop helper's function).
    named = {i for t in tokens for i in (t, NUMBERED_HELPER.sub(r"\1", t) + "Exit", t + "Exit")
             if i in source.inductives}
    renames = {}
    for token in tokens:
        name = token.removeprefix(".")
        if token.startswith("."):
            if not NUMBERED_EXIT.fullmatch(name):
                continue
            images = {exits(i)[name] for i in named if any(c == name for c, _ in source.inductives[i])}
            if len(images) != 1:
                raise ValueError(f"{where}: exit {token} needs its exit type: name it as `<fn>Exit.{name}`")
            renames[token] = "." + images.pop()
        elif name not in source.names:
            continue
        elif (parts := name.rpartition("."))[0] in source.inductives and NUMBERED_EXIT.fullmatch(parts[2]):
            renames[token] = f"{parts[0]}.{exits(parts[0])[parts[2]]}"
        elif helper := NUMBERED_HELPER.fullmatch(name):
            old, new = source.helpers[helper.groups()], target.helpers.get(helper.groups(), [])
            if len(old) != len(new):
                raise ValueError(f"{where}: {helper[1]} has another number of {helper[2]} helpers in "
                                 f"{target.path.relative_to(ROOT)}; the case needs its own source")
            renames[token] = new[old.index(name)]
        elif name not in target.names:
            other = std_name(name, std_names)
            if other in target.names:
                renames[token] = other
                continue
            raise ValueError(f"{where}: {target.path.relative_to(ROOT)} has no {name}; "
                             "the case needs its own source")
    return LEAN_NAME.sub(lambda m: renames.get(m[0], m[0]), block)


def case_std_names(job, namespace):
    """The `STD_NAMES` of a case namespace's version."""
    return job.std_names.get(case_profile(job, namespace)[0], {}) if job.std_names else {}


def case_profile(job, namespace):
    """The version, host and suffix of a case namespace `<family>.<contracts>.V….H_…<suffix>`."""
    version, host, *suffix = namespace.removeprefix(f"{job.family}.{job.contracts}.").split(".")
    return version, host, "".join("." + part for part in suffix)


def missing_section(job, dst, cases, namespace, translation, sources, read_translation):
    """Insert into `cases` the section of a missing case `namespace` over `translation`: the layout
    of an existing section of the same suffix (its head, the blocks it takes or owns, as `from`
    blocks), whose bodies the caller then derives. Fails closed: the translation must exist, every
    head of that suffix must be the same up to its namespace and translation (no case-owned
    declarations), and each block must derive onto the translation (`derive_names`). The first
    section that fits is taken, by the same version (whose std code a new host shares), then the
    same host, then the same OS, then the newest version; Lean checks the result."""
    gen = translation_file(translation)
    if gen is None:
        raise ValueError(f"{dst}: missing case {namespace}: no translation {translation}")
    version, host, suffix = case_profile(job, namespace)
    opened = re.compile(rf"^open {re.escape(job.family)}\.{re.escape(job.stream)}\.\S+$", re.M)

    def layout(case):
        """The section's text outside its block bodies and headers, with placeholders for its
        namespace and translation, without the blank lines around it."""
        ns, head, blocks, _ = case
        head = re.sub(rf"^namespace {re.escape(ns)}$", "namespace \0n", head.lstrip("\n"), count=1, flags=re.M)
        tails = [piece[hi:] for piece, _, hi, _, _ in blocks]
        tails[-1] = re.sub(rf"^end {re.escape(ns)}$", "end \0n", tails[-1], flags=re.M).rstrip("\n")
        return opened.sub("open \0t", head), tuple(tails)

    peers = [case for case in cases if case_profile(job, case[0])[2] == suffix]
    if not peers:
        raise ValueError(f"{dst}: missing case {namespace}: no section of its kind to take; write its section")
    if len({layout(case) for case in peers}) != 1:
        raise ValueError(f"{dst}: missing case {namespace}: the sections of its kind differ outside "
                         "their blocks (case-owned declarations); write its section")

    def os_of(h):
        return bytes.fromhex(h.removeprefix("H_")).decode().split("-")[0]

    def rank(case):
        v, h, _ = case_profile(job, case[0])
        return v != version, h != host, os_of(h) != os_of(host), [-int(n) for n in v[1:].split("_")]

    reasons = []
    for case in sorted(peers, key=rank):
        try:
            for *_, key in case[2]:
                if key not in sources:
                    raise ValueError(f"{dst}: {case[0]} takes the unknown source {key}")
                text, source_gen, _ = sources[key]
                if source_gen is not None:
                    derive_names(text, read_translation(source_gen), read_translation(gen),
                                 f"{dst}: {namespace} from {key or 'the public block'}",
                                 case_std_names(job, namespace))
        except ValueError as error:
            reasons.append(str(error))
            continue
        at = cases.index(case) + 1
        head, tails = layout(case)
        head, *tails = (t.replace("\0n", namespace).replace("\0t", translation) for t in (head, *tails))
        # A section ends with a blank line before the next one; the file's last ends with its line.
        last = at == len(cases)
        if last and not case[2][-1][0].endswith("\n\n"):
            head = "\n" + head
        tails[-1] += "\n" if last else "\n\n"
        blocks = []
        for (*_, key), tail in zip(case[2], tails):
            begin = "-- BEGIN case instances" + (f" from {key}" if key else "") + "\n"
            blocks.append((begin + tail, len(begin), len(begin), "from" if key else None, key))
        cases.insert(at, (namespace, head, blocks, gen))
        return
    raise ValueError(f"{dst}: missing case {namespace}: no section's blocks derive onto {translation}; "
                     f"write its case-owned source ({'; '.join(dict.fromkeys(reasons))})")


def derived(source, gen, read_translation, where, std_names={}):
    """A source `(block, its translation, renames)` made to name the code of the translation
    `gen`: `derive_names` (with `std_names`), then the module's renames (complete identifiers, with
    primes and suffixes). Without both translations (a fixture's stand-in), the block is copied as is."""
    text, source_gen, renames = source
    if source_gen is not None and gen is not None:
        text = derive_names(text, read_translation(source_gen), read_translation(gen), where, std_names)
    return re.sub(r"[\w'?!]+", lambda m: renames.get(m[0], m[0]), text)


def field_span(text, field, where):
    """The offsets of the structure-instance field `field` in a block: its line `  field … :=`
    (two spaces' indentation) and the deeper-indented or blank lines after it. Exactly one."""
    lines = text.splitlines(keepends=True)
    starts = [i for i, line in enumerate(lines) if re.match(rf"  {re.escape(field)}\b.*:=", line)]
    if len(starts) != 1:
        raise ValueError(f"{where}: expected one field {field}, found {len(starts)}")
    end = next((j for j in range(starts[0] + 1, len(lines))
                if lines[j].strip() and not lines[j].startswith("   ")), len(lines))
    while end > starts[0] + 1 and not lines[end - 1].strip():
        end -= 1
    offset = sum(map(len, lines[:starts[0]]))
    return offset, offset + sum(map(len, lines[starts[0]:end]))


def variant_block(public, own, fields, where):
    """A case-owned variant source (`CASE_VARIANTS`): the public block `public`, derived onto the
    case's translation, with the case's own text `own` of each field in `fields`. Its other text is
    regenerated, so it cannot drift from the public block. Fails closed when a field is not exactly
    once in each, or when the case's field is the public one (the case then takes the public block)."""
    for field in fields:
        lo, hi = field_span(public, field, f"{where} (public block)")
        own_lo, own_hi = field_span(own, field, where)
        if own[own_lo:own_hi] == public[lo:hi]:
            raise ValueError(f"{where}: its field {field} is the public block's; take the public block "
                             "or drop the field from CASE_VARIANTS")
        public = public[:lo] + own[own_lo:own_hi] + public[hi:]
    return public


# The arena's specification (tests/roadmap/alloc-arena; its contracts are stated once, in
# AllocArena/Code.lean): each translation proves them in its own modules `<case><part>.lean`,
# whose blocks are the public blocks of `ArenaSpec<part>.lean` (walked over the public
# translation) derived onto the case's translation (`derive_names`), except the blocks a case
# owns where its code differs. By fixture directory: the public module and translation, and per
# case its translation and the keys of the blocks it owns; the parts of each module.
ARENA_INSTANCES = {"tests/roadmap/alloc-arena": (
    ("ArenaSpec", "AllocArena/ArenaLinux.lean"),
    {"ArenaSpecMacos": ("AllocArena/ArenaMacos.lean", ()),
     # The patched arena: its `free` and `resize` (a bounds check) and its vtable ids (`tables`).
     "ArenaSpecFixed": ("AllocArena/ArenaFixedLinux.lean", ("free", "resize", "tables"))},
    ("", "/Tables", "/Walk", "/Entries", "/Loop66"))}


def arena_instances(read_translation):
    """The expected text of each case module of `ARENA_INSTANCES`, by path: each `from KEY` block
    replaced by the public block KEY derived onto the case's translation, each owned `source KEY`
    block kept. Fails closed: a case module has the public module's keys, in its order; a block
    is owned only where `ARENA_INSTANCES` says so, and an owned block equal to the derived public
    one fails (the case then takes the public block). A fixture directory that does not exist has
    nothing to derive."""
    expected = {}
    for directory, ((public_name, public_gen), cases, parts) in ARENA_INSTANCES.items():
        root = ROOT / directory
        if not root.is_dir():
            continue
        for part in parts:
            src = root / f"{public_name}{part}.lean"
            chunks = re.split(r"(?=^-- BEGIN case instances)", src.read_text(), flags=re.M)
            if len(chunks) == 1 or "-- END case instances" in chunks[0]:
                raise ValueError(f"{src}: missing or malformed public instance")
            public = {}
            for chunk in chunks[1:]:
                lo, hi, role, key = instance_block(chunk, src)
                if role != "source" or key in public:
                    raise ValueError(f"{src}: expected distinct `source KEY` public blocks")
                public[key] = chunk[lo:hi]
            for case, (gen, owned) in cases.items():
                dst = root / f"{case}{part}.lean"
                head, *pieces = re.split(r"(?=^-- BEGIN case instances)", dst.read_text(), flags=re.M)
                if "-- END case instances" in head:
                    raise ValueError(f"{dst}: malformed case instance block")
                result, keys = [head], []
                for piece in pieces:
                    lo, hi, role, key = instance_block(piece, dst)
                    keys.append(key)
                    if key not in public:
                        raise ValueError(f"{dst}: block {key} is no public block of {src.name}")
                    where = f"{dst}: from {key}"
                    if role == "source":
                        if key not in owned:
                            raise ValueError(f"{dst}: block {key} is not one {case} owns (ARENA_INSTANCES)")
                        try:
                            text = derived((public[key], root / public_gen, {}), root / gen, read_translation, where)
                        except ValueError:
                            text = None
                        if piece[lo:hi] == text:
                            raise ValueError(f"{dst}: its block {key} is the public one; take it (`from {key}`)")
                        result.append(piece)
                    elif key in owned:
                        raise ValueError(f"{dst}: {case} owns block {key}; write it as `source {key}`")
                    else:
                        text = derived((public[key], root / public_gen, {}), root / gen, read_translation, where)
                        result.append(piece[:lo] + text + piece[hi:])
                if keys != list(public):
                    raise ValueError(f"{dst}: blocks {keys}, expected {list(public)} as in {src.name}")
                expected[dst] = "".join(result)
    return expected


def case_instances(write=False):
    """Derive each namespaced instance from a checked public or case declaration, and each
    arena translation's walks (`arena_instances`)."""
    changes = {}
    translations = {}

    def read_translation(path):
        if path not in translations:
            translations[path] = Translation.read(path)
        return translations[path]

    for job in instance_jobs():
        root, module, names = job.root, job.module, job.names
        dst = root / f"{module}Cases.lean"
        current = dst.read_text()
        # By key: the block, the translation it is checked over (or None), and its renames.
        sources = {}
        public_gen = root / f"{job.stream}.lean"
        public_gen = public_gen if public_gen.is_file() else None
        if job.public:
            blocks = []
            for public in job.publics or (module,):
                src = root / f"{public}.lean"
                # A public module can have distinct checked implementations per backend.
                chunks = re.split(r"(?=^-- BEGIN case instances)", src.read_text(), flags=re.M)
                if len(chunks) == 1 or any(marker in chunks[0] for marker in
                                           ("-- BEGIN case instances", "-- END case instances")):
                    raise ValueError(f"{src}: missing or malformed public instance")
                blocks += [(src, block, job.public_names.get(public, names)) for block in chunks[1:]]
            for src, block, renames in blocks:
                lo, hi, role, key = instance_block(block, src)
                if role == "from" or key in sources or (len(blocks) > 1 and not key):
                    raise ValueError(f"{src}: expected distinct public instance sources")
                sources[key] = (block[lo:hi], public_gen, renames)
        parts = re.split(rf"(?=^namespace {job.family}\.{job.contracts}\.)", current, flags=re.M)
        if len(parts) == 1 or "-- BEGIN case instances" in parts[0]:
            raise ValueError(f"{dst}: expected a case namespace before each instance block")
        local_sources = set(job.local_sources)
        used = set()
        missing = None if job.missing is None else dict(job.missing)
        # First the case-owned sources, so a case may take a source from a later case; then each
        # block that names a source is replaced by it. A case namespace may hold several blocks.
        cases = []
        for case in parts[1:]:
            head, *pieces = re.split(r"(?=^-- BEGIN case instances)", case, flags=re.M)
            if not pieces or "-- END case instances" in head:
                raise ValueError(f"{dst}: expected a case instance block in each case namespace")
            blocks = [(piece, *instance_block(piece, dst)) for piece in pieces]
            if len({key for *_, key in blocks}) != len(blocks):
                raise ValueError(f"{dst}: repeated case instance block in {case.splitlines()[0]}")
            namespace = case.splitlines()[0].removeprefix("namespace ")
            opens = re.findall(rf"^open ({job.family}\.{job.stream}\..*)$", head, re.M)
            # The translation this case's blocks are checked over, when the case opens one.
            gen = translation_file(opens[0]) if len(opens) == 1 else None
            cases.append((namespace, head, blocks, gen))
            if missing is not None:
                translation = missing.pop(namespace, None)
                if translation is None:
                    raise ValueError(f"{dst}: duplicate or unsupported case {namespace}")
                if opens != [translation]:
                    raise ValueError(f"{dst}: {namespace} must open {translation}")
            for piece, lo, hi, role, key in blocks:
                if role == "source":
                    if key not in local_sources or key in sources:
                        raise ValueError(f"{dst}: unexpected or repeated source {key}")
                    local_sources.remove(key)
                    text = piece[lo:hi]
                    if key in job.variants:
                        public, fields = job.variants[key]
                        if public not in sources:
                            raise ValueError(f"{dst}: variant source {key}: no public block {public} "
                                             "(a variant derives from a public module's block)")
                        used.add(public)
                        text = variant_block(derived(sources[public], gen, read_translation,
                                                     f"{dst}: {namespace} source {key} from {public}",
                                                     case_std_names(job, namespace)),
                                             text, fields, f"{dst}: {namespace} source {key}")
                    sources[key] = (text, gen, {})
        if write and missing:
            for namespace, translation in sorted(missing.items()):
                missing_section(job, dst, cases, namespace, translation, sources, read_translation)
            missing = {}
        result = [parts[0]]
        for namespace, head, blocks, gen in cases:
            result.append(head)
            for piece, lo, hi, role, key in blocks:
                if role == "source":
                    result.append(piece[:lo] + sources[key][0] + piece[hi:])
                elif key not in sources:
                    raise ValueError(f"{dst}: missing source for case instance {key}")
                else:
                    used.add(key)
                    text = derived(sources[key], gen, read_translation,
                                   f"{dst}: {namespace} from {key or 'the public block'}",
                                   case_std_names(job, namespace))
                    result.append(piece[:lo] + text + piece[hi:])
        if missing:
            raise ValueError(f"{dst}: missing cases {sorted(missing)}; write-instances writes their sections")
        if local_sources:
            raise ValueError(f"{dst}: missing case sources {sorted(local_sources)}")
        # A case-owned source is itself an instance; a public one needs a case.
        if job.public and sources.keys() - used - job.local_sources:
            raise ValueError(f"{dst}: source without a corresponding case")
        expected = "".join(result)
        if current != expected:
            changes[dst] = expected
    for dst, expected in arena_instances(read_translation).items():
        if dst.read_text() != expected:
            changes[dst] = expected
    if not write:
        return [f"{dst}: stale case instances; run scripts/gen-integrity.py write-instances" for dst in changes]
    # Validate every namespace and source before changing any file.
    for dst, expected in changes.items():
        dst.write_text(expected)
    return []


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("command", choices=("check", "write", "attest", "certify", "list", "invgen",
                                            "case-coverage", "case-check", "case-targets",
                                            "instances", "write-instances"))
    parser.add_argument("paths", nargs="*", help="attest: generated files (default: every tracked one)")
    parser.add_argument("--translator", default=os.environ.get("AIR2LEAN_TRANSLATOR",
                                                             str(ROOT / ".lake/build/bin/air2lean")))
    parser.add_argument("--only", default="", help="check: only cases whose file or label contains this")
    parser.add_argument("--work-dir", type=Path, help="certify: retain artifacts in a new private directory")
    args = parser.parse_args(argv)
    if args.paths and args.command != "attest":
        parser.error("paths are only accepted by attest")
    if args.work_dir is not None and args.command != "certify":
        parser.error("--work-dir is only accepted by certify")
    if args.only and args.command == "invgen":
        parser.error("invgen checks every target of scripts/invgen.py")
    if args.only and (args.command.startswith("case-") or args.command in ("instances", "write-instances")):
        parser.error("case-family coverage cannot select individual cases")
    try:
        if args.command in ("instances", "write-instances"):
            errors = case_instances(write=args.command == "write-instances")
        elif args.command == "invgen":
            errors = invgen_errors()
        else:
            errors = run(args, all_cases())
    except (ValueError, OSError, subprocess.SubprocessError) as error:
        errors = [str(error)]
    for error in errors:
        print(f"error: {error}", file=sys.stderr)
    if errors:
        if args.command != "invgen":  # (each invgen error names its fix)
            print("hint: never edit a generated module by hand: regenerate it from committed AIR "
                  "(scripts/check.sh) and put hand-written definitions in a separate module", file=sys.stderr)
        return 1
    return 0


def run(args, cases):
    if args.command in {"case-coverage", "case-targets"}:
        errors = case_coverage_errors(cases)
        if args.command == "case-targets" and not errors:
            for path in sorted(case_aggregates(c.path for c in cases if c.namespaced)):
                print(path[:-5].replace("/", "."))
        return errors
    if args.command == "list":
        for case in cases:
            dirs = ",".join(str(d.relative_to(ROOT)) for d in case.dirs)
            print(f"{case.label}\t{case.path}\t{case.mode}\t{dirs}\t{' '.join(case.args)}")
        for path, reason in EXCEPTIONS.items():
            print(f"exception\t{path}\t{reason}")
        return coverage_errors(cases)
    if not os.access(args.translator, os.X_OK):
        return [f"translator not found: {args.translator} (lake build air2lean)"]
    if args.work_dir is not None:
        args.work_dir.mkdir(parents=True, exist_ok=False)
    workspace = (contextlib.nullcontext(args.work_dir.resolve()) if args.work_dir is not None else
                 tempfile.TemporaryDirectory(prefix="air2lean-gen-integrity."))
    with workspace as work:
        translator = Translator(args.translator, work, certify=args.command == "certify")
        if args.command == "certify":
            errors = coverage_errors(cases)
            if errors:
                return errors
            selected = [(index, case) for index, case in enumerate(cases)
                        if not args.only or args.only in case.path or args.only in case.label]
            canon_certification.certify(translator, selected)
            return []
        if args.command == "check":
            return run_check(translator, cases, args.only)
        if args.command == "case-check":
            errors = run_check(translator, cases, "", case_only=True)
            if not errors:
                for path in sorted(case_aggregates(c.path for c in cases if c.namespaced)):
                    print(path[:-5].replace("/", "."))
            return errors
        if args.command == "write":
            return run_write(translator, cases, args.only)
        return run_attest(translator, cases, [str(Path(p)) for p in args.paths])


if __name__ == "__main__":
    sys.exit(main())
