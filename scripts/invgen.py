#!/usr/bin/env python3
"""The generated loop invariants (P09, docs/invariant-synthesis.md): every committed `Inv.lean`.

    python3 -B scripts/invgen.py check|write [--offline] [--allow-lost LOOP]... [INV_LEAN...]
    python3 -B scripts/invgen.py retranslate INV_LEAN AIR OUT_DIR

`retranslate` regenerates a target from another export of its program (another Zig version,
permuted struct fields), for a fixture whose proofs are checked against it: `AIR` is translated
as the target's own is, and OUT_DIR gets the translation and the invariants generated from it, at
their paths below the fixture root. Nothing in the checkout is read as already generated.

`--offline` runs it again with the network disabled (`offline_argv`: macOS `sandbox-exec` denying
every network operation, Linux `unshare` into a new network namespace, `linux_prefixes`) and,
inside, first checks that no route leaves the machine (`network_disabled`); where no route leaves
already (a container without network) it runs as it is, and otherwise, without a sandbox, it fails. The generator's
hint producers are local only (docs/invariant-synthesis.md, decision 4), so the files must be
reproduced byte for byte with the network disabled: scripts/preflight.sh, scripts/regen.py's
`invgen` check and the fixture checks run `check --offline`.

`TARGETS` lists each `Inv.lean` with the fixture root it is elaborated under (`lean -R`), the
translated module it is generated from and that module's namespace. For each target (all, or the
given paths), the translated module is compiled into a scratch directory and the generator
(`Air2Lean/InvGenMain.lean`, by `lean --run` with the native `fsym` that the Lake build loads: its checks
take the time and the heartbeats of the proof's build, which the executable's interpreter exceeds) writes
the file there. `check` fails when the committed file differs from it; `write` replaces the stale ones,
but it keeps a file and fails when a loop that has an invariant there would get a refusal instead
(`--allow-lost LOOP`: an intended loss). The translated modules must be current first
(`scripts/gen-integrity.py`): scripts/regen.py runs this as its `invgen` step, right after `gen`,
and a fixture check repeats the comparison for the file it proves against. Lean runs unguarded here: callers
run it under scripts/build-guard.py. `scripts/gen-integrity.py invgen` checks the files' records
(generator revision, source hashes) without running Lean.

The generator gets the semantic fingerprints of the module's functions (`fingerprints`: a source
map of a fresh translation of the module's committed AIR, so the translator must be built) and
records, per loop, the function that runs it and its fingerprint; `check` names the functions
whose fingerprints changed in each stale file.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import dataclasses
import functools
import json
import os
import runpy
import socket
import subprocess
import sys
import tempfile
import threading
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

# The library modules that air2lean-invgen imports besides the translated module: `fsym` for the
# Houdini pruning walks, the counted loop rule for the check of the credit-mode invariants, the
# closed forms of the item-move and the item-swap family and their updates, the families of allocators
# over nodes, over one child and of slots, the rules of the keeping and the consuming walks, the fold of a
# local, an array written by index, the prefix and the sums of a branching iteration, the sifts of a heap, and
# what a machine, or a program with a structure's contents, still has to compute.
LIBRARY = ['ZigLean.Sep.Fsym.AutoAll', 'ZigLean.Sep.Core.Cost', 'ZigLean.Sep.Inv.ArrMove', 'ZigLean.Sep.Inv.ArrFlip',
           'ZigLean.Sep.Iface.AllocHolding', 'ZigLean.Sep.Inv.NodeBump', 'ZigLean.Sep.Inv.Walked',
           'ZigLean.Sep.Inv.Swept', 'ZigLean.Sep.Inv.Consumed', 'ZigLean.Sep.Inv.Fold', 'ZigLean.Sep.Inv.Fill',
           'ZigLean.Sep.Inv.Prefix', 'ZigLean.Sep.Inv.TSum', 'ZigLean.Sep.Inv.Sift',
           'ZigLean.Sep.Inv.Switch', 'ZigLean.Sep.Inv.Contents']
BUILD_COMMAND = ['lake', 'build', '-q', 'Air2Lean.InvGenMain', *LIBRARY]

# The translations of tests/roadmap/env-boundaries/std_io15.zig (0.14.1 and 0.15.2, x86_64- and
# aarch64-linux): one fixture holds them side by side, each under its own namespace.
ENV_STD = ('EnvStd14', 'EnvStd15', 'EnvStdA64v14', 'EnvStdA64v15')
# Those of std_io16.zig (0.16.0 and 0.17.1).
ENV_READ = ('EnvStd16', 'EnvStd17', 'EnvStdA64v16', 'EnvStdA64v17')
# Those of std_thrfile.zig: std's `Io.Threaded.fileClose` in a program with one thread, and in a concurrent one.
ENV_THREADED = tuple(f'EnvThr{conc}{target}' for conc in ('', 'Conc') for target in ('16', '17', 'A64v16', 'A64v17'))
# The event queue of tests/roadmap/wasm-correspondence/kernels.zig, for each Zig version and target.
WASM = 'tests/roadmap/wasm-correspondence'
WASM_QUEUES = tuple(f'WasmCorrespondence.{version}.{target}' for version in ('V0_17_1', 'V0_16_0')
                    for target in ('X64', 'A64', 'Wasm32', 'Wasi'))

# The flagged dot product of tests/roadmap/fast-math, at every Zig version.
FAST_DOT = ('V0_17_1', 'V0_16_0', 'V0_15_2', 'V0_14_1')

# The first translation of each client: (Inv.lean, fixture root, translated module, its namespace)
FIRST = [
    ('tests/roadmap/loop-tactics/nested/Nested/Inv.lean', 'tests/roadmap/loop-tactics/nested',
     'Nested.Gen', 'Nested'),
    ('tests/roadmap/loop-tactics/counted/Counted/Inv.lean', 'tests/roadmap/loop-tactics/counted',
     'Counted.Gen', 'Counted'),
    ('tests/roadmap/loop-tactics/search/Search/Inv.lean', 'tests/roadmap/loop-tactics/search',
     'Search.Gen', 'Search'),
    ('tests/roadmap/loop-tactics/offer/Offer/Inv.lean', 'tests/roadmap/loop-tactics/offer',
     'Offer.Gen', 'Offer'),
    ('tests/roadmap/loop-tactics/fill/Fill/Inv.lean', 'tests/roadmap/loop-tactics/fill', 'Fill.Gen', 'Fill'),
    ('tests/roadmap/loop-tactics/keep/Keep/Inv.lean', 'tests/roadmap/loop-tactics/keep',
     'Keep.Gen', 'Keep'),
    ('tests/roadmap/loop-tactics/sweep/Sweep/Inv.lean', 'tests/roadmap/loop-tactics/sweep',
     'Sweep.Gen', 'Sweep'),
    ('tests/roadmap/loop-tactics/items/Items/Inv.lean', 'tests/roadmap/loop-tactics/items',
     'Items.Gen', 'Items'),
    ('tests/roadmap/loop-tactics/indexed/Indexed/Inv.lean', 'tests/roadmap/loop-tactics/indexed',
     'Indexed.Gen', 'Indexed'),
    ('tests/roadmap/loop-tactics/sift/Sift/Inv.lean', 'tests/roadmap/loop-tactics/sift', 'Sift.Gen', 'Sift'),
    ('tests/roadmap/loop-tactics/switch/Switch/Inv.lean', 'tests/roadmap/loop-tactics/switch',
     'Switch.Gen', 'Switch'),
    ('tests/roadmap/loop-tactics/moves/Moves/Inv.lean', 'tests/roadmap/loop-tactics/moves', 'Moves.Gen', 'Moves'),
    ('tests/roadmap/dispatch-templates/Tok/Inv.lean', 'tests/roadmap/dispatch-templates', 'Tok.Gen', 'Tok'),
    ('tests/roadmap/dispatch/Countdown/Inv.lean', 'tests/roadmap/dispatch', 'Countdown.Gen', 'Dispatch'),
    ('tests/roadmap/loop-tactics/digest/Digest/Inv.lean', 'tests/roadmap/loop-tactics/digest',
     'Digest.Gen', 'Digest'),
    ('tests/roadmap/loop-tactics/blocks/Blocks/Inv.lean', 'tests/roadmap/loop-tactics/blocks',
     'Blocks.Gen', 'Blocks'),
    ('tests/roadmap/loop-tactics/partial/Partial/Inv.lean', 'tests/roadmap/loop-tactics/partial',
     'Partial.Gen', 'Partial'),
    ('tests/roadmap/loop-tactics/retry/Retry/Inv.lean', 'tests/roadmap/loop-tactics/retry',
     'Retry.Gen', 'Retry'),
    ('tests/roadmap/loop-tactics/upto/Upto/Inv.lean', 'tests/roadmap/loop-tactics/upto', 'Upto.Gen', 'Upto'),
    *((f'tests/roadmap/loop-tactics/joins/Joins/{inv}.lean', 'tests/roadmap/loop-tactics/joins', 'Joins.Gen', 'Joins')
      for inv in ('Inv', 'StatesInv')),
    ('tests/roadmap/loop-tactics/wait/Wait/Inv.lean', 'tests/roadmap/loop-tactics/wait', 'Wait.Gen', 'Wait'),
    ('tests/roadmap/loop-tactics/consume/Consume/Inv.lean', 'tests/roadmap/loop-tactics/consume',
     'Consume.Gen', 'Consume'),
    ('tests/roadmap/loop-tactics/fold/Fold/Inv.lean', 'tests/roadmap/loop-tactics/fold', 'Fold.Gen', 'Fold'),
    ('tests/roadmap/loop-tactics/branch/Branch/Inv.lean', 'tests/roadmap/loop-tactics/branch',
     'Branch.Gen', 'Branch'),
    ('tests/roadmap/loop-tactics/swap/Swap/Inv.lean', 'tests/roadmap/loop-tactics/swap', 'Swap.Gen', 'Swap'),
    ('tests/roadmap/loop-tactics/protocol/Waits/Inv.lean', 'tests/roadmap/loop-tactics/protocol', 'Waits.Forms',
     'Waits'),
    ('tests/roadmap/loop-tactics/places/Counts/Inv.lean', 'tests/roadmap/loop-tactics/places', 'Counts.Forms',
     'Counts'),
    ('tests/roadmap/loop-tactics/promises/Promises/Inv.lean', 'tests/roadmap/loop-tactics/promises', 'Promises.Forms',
     'Promises'),
    ('tests/roadmap/loop-tactics/outcomes/Reads/Inv.lean', 'tests/roadmap/loop-tactics/outcomes', 'Reads.Forms',
     'Reads'),
    ('Proofs/Lists/OpenInv.lean', '.', 'Proofs.Lists.Open', 'Lists.Open'),
    ('Proofs/Lists/AllocInv.lean', '.', 'Proofs.Lists.Open', 'Lists.Open'),
    *((f'tests/roadmap/queue-adt/QueueAdt/{inv}.lean', 'tests/roadmap/queue-adt', 'QueueAdt.Gen', 'QueueAdt')
      for inv in ('Inv', 'PushInv')),
    ('tests/roadmap/volatile-effects/DeviceEffects/Inv.lean', 'tests/roadmap/volatile-effects', 'DeviceEffects.Gen',
     'DeviceEffects'),
    ('tests/roadmap/deadline-budget/DeadlineBudget/Inv.lean', 'tests/roadmap/deadline-budget', 'DeadlineBudget.Gen',
     'DeadlineBudget'),
    ('tests/roadmap/event-reuse/EventReuse/PausedInv.lean', 'tests/roadmap/event-reuse', 'EventReuse.Gen', 'EventReuse'),
    ('tests/roadmap/c-libc/CLibc/Inv.lean', 'tests/roadmap/c-libc', 'CLibc.Gen', 'CLibc'),
    ('tests/roadmap/alloc-fba/AllocFba/Inv.lean', 'tests/roadmap/alloc-fba', 'AllocFba.Gen',
     'AllocFba.Gen'),
    ('tests/roadmap/alloc-budget/AllocBudget/Inv.lean', 'tests/roadmap/alloc-budget', 'AllocBudget.Gen',
     'AllocBudget.Gen'),
    ('tests/roadmap/alloc-wrappers/AllocWrappers/Inv.lean', 'tests/roadmap/alloc-wrappers', 'AllocWrappers.Gen',
     'AllocWrappers.Gen'),
    ('tests/roadmap/alloc-slots/AllocSlots/Inv.lean', 'tests/roadmap/alloc-slots', 'AllocSlots.Gen',
     'AllocSlots.Gen'),
    ('tests/roadmap/alloc-pools/AllocPools/Inv.lean', 'tests/roadmap/alloc-pools', 'AllocPools.Gen',
     'AllocPools.Gen'),
    ('tests/roadmap/alloc-arena/AllocArena/Inv.lean', 'tests/roadmap/alloc-arena',
     'AllocArena.ArenaLinux', 'AllocArena.ArenaLinux'),
    *((f'tests/roadmap/alloc-arena/ArenaSpecFixed/{part}.lean', 'tests/roadmap/alloc-arena',
       'AllocArena.ArenaFixedLinux', 'AllocArena.ArenaFixedLinux') for part in ('SearchInv', 'StatesInv')),
    *((f'tests/roadmap/alloc-arena/{spec}/{part}.lean', 'tests/roadmap/alloc-arena',
       f'AllocArena.{code}', f'AllocArena.{code}')
      for spec, code in [('ArenaSpec', 'ArenaLinux'), ('ArenaSpecMacos', 'ArenaMacos'),
                         ('ArenaSpecFixed', 'ArenaFixedLinux')]
      for part in ['WalkInv', 'HeadsInv', 'RetainInv']),
    ('tests/roadmap/io-open/IoOpen/IoFileInv.lean', 'tests/roadmap/io-open', 'IoOpen.IoFile',
     'IoOpen.IoFile'),
    *((f'tests/roadmap/fast-math/FastMath/{v}/Inv.lean', 'tests/roadmap/fast-math', f'FastMath.{v}.Gen', f'FastMath.{v}')
      for v in FAST_DOT),
    ('tests/roadmap/asm-crc32/Crc32/Inv.lean', 'tests/roadmap/asm-crc32', 'Crc32.Gen', 'Crc32'),
    *((f'tests/roadmap/std-sha2/StdSha2/{inv}.lean', 'tests/roadmap/std-sha2', 'StdSha2.Gen', 'StdSha2')
      for inv in ('Inv', 'CallsInv', 'BlocksInv')),
    *((f'tests/roadmap/env-boundaries/{ns}/{inv}.lean', 'tests/roadmap/env-boundaries', f'{ns}.Gen', ns)
      for ns in ENV_STD for inv in ('PosixInv', 'Inv')),
    *((f'tests/roadmap/env-boundaries/{ns}/PosixInv.lean', 'tests/roadmap/env-boundaries', f'{ns}.Gen', ns)
      for ns in ENV_READ),
    *((f'tests/roadmap/env-boundaries/{ns}/Inv.lean', 'tests/roadmap/env-boundaries', f'{ns}.Gen', ns)
      for ns in ENV_THREADED),
    ('Proofs/Shared/Handoff/ThreadInv.lean', '.', 'Proofs.Shared.Handoff.ThreadForms', 'Zig.Handoff'),
    ('Proofs/Shared/Handoff/IoInv.lean', '.', 'Proofs.Shared.Handoff.IoForms', 'Zig.Handoff'),
    ('Proofs/Shared/Handoff/CancelInv.lean', '.', 'Proofs.Shared.Handoff.CancelForms', 'Zig.Handoff'),
    ('Proofs/Shared/Late/Inv.lean', '.', 'Proofs.Shared.Late.Forms', 'Zig.Late'),
    ('Proofs/Sync/Gate/IoInv.lean', '.', 'Proofs.Sync.Gate.IoForms', 'Zig.Gate'),
    ('Proofs/Shared/MutexCounter/ThreadInv.lean', '.', 'Proofs.Shared.MutexCounter.ThreadForms', 'Zig.MutexCounter'),
    ('Proofs/Shared/Counted/LoopInv.lean', '.', 'Proofs.Shared.Counted.Forms', 'Zig.Counted'),
    ('Proofs/Threads/CounterInv.lean', '.', 'Proofs.Threads.CounterForms', 'Threads.Counter'),
    ('Proofs/Atomics/StackLoopInv.lean', '.', 'Proofs.Atomics.StackForms', 'Atomics.Stack'),
    ('Proofs/Threadsync/EventInv.lean', '.', 'ZigLean.Sep.Std.ThreadEvent', 'Zig'),
    ('Proofs/Threadsync/CondInv.lean', '.', 'ZigLean.Sep.Std.ThreadCond', 'Zig'),
    *((f'{WASM}/{ns.replace(".", "/")}/Inv.lean', WASM, f'{ns}.Gen', ns) for ns in WASM_QUEUES),
]

# The modules of `FIRST` that are no translation: their loops are fields of a code structure, which stands for
# the generated code of several translations (Air2Lean/InvGenProtocol.lean). No export is behind one, so the
# generator gets no source map, and the fingerprint of a loop's code is the hash of the module.
STRUCTURES = {'Proofs.Shared.Handoff.ThreadForms', 'Proofs.Shared.Handoff.IoForms',
              'Proofs.Shared.Handoff.CancelForms', 'Proofs.Shared.Late.Forms',
              'Proofs.Sync.Gate.IoForms', 'Proofs.Shared.MutexCounter.ThreadForms', 'Proofs.Shared.Counted.Forms',
              'Proofs.Threads.CounterForms', 'Waits.Forms',
              'Counts.Forms', 'Reads.Forms', 'Promises.Forms', 'Proofs.Atomics.StackForms',
              'ZigLean.Sep.Std.ThreadEvent', 'ZigLean.Sep.Std.ThreadCond'}

# The steps of `work` in the protocol of `mutexCounter`.
COUNTER_STEPS = [f'Zig.MutexCounter.{step}' for step in ('wp_lock', 'wp_incr', 'wp_unlock')]

# The place of a thread in a sync object's code that is set twice.
PLACE_SET = 'Zig.FPlace.set_set'

# The value of each flagged float operation that a loop may fold with, and the load of an item of a region of bytes:
# with it the arrays that a loop only reads are owned as such regions (Air2Lean/InvGenDigest.lean).
FAST_STEPS = [f'Zig.Float.fast{op}_ok' for op in ('Add', 'Sub', 'Mul', 'Neg', 'Div')]
REGION_ITEMS = 'Zig.FTotalTriple.regionLoadFirst'

# A target generated with contracts (`air2lean-invgen --spec … --contract …`): the hand-written
# specification module that states them (of the fixture root, or of the repository's own Lake
# package: `spec_root`) and the rules. The file then holds the loops that call by one of them; the
# module's other loops are in its target without contracts.
FIRST_CONTRACTS = {
    'Proofs/Lists/AllocInv.lean': ('Proofs.Lists.AllocNode', ['Lists.Alloc.node', 'Lists.Alloc.destroy_fields']),
    **{f'Proofs/Shared/Handoff/{unit}Inv.lean':
           ('Proofs.Shared.Handoff.Ops', ['Zig.Handoff.wp_lockM', 'Zig.Handoff.wp_cwait']) for unit in ('Thread', 'Io')},
    'Proofs/Shared/Handoff/CancelInv.lean': (
        'Proofs.Shared.Handoff.CancelForms', ['Zig.Handoff.wp_lockM', 'Zig.Handoff.wp_wait']),
    'Proofs/Shared/Late/Inv.lean': ('Proofs.Shared.Late.Ops', ['Zig.Late.wp_lockM', 'Zig.Late.wp_cwait']),
    'Proofs/Iogroup/CounterInv.lean': ('Proofs.Iogroup.CounterSteps', ['Iogroup.GroupCounter.async_spec']),
    'Proofs/Shared/MutexCounter/ThreadInv.lean': ('Proofs.Shared.MutexCounter.Protocol', COUNTER_STEPS),
    'Proofs/Shared/Counted/LoopInv.lean': ('Proofs.Shared.Counted.Forms', ['Zig.Counted.Code.WorkStmt']),
    'Proofs/Threads/CounterInv.lean': (
        'Proofs.Threads.CounterForms',
        [f'Threads.Counter.{step}' for step in ('wp_inc', 'wp_spawn', 'wp_handle', 'wp_join', 'start_ok')]),
    'Proofs/Sync/Gate/IoInv.lean': ('Proofs.Sync.Gate.Ops', ['Zig.Gate.wp_lockK', 'Zig.Gate.wp_cwait']),
    'Proofs/Atomics/StackLoopInv.lean': (
        'Proofs.Atomics.StackInv', [f'Atomics.Stack.{step}' for step in ('wp_rload', 'wp_next', 'wp_cas')]),
    'Proofs/Threadsync/EventInv.lean': (
        'Proofs.Threadsync.EventSteps', ['Zig.ThreadEventCode.dwait_wp', 'Zig.FEvent.wp_load', 'Zig.FEvent.wp_cas',
                                         'Zig.ThreadEventCode.gD_set', PLACE_SET]),
    'Proofs/Threadsync/CondInv.lean': (
        'ZigLean.Sep.Sync.Cond', ['Zig.FCond.wp_sload', 'Zig.FCond.wp_post', PLACE_SET]),
    'tests/roadmap/loop-tactics/protocol/Waits/Inv.lean': (
        'Proofs.Shared.Handoff.CancelForms', ['Zig.Handoff.wp_lockM', 'Zig.Handoff.wp_cwait', 'Zig.Handoff.wp_unlockRun',
                                              'Waits.SwapStep', 'Zig.Handoff.wp_wait']),
    'tests/roadmap/loop-tactics/places/Counts/Inv.lean': (
        'Proofs.Shared.MutexCounter.Protocol', [*COUNTER_STEPS, 'Counts.ResetStep']),
    'tests/roadmap/loop-tactics/promises/Promises/Inv.lean': (
        'Promises.Forms', [f'Promises.{f}' for f in ('TurnsStmt', 'TwiceStmt', 'SilentStmt', 'LateStmt', 'PaidStmt',
                                                     'ValuedStmt', 'start_ok')]),
    'tests/roadmap/loop-tactics/outcomes/Reads/Inv.lean': (
        'ZigLean.Sep.Sync.Event', ['Zig.FEvent.wp_load', 'Zig.FEvent.wp_cas', 'Reads.StayStep', 'Reads.LeaveStep', PLACE_SET]),
    **{f'tests/roadmap/fast-math/FastMath/{v}/Inv.lean': ('ZigLean.Sep.Inv.FastFold', [*FAST_STEPS, REGION_ITEMS])
       for v in FAST_DOT},
    'tests/roadmap/loop-tactics/offer/Offer/Inv.lean': (
        'OfferSpec', ['Offer.feed_spec', 'Offer.guess_spec', 'Offer.spend_spec', 'Offer.spendVec_spec']),
    'tests/roadmap/loop-tactics/fill/Fill/Inv.lean': (
        'FillSpec', ['Fill.draw_spec', 'Fill.receive_spec', 'Fill.scribble_spec']),
    'tests/roadmap/loop-tactics/keep/Keep/Inv.lean': (
        'KeepSpec', ['Keep.node', 'Keep.count', 'Keep.values', 'Keep.valuesFrom']),
    'tests/roadmap/loop-tactics/sweep/Sweep/Inv.lean': (
        'SweepSpec', ['Sweep.add_spec', 'Sweep.halve_spec', 'Sweep.clear_spec', 'Sweep.fitted']),
    'tests/roadmap/loop-tactics/blocks/Blocks/Inv.lean': (
        'BlocksSpec', ['Blocks.absorb_spec', 'Blocks.mix_spec']),
    'tests/roadmap/loop-tactics/partial/Partial/Inv.lean': (
        'ZigLean.Sep.Inv.FastFold', ['Zig.mul_unsigned_of_lt', *FAST_STEPS, REGION_ITEMS]),
    'tests/roadmap/loop-tactics/items/Items/Inv.lean': (
        'ItemsSpec', [f'Items.{f}_spec' for f in ('add', 'halve', 'put', 'need', 'within', 'clear')]),
    'tests/roadmap/loop-tactics/switch/Switch/Inv.lean': (
        'SwitchSpec', [f'Switch.{f}' for f in ('wordsLeft', 'accepted', 'sumFrom', 'stringsLeft', 'stringLeft',
                                              'doubleLeft', 'followLeft', 'thriceLeft', 'climbLeft', 'lapLeft',
                                              'lapsLeft')]),
    'tests/roadmap/dispatch/Countdown/Inv.lean': (
        'CountdownSpec', ['Dispatch.CountdownSpec.result', 'Dispatch.CountdownSpec.counted']),
    'tests/roadmap/loop-tactics/moves/Moves/Inv.lean': (
        'MovesSpec', [f'Moves.{f}' for f in ('popSum', 'pushSum', 'closes', 'rankSum', 'fillRank')]),
    'tests/roadmap/dispatch-templates/Tok/Inv.lean': (
        'TokenizerSpec', ['Tok.Proof.tokens', 'Tok.Proof.isAlpha_eq', 'Tok.Proof.isDigit_eq']),
    'tests/roadmap/loop-tactics/retry/Retry/Inv.lean': (
        'RetrySpec', ['Retry.ClaimStmt', 'Retry.PushStmt', 'Retry.DrainStmt', 'Retry.TakeStmt', 'Retry.TakeAnyStmt',
                      'Retry.EmptyStmt']),
    'tests/roadmap/loop-tactics/upto/Upto/Inv.lean': (
        'UptoSpec', [f'Upto.{f}' for f in ('PumpStmt', 'SeekStmt', 'SendAllStmt', 'PumpFromStmt', 'PumpThenStmt',
                                           'PumpAnyStmt', 'PumpMoreStmt', 'tick_spec', 'attempt_spec', 'send_spec')]),
    'tests/roadmap/loop-tactics/joins/Joins/Inv.lean': ('ReserveSpec', ['Joins.ReserveStmt']),
    # (the states at the joins: `FIRST_JOINS`)
    'tests/roadmap/loop-tactics/joins/Joins/StatesInv.lean': ('JoinsSpec', []),
    'tests/roadmap/loop-tactics/wait/Wait/Inv.lean': (
        'WaitSpec', [f'Wait.{f}_spec' for f in ('move', 'read', 'poll')]),
    # (a read of the status register that the loop waits on)
    'tests/roadmap/volatile-effects/DeviceEffects/Inv.lean': (
        'DeviceEffects.Spec', ['DeviceEffectsProofs.status_poll']),
    # (the statement of the function with the loop, and the calls through the two pointers)
    'tests/roadmap/deadline-budget/DeadlineBudget/Inv.lean': (
        'DeadlineBudget.Spec', [f'DeadlineBudget.Client.{c}' for c in ('SolveStmt', 'now_call', 'step_call')]),
    # (the statement of the function with the loop, the push it calls and what one more pushed item does)
    'tests/roadmap/queue-adt/QueueAdt/PushInv.lean': (
        'QueueAdt.PushSpec', [f'QueueAdt.{c}' for c in ('PushAllStmt', 'ring_push', 'pushed_take_upd')]),
    'tests/roadmap/event-reuse/EventReuse/PausedInv.lean': (
        'EventReuse.PausedSpec', ['EventReuse.Paused.SolvePausedStmt']),
    'tests/roadmap/loop-tactics/consume/Consume/Inv.lean': (
        'ConsumeSpec', ['Consume.node', 'Consume.put_spec', 'Consume.clear_spec']),
    'tests/roadmap/std-sha2/StdSha2/CallsInv.lean': (
        'StdSha2.Calls', [f'StdSha2.{member}.{call}' for member in ('Sha256', 'Sha512')
                          for call in ('rotr', 'bytes_word', 'word_bytes')]),
    'tests/roadmap/std-sha2/StdSha2/BlocksInv.lean': (
        'StdSha2.Blocks', ['StdSha2.Sha256.round_blocks', 'StdSha2.Sha512.round_blocks']),
    'tests/roadmap/io-open/IoOpen/IoFileInv.lean': (
        'IoOpen.IoFileSpec', ['IoOpen.IoFileSpec.writeStreaming_one']),
    **{f'tests/roadmap/env-boundaries/{ns}/Inv.lean':
           (f'{ns}.StdWriteSpec', [f'{ns}.Proofs.fs_File_{call}_spec' for call in ('write', 'read')]) for ns in ENV_STD},
    **{f'tests/roadmap/env-boundaries/{ns}/PosixInv.lean':
           (f'{ns}.PosixSpec', [f'{ns}.Proofs.{stmt}' for stmt in stmts])
       for names, stmts in [(ENV_STD, ('WriteStmt', 'ReadStmt')), (ENV_READ, ('ReadStmt',))] for ns in names},
    **{f'tests/roadmap/env-boundaries/{ns}/Inv.lean':
           (f'{ns}.CloseSpec', [f'{ns}.Proofs.closeFd_{"spec" if "Conc" in ns else "thread"}']) for ns in ENV_THREADED},
    **{f'{WASM}/{ns.replace(".", "/")}/Inv.lean': (f'{ns}.Order', [f'{ns}.{c}' for c in ('before_eq', 'filled', 'drained')])
       for ns in WASM_QUEUES},
    'tests/roadmap/alloc-arena/ArenaSpecFixed/SearchInv.lean': (
        'ArenaSpecFixed.SearchSpec', ['AllocArena.ArenaSpecFixed.alignedIndex_of', 'AllocArena.Core.listed',
                                      'AllocArena.ArenaSpecFixed.Fits', 'AllocArena.ArenaSpecFixed.AllocStmt']),
    # (the contracts of what `alloc` calls, and what its guard tells of the request)
    'tests/roadmap/alloc-arena/ArenaSpecFixed/StatesInv.lean': (
        'ArenaSpecFixed.AllocSpec',
        [*(f'AllocArena.ArenaSpecFixed.{c}' for c in (
            'Padded', 'child_decode', 'beginResize_ct', 'endResize_ct', 'nodeSizeFor_spec', 'alignedIndex_spec',
            'search_chain', 'push_found', 'push_ends', 'push_joined', 'tryPush_ct')),
         'Zig.NodeLayout.ends_storeNext',
         *(f'Zig.CAllocSpec.{c}' for c in ('resize_head', 'resize_upTo', 'alloc_cown')),
         *(f'Zig.FTotalTriple.{c}' for c in ('region_storePacked_wpts', 'region_storeAll', 'region_storeBytesAll'))]),
    **{f'tests/roadmap/alloc-arena/{spec}/HeadsInv.lean': (
        f'{spec}.Walk', [f'AllocArena.{spec}.loop19_ct'])
       for spec in ['ArenaSpec', 'ArenaSpecMacos', 'ArenaSpecFixed']},
    # (what becomes of a list, the condition on the child, and what the walk of the body is given)
    **{f'tests/roadmap/alloc-arena/{spec}/RetainInv.lean': (
        f'{spec}.Walk', ['AllocArena.Core.retained', 'AllocArena.Core.Room', f'AllocArena.{spec}.child_decode',
                           f'AllocArena.{spec}.loop78_ct', 'Zig.CAllocSpec.free_cown', 'Zig.CAllocSpec.alloc_cown',
                           'Zig.CAllocSpec.resize_upTo', 'Zig.FTotalTriple.region_storePacked_wpts',
                           'Zig.FTotalTriple.region_store_wpts', 'Zig.FTotalTriple.region_storeAll'])
       for spec in ['ArenaSpec', 'ArenaSpecMacos', 'ArenaSpecFixed']},
    **{f'tests/roadmap/alloc-arena/{spec}/WalkInv.lean': (
        f'{spec}.Tables', ['AllocArena.Core.listed', 'AllocArena.Core.capacity', f'AllocArena.{spec}.give_back'])
       for spec in ('ArenaSpec', 'ArenaSpecMacos', 'ArenaSpecFixed')},
}

# A target with the states at the joins of functions (`air2lean-invgen --joins …`, Air2Lean/InvGenJoin.lean) and no
# loops: the statements of these functions. Its contracts (`FIRST_CONTRACTS`) are what the walks are given.
FIRST_JOINS = {
    'tests/roadmap/loop-tactics/joins/Joins/StatesInv.lean': ['Joins.ClipStmt', 'Joins.MarkStmt', 'Joins.ReserveStmt',
                                                              'Joins.TakeStmt'],
    'tests/roadmap/alloc-arena/ArenaSpecFixed/StatesInv.lean': ['AllocArena.ArenaSpecFixed.AllocStmt'],
}

# Retranslations (docs/invariant-synthesis.md, "Retranslation"), by the fixture root of the first
# translation: the directory of the variants and their names. A variant `<directory>/<name>` is a
# fixture root that holds another translation of the same program (another Zig version, permuted
# or added struct fields; its row of scripts/gen-integrity.py FIXTURES) under the module names of the
# first, and the invariants generated from it: the targets of the first translation, at the same
# paths below the variant's root. The hand-written files (specifications, proofs) exist once and
# are checked against every variant unchanged (tests/roadmap/loop-tactics/check-variants.sh).
VARIANTS = {
    'tests/roadmap/loop-tactics/nested': ('tests/roadmap/loop-tactics/nested/variants',
                                          ['0.17.1', '0.15.2', '0.14.1']),
    'tests/roadmap/loop-tactics/counted': ('tests/roadmap/loop-tactics/counted/variants',
                                           ['0.16.0', '0.15.2', '0.14.1']),
    'tests/roadmap/loop-tactics/search': ('tests/roadmap/loop-tactics/search/variants', ['0.16.0']),
    'tests/roadmap/loop-tactics/offer': ('tests/roadmap/loop-tactics/offer/variants', ['0.16.0']),
    'tests/roadmap/loop-tactics/fill': ('tests/roadmap/loop-tactics/fill/variants', ['0.16.0']),
    'tests/roadmap/loop-tactics/keep': ('tests/roadmap/loop-tactics/keep/variants', ['0.16.0', 'permuted']),
    'tests/roadmap/loop-tactics/sweep': ('tests/roadmap/loop-tactics/sweep/variants', ['0.16.0']),
    'tests/roadmap/loop-tactics/items': ('tests/roadmap/loop-tactics/items/variants', ['0.16.0']),
    'tests/roadmap/loop-tactics/indexed': ('tests/roadmap/loop-tactics/indexed/variants', ['0.16.0']),
    'tests/roadmap/loop-tactics/sift': ('tests/roadmap/loop-tactics/sift/variants', ['0.16.0', '0.15.2', '0.14.1']),
    'tests/roadmap/loop-tactics/switch': ('tests/roadmap/loop-tactics/switch/variants', ['0.16.0']),
    'tests/roadmap/loop-tactics/moves': ('tests/roadmap/loop-tactics/moves/variants', ['0.16.0']),
    'tests/roadmap/dispatch-templates': ('tests/roadmap/dispatch-templates/variants', ['0.16.0']),
    'tests/roadmap/loop-tactics/digest': ('tests/roadmap/loop-tactics/digest/variants',
                                          ['0.16.0', '0.15.2', '0.14.1']),
    'tests/roadmap/loop-tactics/blocks': ('tests/roadmap/loop-tactics/blocks/variants',
                                          ['0.16.0', '0.15.2', '0.14.1']),
    'tests/roadmap/loop-tactics/partial': ('tests/roadmap/loop-tactics/partial/variants',
                                           ['0.16.0', '0.15.2', '0.14.1']),
    'tests/roadmap/loop-tactics/retry': ('tests/roadmap/loop-tactics/retry/variants', ['0.16.0']),
    'tests/roadmap/loop-tactics/upto': ('tests/roadmap/loop-tactics/upto/variants', ['0.16.0']),
    'tests/roadmap/loop-tactics/joins': ('tests/roadmap/loop-tactics/joins/variants', ['0.16.0', 'permuted']),
    'tests/roadmap/loop-tactics/wait': ('tests/roadmap/loop-tactics/wait/variants', ['0.16.0']),
    'tests/roadmap/loop-tactics/consume': ('tests/roadmap/loop-tactics/consume/variants', ['0.16.0']),
    '.': ('tests/roadmap/loop-tactics/lists/variants',
          ['0.16.0', '0.15.2', '0.14.1', 'permuted', 'layout', 'wide']),
}


def variants():
    """`(variant root, path of the first translation's target, the variant's target)` for each
    target of `FIRST` that is a translation and each variant of its root."""
    return [(f'{directory}/{name}', path,
             (f'{directory}/{name}/{Path(path).relative_to(root).as_posix()}', f'{directory}/{name}', module, namespace))
            for path, root, module, namespace in FIRST if module not in STRUCTURES
            for directory, names in [VARIANTS.get(root, ('', []))] for name in names]


# The Open interface cases (scripts/gen-integrity.py `open_profiles`: every Zig version of
# compatibility.json, on Linux), by the target of a public Open translation: the directory of its
# case targets. A case target holds the invariants of the case's own translation
# `Proofs/<Family>/Open/V<v>/H_<host>/Gen.lean` (namespace `<Family>.Open.V<v>.H_<host>`, its
# namespaced rule of scripts/gen-integrity.py) at `<directory>/V<v>/H_<host>.lean`, for the case
# theorems that walk that translation (Proofs/Lists/LinkedCases.lean, AllocCases.lean). Each entry
# also names the Zig versions whose cases do not claim those theorems (as scripts/gen-integrity.py
# OPEN_INSTANCES) and, for a target generated with contracts (`FIRST_CONTRACTS`), the module of
# the case theorems that states each case's own: the case's contract for the public `<Family>.<name>` is
# `<Family>.OpenContracts.V<v>.H_<host>.<name>`.
OPEN_CASES = {
    'Proofs/Lists/OpenInv.lean': ('Proofs/Lists/OpenInv', (), None),
    'Proofs/Lists/AllocInv.lean': ('Proofs/Lists/AllocInv', (), 'Proofs.Lists.AllocNodeCases'),
}


def open_cases():
    """The case target of each target of `OPEN_CASES` for each of its Open cases, and the
    contracts (`CONTRACTS`) of each case target generated with them."""
    versions = [v['version'] for v in json.loads((ROOT / 'compatibility.json').read_text())['zig']['versions']]
    host = 'H_' + 'linux'.encode('ascii').hex()
    targets, contracts = [], {}
    for path, (directory, without, spec) in OPEN_CASES.items():
        root, module = next(t[1:3] for t in FIRST if t[0] == path)
        family, stream = module.split('.')[1:3]
        unknown = sorted(set(without) - set(versions))
        if unknown:
            raise ValueError(f"{path}: no Open case for Zig {', '.join(unknown)} (compatibility.json)")
        public = FIRST_CONTRACTS.get(path, (None, []))[1]
        if bool(spec) != bool(public) or any(not name.startswith(family + '.') for name in public):
            raise ValueError(f'{path}: its case targets need a contracts module exactly when it has '
                             f'contracts, each in the family {family}')
        for version in versions:
            if version in without:
                continue
            case = f"V{version.replace('.', '_')}.{host}"
            target = (f"{directory}/{case.replace('.', '/')}.lean", root,
                      f'Proofs.{family}.{stream}.{case}.Gen', f'{family}.{stream}.{case}')
            targets.append(target)
            if spec:
                contracts[target[0]] = (spec, [f'{family}.OpenContracts.{case}.{name.removeprefix(family + ".")}'
                                               for name in public])
    return targets, contracts


OPEN_TARGETS, OPEN_CONTRACTS = open_cases()

# The golden modules whose theorems walk loops of their translation (Proofs/<Family>/Proofs.lean):
# by the target of the public translation, its translated module and namespace, the directory of
# its case targets, and the Zig versions whose golden case has a translation and case theorems of
# its own (Proofs/<Family>/ProofsCases.lean, scripts/gen-integrity.py VERBATIM_INSTANCES). A case
# target holds the invariants of `Proofs/<Family>/Gen/V<v>/H_<host>/Gen.lean` (namespace
# `<Family>.Gen.V<v>.H_<host>`) at `<directory>/V<v>/H_<host>.lean`.
GOLDEN = {
    'Proofs/Basic/Inv.lean': ('Proofs.Basic.Gen', 'Basic', 'Proofs/Basic/Inv', []),
    'Proofs/Errors/Inv.lean': ('Proofs.Errors.Gen', 'Errors', 'Proofs/Errors/Inv', []),
    'Proofs/Floats/Inv.lean': ('Proofs.Floats.Gen', 'Floats', 'Proofs/Floats/Inv', []),
    'Proofs/Iogroup/CounterInv.lean': ('Proofs.Iogroup.Gen', 'Iogroup', 'Proofs/Iogroup/CounterInv', []),
    'Proofs/Options/Inv.lean': ('Proofs.Options.Gen', 'Options', 'Proofs/Options/Inv', []),
    'Proofs/Slices/Inv.lean': ('Proofs.Slices.Gen', 'Slices', 'Proofs/Slices/Inv', ['0.15.2']),
    'Proofs/Variants/Inv.lean': ('Proofs.Variants.Gen', 'Variants', 'Proofs/Variants/Inv', ['0.14.1']),
}


def golden_targets():
    """The target of each module of `GOLDEN` and of each of its cases."""
    host = 'H_' + 'linux'.encode('ascii').hex()
    targets = []
    for path, (module, namespace, directory, versions) in GOLDEN.items():
        targets.append((path, '.', module, namespace))
        for version in versions:
            case = f"V{version.replace('.', '_')}.{host}"
            targets.append((f"{directory}/{case.replace('.', '/')}.lean", '.',
                            f"{module}.{case}.Gen", f"{namespace}.Gen.{case}"))
    return targets


# Every generated file: (Inv.lean, fixture root, translated module, its namespace)
TARGETS = FIRST + [target for _, _, target in variants()] + OPEN_TARGETS + golden_targets()
CONTRACTS = {**FIRST_CONTRACTS, **OPEN_CONTRACTS,
             **{target[0]: FIRST_CONTRACTS[path] for _, path, target in variants() if path in FIRST_CONTRACTS}}


JOINS = {**FIRST_JOINS, **{target[0]: FIRST_JOINS[path] for _, path, target in variants() if path in FIRST_JOINS}}


def module_path(module):
    """The path of `module` below its root."""
    return f"{module.replace('.', '/')}.lean"


def source(root, module):
    """The source of the translated `module` of the fixture at `root`: the generator's input
    (`--source`), which `scripts/gen-integrity.py invgen` checks the record against."""
    return (Path(root) / module_path(module)).as_posix()


def spec_root(root, spec):
    """The root of the specification module `spec` (`--spec`) of a target of the fixture at `root`:
    the fixture's (for a variant that of the first translation, which has the one hand-written
    file) if it has the module, else the repository's Lake package."""
    first = next((base for base, (directory, names) in VARIANTS.items()
                  if root in [f'{directory}/{name}' for name in names]), root)
    return first if (ROOT / source(first, spec)).is_file() else '.'


def spec_source(root, spec):
    """The source of the specification module `spec` of a target of the fixture at `root`."""
    return source(spec_root(root, spec), spec)


@functools.cache
def integrity():
    """The globals of scripts/gen-integrity.py (run once): its translation cases (`FIXTURES`,
    `Case`, `Translator`), its record prefix and its cached sibling loader."""
    return runpy.run_path(str(Path(__file__).with_name('gen-integrity.py')))


def sidecar(src, work, air=None):
    """The source-map sidecar (docs/stable-generation.md) of a fresh translation of the committed
    AIR of the translated module `src` (its case of scripts/gen-integrity.py), with the source map,
    and the translation; with `air`, of that export instead of the case's own."""
    checks = integrity()
    side = work / 'Gen.source-map.json'
    cases = [checks['Case'](path, [ROOT / air], [*args, '--source-map-json', str(side)], mode, path)
             for path, air, args, mode in checks['FIXTURES'] if path == src]
    # (a namespaced case translation, an Open or a golden case: its rule of scripts/gen-integrity.py
    # `namespaced_cases`)
    goldens = list(checks['golden_cases']())
    cases += [dataclasses.replace(case, args=[*case.args, '--source-map-json', str(side)])
              for case in checks['namespaced_cases'](goldens) if case.path == src]
    if not cases:
        # (a public golden module, which the translations of several Zig versions may share: the
        # newest version's, `golden_cases`' first)
        cases = [dataclasses.replace(case, args=[*case.args, '--source-map-json', str(side)])
                 for case in goldens if case.path == src][:1]
    if len(cases) != 1:
        sys.exit(f'{src}: {len(cases)} translation cases in scripts/gen-integrity.py, not one')
    case = dataclasses.replace(cases[0], dirs=[Path(air).resolve()]) if air else cases[0]
    translator = os.environ.get('AIR2LEAN_TRANSLATOR', str(ROOT / '.lake/build/bin/air2lean'))
    if not os.access(translator, os.X_OK):
        sys.exit('build the translator first: lake build air2lean')
    try:
        text = checks['Translator'](translator, work).output(0, case)
    except ValueError as error:
        sys.exit(f'{src}: {error}')
    return checks['sibling']('semantic-fingerprints.py')['load_sidecar'](side), text


def item_type(types, ty):
    """The item type of the slice or of the optional single-item pointer `ty` (`types`: the function's type
    table), for `pointees`: its index (`id`), name, size and alignment, the pointer's alignment
    (`ptrAlign`), whether `ty` is the slice, and the offset of each field of the item that is an optional
    pointer to such an item (`links`; the fields of a union are at 0). None for another type and for an item
    without a layout."""
    def pointee(t):
        """The pointer behind `?*T`."""
        p = types[t['child']] if t.get('k') == 'optional' else {}
        return p if p.get('k') == 'ptr' and p.get('size') == 'one' else None
    t = types[ty]
    is_slice = t.get('k') == 'ptr' and t.get('size') == 'slice'
    ptr = t if is_slice else pointee(t)
    if ptr is None or 'abi_size' not in types[ptr['child']]:
        return None
    item = types[ptr['child']]
    offsets = [(0 if item['k'] == 'union' else f.get('offset'), pointee(types[f['ty']]))
               for f in item.get('fields', []) if item['k'] in ('struct', 'union') and item.get('layout') != 'packed']
    return {'id': ptr['child'], 'name': item.get('name', item['k']), 'size': item['abi_size'],
            'align': item['abi_align'], 'ptrAlign': ptr['ptr_align'], 'slice': is_slice,
            'links': [off for off, link in offsets if link and off is not None and link['child'] == ptr['child']]}


def pointees(doc):
    """What the compiler says of the program's names and types, from the sidecar `doc` (the canonical AIR
    of its functions), for `air2lean-invgen --headers` (Air2Lean/InvGen.lean `Pointees`): each function's
    definition, its name in the source and its parameters that are single-item pointers to structs, with
    the pointer's alignment, the struct's name, its fields in declaration order (the generator reads a
    loop parameter that is one as a header, `headerOf`) and by offset the item type of each field that is a
    slice or an optional pointer (`item_type`); and the field names of each struct."""
    functions, structs = [], set()
    for record in doc['functions']:
        canonical = record['canonical']
        types = canonical['types']
        structs.update(tuple(f['name'] for f in t['fields']) for t in types if t.get('k') == 'struct')
        params = []
        for j, ty in enumerate(canonical['params']):
            t = types[ty]
            if t.get('k') == 'ptr' and t.get('size') == 'one' and types[t['child']].get('k') == 'struct':
                struct = types[t['child']]
                params.append({'param': j, 'align': t['ptr_align'], 'struct': struct['name'],
                               'fields': [[f['offset'], f['name']] for f in struct['fields']],
                               'items': [[f['offset'], item] for f in struct['fields']
                                         for item in [item_type(types, f['ty'])] if item]})
        functions.append({'definition': record['definition'], 'source': record['source'], 'pointees': params})
    return {'functions': sorted(functions, key=lambda f: f['definition']), 'structs': sorted(map(list, structs))}


def fingerprints(doc):
    """`[definition, fingerprint]` of each function of the sidecar `doc` (`sidecar`): its semantic
    fingerprint (docs/stable-generation.md), without the translator's and the
    runtime's revisions. Those two change every fingerprint, at every translator or runtime change,
    while only a change of what they emit or of the library's pruning changes an `Inv.lean`: the
    input hash of the record and `check` cover them. So a fingerprint changes when the function's
    translated AIR, a callee's, the target profile or the translation options change."""
    semantic = integrity()['sibling']('semantic-fingerprints.py')
    unversioned = dict(doc, translator=dict(doc['translator'], revision=''),
                       runtime=dict(doc['runtime'], revision=''))
    return sorted([e['definition'], e['fingerprint']] for e in semantic['fingerprints'](unversioned).values())


def record_entries(text):
    """The entries of the record of the generated file `text`: its loops, allocator states and functions with joins.
    `ValueError`: it has no readable record."""
    prefix = integrity()['INVGEN_PREFIX']
    first = text.split(b'\n', 1)[0]
    if not first.startswith(prefix):
        raise ValueError('no record')
    record = json.loads(first[len(prefix):])
    if not isinstance(record, dict) or 'loops' not in record:
        raise ValueError('a record without loops')
    return record['loops'] + record.get('states', []) + record.get('joins', [])


def entry_name(entry):
    """What an entry of a record is about: a loop, an allocator state, or the statement whose function's joins have states."""
    return entry.get('loop') or entry.get('state') or entry['statement']


def previous(path):
    """The generated file that `write` replaces: the one in the checkout or, if its record cannot be
    read (a merge conflict), the last commit's; None if there is neither."""
    file = ROOT / path
    texts = [file.read_bytes()] if file.is_file() else []
    head = subprocess.run(['git', 'show', f'HEAD:{path}'], cwd=ROOT, capture_output=True)
    for text in texts + ([head.stdout] if head.returncode == 0 else []):
        try:
            record_entries(text)
            return text
        except ValueError:
            continue
    return None


def lost_loops(old, fresh):
    """The loops and states that have an invariant in the generated file `old` and a refusal in
    `fresh`, as `(name, reason)`. One that `fresh` does not name is no refusal: the program changed."""
    had = {entry_name(e) for e in record_entries(old) if 'none' not in e}
    return [(name, e['none']) for e in record_entries(fresh)
            if 'none' in e and (name := entry_name(e)) in had]


def changed_functions(committed, fresh):
    """The functions whose fingerprints differ between the records of two generated files (each
    loop's and allocator state's `function` and `fingerprint`), with their loops and states; a
    function only one record has counts as changed."""
    def loops(text):
        return [(entry_name(e), e['function'], e['fingerprint']) for e in record_entries(text)]
    try:
        old, new = loops(committed), loops(fresh)
    except (ValueError, KeyError, TypeError):
        return 'no comparable record'
    def prints(entries):
        return {f: fp for _, f, fp in entries}
    before, after = prints(old), prints(new)
    changed = sorted(f for f in before.keys() | after.keys() if before.get(f) != after.get(f))
    return ', '.join(f"{f} ({', '.join(sorted({l for l, g, _ in old + new if g == f}))})"
                     for f in changed) or 'none'


_PREPARE = threading.Lock()


def prepare(root, module, namespace, work, spec, contracts, joins=(), over=None, air=None):
    """Prepare a private overlay and command. Only one worker may build in Lake at a time.
    `over`: a directory of sources that come before the fixture root's (another program under the
    module's name). With `air`, the translation of that export is written there first."""
    # (here, not at the top: scripts/gen-integrity.py reads TARGETS and `source` without Lean)
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    import lean_overlay
    src = source(root, module)
    doc, text = ({'functions': []}, None) if module in STRUCTURES else sidecar(src, work, air)
    if air:
        (over / module_path(module)).parent.mkdir(parents=True, exist_ok=True)
        (over / module_path(module)).write_bytes(text)
    if over:  # (recorded: the program the invariants are generated from)
        src = str(over / module_path(module))
    (work / 'fingerprints.json').write_text(json.dumps([] if module in STRUCTURES else fingerprints(doc)))
    (work / 'headers.json').write_text(json.dumps(pointees(doc)))
    # The modules the generator imports, as the fixture root gives them: the root's own modules
    # and, for a variant of a program of the Lake package, the package's modules that import them
    # (the specification module of a retranslation) are compiled here; the rest is Lake's.
    roots = dict.fromkeys([root] + ([spec_root(root, spec)] if spec else []))
    overlay = lean_overlay.Overlay([*([over] if over else []), *(r for r in roots if r != '.')], work / 'olean')
    modules = [module] + ([spec] if spec else [])
    try:
        for name in modules:
            overlay.compile(name)
    except lean_overlay.Failed as error:
        sys.exit(error.output[-4000:] + str(error))
    lake = [name for name in modules if not overlay.dirty(name)]
    if lake:
        subprocess.run(['lake', 'build', '-q', *lake], cwd=ROOT, check=True)
    out = work / 'Inv.lean'
    options = []
    if spec:
        options += ['--spec', spec, spec_source(root, spec)]
        for contract in contracts:
            options += ['--contract', contract]
    for statement in joins:
        options += ['--joins', statement]
    overlay.link()
    return lean_overlay, overlay.lean_path(), [
        os.environ.get('LEAN') or 'lean', *lean_overlay.deps().native_code(LIBRARY), '--run',
        'Air2Lean/InvGenMain.lean', module, namespace, '--source', src, *options,
        '--fingerprints', str(work / 'fingerprints.json'), '--headers', str(work / 'headers.json'),
        '-o', str(out)]


def generate(target, work, over=None, air=None):
    """The file generated for `target` and the generator's messages (what got no invariant, and
    why); `over`, `air`: from another program (`prepare`)."""
    path, root, module, namespace = target
    with _PREPARE:
        overlay, lean_path, command = prepare(root, module, namespace, work, *CONTRACTS.get(path, (None, ())),
                                              JOINS.get(path, ()), over=over, air=air)
    result = overlay.in_front(lean_path, command)
    if result.returncode:
        sys.exit(result.stdout[-4000:] + f'air2lean-invgen failed for {source(root, module)}')
    return (work / 'Inv.lean').read_bytes(), result.stdout


def generate_target(target):
    with tempfile.TemporaryDirectory(prefix='air2lean-invgen.') as work:
        return target[0], generate(target, Path(work))[0]


def retranslate(target, air, out):
    """Write the translation of the export `air` of `target`'s program and the invariants
    generated from it into `out`, at their paths below the fixture root."""
    path, root = Path(target[0]), target[1]
    with tempfile.TemporaryDirectory(prefix='air2lean-invgen.') as work:
        text, _ = generate(target, Path(work), over=out.resolve(), air=air)
    inv = out / path.relative_to(root)
    inv.parent.mkdir(parents=True, exist_ok=True)
    inv.write_bytes(text)


def spec_sources(root, spec):
    """The sources that the specification module `spec` of a target of the fixture at `root` imports,
    transitively (its own among them), relative to the repository."""
    imports = integrity()['sibling']('lean-deps.py')['imports']
    roots, found, todo = (root, spec_root(root, spec), '.'), set(), [spec]
    written = {t[0] for t in TARGETS}
    while todo:
        name = todo.pop()
        # (a target that is not written yet counts too)
        path = next((p for r in roots if (ROOT / (p := source(r, name))).is_file() or p in written), None)
        if path and path not in found:
            found.add(path)
            todo += imports(ROOT / path) if (ROOT / path).is_file() else ()
    return found


def waves(targets):
    """`targets` in the order of generation: first those without contracts, then each target when the
    generated files that its specification module imports are there (a specification can be proved by
    invariants generated from another one: `EnvStd15/StdWriteSpec.lean` by `EnvStd15/PosixInv.lean`)."""
    plain = [t for t in targets if t[0] not in CONTRACTS]
    if plain:
        yield plain
    left = [t for t in targets if t[0] in CONTRACTS]
    chained = {t[0] for t in left} if len(left) > 1 else set()
    needs = {t[0]: chained & spec_sources(t[1], CONTRACTS[t[0]][0]) - {t[0]} if chained else set() for t in left}
    while left:
        waiting = {t[0] for t in left}
        ready = [t for t in left if not needs[t[0]] & waiting]
        if not ready:
            sys.exit('specifications that import each other\'s generated invariants: ' + ', '.join(sorted(waiting)))
        yield ready
        left = [t for t in left if t not in ready]


def generated(targets, workers):
    # Specifications can import generated invariants (AllocNode → Linked → OpenInv).
    # Publish every result of a wave before compiling a specification that imports it. The caller
    # alone writes files, in input order within each wave.
    with ThreadPoolExecutor(max_workers=workers) as pool:
        for wave in waves(targets):
            # Finish reads before the caller replaces any source in this wave.
            results = list(pool.map(generate_target, wave))
            yield from results


# Set in the environment of the run that `--offline` starts inside the sandbox.
OFFLINE_ENV = 'AIR2LEAN_INVGEN_OFFLINE'

# macOS: the sandbox profile of `sandbox-exec`, everything allowed but the network.
MACOS_PROFILE = '(version 1)(allow default)(deny network*)'

# The variables the run inside the `sudo` sandbox gets back by name: a sudoers policy may ignore
# `-E` and reset the environment, and without `HOME` elan looks for its toolchains in root's home.
SANDBOX_ENV = ('HOME', 'USER', 'PATH')
SANDBOX_ENV_PREFIXES = ('AIR2LEAN_', 'ELAN', 'LAKE', 'LEAN')


def sandbox_env(environ=None):
    """`NAME=value` for each variable of `environ` (default: this process's) that the run inside
    the `sudo` sandbox gets back (`SANDBOX_ENV`, `SANDBOX_ENV_PREFIXES`), and `OFFLINE_ENV=1`."""
    environ = os.environ if environ is None else environ
    kept = [name for name in sorted(environ)
            if name in SANDBOX_ENV or name.startswith(SANDBOX_ENV_PREFIXES)]
    return [*(f'{name}={environ[name]}' for name in kept if name != OFFLINE_ENV), f'{OFFLINE_ENV}=1']


def linux_prefixes():
    """The ways to start a command in a new network namespace (whose only interface is a loopback
    that is down), in order: directly as root (a container); in a user namespace, which needs no
    privilege where the kernel admits unprivileged user namespaces; and through `sudo` without a
    password, back to this user (`setpriv`) with this user's `sandbox_env`, where it does not
    (Ubuntu 24.04's AppArmor restriction, as on the CI runners)."""
    if os.geteuid() == 0:
        return [['unshare', '--net', '--']]
    return [['unshare', '--user', '--map-root-user', '--net', '--'],
            ['sudo', '-n', '-E', 'unshare', '--net', '--', 'setpriv', f'--reuid={os.getuid()}',
             f'--regid={os.getgid()}', '--init-groups', '--', 'env', *sandbox_env()]]


def starts(prefix):
    """The sandbox `prefix` starts here: it runs `true`."""
    try:
        return subprocess.run([*prefix, 'true'], capture_output=True).returncode == 0
    except FileNotFoundError:
        return False


def offline_argv(argv, platform=None, starts=starts):
    """`argv` run with the network disabled on `platform` (default: this one), or None if there is
    no sandbox for it (on Linux, none of `linux_prefixes` starts)."""
    platform = platform or sys.platform
    if platform == 'darwin':
        return ['sandbox-exec', '-p', MACOS_PROFILE, *argv]
    if platform.startswith('linux'):
        return next(([*prefix, *argv] for prefix in linux_prefixes() if starts(prefix)), None)
    return None


def network_disabled():
    """No route leaves the machine: a UDP socket cannot be connected to TEST-NET-1 (RFC 5737,
    never routed). A UDP `connect` only picks a route and sends nothing, so this probe sends no
    packet either way."""
    try:
        with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as probe:
            probe.connect(('192.0.2.1', 9))
    except OSError:
        # (a sandbox may already refuse the socket itself)
        return True
    return False


def known_target(parser, path):
    return next((t for t in TARGETS if t[0] == path), None) or parser.error(
        f'not a target of scripts/invgen.py: {path}')


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('mode', choices=['check', 'write', 'retranslate'])
    parser.add_argument('--offline', action='store_true',
                        help='run with the network disabled (fails where there is no sandbox)')
    parser.add_argument('paths', nargs='*',
                        help='Inv.lean files of TARGETS (default: all); retranslate: INV_LEAN AIR OUT_DIR')
    parser.add_argument('--allow-lost', action='append', default=[], metavar='LOOP',
                        help='write: LOOP may lose the invariant that its file has now (repeatable)')
    # (intermixed: before Python 3.12, `check --offline PATH` leaves `PATH` unparsed otherwise)
    args = parser.parse_intermixed_args(argv)
    # (where the network is off already, as in a container without one, no sandbox is needed)
    if args.offline and not os.environ.get(OFFLINE_ENV) and not network_disabled():
        inner = [sys.executable, '-B', str(Path(__file__).resolve()), args.mode, *args.paths,
                 *(option for loop in args.allow_lost for option in ('--allow-lost', loop))]
        wrapped = offline_argv(inner)
        if wrapped is None:
            sys.exit(f'--offline: no network sandbox on {sys.platform}')
        try:
            code = subprocess.run(wrapped, env=dict(os.environ, **{OFFLINE_ENV: '1'})).returncode
        except FileNotFoundError as error:
            sys.exit(f'--offline: {error}')
        sys.exit(code)
    if os.environ.get(OFFLINE_ENV) and not network_disabled():
        sys.exit('--offline: the sandbox left the network enabled')
    if args.mode == 'retranslate':
        if len(args.paths) != 3:
            parser.error('retranslate INV_LEAN AIR OUT_DIR')
        target = known_target(parser, args.paths[0])
        subprocess.run(BUILD_COMMAND, cwd=ROOT, check=True)
        return retranslate(target, *map(Path, args.paths[1:]))
    chosen = [known_target(parser, p) for p in dict.fromkeys(args.paths)]
    stale, refused = [], []
    # The generator, and the library it imports for its pruning walks (Air2Lean/InvGenMain.lean).
    subprocess.run(BUILD_COMMAND, cwd=ROOT, check=True)
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    import par
    targets = chosen or TARGETS
    # The largest generator process peaked at 5279 MiB over all targets (2026-12-26, macOS). Two of them
    # beside Lake pass a fixture unit's 11000 MiB, so one runs there at a time. The outer build guard still
    # enforces the total RSS.
    workers = par.workers(mem_mib=5600, count=len(targets)) if os.environ.get('AIR2LEAN_MEM_MIB') else 1
    print(f'invgen: {len(targets)} targets, up to {workers} generators', flush=True)
    for path, fresh in generated(targets, workers):
        committed = ROOT / path
        if committed.is_file() and committed.read_bytes() == fresh:
            continue
        if args.mode == 'check':
            changed = changed_functions(committed.read_bytes(), fresh) if committed.is_file() else 'new file'
            stale.append(f'{path} (functions changed: {changed})')
        else:
            old = previous(path)
            lost = [(loop, why) for loop, why in (lost_loops(old, fresh) if old else [])
                    if loop not in args.allow_lost]
            if lost:
                refused += [f'{path}: {loop}: {(why.splitlines() or [""])[0]}' for loop, why in lost]
                continue
            committed.parent.mkdir(parents=True, exist_ok=True)
            committed.write_bytes(fresh)
            print('wrote ' + path)
    if stale:
        sys.exit('stale generated invariants (regenerate with scripts/invgen.py write): ' + ', '.join(stale))
    if refused:
        sys.exit('these loops have a generated invariant and would lose it; their files are kept (an intended '
                 'loss: scripts/invgen.py write --allow-lost LOOP PATH):\n  ' + '\n  '.join(refused))


if __name__ == '__main__':
    main()
