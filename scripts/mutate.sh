#!/usr/bin/env bash
# Mutation testing for the differential test's panic-kind comparison (docs/generated-code.md
# §Panics). Each mutation below needs a typed semantic mismatch or eligible semantic count change; this script
# exits 0 only if every mutation was detected. Guards against a diff test that always passes.
# Each mutation runs diff.sh over its own example only, so a mismatch elsewhere cannot count as
# a detection.
# For a focused local run, scripts/mutate.sh --only LABEL keeps the same controls
# and detection criteria. CI shards always run their complete selection.
#
# (a) Zig-source mutation: `scale`'s checked `a * b` becomes wrapping `a *% b` in a temp copy of
#     examples/basic/basic.zig, re-translated to Lean. The Zig side keeps checked semantics (it
#     always builds from the real examples/basic/basic.zig — untouched here), so `scale`'s
#     overflow inputs now disagree: Zig fails, Lean's regenerated `scale` does not. Exercises the
#     plain ok-vs-fail comparison — a baseline sanity check.
# (b) Lean-runtime mutation: `Zig.add` (ZigLean/Basic.lean) throws `.panic` instead of
#     `.overflow` in its safety-checked form (`.ifSafe safe _`) for the same failing inputs.
#     Both sides still fail, but with different `Zig.Error` kinds — this exercises the kind
#     comparison in diff.sh/Emit.lean/harness.zig; the plain ok/fail check alone would miss it.
#     `ZigLean.Lemmas`'s `add_unsigned` states `add`'s result in terms of `.overflow`, so it stops
#     type-checking under this mutation (a real, expected proof failure, not a bug);
#     `ZigLean.lean` imports `ZigLean.Lemmas` unconditionally, and `Proofs/Basic/Gen.lean` imports
#     `ZigLean`, so this mutation also drops that one theorem for the duration of the rebuild.
# (c) Zig-source mutation, options: `findOr`'s `orelse xs.len` becomes `orelse 0` in a temp copy
#     of examples/options/options.zig, re-translated to Lean — same shape as (a), but for the
#     optional-result protocol (a not-found search now returns 0 instead of xs.len).
# (d) Lean-runtime mutation: `roundQuot` (ZigLean/Float/Round.lean) rounds ties away from zero
#     instead of to even. `Float.roundRat`'s domain is nonnegative, so "away from zero" is
#     "always round up": the tie branch `else if m % 2 = 0 then (m : Int) else (m : Int) + 1`
#     becomes `else (m : Int) + 1`. Every float op that rounds (`+ - * /`, `@sqrt`,
#     `@floatFromInt`, …) goes through it, so `scripts/diff.sh` must catch it via mismatches,
#     not a build failure: the one lemma that unfolds `roundQuot` (`roundQuot_le`) is written to
#     hold for both forms.
# (e) Emitter-output mutation, variants: the generated `Light.ofInt?` (Proofs/Variants/Gen.lean) also
#     accepts the unnamed value 3. `lightOf(3)` then returns `.red`, where Zig panics
#     (`invalidEnumValue`): the conversion an enum's generated defs do must match Zig's.
# (f) Lean-runtime mutation, pointers: `Zig.store` (ZigLean/Mem/Basic.lean) writes one byte too
#     few (the last byte of the value stays as it was). `swap`, `delay` and `copyJob` then leave
#     other bytes in the buffers than Zig: the diff test compares the buffers after each call.
# (g) Lean-runtime mutation, slices: `Zig.memmove` (ZigLean/Mem/Basic.lean) writes one byte too
#     few (the last byte of the destination stays as it was). `copy` and `copyWithin` then leave
#     other bytes in the buffers than Zig.
# (h) Environment mutation, lists: the translated `TestAllocator` (tests/diff/ListsEnvironment.lean)
#     starts without its `fail_at`, so that allocation succeeds. Every lists function then
#     returns a value where Zig returns `error.OutOfMemory`.
# (i) Lean-runtime mutation, asm: the x86_64 instruction model's `bswap` (`UnOp.eval`,
#     ZigLean/Isa/X86.lean) returns its operand unchanged. `Asm.bswap32` is a defined function
#     over that model (A02, premise ASM-07), so the differential test of `examples/asm/asm.zig`'s
#     real inline asm must see the wrong bytes. x86_64 only, same as `asm` itself.
# (j) Lean-runtime mutation, vectors: `Vec.reduce` (ZigLean/Vec.lean) folds only lanes
#     `1..n-1`, dropping the last lane. `maxLane`'s `@reduce(.Max)` then ignores the vector's
#     last lane, so an input whose max is in that lane disagrees with Zig.
# (k) Lean-runtime mutation, threads: `racePair` (ZigLean/Mem/Basic.lean) makes two atomic
#     accesses race, as the eager model did. `parallelCounter` and `xchgRace` then throw
#     `.illegal` -- tests/diff/threads/unspecified.txt's pinned counts change.
# (l) Lean-runtime mutation, threads: `raceAt` (ZigLean/Mem/Basic.lean) never reports a race
#     (every access is recorded race-free). `race` then returns a
#     value instead of throwing `.illegal` -- tests/diff/threads/unspecified.txt's pinned count
#     drops to 0.
# (m) Emitter-output mutation, layout: the generated `Zig.Packed Flags 8` instance
#     (Proofs/Layout/Gen.lean) reads `ready` from bit 1 and `err` from bit 0 in `ofBits` (two
#     fields swapped). `byteToFlags`, `isOk` and the `@bitCast` round trip in `setMode` then
#     differ from Zig.
# (n) Lean-runtime mutation, layout: `Mem.accessW` (ZigLean/Mem/Basic.lean) does not check for a
#     `const` global. `writeTable` then writes to the read-only `table` and returns a value
#     instead of throwing `.illegal`: tests/diff/layout/unspecified.txt's pinned count for it
#     (3) drops to 0.
# (o) Lean-runtime mutation, layout: `byteBits` (ZigLean/Mem/Enc.lean) rejects every `Byte.part`
#     byte. `nibArg` and `setNib` then throw `.unspecified` for their `u4` fields instead of
#     returning a value: tests/diff/layout/unspecified.txt expects 0 for them.
# (p) Lean-runtime mutation, layout: `byteBits` (ZigLean/Mem/Enc.lean) accepts a set bit above an
#     `N`-bit integer in its last byte (the old truncation). `numInt` then reads the tag byte 2
#     of its 1-bit hidden tag as tag 0: tests/diff/layout/unspecified.txt's pinned count for it
#     (30) drops to 0.
# (q) Lean-runtime mutation, vectors: `Zig.mod` (ZigLean/Basic.lean) throws `.panic` for a
#     negative divisor (the old model; Sema checks only `b ≠ 0`). `sMod` and `vMod` then
#     fail where Zig returns the floored modulo.
# (r) Emitter-output mutation, slices: the generated constant `"xyz".*` in `sentinelArr`
#     (Proofs/Slices/Gen.lean) has no sentinel item (`Vector (BitVec 8) 3`), as when the emitter
#     drops the sentinel of a `[N:s]T` value. `sentinelArr(3)` then panics where Zig returns.
# (s) Emitter-output mutation, lists: `mem.absorbSentinel` of a `[:0]u8` (Proofs/Lists/Gen.lean)
#     returns `len` items, not `len + 1`: the free in `dupeZLen` then misses the sentinel byte, and
#     the translated `TestAllocator` panics (no live allocation has that length).
# (t) Emitter-output mutation, layout: the generated `Zig.Packed Mode 2` instance
#     (Proofs/Layout/Gen.lean) calls every value `valid`, as when the emitter drops the check of
#     an enum field of a packed struct. `ctlSum` and `ctlMode` then read mode 3 as `off`.
# (u) Lean-runtime mutation, layout: the `Enc (Vec Bool n)` instance (ZigLean/Vec.lean) encodes the
#     lanes in reverse order (lane `i` in bit `n - 1 - i`). `maskStore` then writes the wrong byte
#     and counts wrong lanes. This mutation also drops `Vec.boolEncOf_little`, as (b) drops its theorem.
# (v) Lean-runtime mutation, threads: `cmpxchgAs` (ZigLean/Mem/Thread.lean) compares with the
#     new value, not the expected one. In `claimOnce` no thread wins the claim.
# (w) Lean-runtime mutation, atomics: `acquireClock` (ZigLean/Mem/Thread.lean) adopts no clock:
#     an acquire read gives no happens-before edge. Detected by the proof build: in
#     `mp_sees_data` (Proofs/Atomics/Proofs.lean) the data read after the flag is then a race.
# (x) Lean-runtime mutation, atomics: `writeSlots` offers only the end: a relaxed write never
#     goes before a newer message. Detected by the proof build: `twoPlusTwoW_weak` needs it.
#     A weak-memory result is rare on real hardware, so the diff test seldom sees one; the
#     proofs show each one under a fixed schedule.
# (y) Lean-runtime mutation, sync: a futex `wait` (ZigLean/Mem/Thread.lean) never blocks.
#     Detected by the proof build: `wait_alone_deadlock` (Proofs/Sync/Proofs.lean).
# (z) Lean-runtime mutation, sync: the scheduler's deadlock check is off (no result instead of
#     `.deadlock`). Detected by the proof build: `wait_alone_deadlock`.
# (aa) Lean-runtime mutation, threads: an RMW (ZigLean/Mem/Thread.lean's `readOpts`) can read any
#     message, also one with an RMW after it: a lost update. Detected by the proof build:
#     `readOpts_chain` (ZigLean/Conc/Lemmas.lean), which `parallelCounter_spec`
#     (Proofs/Threads/Counter.lean) needs. The diff test does not see it: the newest message is
#     still option 0.
# (ab) Lean-runtime mutation, threads: a spawned thread (`Thread.fork`) gets an empty clock: it
#     no longer happens after its spawner's writes. Detected by the proof build:
#     `parallelCounter_safe` (Proofs/Threads/Counter.lean; a kid's read of its context would race).
#     The diff test does not see it: a schedule with a race matches any Zig result.
# (ac) Lean-runtime mutation, sync: a futex wake (ZigLean/Mem/Thread.lean's `futexWake`) wakes no
#     thread. Detected by the proof build: `LockWord.WInv.wake` (ZigLean/Sep/Sync/LockWord.lean),
#     which `mutexCounter_safe` (Proofs/Sync/Mutex.lean, through `Sync.ioMutex`'s `unlock`) needs:
#     a waiter stays in the queue, a deadlock.
# (ad) Lean-runtime mutation, atomics: a `cmpxchg` (ZigLean/Mem/Thread.lean's `casPrep`) can
#     succeed on a message with an RMW after it: two pushes read the same head, one is lost.
#     Detected by the proof build: `casOpts_pos` (ZigLean/Conc/Lemmas.lean), which
#     `stackPush_spec` (Proofs/Atomics/Stack.lean) needs. The diff test does not see it: the
#     newest message is still option 0.
# (ae) Lean-runtime mutation, iogroup: `Io.Group.await` (ZigLean/Mem/Basic.lean's `groupTasks`)
#     forgets the last task, so it is not joined. Detected by the proof build:
#     `groupCounter_safe` (Proofs/Iogroup/Counter.lean) needs every task joined before `main`
#     reads the counter. The diff test sees the race too, but since C05's spurious futex returns
#     its schedule search for a matching witness ends at the search cap, which is budget
#     evidence, not a semantic detection.
# (af) Lean-runtime mutation, threads: `Thread.join` (ZigLean/Mem/Thread.lean) does not merge the
#     joined thread's clock, so the joiner does not happen after that thread's writes. Detected by
#     the proof build: `join_eq` (ZigLean/Conc/Lemmas.lean) fails first; `FOwned.join`
#     (ZigLean/Sep/Thread/ThreadOwned.lean), which `disjoint_safe` (Proofs/Threads/Disjoint.lean) needs, uses the
#     merged clock too (`main`'s read of a flag would race with its kid's write).
# (ag) Lean-runtime mutation, floats: `Float.Allowed` (ZigLean/Float/Allowed.lean) admits only the
#     model's own NaN where the model returns a NaN, so a proof stated with it would cover no
#     other target. Detected by the proof build: `nan_varies` (Proofs/Floats/AllowedNeg.lean)
#     evaluates the relation on another NaN; the library's `Float.Allowed.of_isNaN` fails too.
# (ah) Lean-runtime mutation, floats: `Float.MinAllowed`/`MaxAllowed` admit only `+0` for
#     `@min`/`@max` of `+0` and `−0` (group D). Detected by the proof build: `min_zero_varies`
#     (Proofs/Floats/AllowedNeg.lean).
#
# Translator mutations (ai)-(aq): one change of the translator's own sources (Air2Lean/), made in
# a check tree (scripts/check-tree.py; the checkout is never edited). The tree's mutated
# translator translates the unmodified example (`check.sh --example`: AIR dump, golden AIR
# check, translation); that translation replaces the committed Proofs/<Ex>/Gen.lean in the tree,
# where scripts/diff.sh runs, as in check.sh's step 4. A mutation that leaves the example's
# translation unchanged is reported as a survivor: no regression of that example can see it.
# (ai) operand order, vectors: an integer `@divTrunc`/`@rem`/`@mod` (Emit.lean) gets its operands
#     swapped. `sDiv`, `sRem` and `sMod` then divide `b` by `a`.
# (aj) operand order, basic: a safety-checked `-` (Emit.lean) gets its operands swapped:
#     `absDiff` and `tardiness` then compute `b - a` and overflow where Zig does not.
# (ak) operand order, slices: `@memcpy` (Emit.lean) passes the source as the destination: `copy`
#     then leaves its destination as it was.
# (al) operand order, slices: a pointer `>=` (Emit.lean) is emitted as `a <= b`.
# (am) layout, pointers: every field of an `extern`/auto struct (Emit.lean's `fieldOffsetIn`) is
#     at offset 0: `swap` and `delay` then read and write the first field.
# (an) layout, layout: a tagged union's memory decoding (Emit.lean's `emitEnc`) reads the payload
#     at the tag's offset: `shapeArea`'s load of a `Shape` then disagrees with Zig.
# (ao) layout, layout: a packed struct's `ofBits` (Emit.lean) reads its fields at the offsets in
#     reverse order.
# (ap) forwarding, options: `wrap_optional` forwards no payload (`none`): `findOr`-style results
#     are null where Zig has a value.
# The profile mutations select another version's facts for the Zig version this script runs
# (CI: 0.16.0).
# (aq) profile selection: a pre-0.17 program's `@bitCast` follows 0.17.0's logical bit order
#     (Air/Dialect.lean's `bitCast`). No example has such a cast, so the check is
#     tests/roadmap/packed-casts/check.sh: its fresh translation of the retained pre-0.17 exports
#     must equal the retained one, which its models compare with native observations.
# Memory-encoding mutations of a Zig <=0.16 `bool` (`Zig.boolEncLoose`, ZigLean/Endian.lean;
# docs/architecture-audit/enc-exactness.md, premise TRU-07), killed by the kernel proof that
# tests/roadmap/enc-exactness/check.sh builds (`boolEncLoose_decode_eq_pure`, ZigLean/EndianLemmas.lean;
# the regression rows of EncExactness/Rows.lean state the same bytes):
# (ba) a `bool` load reads bit 0 of any defined byte: a byte with a bit above bit 0 set (0x02,
#     0x81, 0xff), which native `load i1` reads as no `bool`, gets a value.
# (bb) a `bool` load reads a `Byte.part` byte, as the first draft did: bit 0 of a bit-pointer
#     store over `undefined` gets a value, where native 0.14.1 ReleaseSafe reads the byte 0xaa.
# (bc) a packed union whose field has padding bits stays in a local on 0.17 (translator;
#     `Memory.paddedRawField`, BUG-4 of the same document): the `u24` read of a stored `i24` -1 gets
#     a value, where 0.17.1's LLVM reads poison (0xffffffff on x86_64 Debug). Killed by the retained
#     0.17.1 translation of union_padding.zig.
#
# Usage: mutate.sh
# Env:
#   AIR2LEAN_ZIG_AIR      Patched zig for translation (same as check.sh), needed for (a)/(c).
#   AIR2LEAN_ZIG_VERSION  Zig version: selects the default patched zig. Default: zig.default of compatibility.json (same as check.sh).
#   AIR2LEAN_EXAMPLES     Space-separated example dirs. A mutation runs only if its example
#                         (basic for (a)/(b), options for (c), floatops for (d), variants for (e),
#                         pointers (f), slices (g), lists (h)/(at), asm (i), vectors (j),
#                         threads (k)/(l), layout (m)/(n)/(o)/(p), vectors (q), slices (r), lists (s), layout (t)/(u), threads (v), atomics (w)/(x), sync (y)/(z), threads (aa)/(ab), floats (ag)/(ah),
#                         vectors (ai), basic (aj)/(ar), slices (ak)/(al), pointers (am),
#                         layout (an)/(ao)/(aq)/(as)/(au)/(av)/(aw)/(ba)/(bb)/(bc), options (ap))
#                         is in the list.
#                         Default: every dir in examples/.
#   AIR2LEAN_MUTATION_SHARD   Run only the mutations of line N (from 1) of
#                         scripts/mutation-shards.txt (CI runs one job per line). Default: all.
#   AIR2LEAN_MUTATION_KILL_LOG  Append "<label> killed|survived diff|proof <example|module>" per mutation run
#                         (what killed it); `scripts/mutation-map.py kills record|verify` uses it.
#   AIR2LEAN_MUTATION_SHARDS  The number of shard jobs. If set, the file must have that many lines.
#                         Each run checks that the lines name every mutation exactly once, so a
#                         new mutation that is in no line fails.
set -euo pipefail

repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
cd "$repo_root"

# One mutation run per checkout: it changes sources in place, so a second run at the same time would
# build and judge this one's mutants. It waits (AIR2LEAN_LOCK_WAIT seconds, else without limit); the
# kernel drops the lock when the holder ends, however it ends.
if [ "${AIR2LEAN_MUTATE_LOCKED:-}" != "$repo_root" ]; then
  mkdir -p .lake
  export AIR2LEAN_MUTATE_LOCKED=$repo_root
  exec python3 -c '
import fcntl, os, sys, time
lock = os.open(".lake/mutate.lock", os.O_RDWR | os.O_CREAT, 0o644)
wait, said, start = os.environ.get("AIR2LEAN_LOCK_WAIT"), False, time.monotonic()
while True:
    try:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        break
    except BlockingIOError:
        if wait and time.monotonic() - start >= int(wait):
            sys.exit("mutate.sh: another mutation run holds " + os.path.abspath(".lake/mutate.lock"))
        if not said:
            print("mutate.sh: waiting for the other mutation run in", os.getcwd(), file=sys.stderr, flush=True)
            said = True
        time.sleep(1)
os.set_inheritable(lock, True)  # held until this process and its children end
os.execvp(sys.argv[1], sys.argv[1:])' "$BASH" "$repo_root/scripts/mutate.sh" "$@"
fi
. "$repo_root/scripts/zig-default.sh"

zig_version=${AIR2LEAN_ZIG_VERSION:-$(air2lean_default_zig_version "$repo_root")}
zig_air=${AIR2LEAN_ZIG_AIR:-zig-air-$zig_version/bin/zig}
[ -x "$zig_air" ] || {
  echo "error: patched zig not found/executable at $zig_air" >&2
  echo "hint: build one with zig-patch/build.sh $zig_version (see zig-patch/README.md)" >&2
  exit 1
}

if [ -n "${AIR2LEAN_EXAMPLES:-}" ]; then
  examples=$AIR2LEAN_EXAMPLES
else
  source "$repo_root/scripts/example-selection.sh"
  examples=$(air2lean_default_examples "$repo_root" "$zig_version" "$(uname -m)")
fi
example_count=0
for ex in $examples; do
  case "$ex" in *[!a-zA-Z0-9_-]* | "")
    echo "error: invalid example name: $ex" >&2; exit 1 ;;
  esac
  [ -f "examples/$ex/$ex.zig" ] || { echo "error: unknown example: $ex" >&2; exit 1; }
  example_count=$((example_count + 1))
done
[ "$example_count" -gt 0 ] || { echo "error: no examples selected" >&2; exit 1; }
has_example() {
  local needle=$1 e
  for e in $examples; do
    [ "$e" = "$needle" ] && return 0
  done
  return 1
}

# The shards (scripts/mutation-shards.txt): every mutation of this script in exactly one line.
shards_file="scripts/mutation-shards.txt"
all_labels=$(sed -n 's/^echo "== mutation (\([a-z]*\)).*/\1/p' scripts/mutate.sh | sort)
shard_labels=$(tr ' ' '\n' < "$shards_file" | sed '/^$/d' | sort)
if [ "$all_labels" != "$shard_labels" ]; then
  echo "error: $shards_file must name every mutation exactly once" >&2
  diff <(echo "$all_labels") <(echo "$shard_labels") >&2 || true
  exit 1
fi
if [ -n "${AIR2LEAN_MUTATION_SHARDS:-}" ] && [ "$(sed '/^$/d' "$shards_file" | wc -l)" -ne "$AIR2LEAN_MUTATION_SHARDS" ]; then
  echo "error: $shards_file has not $AIR2LEAN_MUTATION_SHARDS lines (one per CI shard job)" >&2
  exit 1
fi
selected=""
if [ "$#" -ne 0 ]; then
  if [ "$#" -ne 2 ] || [ "$1" != --only ] || ! grep -Fxq -- "$2" <<< "$all_labels" ||
      [[ "$2" == *$'\n'* ]] || [ -n "${AIR2LEAN_MUTATION_SHARD:-}${AIR2LEAN_MUTATION_SHARDS:-}" ]; then
    echo "usage: scripts/mutate.sh [--only LABEL] (without shard settings)" >&2
    exit 2
  fi
  selected=$2
fi
if [ -n "${AIR2LEAN_MUTATION_SHARD:-}" ]; then
  selected=$(sed '/^$/d' "$shards_file" | sed -n "${AIR2LEAN_MUTATION_SHARD}p")
  [ -n "$selected" ] || { echo "error: $shards_file has no line $AIR2LEAN_MUTATION_SHARD" >&2; exit 1; }
fi
want_mutation() {
  local l
  [ -z "$selected" ] && return 0
  for l in $selected; do [ "$l" = "$1" ] && return 0; done
  return 1
}

# Mutations of a rule that only some Zig versions' AIR reaches (`label:version,...`): on every
# other version the mutated translator emits the same code (an equivalent mutant), so the
# mutation is not run there. (aw): 0.16.0+ keep a packed field behind a bit-pointer base a
# bit-pointer, whose byte offset is 0 (Emit.lean `.structFieldPtr`).
version_mutations="aw:0.14.1,0.15.2"
on_version() {
  local entry
  for entry in $version_mutations; do
    [ "${entry%%:*}" = "$1" ] || continue
    case ",${entry#*:}," in *",$zig_version,"*) return 0 ;; *) return 1 ;; esac
  done
  return 0
}

# A mismatch is evidence only if the unmutated example passes first. Run each selected
# differential example once; proof-only labels have their own baseline below.
# select_example <var> <ex> <label>...: append <ex> to $<var> if it is selected and one of the
# labels is in this run.
select_example() {
  local var=$1 ex=$2 label
  shift 2
  has_example "$ex" || return 0
  for label in "$@"; do
    if want_mutation "$label" && on_version "$label"; then
      printf -v "$var" '%s %s' "${!var}" "$ex"
      return 0
    fi
  done
}
diff_baselines=
diff_baseline_for() { select_example diff_baselines "$@"; }
diff_baseline_for basic a b aj ar
diff_baseline_for options c ap
diff_baseline_for floatops d
diff_baseline_for variants e
diff_baseline_for pointers f am
diff_baseline_for slices g r ak al
diff_baseline_for lists h s at
diff_baseline_for asm i
diff_baseline_for vectors j q ai
diff_baseline_for threads k l v
diff_baseline_for layout m n o p t u an ao au av aw
diff_baseline_for iogroup ae

# A translator mutation is compared with the committed translation: the unmutated translator
# must reproduce it (check.sh --example writes a replacement only for a differing translation).
translator_baselines=
translator_baseline_for() { select_example translator_baselines "$@"; }
translator_baseline_for vectors ai
translator_baseline_for basic aj ar
translator_baseline_for lists at
translator_baseline_for slices ak al
translator_baseline_for pointers am
translator_baseline_for layout an ao au av aw
translator_baseline_for options ap
# Every run, mutated or not, is on this host's translations for this Zig version. One that is
# another file than the public Proofs/<Ex>/Gen.lean (scripts/check-tree.py host-goldens) takes that
# module's place until the script ends, as a mutated source does. The mutation trees copy it, except
# for a fixture check (tree_mutation).
models_backup=$(mktemp -d "${TMPDIR:-/tmp}/air2lean-mutate-models.XXXXXX")
restore_models() {
  cp -R "$models_backup/." "$repo_root/"
  rm -rf "$models_backup"
}
trap restore_models EXIT
# Default signal termination does not run the EXIT trap. Exit explicitly so an
# interrupted mutation restores sources just like a failed build does.
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'echo "error: mutation interrupted by TERM" >&2; exit 143' TERM
host_goldens=$(python3 scripts/check-tree.py host-goldens "$zig_version")
while IFS='=' read -r module golden; do
  [ -n "$module" ] || continue
  mkdir -p "$models_backup/$(dirname -- "$module")"
  cp "$module" "$models_backup/$module"
  cp "$golden" "$module"
done <<<"$host_goldens"
if [ -n "$diff_baselines" ]; then
  # Batch the examples so their shared libm archive and Lean executable build once.
  echo "== unmutated differential baseline:$diff_baselines ==" >&2
  AIR2LEAN_EXAMPLES="$diff_baselines" bash scripts/diff.sh || {
    echo "error: unmutated differential baseline failed:$diff_baselines" >&2
    exit 1
  }
fi
zig_air_abs=$(cd -- "$(dirname -- "$zig_air")" && pwd)/$(basename -- "$zig_air")
# check_example <dir> <ex> <reports> <result>: check.sh's steps 1-2 for <ex> in <dir> (the
# checkout or the mutation tree), its translation in <reports>/<ex>.Gen.lean.
check_example() {
  (cd -- "$1" && AIR2LEAN_ZIG_VERSION=$zig_version AIR2LEAN_ZIG_AIR=$zig_air_abs \
    AIR2LEAN_CHECK_REPORT_DIR=$3 bash scripts/check.sh --example "$2" "$4")
}
for ex in $translator_baselines; do
  echo "== unmutated translation baseline: $ex ==" >&2
  baseline_reports=$(mktemp -d "${TMPDIR:-/tmp}/air2lean-mutate-reports.XXXXXX")
  check_example "$repo_root" "$ex" "$baseline_reports" "$baseline_reports/result" || {
    echo "error: unmutated translation of $ex failed" >&2
    rm -rf "$baseline_reports"
    exit 1
  }
  if [ -s "$baseline_reports/result" ]; then
    echo "error: the committed translation of $ex is not this translator's output (run scripts/regen.sh)" >&2
    rm -rf "$baseline_reports"
    exit 1
  fi
  rm -rf "$baseline_reports"
done

# A mutant proof failure is evidence only after the same unmutated target builds.
# Check the toolchain before editing any source, and build just this selection's proofs.
command -v lake >/dev/null 2>&1 || { echo "error: lake not found" >&2; exit 1; }
lake env lean --version >/dev/null
proof_baselines=()
baseline_for() {
  local ex=$1 mod=$2 label
  shift 2
  if has_example "$ex"; then
    for label in "$@"; do
      if want_mutation "$label"; then
        proof_baselines+=("$mod")
        break
      fi
    done
  fi
}
baseline_for atomics Proofs.Atomics.Proofs w x
baseline_for sync Proofs.Sync.Proofs y z
baseline_for threads Proofs.Threads.Counter aa ab
baseline_for sync Proofs.Sync.Mutex ac
baseline_for atomics Proofs.Atomics.Stack ad
baseline_for threads Proofs.Threads.Disjoint af
baseline_for floats Proofs.Floats.AllowedNeg ag ah
if [ "${#proof_baselines[@]}" -gt 0 ]; then
  echo "== building unmutated proof baseline ==" >&2
  lake build "${proof_baselines[@]}"
fi

gen_file="Proofs/Basic/Gen.lean"
options_gen="Proofs/Options/Gen.lean"
variants_gen="Proofs/Variants/Gen.lean"
layout_gen="Proofs/Layout/Gen.lean"
slices_gen="Proofs/Slices/Gen.lean"
basic_lean="ZigLean/Basic.lean"
lemmas_lean="ZigLean/Lemmas.lean"
round_lean="ZigLean/Float/Round.lean"
mem_lean="ZigLean/Mem/Basic.lean"
enc_lean="ZigLean/Mem/Enc.lean"
lists_gen="Proofs/Lists/Gen.lean"
lists_environment="tests/diff/ListsEnvironment.lean"
asm_zig="ZigLean/Isa/X86.lean"
vec_lean="ZigLean/Vec.lean"
endian_lean="ZigLean/Endian.lean"
thread_lean="ZigLean/Mem/Thread.lean"
sched_lean="ZigLean/Conc/Sched.lean"
allowed_lean="ZigLean/Float/Allowed.lean"
gen_backup=$(mktemp "${TMPDIR:-/tmp}/air2lean-mutate-gen.XXXXXX")
options_backup=$(mktemp "${TMPDIR:-/tmp}/air2lean-mutate-options-gen.XXXXXX")
variants_backup=$(mktemp "${TMPDIR:-/tmp}/air2lean-mutate-variants-gen.XXXXXX")
layout_backup=$(mktemp "${TMPDIR:-/tmp}/air2lean-mutate-layout-gen.XXXXXX")
slices_backup=$(mktemp "${TMPDIR:-/tmp}/air2lean-mutate-slices-gen.XXXXXX")
basic_backup=$(mktemp "${TMPDIR:-/tmp}/air2lean-mutate-basic.XXXXXX")
lemmas_backup=$(mktemp "${TMPDIR:-/tmp}/air2lean-mutate-lemmas.XXXXXX")
round_backup=$(mktemp "${TMPDIR:-/tmp}/air2lean-mutate-round.XXXXXX")
mem_backup=$(mktemp "${TMPDIR:-/tmp}/air2lean-mutate-mem.XXXXXX")
enc_backup=$(mktemp "${TMPDIR:-/tmp}/air2lean-mutate-enc.XXXXXX")
lists_backup=$(mktemp "${TMPDIR:-/tmp}/air2lean-mutate-lists-gen.XXXXXX")
lists_environment_backup=$(mktemp "${TMPDIR:-/tmp}/air2lean-mutate-lists-environment.XXXXXX")
asm_backup=$(mktemp "${TMPDIR:-/tmp}/air2lean-mutate-asm.XXXXXX")
vec_backup=$(mktemp "${TMPDIR:-/tmp}/air2lean-mutate-vec.XXXXXX")
endian_backup=$(mktemp "${TMPDIR:-/tmp}/air2lean-mutate-endian.XXXXXX")
thread_backup=$(mktemp "${TMPDIR:-/tmp}/air2lean-mutate-thread.XXXXXX")
sched_backup=$(mktemp "${TMPDIR:-/tmp}/air2lean-mutate-sched.XXXXXX")
allowed_backup=$(mktemp "${TMPDIR:-/tmp}/air2lean-mutate-allowed.XXXXXX")
cp "$gen_file" "$gen_backup"
cp "$options_gen" "$options_backup"
cp "$variants_gen" "$variants_backup"
cp "$layout_gen" "$layout_backup"
cp "$slices_gen" "$slices_backup"
cp "$basic_lean" "$basic_backup"
cp "$lemmas_lean" "$lemmas_backup"
cp "$round_lean" "$round_backup"
cp "$mem_lean" "$mem_backup"
cp "$enc_lean" "$enc_backup"
cp "$lists_gen" "$lists_backup"
cp "$lists_environment" "$lists_environment_backup"
cp "$asm_zig" "$asm_backup"
cp "$vec_lean" "$vec_backup"
cp "$endian_lean" "$endian_backup"
cp "$thread_lean" "$thread_backup"
cp "$sched_lean" "$sched_backup"
cp "$allowed_lean" "$allowed_backup"

mutate_tmp=""
air_dir=""
mutation_outcome_tmp=""
mutation_reports=""
cleanup() {
  # Capture the exit status that triggered this trap first — cleanup's own commands would
  # otherwise overwrite it, and bash uses whatever $? is left when the script exits.
  local ec=$?
  cp "$gen_backup" "$gen_file"
  cp "$options_backup" "$options_gen"
  cp "$variants_backup" "$variants_gen"
  cp "$layout_backup" "$layout_gen"
  cp "$slices_backup" "$slices_gen"
  cp "$basic_backup" "$basic_lean"
  cp "$lemmas_backup" "$lemmas_lean"
  cp "$round_backup" "$round_lean"
  cp "$mem_backup" "$mem_lean"
  cp "$enc_backup" "$enc_lean"
  cp "$lists_backup" "$lists_gen"
  cp "$lists_environment_backup" "$lists_environment"
  cp "$asm_backup" "$asm_zig"
  cp "$vec_backup" "$vec_lean"
  cp "$endian_backup" "$endian_lean"
  cp "$thread_backup" "$thread_lean"
  cp "$sched_backup" "$sched_lean"
  cp "$allowed_backup" "$allowed_lean"
  rm -f "$gen_backup" "$options_backup" "$variants_backup" "$layout_backup" "$slices_backup" "$basic_backup" "$lemmas_backup" "$round_backup" \
    "$mem_backup" "$enc_backup" "$lists_backup" "$lists_environment_backup" "$asm_backup" "$vec_backup" "$endian_backup" "$thread_backup" "$sched_backup" "$allowed_backup"
  [ -n "$mutate_tmp" ] && rm -rf "$mutate_tmp"
  [ -n "$air_dir" ] && rm -rf "$air_dir"
  [ -n "$mutation_outcome_tmp" ] && rm -rf "$mutation_outcome_tmp"
  [ -n "$mutation_reports" ] && rm -rf "$mutation_reports"
  restore_models  # Last: the backups above were taken with this version's models in place.
  exit "$ec"
}
trap cleanup EXIT

# translate_mutated <ex> <sed-expr> <grep-pattern>: apply <sed-expr> to a temp copy of
# examples/<ex>/<ex>.zig, check with <grep-pattern> that it changed, and translate the copy to
# Proofs/<Ex>/Gen.lean (the same steps as check.sh). The Zig harness keeps the real source.
translate_mutated() {
  local ex=$1 expr=$2 pattern=$3
  local Ex
  Ex="$(printf '%s' "${ex:0:1}" | tr '[:lower:]' '[:upper:]')${ex:1}"
  mutate_tmp=$(mktemp -d "${TMPDIR:-/tmp}/air2lean-mutate-src.XXXXXX")
  cp "examples/$ex/$ex.zig" "$mutate_tmp/$ex.zig"
  sed -i.bak "$expr" "$mutate_tmp/$ex.zig"
  grep -q "$pattern" "$mutate_tmp/$ex.zig" || {
    echo "error: sed '$expr' did not change examples/$ex/$ex.zig" >&2
    exit 1
  }
  air_dir=$(mktemp -d "${TMPDIR:-/tmp}/air2lean-mutate-air.XXXXXX")
  ZIG_AIR_JSON_DIR="$air_dir" ZIG_AIR_JSON_FILTER="$ex." "$zig_air" \
    build-obj -fno-emit-bin -OReleaseSafe -fno-error-tracing "$mutate_tmp/$ex.zig"
  lake exe air2lean "$air_dir" -o "Proofs/$Ex/Gen.lean" --namespace "$Ex" --prefix "$ex."
  rm -rf "$air_dir" "$mutate_tmp"
  air_dir=""
  mutate_tmp=""
}

# The check tree of the tree mutations (ai)-(aq): recreated from the checkout by each one.
mutation_tree=$repo_root/.lake/check-tree/mutate-$zig_version
# mutated_copy <label> <src> <sed-expr> <new-text> <dst>: write <src> with <sed-expr> applied to
# <dst>. Aborts as a setup failure unless the edit changed exactly one line, which now contains
# <new-text>.
mutated_copy() {
  local label=$1 src=$2 expr=$3 new=$4 dst=$5
  sed "$expr" "$src" >"$dst.tmp"
  if [ "$(diff "$src" "$dst.tmp" | grep -c '^<')" != 1 ] || ! grep -qF -- "$new" "$dst.tmp"; then
    echo "error: $label: sed '$expr' did not change exactly one line of $src" >&2
    exit 1
  fi
  mv "$dst.tmp" "$dst"
}

# tree_mutated <label> <file> <sed-expr> <new-text>: make the mutation tree a copy of the
# checkout with <sed-expr> applied to <file> (mutated_copy).
tree_mutated() {
  local label=$1 file=$2 copy
  mutate_tmp=$(mktemp -d "${TMPDIR:-/tmp}/air2lean-mutate-src.XXXXXX")
  copy="$mutate_tmp/$(basename -- "$file")"
  mutated_copy "$label" "$file" "$3" "$4" "$copy"
  python3 scripts/check-tree.py create "$mutation_tree" --replace "$file=$copy" >&2
  rm -rf "$mutate_tmp"
  mutate_tmp=""
}

# check_report <label> <script> <pattern>: the fixture check <script> (a CI step) runs in the
# mutation tree with the tree's (mutated) translator. Killed only when it fails and its output
# has <pattern>, the failure of the comparison that states the mutated property; a pass is a
# survivor; any other failure aborts as a setup failure.
check_report() {
  local label=$1 script=$2 pattern=$3 out status=0
  mutations_run=$((mutations_run + 1))
  out=$(mktemp "${TMPDIR:-/tmp}/air2lean-mutate-check.XXXXXX")
  (cd -- "$mutation_tree" && lake build -q air2lean &&
    case "$script" in
      *.py) python3 -B "$script" "$mutation_tree/.lake/build/bin/air2lean" ;;
      *) AIR2LEAN_TRANSLATOR="$mutation_tree/.lake/build/bin/air2lean" bash "$script" ;;
    esac) >"$out" 2>&1 || status=$?
  if [ "$status" -eq 0 ]; then
    echo "$label: NOT detected ($script passed)"
    detected=0
    kill_log "$label" check "$script" survived
  elif grep -qE -- "$pattern" "$out"; then
    grep -E -- "$pattern" "$out" | head -3 >&2
    echo "$label: detected ($script failed: $pattern)"
    detected=1
    kill_log "$label" check "$script" killed
  else
    echo "error: $label: $script failed for another reason (exit=$status)" >&2
    tail -30 "$out" >&2
    rm -f "$out"
    exit 1
  fi
  rm -f "$out"
}

# translator_report <label> <ex>: the mutation tree's (mutated) translator translates the
# unmodified example; with that translation in place of the tree's Proofs/<Ex>/Gen.lean, the
# differential test runs in the tree (run_and_report). An unchanged translation is a survivor.
translator_report() {
  local label=$1 ex=$2 Ex
  Ex="$(printf '%s' "${ex:0:1}" | tr '[:lower:]' '[:upper:]')${ex:1}"
  mutation_reports=$(mktemp -d "${TMPDIR:-/tmp}/air2lean-mutate-reports.XXXXXX")
  check_example "$mutation_tree" "$ex" "$mutation_reports" "$mutation_reports/result" || {
    echo "error: $label: the mutated translator failed on $ex (setup broke, not a detection)" >&2
    exit 1
  }
  if [ -s "$mutation_reports/result" ]; then
    cp "$mutation_reports/$ex.Gen.lean" "$mutation_tree/Proofs/$Ex/Gen.lean"
    run_and_report "$label" "$ex" "$mutation_tree"
  else
    mutations_run=$((mutations_run + 1))
    echo "$label: NOT detected (the mutation does not change the translation of $ex)"
    detected=0
    kill_log "$label" diff "$ex" survived
  fi
  rm -rf "$mutation_reports"
  mutation_reports=""
}

# run_and_report <label> <ex>: runs scripts/diff.sh over <ex>, prints "<label>: detected/NOT
# detected (mismatch=N)" and sets $detected (1/0). A diff.sh crash with no TOTAL line at all (not
# even a mismatch report) is a broken test setup, not an undetected mutation, so that case
# aborts the whole script instead.
# require_mutated <label>: a mutation that changed none of the sources it may edit (a sed whose
# pattern stopped matching, an unchanged translation) would run the unmutated build and report a
# survivor that proves nothing. Abort as a setup failure instead: never "survived" or "killed".
# Sets mutated_pairs to the "<source>:<backup>" of each changed source.
require_mutated() {
  local pair
  mutated_pairs=()
  for pair in "$gen_file:$gen_backup" "$options_gen:$options_backup" "$variants_gen:$variants_backup" \
      "$layout_gen:$layout_backup" "$slices_gen:$slices_backup" "$basic_lean:$basic_backup" \
      "$lemmas_lean:$lemmas_backup" "$round_lean:$round_backup" "$mem_lean:$mem_backup" \
      "$enc_lean:$enc_backup" "$lists_gen:$lists_backup" \
      "$lists_environment:$lists_environment_backup" "$asm_zig:$asm_backup" "$vec_lean:$vec_backup" \
      "$endian_lean:$endian_backup" \
      "$thread_lean:$thread_backup" "$sched_lean:$sched_backup" "$allowed_lean:$allowed_backup"; do
    cmp -s "${pair%%:*}" "${pair#*:}" || mutated_pairs+=("$pair")
  done
  [ "${#mutated_pairs[@]}" -eq 0 ] || return 0
  echo "error: $1: the mutation changed no source file (its pattern no longer matches?)" >&2
  exit 1
}

# kill_log <label> <kind> <target> <status>: with AIR2LEAN_MUTATION_KILL_LOG set, append one
# "<letter> <status> <kind> <target>" line (kind diff|proof; target the example or module whose
# regression ran). `scripts/mutation-map.py kills record|verify` turns the log into, or checks it
# against, assurance/mutation-kills.json.
kill_log() {
  [ -n "${AIR2LEAN_MUTATION_KILL_LOG:-}" ] || return 0
  local letter=${1#mutation (}
  printf '%s %s %s %s\n' "${letter%)}" "$4" "$2" "$3" >>"$AIR2LEAN_MUTATION_KILL_LOG"
}

# proof_report <label> <module>: `lake build <module>` fails with the mutation (a detection).
proof_report() {
  local label=$1 mod=$2
  mutations_run=$((mutations_run + 1))
  require_mutated "$1"
  local out status=0
  out=$(mktemp "${TMPDIR:-/tmp}/air2lean-mutate-proof.XXXXXX")
  lake build "$mod" >"$out" 2>&1 || status=$?
  if [ "$status" -eq 0 ]; then
    echo "$label: NOT detected (lake build $mod succeeded)"
    detected=0
    kill_log "$label" proof "$mod" survived
  elif [ "$status" -eq 1 ] && grep -Eq '(^error: .*\.lean:[0-9]+:[0-9]+:|\.lean:[0-9]+:[0-9]+: error:)' "$out"; then
    cat "$out" >&2
    echo "$label: detected (lake build $mod failed)"
    detected=1
    kill_log "$label" proof "$mod" killed
  else
    echo "error: $label: proof build setup failed (exit=$status)" >&2
    cat "$out" >&2
    rm -f "$out"
    exit 1
  fi
  rm -f "$out"
}

run_and_report() {
  # <dir>: the tree the test runs in; a mutation tree was checked by tree_mutated.
  local label=$1 ex=$2 dir=${3:-$repo_root}
  mutations_run=$((mutations_run + 1))
  # A mutation of the example's generated module is declared to diff.sh, which refuses any other
  # module that is not the translation (check-tree.py check-models).
  local pair module mutant=""
  if [ "$dir" = "$repo_root" ]; then
    require_mutated "$1"
    module="Proofs/$(printf '%s' "${ex:0:1}" | tr '[:lower:]' '[:upper:]')${ex:1}/Gen.lean"
    for pair in "${mutated_pairs[@]}"; do
      [ "${pair%%:*}" != "$module" ] || mutant="$module=${pair#*:}"
    done
  fi
  local out
  out=$(mktemp "${TMPDIR:-/tmp}/air2lean-mutate-diff.XXXXXX")
  local status=0
  local report_dir
  if [ -n "${AIR2LEAN_MUTATION_REPORT_DIR:-}" ]; then
    mkdir -p "$AIR2LEAN_MUTATION_REPORT_DIR"
    report_dir=$(cd -- "$(mktemp -d "$AIR2LEAN_MUTATION_REPORT_DIR/case.XXXXXX")" && pwd)
    printf '%s: typed evidence %s\n' "$label" "$report_dir/summary.json" >&2
  else
    mutation_outcome_tmp=$(mktemp -d "${TMPDIR:-/tmp}/air2lean-mutate-outcomes.XXXXXX")
    report_dir=$mutation_outcome_tmp
  fi
  # The runtime root (`import ZigLean`) reaches no proof-only module (assurance/runtime-root.json;
  # preflight runs `lean-deps.py --runtime-root check`), so the differential build does not
  # elaborate the Mem/Conc lemmas that Lean-runtime mutants (e.g. k/n) correctly break.
  (cd -- "$dir" && AIR2LEAN_DIFF_REPORT="$report_dir/summary.json" AIR2LEAN_EXAMPLES=$ex \
    AIR2LEAN_DIFF_MUTANT=$mutant bash scripts/diff.sh) >"$out" 2>&1 || status=$?
  local total_line
  total_line=$(grep '^TOTAL:' "$out" || true)
  if [ -z "$total_line" ]; then
    echo "error: $label: diff.sh produced no TOTAL line (setup broke, not just undetected)" >&2
    cat "$out" >&2
    rm -f "$out"
    if [ -z "${AIR2LEAN_MUTATION_REPORT_DIR:-}" ]; then rm -rf "$report_dir"; mutation_outcome_tmp=""; fi
    exit 1
  fi
  local mismatch counts
  mismatch=$(echo "$total_line" | sed -n 's/.*mismatch=\([0-9]*\).*/\1/p')
  # Retain the historical counters for logs and old isolated mocks. Typed evidence
  # filters cap changes, host exclusions, bounded no-results and setup failures.
  counts=$(grep -c '^\(UNSPECIFIED\|CAPPED\) COUNT' "$out" || true)
  local eligible=""
  if [ -f "$report_dir/summary.json" ]; then
    eligible=$(python3 scripts/diff-report.py eligible --summary "$report_dir/summary.json") || {
      echo "error: $label: typed differential setup/accounting failed" >&2
      cat "$out" >&2
      rm -f "$out"
      if [ -z "${AIR2LEAN_MUTATION_REPORT_DIR:-}" ]; then rm -rf "$report_dir"; mutation_outcome_tmp=""; fi
      exit 1
    }
  fi
  rm -f "$out"
  if [ -z "${AIR2LEAN_MUTATION_REPORT_DIR:-}" ]; then rm -rf "$report_dir"; mutation_outcome_tmp=""; fi
  # Old isolated mocks have no report; real new runs always initialize one.
  if [ "$status" -ne 0 ] && { { [ -n "$eligible" ] && [ "$eligible" -gt 0 ]; } ||
      { [ -z "$eligible" ] && { [ "${mismatch:-0}" -gt 0 ] || [ "${counts:-0}" -gt 0 ]; }; }; }; then
    echo "$label: detected (exit=$status mismatch=$mismatch count_changes=$counts)"
    detected=1
    kill_log "$label" diff "$ex" killed
  else
    echo "$label: NOT detected (exit=$status mismatch=$mismatch count_changes=$counts)"
    detected=0
    kill_log "$label" diff "$ex" survived
  fi
}

# tree_mutation <letter> <ex> <file> <sed-expr> <new-text> [check <script> <pattern>]: a mutation
# of the translator source <file> in the mutation tree (tree_mutated), reported by
# translator_report, or by the fixture check <script> (check_report).
tree_mutation() {
  local label="mutation ($1)" ex=$2
  if ! want_mutation "$1"; then
    echo "$label: skipped (not in this shard)"
  elif ! on_version "$1"; then
    echo "$label: skipped (equivalent on Zig $zig_version: version_mutations)"
  elif ! has_example "$ex"; then
    echo "$label: skipped (AIR2LEAN_EXAMPLES excludes $ex)"
  else
    case "${6:-}" in
      # A fixture check is a CI step on the checkout, so it sees the public modules.
      check) tree_mutated "$label" "$3" "$4" "$5"; cp -R "$models_backup/." "$mutation_tree/"
        check_report "$label" "$7" "$8" ;;
      *) tree_mutated "$label" "$3" "$4" "$5"; translator_report "$label" "$ex" ;;
    esac
    [ "$detected" -eq 1 ] || all_detected=0
  fi
}

all_detected=1
mutations_run=0

echo "== mutation (a): scale a*b -> a*%b (Zig source) ==" >&2
if ! want_mutation a; then
  echo "mutation (a): skipped (not in this shard)"
elif ! has_example basic; then
  echo "mutation (a): skipped (AIR2LEAN_EXAMPLES excludes basic)"
else
  translate_mutated basic 's/return a \* b;/return a *% b;/' 'a \*% b'
  # No top-level `lake build` here: scripts/diff.sh's own `(cd tests/diff && lake build
  # difftest)` already rebuilds Proofs.Basic.Gen as a dependency of Diff.lean.
  run_and_report "mutation (a)" basic
  [ "$detected" -eq 1 ] || all_detected=0
  # Restore Gen.lean before mutation (b) so the two mutations don't compound.
  cp "$gen_backup" "$gen_file"
fi

echo "== mutation (b): Zig.add throws .panic instead of .overflow (Lean runtime) ==" >&2
if ! want_mutation b; then
  echo "mutation (b): skipped (not in this shard)"
elif ! has_example basic; then
  echo "mutation (b): skipped (AIR2LEAN_EXAMPLES excludes basic)"
else
  sed -i.bak 's/a\.uaddOverflow b) then throw (\.ifSafe safe \.overflow)/a.uaddOverflow b) then throw (.ifSafe safe .panic)/' "$basic_lean"
  rm -f "$basic_lean.bak"
  grep -q 'a.uaddOverflow b) then throw (.ifSafe safe .panic)' "$basic_lean" || {
    echo "error: mutation (b): sed did not change Zig.add" >&2
    exit 1
  }

  # `Proofs/Basic/Gen.lean` imports `ZigLean`, and `ZigLean.lean` imports `ZigLean.Lemmas`
  # unconditionally, so building `difftest` always builds `ZigLean.Lemmas` too. Its
  # `add_unsigned` states `add`'s result in terms of `.overflow`, which no longer holds once
  # `add` throws `.panic` instead — a genuine, expected proof failure. Drop just that theorem
  # for this mutation's window.
  awk '/@\[simp\] theorem add_unsigned/,/simp \[add, BitVec\.uaddOverflow\]/{next} {print}' \
    "$lemmas_lean" >"$lemmas_lean.tmp" && mv "$lemmas_lean.tmp" "$lemmas_lean"
  grep -q 'theorem add_unsigned' "$lemmas_lean" && {
    echo "error: mutation (b): failed to remove add_unsigned from $lemmas_lean" >&2
    exit 1
  }

  run_and_report "mutation (b)" basic
  [ "$detected" -eq 1 ] || all_detected=0
  # Restore ZigLean before mutation (c) so the mutations don't compound.
  cp "$basic_backup" "$basic_lean"
  cp "$lemmas_backup" "$lemmas_lean"
fi

echo "== mutation (c): findOr orelse xs.len -> orelse 0 (Zig source) ==" >&2
if ! want_mutation c; then
  echo "mutation (c): skipped (not in this shard)"
elif ! has_example options; then
  echo "mutation (c): skipped (AIR2LEAN_EXAMPLES excludes options)"
else
  translate_mutated options 's/orelse xs\.len/orelse 0/' 'orelse 0'
  run_and_report "mutation (c)" options
  [ "$detected" -eq 1 ] || all_detected=0
fi

echo "== mutation (d): roundQuot ties away from zero (Lean runtime) ==" >&2
if ! want_mutation d; then
  echo "mutation (d): skipped (not in this shard)"
elif ! has_example floatops; then
  echo "mutation (d): skipped (AIR2LEAN_EXAMPLES excludes floatops)"
else
  sed -i.bak 's/else if m % 2 = 0 then (m : Int) else (m : Int) + 1/else (m : Int) + 1/' "$round_lean"
  rm -f "$round_lean.bak"
  ! grep -q 'if m % 2 = 0 then' "$round_lean" || {
    echo "error: mutation (d): sed did not change roundQuot" >&2
    exit 1
  }

  run_and_report "mutation (d)" floatops
  [ "$detected" -eq 1 ] || all_detected=0
  cp "$round_backup" "$round_lean"
fi

echo "== mutation (e): Light.ofInt? accepts the unnamed value 3 (emitter output) ==" >&2
if ! want_mutation e; then
  echo "mutation (e): skipped (not in this shard)"
elif ! has_example variants; then
  echo "mutation (e): skipped (AIR2LEAN_EXAMPLES excludes variants)"
else
  sed -i.bak 's/(\.node \.nil 2 \.green \.nil)/(.node .nil 2 .green (.node .nil 3 .red .nil))/' "$variants_gen"
  rm -f "$variants_gen.bak"
  grep -q '(.node .nil 3 .red .nil)' "$variants_gen" || {
    echo "error: mutation (e): sed did not change Light.ofInt?" >&2
    exit 1
  }

  run_and_report "mutation (e)" variants
  [ "$detected" -eq 1 ] || all_detected=0
  cp "$variants_backup" "$variants_gen"
fi

echo "== mutation (f): Zig.store writes one byte too few (Lean runtime) ==" >&2
if ! want_mutation f; then
  echo "mutation (f): skipped (not in this shard)"
elif ! has_example pointers; then
  echo "mutation (f): skipped (AIR2LEAN_EXAMPLES excludes pointers)"
else
  sed -i.bak 's/storeBytes p align (Enc.encode v)$/storeBytes p align (Enc.encode v).pop/' "$mem_lean"
  rm -f "$mem_lean.bak"
  grep -q 'storeBytes p align (Enc.encode v).pop' "$mem_lean" || {
    echo "error: mutation (f): sed did not change Zig.store" >&2
    exit 1
  }

  run_and_report "mutation (f)" pointers
  [ "$detected" -eq 1 ] || all_detected=0
  cp "$mem_backup" "$mem_lean"
fi

echo "== mutation (g): Zig.memmove writes one byte too few (Lean runtime) ==" >&2
if ! want_mutation g; then
  echo "mutation (g): skipped (not in this shard)"
elif ! has_example slices; then
  echo "mutation (g): skipped (AIR2LEAN_EXAMPLES excludes slices)"
else
  sed -i.bak 's/^  storeBytes dst dstAlign bs$/  storeBytes dst dstAlign bs.pop/' "$mem_lean"
  rm -f "$mem_lean.bak"
  grep -q 'storeBytes dst dstAlign bs.pop' "$mem_lean" || {
    echo "error: mutation (g): sed did not change Zig.memmove" >&2
    exit 1
  }

  run_and_report "mutation (g)" slices
  [ "$detected" -eq 1 ] || all_detected=0
  cp "$mem_backup" "$mem_lean"
fi

echo "== mutation (h): the translated TestAllocator has no fail_at (environment) ==" >&2
if ! want_mutation h; then
  echo "mutation (h): skipped (not in this shard)"
elif ! has_example lists; then
  echo "mutation (h): skipped (AIR2LEAN_EXAMPLES excludes lists)"
else
  # `init` stores its `fail_at` argument first, at the start of the allocator.
  sed -i.bak '/^def init /,/^$/s/Zig\.store (α := Option (BitVec 64)) 8 i6 p1$/Zig.store (α := Option (BitVec 64)) 8 i6 none/' "$lists_environment"
  rm -f "$lists_environment.bak"
  grep -q 'Zig\.store (α := Option (BitVec 64)) 8 i6 none$' "$lists_environment" || {
    echo "error: mutation (h): sed did not change the environment's init" >&2
    exit 1
  }

  run_and_report "mutation (h)" lists
  [ "$detected" -eq 1 ] || all_detected=0
  cp "$lists_environment_backup" "$lists_environment"
fi

echo "== mutation (i): the instruction model's bswap returns its operand unchanged (Lean runtime) ==" >&2
if ! want_mutation i; then
  echo "mutation (i): skipped (not in this shard)"
elif ! has_example asm; then
  echo "mutation (i): skipped (AIR2LEAN_EXAMPLES excludes asm)"
else
  sed -i.bak 's/^  | \.bswap, a => Zig\.byteSwap a$/  | .bswap, a => a/' "$asm_zig"
  rm -f "$asm_zig.bak"
  grep -q '^  | \.bswap, a => a$' "$asm_zig" || {
    echo "error: mutation (i): sed did not change UnOp.eval's bswap" >&2
    exit 1
  }

  run_and_report "mutation (i)" asm
  [ "$detected" -eq 1 ] || all_detected=0
  cp "$asm_backup" "$asm_zig"
fi

echo "== mutation (j): Vec.reduce drops the last lane (Lean runtime) ==" >&2
if ! want_mutation j; then
  echo "mutation (j): skipped (not in this shard)"
elif ! has_example vectors; then
  echo "mutation (j): skipped (AIR2LEAN_EXAMPLES excludes vectors)"
else
  sed -i.bak 's/(v\.lanes\.toArray\.extract 1 n)\.foldl f v\.lanes\.toArray\[0\]!/(v.lanes.toArray.extract 1 (n - 1)).foldl f v.lanes.toArray[0]!/' "$vec_lean"
  rm -f "$vec_lean.bak"
  grep -q 'extract 1 (n - 1)).foldl f' "$vec_lean" || {
    echo "error: mutation (j): sed did not change Vec.reduce" >&2
    exit 1
  }

  run_and_report "mutation (j)" vectors
  [ "$detected" -eq 1 ] || all_detected=0
  cp "$vec_backup" "$vec_lean"
fi

echo "== mutation (k): two atomic accesses race (Lean runtime) ==" >&2
if ! want_mutation k; then
  echo "mutation (k): skipped (not in this shard)"
elif ! has_example threads; then
  echo "mutation (k): skipped (AIR2LEAN_EXAMPLES excludes threads)"
else
  sed -i.bak 's/^  if (a\.isWrite || b\.isWrite) \&\& !(a\.isAtomic \&\& b\.isAtomic) then some \.illegal else none$/  if a.isWrite || b.isWrite then some .illegal else none/' "$mem_lean"
  rm -f "$mem_lean.bak"
  grep -q '^  if a.isWrite || b.isWrite then some .illegal else none$' "$mem_lean" || {
    echo "error: mutation (k): sed did not change racePair" >&2
    exit 1
  }

  run_and_report "mutation (k)" threads
  [ "$detected" -eq 1 ] || all_detected=0
  cp "$mem_backup" "$mem_lean"
fi

echo "== mutation (l): raceAt never reports a race (Lean runtime) ==" >&2
if ! want_mutation l; then
  echo "mutation (l): skipped (not in this shard)"
elif ! has_example threads; then
  echo "mutation (l): skipped (AIR2LEAN_EXAMPLES excludes threads)"
else
  sed -i.bak 's/^        VClock.concurrent e.clock clock then racePair e.kind kind$/        VClock.concurrent e.clock clock then none/' "$mem_lean"
  rm -f "$mem_lean.bak"
  grep -q '^        VClock.concurrent e.clock clock then none$' "$mem_lean" || {
    echo "error: mutation (l): sed did not change raceAt" >&2
    exit 1
  }

  run_and_report "mutation (l)" threads
  [ "$detected" -eq 1 ] || all_detected=0
  cp "$mem_backup" "$mem_lean"
fi

echo "== mutation (m): Flags.ofBits swaps ready and err (emitter output) ==" >&2
if ! want_mutation m; then
  echo "mutation (m): skipped (not in this shard)"
elif ! has_example layout; then
  echo "mutation (m): skipped (AIR2LEAN_EXAMPLES excludes layout)"
else
  sed -i.bak 's/ready := Zig.Packed.get b 0, err := Zig.Packed.get b 1,/ready := Zig.Packed.get b 1, err := Zig.Packed.get b 0,/' "$layout_gen"
  rm -f "$layout_gen.bak"
  grep -q 'ready := Zig.Packed.get b 1, err := Zig.Packed.get b 0,' "$layout_gen" || {
    echo "error: mutation (m): sed did not change Flags.ofBits" >&2
    exit 1
  }

  run_and_report "mutation (m)" layout
  [ "$detected" -eq 1 ] || all_detected=0
  cp "$layout_backup" "$layout_gen"
fi

echo "== mutation (n): Mem.accessW does not check for a const global (Lean runtime) ==" >&2
if ! want_mutation n; then
  echo "mutation (n): skipped (not in this shard)"
elif ! has_example layout; then
  echo "mutation (n): skipped (AIR2LEAN_EXAMPLES excludes layout)"
else
  sed -i.bak 's/if r\.2\.1\.kind = \.constGlobal then throw \.illegal else pure r/if false then throw .illegal else pure r/' "$mem_lean"
  rm -f "$mem_lean.bak"
  grep -q 'if false then throw .illegal else pure r' "$mem_lean" || {
    echo "error: mutation (n): sed did not change Mem.accessW" >&2
    exit 1
  }

  run_and_report "mutation (n)" layout
  [ "$detected" -eq 1 ] || all_detected=0
  cp "$mem_backup" "$mem_lean"
fi

echo "== mutation (o): byteBits rejects every Byte.part (Lean runtime) ==" >&2
if ! want_mutation o; then
  echo "mutation (o): skipped (not in this shard)"
elif ! has_example layout; then
  echo "mutation (o): skipped (AIR2LEAN_EXAMPLES excludes layout)"
else
  sed -i.bak 's/^    if m < 8 ∧ n - 8 \* i ≤ m ∧ (trunc ∨ x\.toNat < 2 ^ (n - 8 \* i)) then some x else none$/    none/' "$enc_lean"
  rm -f "$enc_lean.bak"
  grep -q '^    none$' "$enc_lean" || {
    echo "error: mutation (o): sed did not change byteBits" >&2
    exit 1
  }

  run_and_report "mutation (o)" layout
  [ "$detected" -eq 1 ] || all_detected=0
  cp "$enc_backup" "$enc_lean"
fi

echo "== mutation (p): byteBits accepts a set bit above the integer (Lean runtime) ==" >&2
if ! want_mutation p; then
  echo "mutation (p): skipped (not in this shard)"
elif ! has_example layout; then
  echo "mutation (p): skipped (AIR2LEAN_EXAMPLES excludes layout)"
else
  sed -i.bak 's/| \.int x => if !trunc ∧ n - 8 \* i < 8 ∧ 2 ^ (n - 8 \* i) ≤ x\.toNat then none else some x/| .int x => some x/' "$enc_lean"
  rm -f "$enc_lean.bak"
  grep -q '| .int x => some x' "$enc_lean" || {
    echo "error: mutation (p): sed did not change byteBits" >&2
    exit 1
  }

  run_and_report "mutation (p)" layout
  [ "$detected" -eq 1 ] || all_detected=0
  cp "$enc_backup" "$enc_lean"
fi

echo "== mutation (q): Zig.mod throws .panic for a negative divisor (Lean runtime) ==" >&2
if ! want_mutation q; then
  echo "mutation (q): skipped (not in this shard)"
elif ! has_example vectors; then
  echo "mutation (q): skipped (AIR2LEAN_EXAMPLES excludes vectors)"
else
  sed -i.bak 's/^  else if s then (if remOverflows a b then throw \.illegal else pure (a\.smod b))$/  else if s then (if b.toInt < 0 then throw .panic else pure (a.smod b))/' "$basic_lean"
  rm -f "$basic_lean.bak"
  grep -q 'if b.toInt < 0 then throw .panic else pure (a.smod b)' "$basic_lean" || {
    echo "error: mutation (q): sed did not change Zig.mod" >&2
    exit 1
  }

  run_and_report "mutation (q)" vectors
  [ "$detected" -eq 1 ] || all_detected=0
  cp "$basic_backup" "$basic_lean"
fi

echo "== mutation (r): a [3:0]u8 constant without its sentinel item (emitter output) ==" >&2
if ! want_mutation r; then
  echo "mutation (r): skipped (not in this shard)"
elif ! has_example slices; then
  echo "mutation (r): skipped (AIR2LEAN_EXAMPLES excludes slices)"
else
  sed -i.bak 's/(#v\[(120 : BitVec 8), (121 : BitVec 8), (122 : BitVec 8), (0 : BitVec 8)\] : Vector (BitVec 8) 4)/(#v[(120 : BitVec 8), (121 : BitVec 8), (122 : BitVec 8)] : Vector (BitVec 8) 3)/' "$slices_gen"
  rm -f "$slices_gen.bak"
  grep -q '(122 : BitVec 8)\] : Vector (BitVec 8) 3)' "$slices_gen" || {
    echo "error: mutation (r): sed did not change the constant" >&2
    exit 1
  }

  run_and_report "mutation (r)" slices
  [ "$detected" -eq 1 ] || all_detected=0
  cp "$slices_backup" "$slices_gen"
fi

echo "== mutation (s): a sentinel slice is freed as len items, not len + 1 (emitter output) ==" >&2
if ! want_mutation s; then
  echo "mutation (s): skipped (not in this shard)"
elif ! has_example lists; then
  echo "mutation (s): skipped (AIR2LEAN_EXAMPLES excludes lists)"
else
  # Only the instance for a sentinel slice adds the sentinel's item.
  sed -i.bak '/^def mem_absorbSentinel__/,/^$/s/Zig\.add false i6 (1 : BitVec 64)$/Zig.add false i6 (0 : BitVec 64)/' "$lists_gen"
  rm -f "$lists_gen.bak"
  sed -n '/^def mem_absorbSentinel__/,/^$/p' "$lists_gen" | grep -q 'Zig\.add false i6 (0 : BitVec 64)$' || {
    echo "error: mutation (s): sed did not change mem.absorbSentinel" >&2
    exit 1
  }

  run_and_report "mutation (s)" lists
  [ "$detected" -eq 1 ] || all_detected=0
  cp "$lists_backup" "$lists_gen"
fi

echo "== mutation (t): every Mode value is valid in a packed struct (emitter output) ==" >&2
if ! want_mutation t; then
  echo "mutation (t): skipped (not in this shard)"
elif ! has_example layout; then
  echo "mutation (t): skipped (AIR2LEAN_EXAMPLES excludes layout)"
else
  sed -i.bak 's/^  valid b := (Mode\.ofInt? (Zig\.val false b))\.isSome$/  valid _ := true/' "$layout_gen"
  rm -f "$layout_gen.bak"
  grep -q '^  valid _ := true$' "$layout_gen" || {
    echo "error: mutation (t): sed did not change the Mode instance" >&2
    exit 1
  }

  run_and_report "mutation (t)" layout
  [ "$detected" -eq 1 ] || all_detected=0
  cp "$layout_backup" "$layout_gen"
fi

echo "== mutation (u): a bool vector in memory has its lanes in reverse bit order (Lean runtime) ==" >&2
if ! want_mutation u; then
  echo "mutation (u): skipped (not in this shard)"
elif ! has_example layout; then
  echo "mutation (u): skipped (AIR2LEAN_EXAMPLES excludes layout)"
else
  sed -i.bak 's/^  Vec.packedEnc n 1 boolBit (· == 1#1)$/  { Vec.packedEnc n 1 boolBit (· == 1#1) with encode := fun v => (Vec.packedEnc n 1 boolBit (· == 1#1)).encode ⟨v.lanes.reverse⟩ }/' "$vec_lean"
  rm -f "$vec_lean.bak"
  grep -q 'encode ⟨v.lanes.reverse⟩ }$' "$vec_lean" || {
    echo "error: mutation (u): sed did not change the Vec Bool encoding" >&2
    exit 1
  }

  # `Vec.boolEncOf_little` states that the little-endian case of `Vec.boolEncOf` is this instance,
  # so the mutated runtime does not build with it. As in mutation (b), drop just that theorem.
  awk '/^theorem Vec\.boolEncOf_little /,/:= rfl$/{next} {print}' \
    "$endian_lean" >"$endian_lean.tmp" && mv "$endian_lean.tmp" "$endian_lean"
  grep -q 'theorem Vec.boolEncOf_little' "$endian_lean" && {
    echo "error: mutation (u): failed to remove Vec.boolEncOf_little from $endian_lean" >&2
    exit 1
  }

  run_and_report "mutation (u)" layout
  [ "$detected" -eq 1 ] || all_detected=0
  cp "$vec_backup" "$vec_lean"
  cp "$endian_backup" "$endian_lean"
fi

echo "== mutation (v): cmpxchgAs compares with the new value (Lean runtime) ==" >&2
if ! want_mutation v; then
  echo "mutation (v): skipped (not in this shard)"
elif ! has_example threads; then
  echo "mutation (v): skipped (AIR2LEAN_EXAMPLES excludes threads)"
else
  sed -i.bak 's/^  match ← cmpxchgAt c succ fail align p (Packed.toBits expected) (Packed.toBits new) with$/  match ← cmpxchgAt c succ fail align p (Packed.toBits new) (Packed.toBits new) with/' "$thread_lean"
  rm -f "$thread_lean.bak"
  grep -q 'cmpxchgAt c succ fail align p (Packed.toBits new) (Packed.toBits new) with' "$thread_lean" || {
    echo "error: mutation (v): sed did not change cmpxchgAs" >&2
    exit 1
  }

  run_and_report "mutation (v)" threads
  [ "$detected" -eq 1 ] || all_detected=0
  cp "$thread_backup" "$thread_lean"
fi

echo "== mutation (w): an acquire read adopts no clock (Lean runtime, proof build) ==" >&2
if ! want_mutation w; then
  echo "mutation (w): skipped (not in this shard)"
elif ! has_example atomics; then
  echo "mutation (w): skipped (AIR2LEAN_EXAMPLES excludes atomics)"
else
  sed -i.bak 's/^  { m with clocks := m.clocks.set! m.current (VClock.merge (m.clocks\[m.current\]!) c) }$/  { m with clocks := m.clocks.set! m.current (m.clocks[m.current]!) }/' "$thread_lean"
  rm -f "$thread_lean.bak"
  grep -q '^  { m with clocks := m.clocks.set! m.current (m.clocks\[m.current\]!) }$' "$thread_lean" || {
    echo "error: mutation (w): sed did not change acquireClock" >&2
    exit 1
  }

  proof_report "mutation (w)" Proofs.Atomics.Proofs
  [ "$detected" -eq 1 ] || all_detected=0
  cp "$thread_backup" "$thread_lean"
fi

echo "== mutation (x): a write goes only at the end (Lean runtime, proof build) ==" >&2
if ! want_mutation x; then
  echo "mutation (x): skipped (not in this shard)"
elif ! has_example atomics; then
  echo "mutation (x): skipped (AIR2LEAN_EXAMPLES excludes atomics)"
else
  sed -i.bak 's/^  ((Array.range (n - f)).map fun k => n - k).filter fun p => p == n || !l.hasRmwAfter (p - 1)$/  ((Array.range (n - f)).map fun k => n - k).filter fun p => p == n/' "$thread_lean"
  rm -f "$thread_lean.bak"
  grep -q 'filter fun p => p == n$' "$thread_lean" || {
    echo "error: mutation (x): sed did not change writeSlots" >&2
    exit 1
  }

  proof_report "mutation (x)" Proofs.Atomics.Proofs
  [ "$detected" -eq 1 ] || all_detected=0
  cp "$thread_backup" "$thread_lean"
fi

echo "== mutation (y): a futex wait never blocks (Lean runtime, proof build) ==" >&2
if ! want_mutation y; then
  echo "mutation (y): skipped (not in this shard)"
elif ! has_example sync; then
  echo "mutation (y): skipped (AIR2LEAN_EXAMPLES excludes sync)"
else
  sed -i.bak 's/^    if v = e then$/    if false then/' "$thread_lean"
  rm -f "$thread_lean.bak"
  grep -q '^    if false then$' "$thread_lean" || {
    echo "error: mutation (y): sed did not change the futex wait" >&2
    exit 1
  }

  proof_report "mutation (y)" Proofs.Sync.Proofs
  [ "$detected" -eq 1 ] || all_detected=0
  cp "$thread_backup" "$thread_lean"
fi

echo "== mutation (z): no deadlock check (Lean runtime, proof build) ==" >&2
if ! want_mutation z; then
  echo "mutation (z): skipped (not in this shard)"
elif ! has_example sync; then
  echo "mutation (z): skipped (AIR2LEAN_EXAMPLES excludes sync)"
else
  sed -i.bak 's/^      (if s.anyRunning then some (.error .deadlock) else none, s.trace)$/      (none, s.trace)/' "$sched_lean"
  rm -f "$sched_lean.bak"
  grep -q '^      (none, s.trace)$' "$sched_lean" || {
    echo "error: mutation (z): sed did not change the deadlock check" >&2
    exit 1
  }

  proof_report "mutation (z)" Proofs.Sync.Proofs
  [ "$detected" -eq 1 ] || all_detected=0
  cp "$sched_backup" "$sched_lean"
fi

echo "== mutation (aa): an RMW can read a message with an RMW after it (Lean runtime, proof build) ==" >&2
if ! want_mutation aa; then
  echo "mutation (aa): skipped (not in this shard)"
elif ! has_example threads; then
  echo "mutation (aa): skipped (AIR2LEAN_EXAMPLES excludes threads)"
else
  sed -i.bak 's/^  ((Array.range (n - f)).map fun k => n - 1 - k).filter fun p => !rmw || !l.hasRmwAfter p$/  ((Array.range (n - f)).map fun k => n - 1 - k).filter fun p => !rmw || true/' "$thread_lean"
  rm -f "$thread_lean.bak"
  grep -q 'filter fun p => !rmw || true$' "$thread_lean" || {
    echo "error: mutation (aa): sed did not change readOpts" >&2
    exit 1
  }

  proof_report "mutation (aa)" Proofs.Threads.Counter
  [ "$detected" -eq 1 ] || all_detected=0
  cp "$thread_backup" "$thread_lean"
fi

echo "== mutation (ab): a spawned thread gets an empty clock (Lean runtime, proof build) ==" >&2
if ! want_mutation ab; then
  echo "mutation (ab): skipped (not in this shard)"
elif ! has_example threads; then
  echo "mutation (ab): skipped (AIR2LEAN_EXAMPLES excludes threads)"
else
  sed -i.bak 's/^    clocks := (m.clocks.set! parent parentClock).push parentClock$/    clocks := (m.clocks.set! parent parentClock).push #[]/' "$thread_lean"
  rm -f "$thread_lean.bak"
  grep -q '^    clocks := (m.clocks.set! parent parentClock).push #\[\]$' "$thread_lean" || {
    echo "error: mutation (ab): sed did not change Thread.fork" >&2
    exit 1
  }

  proof_report "mutation (ab)" Proofs.Threads.Counter
  [ "$detected" -eq 1 ] || all_detected=0
  cp "$thread_backup" "$thread_lean"
fi

echo "== mutation (ac): a futex wake wakes no thread (Lean runtime, proof build) ==" >&2
if ! want_mutation ac; then
  echo "mutation (ac): skipped (not in this shard)"
elif ! has_example sync; then
  echo "mutation (ac): skipped (AIR2LEAN_EXAMPLES excludes sync)"
else
  # Both wakes: `futexWake` (at a key) and `futexWakePtr` (at a pointer, the one the std code calls).
  sed -i.bak 's/^\( *\)let woke := wakeSet m.waiters k n cs$/\1let woke : Array ThreadId := #[]/' "$thread_lean"
  rm -f "$thread_lean.bak"
  [ "$(grep -c '^ *let woke : Array ThreadId := #\[\]$' "$thread_lean")" -eq 2 ] || {
    echo "error: mutation (ac): sed did not change futexWake" >&2
    exit 1
  }

  proof_report "mutation (ac)" Proofs.Sync.Mutex
  [ "$detected" -eq 1 ] || all_detected=0
  cp "$thread_backup" "$thread_lean"
fi

echo "== mutation (ad): a cmpxchg succeeds on a stale message (Lean runtime, proof build) ==" >&2
if ! want_mutation ad; then
  echo "mutation (ad): skipped (not in this shard)"
elif ! has_example atomics; then
  echo "mutation (ad): skipped (AIR2LEAN_EXAMPLES excludes atomics)"
else
  # CAS preparation now shares its readable array; mutate the strong-choice filter
  # that still excludes matching predecessors with an RMW after them.
  sed -i.bak '/^def casStrongOpts /,/^$/s/!((m.atomics\[li\]!).hasRmwAfter pos \&\&/!(false \&\&/' "$thread_lean"
  rm -f "$thread_lean.bak"
  grep -q '^    !(false && casMsgEq ' "$thread_lean" || {
    echo "error: mutation (ad): sed did not change casStrongOpts" >&2
    exit 1
  }

  proof_report "mutation (ad)" Proofs.Atomics.Stack
  [ "$detected" -eq 1 ] || all_detected=0
  cp "$thread_backup" "$thread_lean"
fi

echo "== mutation (ae): Io.Group.await does not join the last task (Lean runtime, proof build) ==" >&2
if ! want_mutation ae; then
  echo "mutation (ae): skipped (not in this shard)"
elif ! has_example iogroup; then
  echo "mutation (ae): skipped (AIR2LEAN_EXAMPLES excludes iogroup)"
else
  sed -i.bak 's/^  m.groups.filterMap fun e => if e.1 == g then e.2.task? else none$/  (m.groups.filterMap fun e => if e.1 == g then e.2.task? else none).pop/' "$mem_lean"
  rm -f "$mem_lean.bak"
  grep -q '^  (m.groups.filterMap fun e => if e.1 == g then e.2.task? else none).pop$' "$mem_lean" || {
    echo "error: mutation (ae): sed did not change groupTasks" >&2
    exit 1
  }

  proof_report "mutation (ae)" Proofs.Iogroup.Counter
  [ "$detected" -eq 1 ] || all_detected=0
  cp "$mem_backup" "$mem_lean"
fi

echo "== mutation (af): a join does not merge the joined thread's clock (Lean runtime, proof build) ==" >&2
if ! want_mutation af; then
  echo "mutation (af): skipped (not in this shard)"
elif ! has_example threads; then
  echo "mutation (af): skipped (AIR2LEAN_EXAMPLES excludes threads)"
else
  sed -i.bak 's/^  let merged := VClock.merge callerClock (m.clocks\[tid\]!)$/  let merged := callerClock/' "$thread_lean"
  rm -f "$thread_lean.bak"
  grep -q '^  let merged := callerClock$' "$thread_lean" || {
    echo "error: mutation (af): sed did not change Thread.join" >&2
    exit 1
  }

  proof_report "mutation (af)" Proofs.Threads.Disjoint
  [ "$detected" -eq 1 ] || all_detected=0
  cp "$thread_backup" "$thread_lean"
fi

echo "== mutation (ag): an allowed result of a NaN is only the model's NaN (Lean runtime, proof build) ==" >&2
if ! want_mutation ag; then
  echo "mutation (ag): skipped (not in this shard)"
elif ! has_example floats; then
  echo "mutation (ag): skipped (AIR2LEAN_EXAMPLES excludes floats)"
else
  sed -i.bak 's/^  if x\.isNaN then r\.isNaN = true else r = x$/  if x.isNaN then r = x else r = x/' "$allowed_lean"
  rm -f "$allowed_lean.bak"
  grep -q '^  if x\.isNaN then r = x else r = x$' "$allowed_lean" || {
    echo "error: mutation (ag): sed did not change Float.Allowed" >&2
    exit 1
  }

  proof_report "mutation (ag)" Proofs.Floats.AllowedNeg
  [ "$detected" -eq 1 ] || all_detected=0
  cp "$allowed_backup" "$allowed_lean"
fi

echo "== mutation (ah): @min/@max of +0 and -0 may give only +0 (Lean runtime, proof build) ==" >&2
if ! want_mutation ah; then
  echo "mutation (ah): skipped (not in this shard)"
elif ! has_example floats; then
  echo "mutation (ah): skipped (AIR2LEAN_EXAMPLES excludes floats)"
else
  sed -i.bak 's/^  if Float\.zeroSignVaries a b then r = Float\.zero false ∨ r = Float\.zero true$/  if Float.zeroSignVaries a b then r = Float.zero false/' "$allowed_lean"
  rm -f "$allowed_lean.bak"
  [ "$(grep -c '^  if Float\.zeroSignVaries a b then r = Float\.zero false$' "$allowed_lean")" -eq 2 ] || {
    echo "error: mutation (ah): sed did not change Float.MinAllowed and Float.MaxAllowed" >&2
    exit 1
  }

  proof_report "mutation (ah)" Proofs.Floats.AllowedNeg
  [ "$detected" -eq 1 ] || all_detected=0
  cp "$allowed_backup" "$allowed_lean"
fi

echo "== mutation (ai): integer @divTrunc/@rem/@mod operands swapped (translator) ==" >&2
tree_mutation ai vectors Air2Lean/Emit.lean \
  's#s!"{f} {sgn} {rv a} {rv b}"#s!"{f} {sgn} {rv b} {rv a}"#' '{f} {sgn} {rv b} {rv a}'

echo "== mutation (aj): a checked integer op's operands swapped (translator) ==" >&2
tree_mutation aj basic Air2Lean/Emit.lean \
  's#.checked => .act s!"{fn} {sgn} {rv a} {rv b}"#.checked => .act s!"{fn} {sgn} {rv b} {rv a}"#' \
  '.checked => .act s!"{fn} {sgn} {rv b} {rv a}"'

echo "== mutation (ak): @memcpy's source and destination swapped (translator) ==" >&2
tree_mutation ak slices Air2Lean/Emit.lean \
  's#{fc.ptrAlign src} {dptr} {sptr} {n}"#{fc.ptrAlign src} {sptr} {dptr} {n}"#' '{sptr} {dptr} {n}"'

echo "== mutation (al): a pointer >= emitted as <= (translator) ==" >&2
tree_mutation al slices Air2Lean/Emit.lean \
  's#^      | .ptr .., .ge => some s!"Zig.ptrLe {rv b} {rv a}"$#      | .ptr .., .ge => some s!"Zig.ptrLe {rv a} {rv b}"#' \
  '.ge => some s!"Zig.ptrLe {rv a} {rv b}"'

echo "== mutation (am): every struct field pointer at offset 0 (translator) ==" >&2
tree_mutation am pointers Air2Lean/Emit.lean \
  's#^  | _ => (fc.layouts\[c\]?.bind (·.offsets\[idx\]?)).getD 0$#  | _ => (fc.layouts[c]?.bind (·.offsets[0]?)).getD 0#' \
  '(·.offsets[0]?)'

echo "== mutation (an): a tagged union's payload decoded at its tag's offset (translator) ==" >&2
tree_mutation an layout Air2Lean/Emit.lean \
  's#decodeAt _ {dictOf f} bs {po}#decodeAt _ {dictOf f} bs {to}#' 'decodeAt _ {dictOf f} bs {to}'

echo "== mutation (ao): a packed struct decodes its fields at reversed offsets (translator) ==" >&2
tree_mutation ao layout Air2Lean/Emit.lean \
  's#^    let ofBits := (fields.toList.zip offs).map fun ((f, _), o) =>$#    let ofBits := (fields.toList.zip offs.reverse).map fun ((f, _), o) =>#' \
  'zip offs.reverse).map'

echo "== mutation (ap): wrap_optional forwards no payload (translator) ==" >&2
tree_mutation ap options Air2Lean/Emit.lean \
  's#s!"(some {rv a})"#s!"(none : {fc.emitTyOf inst.ty})"#' 's!"(none : {fc.emitTyOf inst.ty})"'

echo "== mutation (aq): a pre-0.17 program's @bitCast in 0.17's logical bit order (translator profile) ==" >&2
tree_mutation aq layout Air2Lean/Air/Dialect.lean \
  's#^  | v0_14_1 | v0_15_2 | v0_16_0 => \.memory$#  | v0_14_1 | v0_15_2 | v0_16_0 => .logical#' \
  '| v0_16_0 => .logical' check tests/roadmap/packed-casts/check.sh ' differ: '


echo "== mutation (ar): a store keeps the place's old value (translator) ==" >&2
# The loops of basic never advance their counter: killed only through difftest's per-case CPU
# budget (tests/diff/Diff.lean `withCpuBudget`), which types the runaway case as a mismatch.
tree_mutation ar basic Air2Lean/Emit.lean \
  's#^  fc.modifyPlace ptr fun _ => v$#  fc.modifyPlace ptr fun old => old#' 'fc.modifyPlace ptr fun old => old'

echo "== mutation (at): a try's error path skips its cleanup calls (translator) ==" >&2
# `errdefer` is the calls of a `try`'s error body in AIR: lists' `evens` then keeps its list
# allocated when an append fails (std's ArrayListUnmanaged.deinit is not called).
tree_mutation at lists Air2Lean/Emit.lean \
  '/^      | \.«try» v errBody =>$/,/errStr :=/ s#^        let errStr := lowerStmts fc env errBody.toList$#        let errStr := lowerStmts fc env (errBody.toList.filter fun i => !(i.op matches .call ..))#' \
  'errBody.toList.filter fun i => !(i.op matches .call ..)'

echo "== mutation (as): a pre-0.17 program's padded integers stored extended (translator profile) ==" >&2
# No differential input reads such padding; zig017/test_cli.py's upgrade check finds the 0.17.1
# encoding in a 0.16.0 translation.
tree_mutation as layout Air2Lean/Air/Dialect.lean \
  '/^def intPaddingExtended :/,/^$/ s#^  | v0_14_1 | v0_15_2 | v0_16_0 => false$#  | v0_14_1 | v0_15_2 | v0_16_0 => true#' \
  '| v0_16_0 => true' check tests/roadmap/zig017/test_cli.py 'assert "Zig.intEncExt" not in old_body'

echo "== mutation (au): a tagged union's payload encoded at its tag's offset (translator) ==" >&2
# layout's copyShape stores a whole Shape and reads it back.
tree_mutation au layout Air2Lean/Emit.lean \
  's#({po}, {dictOf f}[.]encode#({to}, {dictOf f}.encode#' '({to}, {dictOf f}.encode'

echo "== mutation (av): a pointer to a tagged union's field points at the union (translator) ==" >&2
# layout's bumpTagged writes through a pointer to Tagged's payload.
tree_mutation av layout Air2Lean/Emit.lean \
  's#^    ((unionOffsets fc.types fc.layouts tag (fields.map (·.2)) fc.errBits).map (·.2)).getD 0$#    0#' \
  '    0'

echo "== mutation (aw): a packed field pointer behind a bit-pointer drops the base's bit offset (translator) ==" >&2
# Equivalent on 0.16.0 and 0.17.1, whose bit-pointer base keeps a bit-pointer field: killed by
# layout's bumpInner with AIR2LEAN_ZIG_VERSION=0.15.2 or 0.14.1 (a byte pointer at
# (baseBit + fieldBit) / 8), not by the 0.16.0 mutation rows (assurance/mutation-kills.json).
tree_mutation aw layout Air2Lean/Emit.lean \
  's#^  | \.ptr _ _ c => fc\.fieldOffsetIn c idx (((fc\.valTyId? base)\.map fc\.bitOffset)\.getD 0)$#  | .ptr _ _ c => fc.fieldOffsetIn c idx#' \
  '| .ptr _ _ c => fc.fieldOffsetIn c idx'

# P08 (ledger #residual-air-site): each path on which a residual's command has no generated name
# must report no instruction, never another one. Killed by the reports of Sites.lean (expected.txt).
echo "== mutation (ax): bind_assoc names the result of any inner program by the outer continuation (fsym report) ==" >&2
tree_mutation ax pointers ZigLean/Sep/Fsym/AutoRules.lean \
  's#^    | none, \.lam _ _ b _ => if packsBound b then contBinder (e\.getArg! 5) else \.anonymous$#    | none, .lam _ _ b _ => contBinder (e.getArg! 5)#' \
  '| none, .lam _ _ b _ => contBinder (e.getArg! 5)' check tests/roadmap/residual-sites/check.sh \
  'the resolved reports differ from expected.txt'

echo "== mutation (ay): an unnamed command takes the next generated name of its continuation (fsym report) ==" >&2
tree_mutation ay pointers ZigLean/Sep/Fsym/AutoReport.lean \
  's#^  | none => return { binder := n\.toString, locals, reason := "unnamed_binder" }$#  | none => match body.find? (fun e => match e with | .lam m _ _ _ => (instBinder? m).isSome | _ => false) with | some (.lam m _ _ _) => return { inst := instBinder? m, binder := m.toString, locals } | _ => return { binder := n.toString, locals, reason := "unnamed_binder" }#' \
  'some (.lam m _ _ _) => return { inst := instBinder? m' check tests/roadmap/residual-sites/check.sh \
  'the resolved reports differ from expected.txt'

echo "== mutation (az): a command without continuation takes another generated binder of the goal (fsym report) ==" >&2
tree_mutation az pointers ZigLean/Sep/Fsym/AutoReport.lean \
  's#^  let \.lam n _ body _ := k\.consumeMData | return { reason := "no_continuation" }$#  let .lam n _ body _ := k.consumeMData | return match t.find? (fun e => match e with | .lam m _ _ _ => (instBinder? m).isSome | _ => false) with | some (.lam m _ _ _) => { inst := instBinder? m, binder := m.toString } | _ => { reason := "no_continuation" }#' \
  'k.consumeMData | return match t.find?' check tests/roadmap/residual-sites/check.sh \
  'the resolved reports differ from expected.txt'


echo "== mutation (ba): a Zig <=0.16 bool load reads bit 0 of any defined byte (memory encoding) ==" >&2
tree_mutation ba layout ZigLean/Endian.lean \
  's#^    | some (\.int x) => if x = 0 then pure false else if x = 1 then pure true else throw \.illegal$#    | some (.int x) => pure (x.getLsbD 0)#' \
  '| some (.int x) => pure (x.getLsbD 0)' check tests/roadmap/enc-exactness/check.sh \
  'error: ZigLean/EndianLemmas.lean:'

echo "== mutation (bb): a Zig <=0.16 bool load reads a Byte.part byte (memory encoding) ==" >&2
tree_mutation bb layout ZigLean/Endian.lean \
  '/^@\[instance_reducible\] def boolEncLoose/,/^$/ s#^    | _ => throw \.unspecified$#    | some (.part _ x) => if x = 0 then pure false else if x = 1 then pure true else throw .illegal | _ => throw .unspecified#' \
  '| some (.part _ x) => if x = 0' check tests/roadmap/enc-exactness/check.sh \
  'error: ZigLean/EndianLemmas.lean:'


echo "== mutation (bc): a packed union with a padded field stays in a local on 0.17 (translator) ==" >&2
tree_mutation bc layout Air2Lean/Memory.lean \
  's#^  f\.dialect\.intPadding == \.extended \&\& ptrToRawUnion f\.types insts b \&\&$#  f.dialect.intPadding == .unknown \&\& ptrToRawUnion f.types insts b \&\&#' \
  'f.dialect.intPadding == .unknown && ptrToRawUnion' check tests/roadmap/enc-exactness/check.sh \
  ' differ: '

echo "== mutation (bd): a function with only a step on shared state is never concurrent (translator) ==" >&2
# address-reuse's release.zig: the functions that only unmap are memory functions again.
tree_mutation bd threads Air2Lean/Memory.lean \
  's#^          ((reached\.contains f\.name || nextReached\.contains f\.name) \&\&$#          (false \&\&#' \
  '          (false &&' check tests/roadmap/address-reuse/check.sh \
  ' differ: '

[ "$mutations_run" -gt 0 ] || { echo "error: selection ran no mutations" >&2; exit 1; }
[ "$all_detected" -eq 1 ]
