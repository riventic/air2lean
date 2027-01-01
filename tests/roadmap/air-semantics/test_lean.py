"""AIR semantics certificates (V01 slice): Lean-side checks.

Needs `lake build Proofs.<Ex>.AirCert Air2Lean.Main` (every committed certificate) first.
(a) RoundTrip.lean: each certificate's embedded `Func` is the decoded golden AIR.
(b) Mutations: a certificate whose embedded AIR differs from what the generated code does
    (one operator changed) no longer checks, at that function's theorem. The committed
    certificates are not vacuous.
(c) fixtures/caller (the 0.15.2 compiler export of caller/basic.zig, exports.json): a non-recursive
caller of a certified function (a path the committed
    examples do not exercise) gets `_complete` and `_eq`, and its fresh certificate checks.
(d) Slices and pointer arithmetic: the Zig 0.15.2 files of tests/golden/slices (the committed
    certificate is that of Zig 0.17.1) certify the expected functions, and the fresh certificate
    checks.
(e) PlacementCounterexample.lean: an extra block changes a later allocation's address, so a
    memory extension cannot relate a promoted local to a block; and a local allocated at its AIR
    `alloc` or at function entry gives different runs.
(f) Fresh recursive certificates use the compiled clique's actual motive order; replacing it
    with rendered declaration order fails. A present modeled-panic handler can break executable
    recursion without changing the complete original program's recursive cost classification.
fixtures/clique and fixtures/panic are hand-written schema-12 AIR (the profile of the caller export):
their panic handler calls back into the program with an argument, which no compiler emits.
(g) tests/roadmap/view-calls: functions that pass their slice parameters on to certified
    functions (recursive, with two slices, with a `try`) and recursive functions with loops certify,
    their fresh certificates check, and not over a mutated generated module.
(h) tests/roadmap/null-pointers: the functions on C and `allowzero` pointers certify, the fresh
    certificate checks, and its mutants do not.
(i) tests/roadmap/atomic-arms: the functions with one atomic op of each kind certify at every Zig
    version, and the fresh certificates at a little-endian and a big-endian target check.
(j) tests/roadmap/spawn-arms: the functions that spawn threads (two workers at once, one that spawns
    itself, one with several captured values, one with a captured struct, a detached thread) certify
    at every Zig version, and the fresh certificates of both spawn policies check. `SPAWN_MUTANTS`: a certificate does not check
    against generated code that spawns another function, passes another argument or has another
    dispatcher, nor does one whose targets never answer or are over the other policy.
    WholeProgram.lean: whole runs of `both` and `relay`, children included, are those of the generated
    program.
(k) tests/roadmap/struct-values: the functions on struct values certify, the fresh certificate
    checks, and its mutants (another field, swapped fields, a wrong field value) do not.
(l) Integer bit operations, overflow builtins and casts of `bool` (`BIT_FUNCTIONS`, of three fixtures):
    the functions certify at every exported Zig version, the fresh certificates check, and none of
    `BIT_MUTANTS` does.
(m) tests/roadmap/sync-arms: the functions with a call of each `std.Io` row of the thread model (futex waits
    and the wake, tasks of a group, its await and cancel, a cancelation point) certify, those with a captured
    struct or a word of another type are rejected with their reason, and none of `SYNC_MUTANTS` checks. The
    fresh certificates of Zig 0.17.1 (both spawn policies) and of s390x check. Those of 0.16.0 are generated and
    their certified functions compared, but not elaborated.
(n) `DISPATCH_MUTANTS`: the whole programs of SemArms.lean fail over an interpreter whose dispatcher (`Sem.runTask`)
    runs a task of a group as a thread of its own.
(o) tests/roadmap/union-values: the functions on tagged unions, optionals and enums certify at every
    exported Zig version, the fresh certificates of the last one check (in parts, `UNION_PARTS`), and
    not over a mutated generated module (`UNION_GEN_MUTATIONS`).
(p) tests/roadmap/array-values: the same for the functions on arrays, `@memset`, `@memcpy` and slicings
    (`ARRAY_PARTS`, `ARRAY_MUTANTS`).
(q) tests/roadmap/global-init/escape.zig: the functions on pointers into globals certify at every Zig version,
    the fresh certificate of the last one checks, and not over a generated module with another block or
    offset (`GLOBAL_MUTANTS`).
(r) certificate_check.py (the runner over the census's certificates) reports a good certificate as checked and
    a broken one with its failing theorems.
(s) places/places.zig: the accesses through bit-pointers and lane pointers, and packed structs as values and in
    memory, certify at every Zig version, both byte orders and both pointer widths, all these certificates check, and
    none over a mutated generated module (`PLACE_MUTANTS`, `PACKED_GEN_MUTATIONS`); so do the lanes at their own
    stride of vector-layouts/strided_lanes.zig (`PLACE_CELL_MUTANTS`).
(t) Translations with a model registry (docs/external-models.md, docs/interfaces.md): the functions certify at
    every Zig version, with the equation of each model that they call, and the fresh certificates of the last
    one check: over a program with models, and over one with an open interface, whose concurrent functions are
    for every environment (`Ext`). None of `REGISTRY_MUTANTS`, `MODEL_MUTANTS` and `MODEL_DEFINITIONS` checks.
(u) casts/casts.zig and casts017.zig: `@bitCast` from and to packed structs, in the same way as (s) (`CAST_MUTANTS`);
    compares/compares.zig and compares016.zig: `==`, `!=` and a `switch` (`COMPARE_MUTANTS`); constants/constants.zig
    and slices.zig: constants with pointers and slices in them as operands (`CONSTANT_MUTANTS`);
    errstores/errstores.zig: stores in memory of errors of declared sets (`ERR_STORE_MUTANTS`).
(v) The same as (l) for the functions on parts of a value behind a pointer (`PART_FUNCTIONS`, `PART_MUTANTS`).
(w) A call with an `Io` argument certifies and checks, and not without the equation of `Sem.valOk` at `Ty.io`
    (`IO_EQUATIONS`).

`--jobs N` runs the same checks with up to N Lean processes at once (default 1); most take 3 GB, some 5.5 GB.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
import re
import shutil
from pathlib import Path
import subprocess
import sys
import tempfile
import threading
import traceback

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / 'scripts'))
sys.path.insert(0, str(Path(__file__).resolve().parent))
import certificate_check  # noqa: E402
import lean_mutant  # noqa: E402
from mutation_kill_log import killed as log_kill  # noqa: E402

# This file and the fixture of the rejected bindings, as the kill ledger names them (Q02).
SELF = 'tests/roadmap/air-semantics/test_lean.py'
DEPS = certificate_check.census.load('lean-deps')
QUERY = certificate_check.census.load('certificate-query')
BINDING = 'tests/roadmap/air-semantics/CanonBinding.lean'

SHARED_LAYOUT = '''def shared_2 : @_root_.Air2Lean.Layout :=
(@_root_.Air2Lean.Layout.mk
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit SIZE)
(@_root_.instOfNatNat
(nat_lit SIZE))))
'''

# name -> (example, AIR text, mutated text, the theorem that must break, scope). The names are the
# designated mutants of assurance/mutation-map.json (V01; `sum-view-key` V02).
MUTATIONS = {
    'scale-mul-wrapping': ('Basic', '(.arith .mul .checked (.inst 0) (.inst 2))', '(.arith .mul .wrap (.inst 0) (.inst 2))', 'scale_step', 'def'),
    'absdiff-gt-as-lt': ('Basic', '(.cmp .gt (.inst 0) (.inst 1))', '(.cmp .lt (.inst 0) (.inst 1))', 'absDiff_step', 'def'),
    'clampadd-add-as-sub': ('Basic', '(.arith .add .sat (.inst 0) (.inst 1))', '(.arith .sub .sat (.inst 0) (.inst 1))', 'clampAdd_step', 'def'),
    'gcd-rem-as-divtrunc': ('Recursion', '(.div .rem (.inst 0) (.inst 1))', '(.div .divTrunc (.inst 0) (.inst 1))', 'gcd_step', 'def'),
    'iseven-ret-false': ('Recursion', '(.ret (.bool true))', '(.ret (.bool false))', 'isEven_step', 'def'),
    # The step policy table (`Eval.tickPolicies_of`): a function that is said to loop.
    'policy-loop-flag': ('Errors', 'theorem policies : program.tickPolicies =\n    #[("errors.digitOrZero", { loop := false, entry := false, frame := false })',
                         'theorem policies : program.tickPolicies =\n    #[("errors.digitOrZero", { loop := true, entry := false, frame := false })', 'policies', 'once'),
    # What it is composed of: a row without a callee, a row that says that the function uses memory, a table with a
    # recursive function, a function looked up at another one's place.
    'policy-row-callee': ('Errors', ' source_0\n    ⟨2, false, false, false, false, [1], [], [1]⟩',
                          ' source_0\n    ⟨2, false, false, false, false, [], [], [1]⟩', 'policies_row_0', 'once'),
    'policy-row-memory': ('Errors', ' source_2\n    ⟨0, false,', ' source_2\n    ⟨0, true,', 'policies_row_2', 'once'),
    'policy-table-recursive': ('Errors', ' policies_rows [] [] =\n    [⟨false,', ' policies_rows [] [] =\n    [⟨true,',
                               'policies_table', 'once'),
    'policy-lookup-place': ('Errors', 'lookup_of_place policies_names 0 rfl rfl', 'lookup_of_place policies_names 1 rfl rfl',
                            'lookup_digitOrZero', 'once'),
    # The equation of a call's answer (`Sem.answer_at`) at another name's place.
    'gen-equation-place': ('Errors', 'answer_at gen_names 0 rfl args', 'answer_at gen_names 1 rfl args', 'gen_at_0', 'once'),
    'callgen-equation-place': ('Pointers', 'answer_at callGen_names 0 rfl args', 'answer_at callGen_names 1 rfl args',
                               'callGen_at_0', 'once'),
    # The size of a layout that the functions share (`Reify.quote`): of an `i32`, 8 for 4 bytes.
    'shared-layout-size': ('Pointers', *(SHARED_LAYOUT.replace('SIZE', size) for size in '48'), 'air_bumpOpt_layouts', 'once'),
    # Memory: a field offset, a store's value, a pointer comparison, a load's address.
    'dueof-field-offset': ('Pointers', '(.fieldPtr (.inst 0) 1)', '(.fieldPtr (.inst 0) 2)', 'dueOf_step', 'def'),
    'swap-store-wrong-value': ('Pointers', '(.store (.inst 0) (.inst 3))', '(.store (.inst 0) (.inst 2))', 'swap_step', 'def'),
    'same-eq-as-ne': ('Pointers', '(.cmp .eq (.inst 0) (.inst 1))', '(.cmp .ne (.inst 0) (.inst 1))', 'same_step', 'def'),
    'writeflag-field-offset': ('Threads', '(.fieldPtr (.inst 0) 1)', '(.fieldPtr (.inst 0) 0)', 'writeFlag_step', 'def'),
    # A loop: the checked increment of the loop counter made wrapping. The loop's AIR also appears
    # in its field and loop lemmas, so the mutation goes everywhere: the iteration lemma breaks.
    'sumto-counter-wrapping': ('Pointers', '(.arith .add .checked (.inst 13) (.int 0 (1 : Int)))',
                               '(.arith .add .wrap (.inst 13) (.int 0 (1 : Int)))', 'sumTo_loop6_body', 'all'),
    # A pure function with a slice parameter (a view): its loop's sum, and the view's wiring.
    'sum-add-as-sub': ('Basic', '(.arith .add .checked (.inst 15) (.inst 16))', '(.arith .sub .checked (.inst 15) (.inst 16))',
                       'sum_loop7_body', 'all'),
    'sum-view-key': ('Basic', 'if k = 0 then some (a0.map (fun x => (Value.int ', 'if k = 1 then some (a0.map (fun x => (Value.int ',
                     'sum_loop7_body', 'once'),
    # Error unions: the test, and the error a function returns.
    'digitorzero-nonerr-as-err': ('Errors', '(.isNonErr (.inst 2))', '(.isErr (.inst 2))', 'digitOrZero_step', 'def'),
    'parsedigit-wrong-error': ('Errors', '(.errUnionErr 1 "NotDigit")', '(.errUnionErr 1 "Other")', 'parseDigit_step', 'def'),
    # Names: the block of an enum's first tag name, and that of an error's name.
    'colorname-wrong-block': ('Slices', '(.pair "slices.Color" 2)', '(.pair "slices.Color" 3)', 'colorName_step', 'def'),
    'failname-wrong-block': ('Slices', '(.pair "TooLong" 6)', '(.pair "TooLong" 5)', 'failName_step', 'def'),
    # Floats and vectors: an operation, the overflow check of a conversion, the scalar arm of a lane-wise
    # operation, and the two vectors of a `@select`.
    'lerp-add-as-sub': ('Floats', '(.arith .add .unchecked (.inst 0) (.inst 4))',
                        '(.arith .sub .unchecked (.inst 0) (.inst 4))', 'lerp_step', 'def'),
    'toi32-unchecked': ('Floatconv', '(.intFromFloat true (.inst 0))', '(.intFromFloat false (.inst 0))',
                        'toI32_step', 'def'),
    'udotwrap-mul-as-add': ('Vectors', '(.arith .mul .wrap (.inst 0) (.inst 1))',
                            '(.arith .add .wrap (.inst 0) (.inst 1))', 'uDotWrap_step', 'def'),
    'pick-lanes-swapped': ('Vectors', '(.select (.inst 0) (.inst 1) (.inst 2))',
                           '(.select (.inst 0) (.inst 2) (.inst 1))', 'pick_step', 'def'),
    # A tagged union's payload of another field of the same type, and a test of another tag; a null test.
    'area-other-field': ('Variants', '(.structFieldVal (.inst 0) 0)', '(.structFieldVal (.inst 0) 2)', 'area_step', 'def'),
    'isround-other-tag': ('Variants', '(.enumTag 3 (0 : Int))', '(.enumTag 3 (3 : Int))', 'isRound_step', 'def'),
    # The chain from the exported function to the canonical one, a mutant per link: the exported body, a step's
    # data (another ID, two IDs made one, a rewrite left out), the relation of the steps (an item read is no
    # equality), the step policies, and the names, which must be closed under calls.
    'raw-body-other-mode': ('Basic', '⟨4, 0, (.arith .mul .checked (.inst 0) (.inst 3))⟩',
                            '⟨4, 0, (.arith .mul .wrap (.inst 0) (.inst 3))⟩', 'raw_steps_0', 'once'),
    'raw-step-other-id': ('Basic', 'def rawSteps_3 : List Step := [(.rename (.node (.node (.node .nil 0 0 .nil) 1 1 (.node '
                          '.nil 2 5 .nil)) 3 2',
                          'def rawSteps_3 : List Step := [(.rename (.node (.node (.node .nil 0 0 .nil) 1 1 (.node '
                          '.nil 2 5 .nil)) 3 3', 'raw_steps_0', 'once'),
    'raw-step-ids-collapsed': ('Basic', 'def rawSteps_3 : List Step := [(.rename (.node (.node (.node .nil 0 0 .nil) 1 1 (.node '
                               '.nil 2 5 .nil)) 3 2',
                               'def rawSteps_3 : List Step := [(.rename (.node (.node (.node .nil 0 0 .nil) 1 1 (.node '
                               '.nil 2 2 .nil)) 3 2', 'raw_steps_0', 'once'),
    'raw-step-missing': ('Slices', 'def rawSteps_0 : List Step := [(.copies [2, 3, 4, 6]), ', 'def rawSteps_0 : List Step := [',
                         'raw_steps_0', 'once'),
    'raw-relation-too-strong': ('Slices', 'Step.chain .ub rawSteps_0 raw_0 ', 'Step.chain .eq rawSteps_0 raw_0 ',
                                'raw_steps_0', 'once'),
    'raw-policy-other': ('Basic', 'rawProgram.tickPolicies =\n    #[("basic.absDiff", { loop := false',
                         'rawProgram.tickPolicies =\n    #[("basic.absDiff", { loop := true', 'rawPolicies', 'once'),
    'raw-names-not-closed': ('Basic', "(callsTo false [\"debug.FullPanic((function 'defaultPanic')).outOfBounds\", "
                             '"basic.weightedTardiness"]) raw_6.', "(callsTo false [\"debug.FullPanic((function 'defaultPanic'))"
                             '.outOfBounds"]) raw_6.', 'raw_steps_1', 'once'),
    'lenor-null-as-nonnull': ('Slices', '(.isNonNull (.inst 0))', '(.isNull (.inst 0))', 'lenOr_step', 'def'),
}

# The functions of tests/roadmap/null-pointers that certify at Zig 0.17.1.
NULL_CERTIFIED = [f'nullpointers.{name}' for name in sorted((
    'addIsNull allowzeroAdd allowzeroAddress allowzeroManyAddress allowzeroNextPtr arrayAz arrayNonnull '
    'cAdd cElem cIndex cNull cRead cSub cZero castChecked errPtr errStore memcpyAz memsetAz memsetC mmioIsNull nextPtr nodeVal '
    'optCIsNull optIsNull optUnwrap optWrap sliceAz sliceC toOptional valPtr '
    # The generated code names the dictionaries of these: of a nullable pointer, and of an optional one (a flag
    # after the pointer), also in an array or a struct.
    'allowzeroStoreLoad arrayItem boxPtr nodeNext optStoreLoad storeLoad storedIsNull '
    # Casts from and to a `?*T`, the payload of one behind a pointer, a union's field and parent pointers.
    'boxSet fromOptional nodeRoundTrip optFromOrdinary optPayloadPtr parentFirst parentSecond').split())]
NULL_EXCLUDED = {'optEq': 'a comparison of values'}

# Mutants of that certificate, as in `MUTATIONS`: the offset of a C pointer read as the unsigned one
# of a many-item pointer, and the null test inverted.
NULL_MUTATIONS = {
    'cadd-offset-unsigned': ('"c"', '"many"', 'cAdd_step', 'def'),
    'cnull-isnull-as-nonnull': ('(.isNull (.inst 1))', '(.isNonNull (.inst 1))', 'cNull_step', 'def'),
}
# As in `STRUCT_GEN_MUTATIONS`: an optional nullable pointer loaded with the dictionary of one that is never null.
NULL_GEN_MUTATIONS = {
    'null-pointer-dictionary': ('Zig.Enc.optionWith (Zig.nullablePtrEnc); Zig.load',
                                'Zig.Enc.optionWith (inferInstance); Zig.load', 'optStoreLoad_step'),
}

# Values carried as bytes: the certified functions of tests/roadmap/undef-values, some reasons of the others, and the
# functions whose certificates Lean checks here, with those of `carried_parts` (certificate_check.py checks the rest).
CARRIED_CERTIFIED = [f'values.{name}' for name in sorted((
    'array arrayOf badArray badArrayOf badBranch badCopies badFilled badNested badNestedOf badOptional badParam badPointerArg '
    'badRefs badResult badScalar badStruct badStructOf badThrough badTupleOf badWhole branch bufOf complete lenOf nested nestedOf '
    'okArray okArrayOf okBranch okFilled okNested okNestedOf okOptional okParam okPointerArg okRefs okResult okStruct okStructOf '
    'okThrough okTried okTupleOf optional pass refs result scalar state stateOf through tried tupleOf whole').split())]
CARRIED_EXCLUDED = {'callBad': 'of which only some carry a value as bytes', 'okField': 'a byte local',
                    'okChoice': '`unionTag` of a value carried as bytes',
                    'optionalOf': '`wrapOptional` of a value carried as bytes, of operands known only at run time'}
CARRIED_CHECKED = 'array badArray bufOf lenOf nested okNested okStruct okThrough state through'.split()
# Mutants of those certificates, as in `MUTATIONS`: another field, and the flag of a carried optional inverted.
CARRIED_MUTATIONS = {
    'carried-field-index': ('(.structFieldVal (.inst 0) 2)', '(.structFieldVal (.inst 0) 0)', 'lenOf_step', 'def'),
    'carried-flag-inverted': ('(.isNonNull (.inst 0))', '(.isNull (.inst 0))', 'optBuf_step', 'def'),
}
# As in `STRUCT_GEN_MUTATIONS`: a copy that is one value, so an undefined item makes all of it undefined; a part read
# at another offset; and the flag of a carried error union inverted.
CARRIED_GEN_MUTATIONS = {
    'carried-copy-whole': ('Zig.Bytes.Copy.items 3 1 (Zig.Bytes.Copy.leaf (BitVec 8))',
                           'Zig.Bytes.Copy.leaf (Vector (BitVec 8) 3)', 'array_step'),
    'carried-part-offset': ('Zig.Bytes.get (BitVec 16) i0 16', 'Zig.Bytes.get (BitVec 16) i0 0', 'okNested_step'),
    'carried-error-inverted': ('Zig.isNonErr <$> Zig.Bytes.errUnion', 'Zig.isErr <$> Zig.Bytes.errUnion', 'errLen_step'),
}

# CanonBinding.lean's wrong canonical functions, which the native binding must reject (V02's
# designated mutants): ledger name -> the line the fixture prints for the rejection.
BINDING_MUTANTS = {
    'debug-wrong-live-id': 'native-debug-binding: wrong live ID rejected',
    'debug-wrong-nested-body': 'native-debug-binding: wrong nested body rejected',
    'debug-wrong-layout': 'native-debug-binding: wrong layout rejected',
    'debug-wrong-function-metadata': 'native-debug-binding: wrong function metadata rejected',
    'debug-wrong-offset': 'native-debug-binding: wrong offset rejected',
    'debug-wrong-global-initializer': 'native-debug-binding: wrong global initializer rejected',
    'debug-one-bad-item': 'native-debug-binding: one bad item rejected',
    'renumber-collapsed-ids': 'native-renumber-binding: collapsed IDs rejected',
    'renumber-wrong-operand': 'native-renumber-binding: wrong operand rejected',
    'renumber-wrong-function-metadata': 'native-renumber-binding: wrong function metadata rejected',
}

# The certificate embeds each function's AIR once, as a `source_<i>` term over its shared parts printed with explicit
# names (`@_root_.Air2Lean.Op.arith …`); loop lemmas restate a body in the short form above.
# `explicit` renders a short-form mutation text in the embedded term's syntax: every argument of
# an application on a line of its own (`Reify.term`; one long line made the `.ilean` writer slow).
CTOR_TYPES = {
    'Op': ('arith', 'cmp', 'div', 'ret', 'fieldPtr', 'structFieldVal', 'store', 'isNonErr', 'isErr', 'isNull',
           'isNonNull', 'select', 'intFromFloat'),
    'ArithOp': ('mul', 'add', 'sub'), 'Mode': ('checked', 'wrap', 'sat', 'unchecked'),
    'CmpOp': ('gt', 'lt', 'eq', 'ne'), 'DivOp': ('rem', 'divTrunc'),
    'Val': ('inst', 'bool', 'int', 'enumTag', 'errUnionErr'),
}
CTOR_TYPE = {ctor: ty for ty, ctors in CTOR_TYPES.items() for ctor in ctors}


def explicit(short):
    tokens = re.findall(r'"[^"]*"|\(\d+ : Int\)|[()]|[^\s()]+', short)
    pos = 0

    def term():
        nonlocal pos
        tok = tokens[pos]
        pos += 1
        if tok == '(':
            head = term()
            args = []
            while tokens[pos] != ')':
                args.append(term())
            pos += 1
            return '(' + '\n'.join([head] + args) + ')'
        if tok == '.pair':
            # A name and its block (`NameBlocks`).
            return '@_root_.Prod.mk\n@_root_.String\n@_root_.Nat'
        if tok.startswith('.'):
            return f'@_root_.Air2Lean.{CTOR_TYPE[tok[1:]]}.{tok[1:]}'
        if tok in ('true', 'false'):
            return f'@_root_.Bool.{tok}'
        if tok.startswith('"'):
            return tok
        if tok.endswith(': Int)'):
            n = tok[1:].split()[0]
            return f'(@_root_.OfNat.ofNat\n@_root_.Int\n(nat_lit {n})\n(@_root_.instOfNat\n(nat_lit {n})))'
        assert tok.isdigit(), (short, tok)
        return f'(@_root_.OfNat.ofNat\n@_root_.Nat\n(nat_lit {tok})\n(@_root_.instOfNatNat\n(nat_lit {tok})))'

    rendered = term()
    assert pos == len(tokens), short
    return rendered


def source_block(source, fn, text):
    """The span of the quotation that has `text` for the function `fn`: the `source_<i>` that `air_<fn>` names, or a
    `shared_<k>` that it names."""
    todo = re.findall(rf'^def air_{re.escape(fn)} : _root_\.Air2Lean\.Func := (source_\d+)$', source, re.M)
    blocks = {}
    while todo:
        if (name := todo.pop()) not in blocks:
            start = source.index(f'def {name} : ')
            blocks[name] = start, source.index('\n\n', start)
            todo += re.findall(r'\bshared_\d+\b', source[slice(*blocks[name])])
    found = [span for span in blocks.values() if text in source[slice(*span)]]
    assert len(found) == 1, (fn, text, len(found))
    return found[0]


LEAN_SLOTS = threading.Semaphore(1)  # `--jobs`: how many Lean processes run at once


def lake_env(*command):
    with LEAN_SLOTS:
        return subprocess.run(['lake', 'env', *command], cwd=ROOT, capture_output=True, text=True, timeout=1800)


BUILT, BUILD_LOCK = set(), threading.Lock()


# Seconds for one translation with its certificate. That compiles the generated module (view-calls: minutes), and
# waits while `build_imports` builds.
TRANSLATE_TIMEOUT = 1800


def build_imports(path):
    """Lake builds the library modules that `path` imports: a generated module or certificate imports some that
    nothing else of a checkout has built (the OS rows, the rules of one kind of value). Not while a translation beside it
    queries the compiler over the same library (scripts/certificate-query.py)."""
    with BUILD_LOCK:  # Lake has no lock of its own
        if missing := sorted(m for m in DEPS.imports(path) - BUILT if m.split('.')[0] in DEPS.lib_roots()):
            with QUERY.library_lock(ROOT, exclusive=True):
                subprocess.run(['lake', 'build', *missing], cwd=ROOT, check=True)
            BUILT.update(missing)


def together(calls):
    """Run the independent `calls` (a function and its arguments), whose Lean processes share `LEAN_SLOTS`.
    After all have ended, the failures are printed and the first one is raised."""
    with ThreadPoolExecutor(len(calls)) as pool:
        failures = [e for done in [pool.submit(*call) for call in calls] if (e := done.exception())]
    for failure in failures[1:]:
        traceback.print_exception(failure)
    if failures:
        raise failures[0]


def lean(path):
    build_imports(path)
    return lake_env('lean', str(path))


def run_certificate(cert, tmp, *flags):
    """`lean` on `cert`, which may import the modules compiled into `tmp`."""
    build_imports(cert)
    return lake_env('sh', '-c', 'LEAN_PATH="$1:$LEAN_PATH"; shift; exec lean "$@"', 'sh', str(tmp), *flags, str(cert))


def check_certificate(cert, tmp):
    check = run_certificate(cert, tmp)
    assert check.returncode == 0, check.stdout + check.stderr
    return check


def check_module(gen, cert, tmp):
    """Compile the generated module `gen` into `tmp`, then kernel-check the certificate `cert`."""
    compile_module(gen, tmp)
    check_certificate(cert, tmp)


def compile_module(module, tmp):
    olean = run_certificate(module, tmp, f'--root={tmp}', '-o', str(module.with_suffix('.olean')))
    assert olean.returncode == 0, olean.stdout + olean.stderr


def check_native_binding():
    fixture = ROOT / 'tests/roadmap/air-semantics/CanonBinding.lean'
    result = lake_env('lean', '--run', str(fixture))
    assert result.returncode == 0, result.stdout + result.stderr
    lines = result.stdout.splitlines()
    assert lines[0] == 'native-debug-binding: 17 complete snapshots checked', result.stdout
    # A wrong debug-ID snapshot is rejected. `renumber`: an injective renaming binds; a collapsed
    # ID, a changed operand or changed metadata keeps it trusted (fail closed).
    assert lines.count('native-renumber-binding: injective renaming bound') == 1, result.stdout
    for line in BINDING_MUTANTS.values():
        assert lines.count(line) == 1, result.stdout
    assert json.loads(lines[-1]) == dict(kind='canon-debug-native-binding', version=1,
                                      functions=17, changed=True), result.stdout
    log_kill(BINDING, list(BINDING_MUTANTS), SELF)
    print(result.stdout, end='')


SLICES_CERTIFIED = ['slices.at', 'slices.bump', 'slices.bumpAt', 'slices.clear', 'slices.colorName', 'slices.copy',
                    'slices.copyWithin', 'slices.factorial', 'slices.failName', 'slices.fill',
                    'slices.indexOfScalar', 'slices.lenOr', 'slices.localArr', 'slices.prevItem', 'slices.second',
                    'slices.subZ', 'slices.sumMid', 'slices.sumSlice', 'slices.sumZ', 'slices.total']


def reject_mutant(name, source, old, new, theorem, scope, tmp):
    """The certificate `source` with `old` replaced by `new` fails, first at `theorem`."""
    if scope == 'once':
        # A text that occurs once in the certificate (a view's key).
        assert source.count(old) == 1, (name, theorem, old)
        mutated = source.replace(old, new)
    else:
        # Mutate the theorem's own function where the certificate embeds its AIR (`source_block`).
        fn = re.sub(r'_(step|loop\d+_body)$', '', theorem)
        start_def, end_def = source_block(source, fn, explicit(old))
        block = source[start_def:end_def]
        assert block.count(explicit(old)) == 1, (name, fn, old)
        mutated = source[:start_def] + block.replace(explicit(old), explicit(new)) + source[end_def:]
        # A function with structs restates its body in `air_<fn>_body` (`rfl`), which the step rewrites by:
        # mutate that copy too, or the two copies disagree before the step is reached.
        fact = mutated.find(f'theorem air_{fn}_body ')
        if scope == 'def' and fact >= 0:
            end_fact = mutated.index(' := rfl', fact)
            body = mutated[fact:end_fact]
            assert body.count(old) == 1, (name, fn, old)
            mutated = mutated[:fact] + body.replace(old, new) + mutated[end_fact:]
        if scope == 'all':
            # A function with loops restates its AIR in its body and loop lemmas: mutate
            # every copy too, so only the generated code disagrees with the AIR.
            assert mutated.count(old) >= 2, (name, theorem, old)
            mutated = mutated.replace(old, new)
    reject_first(name, mutated, theorem, tmp)


def reject_first(name, mutated, theorem, tmp):
    """The certificate `mutated` fails against the generated module in `tmp`, first at `theorem`."""
    mutant = tmp / f'Mutant-{name}.lean'
    mutant.write_text(mutated)
    result = run_certificate(mutant, tmp)
    output = result.stdout + result.stderr
    assert result.returncode != 0, f'mutant {name} ({theorem}) still checks'
    lines = mutated.splitlines()
    start = next(i for i, l in enumerate(lines) if l.removeprefix('@[local air_sem] ').startswith(f'theorem {theorem} '))
    end = next(i for i in range(start + 1, len(lines)) if lines[i] == '')
    errors = [int(l.split(':')[1]) for l in output.splitlines()
              if l.startswith(str(mutant)) and ': error' in l]
    assert errors and all(start < n <= end + 1 for n in errors[:1]), (theorem, errors, output[:2000])
    log_kill(SELF, name, SELF)
    print(f'mutant {name}: {theorem} rejected')


def certify(binary, air, tmp, namespace, prefix, *flags):
    """The generated module and the certificate of the AIR in `air`, and the certified functions."""
    gen, cert = tmp / f'{namespace}Gen.lean', tmp / f'{namespace}Cert.lean'
    result = subprocess.run([str(binary), str(air), '-o', str(gen), '--namespace', namespace, '--prefix', prefix,
                             '--air-certificate', str(cert), '--air-certificate-import', gen.stem, *flags],
                            capture_output=True, text=True, timeout=TRANSLATE_TIMEOUT)
    assert result.returncode == 0, result.stdout + result.stderr
    return gen, cert, re.findall(r'`([^`]+)`', re.search(r'^/-! Certified: (.*)$', cert.read_text(), re.M)[1])


def check_null_pointers(binary, tmp):
    air = ROOT / 'tests/roadmap/null-pointers/air/0.17.1'
    gen, cert, certified = certify(binary, air, tmp, 'NullPointers', 'nullpointers.')
    assert certified == NULL_CERTIFIED, certified
    for name, reason in NULL_EXCLUDED.items():
        assert re.search(rf'^\* `nullpointers\.{name}`: .*{reason}', cert.read_text(), re.M), (name, reason)
    check_module(gen, cert, tmp)
    print(f'null pointers: {len(certified)} certified functions check')
    # The mutants run on a certificate of their own functions only, which is much smaller.
    few = tmp / 'null-pointers-mutated'
    few.mkdir()
    for fn in {m[2].removesuffix('_step') for m in [*NULL_MUTATIONS.values(), *NULL_GEN_MUTATIONS.values()]}:
        shutil.copy(air / f'nullpointers.{fn}.json', few)
    gen, cert, _ = certify(binary, few, tmp, 'NullMutants', 'nullpointers.')
    check_module(gen, cert, tmp)
    together([(reject_mutant, name, cert.read_text(), *mutation, tmp) for name, mutation in NULL_MUTATIONS.items()]
             + [(reject_generated_first, name, gen, cert, *mutation, tmp)
                for name, mutation in NULL_GEN_MUTATIONS.items()])


def carried_parts(air, out):
    """AIR in which a function reads the parts of a carried optional and error union, from the export of undef-values:
    the roots `badOptional` and `okResult` take as a parameter what they get from a call, and a caller passes a value
    with an undefined part, so that the translator carries the parameter as bytes."""
    def param(term):
        if isinstance(term, dict):
            return {'inst': 0} if term == {'inst': 4} else {k: param(v) for k, v in term.items()}
        return [param(v) for v in term] if isinstance(term, list) else term
    for source, name, whole, form in (('badOptional', 'optBuf', '?values.State', 'some'),
                                      ('okResult', 'errLen', 'error{Big,Small}!values.State', 'payload')):
        func = json.loads((air / f'values.{source}.json').read_text())
        block = next(i for i in func['body'] if i['tag'] == 'block')
        block['body'] = [i for i in block['body'] if i['tag'] != 'call']
        assert func['body'][0]['tag'] == 'arg'
        body = [{'id': 0, 'tag': 'arg', 'ty': 4, 'param': 0}, *param(func['body'][1:])]
        func['types'][5]['name'] = f'fn ({whole}) u32'
        del func['export']
        s, buf, length = (field['ty'] for field in func['types'][3]['fields'])
        state = {'ty': 3, 'elems': [{'ty': s, 'elems': [{'ty': 1, 'val': '1'}, {'ty': 1, 'val': '2'}]},
                                    {'ty': buf, 'undef': True}, {'ty': length, 'val': '3'}]}
        call = {'id': 0, 'tag': 'call', 'ty': 1, 'args': [{'ty': 4, form: state}],
                'callee': {'ty': 5, 'func': f'values.{name}', 'module': 'root', 'noreturn': False}}
        caller = [call, {'id': 1, 'tag': 'ret_safe', 'ty': 6, 'args': [{'inst': 0}]}]
        for f in ({**func, 'name': f'values.{name}', 'params': [4], 'body': body},
                  {**func, 'name': f'values.{name}Of', 'params': [], 'body': caller}):
            (out / f"{f['name']}.json").write_text(json.dumps(f))


def check_carried(binary, tmp):
    """Certificates of functions with values that are carried as bytes (`Air2Lean/SemCarried.lean`)."""
    air = ROOT / 'tests/roadmap/undef-values/air/0.17.1'
    _, cert, certified = certify(binary, air, tmp, 'UndefValues', 'values.')
    text = cert.read_text()
    assert certified == CARRIED_CERTIFIED, certified
    for name, reason in CARRIED_EXCLUDED.items():
        assert re.search(rf'^\* `values\.{name}`: .*{re.escape(reason)}', text, re.M), (name, reason)
    # The functions for which the certificate trusts `Sem.carryProgram`: `complete` has no carried value.
    listed = text[text.index('Values with undefined parts, carried as bytes'):].split('\n\n')[1]
    assert '* `values.through`' in listed and '`values.complete`' not in listed, listed
    few = tmp / 'carried'
    few.mkdir()
    carried_parts(air, few)
    for fn in CARRIED_CHECKED:
        shutil.copy(air / f'values.{fn}.json', few)
    gen, cert, certified = certify(binary, few, tmp, 'CarriedMutants', 'values.')
    parts = ['errLen', 'errLenOf', 'optBuf', 'optBufOf']
    assert certified == [f'values.{fn}' for fn in sorted([*CARRIED_CHECKED, *parts])], certified
    check_module(gen, cert, tmp)
    print(f'carried values: {len(certified)} certified functions check')
    together([(reject_mutant, name, cert.read_text(), *mutation, tmp) for name, mutation in CARRIED_MUTATIONS.items()]
             + [(reject_generated_first, name, gen, cert, *mutation, tmp)
                for name, mutation in CARRIED_GEN_MUTATIONS.items()])


def check_slices(binary, tmp):
    air = tmp / 'slices-0.15.2'
    air.mkdir()
    for path in sorted((ROOT / 'tests/golden/slices/air').glob('*.json')):
        if json.loads(path.read_text())['zig_version'] == '0.15.2':
            shutil.copy(path, air / path.name)
    gen, cert, certified = certify(binary, air, tmp, 'Slices', 'slices.')
    assert certified == SLICES_CERTIFIED, certified
    check_module(gen, cert, tmp)
    print(f'slices: {len(certified)} certified functions check')


def check_caller(binary, tmp):
    gen, cert = tmp / 'CallerGen.lean', tmp / 'CallerCert.lean'
    result = subprocess.run([str(binary), str(ROOT / 'tests/roadmap/air-semantics/fixtures/caller'),
                             '-o', str(gen), '--namespace', 'Caller', '--prefix', 'basic.',
                             '--air-certificate', str(cert), '--air-certificate-import', 'CallerGen'],
                            capture_output=True, text=True, timeout=TRANSLATE_TIMEOUT)
    assert result.returncode == 0, result.stderr
    text = cert.read_text()
    for name in ('scale_run', 'scaleTwice_sound', 'scaleTwice_complete', 'scaleTwice_eq'):
        assert f'theorem {name} ' in text, name
    check_module(gen, cert, tmp)
    print('caller fixture: scaleTwice_eq checks')


def check_runner(binary, tmp):
    """certificate_check.py on the caller fixture: its certificate checks; with another operator in the AIR of
    `scale`, `scale` fails, and so does its caller, whose equality rests on it. Likewise in parts, where the failed
    theorem is in an earlier module than what uses it, and for a proof by `sorry`."""
    env, old, new = certificate_check.lean_env(), *MUTATIONS['scale-mul-wrapping'][1:3]

    def broken(text):
        return text.replace(explicit(old), explicit(new), 1)

    def unproved(text):
        return re.sub(r'(?m)^(theorem lookup_basic_scale : .* :=)\n.*', r'\1 sorry', text)
    whole = certificate_check.PART_WEIGHT
    for name, change, weight, failing in (
            ('good', str, whole, ()), ('broken', broken, whole, ('basic_scale_step',)),
            ('parts-good', str, 20_000, ()), ('parts-broken', broken, 20_000, ('basic_scale_step',)),
            ('parts-sorry', unproved, 20_000, ('lookup_basic_scale', 'basic_scale_run'))):
        directory = tmp / f'runner-{name}'
        directory.mkdir()
        gen, cert = certificate_check.files_of(directory)
        result = subprocess.run([str(binary), str(ROOT / 'tests/roadmap/air-semantics/fixtures/caller'), '-o', str(gen),
                                 '--namespace', certificate_check.NAMESPACE, '--air-certificate', str(cert),
                                 '--air-certificate-import', certificate_check.GEN],
                                capture_output=True, text=True, timeout=TRANSLATE_TIMEOUT)
        assert result.returncode == 0, result.stderr
        text = change(cert.read_text())
        assert (text == cert.read_text()) == (not failing), name
        cert.write_text(text)
        output = directory / 'result.json'
        with LEAN_SLOTS:
            run = subprocess.run(certificate_check.command_of(directory, output, certificate_check.MEMORY_MIB,
                                                             weight), cwd=ROOT, env=env, capture_output=True,
                                 text=True, timeout=1800)
        assert run.returncode == 0, run.stdout + run.stderr
        record = json.loads(output.read_text())
        assert (len(record['parts']) > 2) == name.startswith('parts'), record
        found = certificate_check.verdict(text, record)
        if failing:
            assert {*failing} <= {*found['basic.scale']} and 'basic_scaleTwice_eq' in found['basic.scaleTwice'], found
        else:
            assert found == {'basic.scale': [], 'basic.scaleTwice': []}, (found, record['errors'])
    print('certificate_check.py: a good certificate checks, a broken one is reported, whole and in parts')


def translate_fixture(binary, tmp, fixture, namespace):
    gen, cert = tmp / f'{namespace}Gen.lean', tmp / f'{namespace}Cert.lean'
    result = subprocess.run([str(binary), str(ROOT / 'tests/roadmap/air-semantics/fixtures' / fixture),
                             '-o', str(gen), '--namespace', namespace, '--prefix', f'{fixture}.',
                             '--air-certificate', str(cert),
                             '--air-certificate-import', gen.stem],
                            capture_output=True, text=True, timeout=1800)
    assert result.returncode == 0, result.stdout + result.stderr
    return gen, cert


def compiler_metadata(gen, tmp):
    """Read facts from the freshly compiled Gen through the existing Assurance helper."""
    marker = 'AIR2LEAN_FIXPOINT_JSON:'
    query = tmp / f'{gen.stem}Facts.lean'
    query.write_text(f'import tools.Assurance\nimport {gen.stem}\n'
                     'run_meta do\n'
                     f'  let result ← Air2Lean.Assurance.partialFixpointData #["{gen.stem}"]\n'
                     f'  liftM <| IO.println ("{marker}" ++ result.compress)\n')
    result = check_certificate(query, tmp)
    payloads = [line[len(marker):] for line in result.stdout.splitlines() if line.startswith(marker)]
    assert len(payloads) == 1, result.stdout
    return json.loads(payloads[0])['fixpoint_groups']


def check_clique_order(binary, tmp):
    gen, cert = translate_fixture(binary, tmp, 'clique', 'Clique')
    source = cert.read_text()
    names = ['aB', 'bC', 'cA']
    for name in names:
        for suffix in ('sound', 'complete', 'eq'):
            assert f'theorem {name}_{suffix} ' in source, (name, suffix)
    check_module(gen, cert, tmp)
    definitions = r'^def (' + '|'.join(re.escape(name) for name in names) + r') '
    rendered = [f'Clique.{name}' for name in re.findall(definitions, gen.read_text(), re.M)]
    groups = compiler_metadata(gen, tmp)
    assert len(groups) == 1, groups
    group = groups[0]
    actual = [member['name'] for member in group['members']]
    assert len(rendered) == len(actual) == len(names) and set(actual) == set(rendered), (rendered, actual)
    # B's first branch calls present panic handler H, whose original body calls C. The
    # complete Program follows B→H→C→A; panic lowering removes B→H, leaving the actual
    # three-member executable clique. The two existing graph passes expose this mismatch.
    assert rendered != actual, (rendered, actual)
    lines, changed = source.splitlines(keepends=True), []
    for induction in group['inductions']:
        roles = induction['members']
        assert [role['name'] for role in roles] == actual, induction
        guessed = dict(zip(rendered, roles))
        labels = {role['motive']['name']: guessed[role['name']]['motive']['name'] for role in roles}
        pattern = r'\((' + '|'.join(re.escape(label) for label in labels) + r') :='
        matching = [i for i, line in enumerate(lines)
                    if line.lstrip().startswith(f'apply {induction["name"]} ')]
        assert len(matching) == 1, (induction['name'], matching)
        index = matching[0]
        mutated, count = re.subn(pattern, lambda match: f'({labels[match[1]]} :=', lines[index])
        assert count == len(names) and mutated != lines[index], (induction['name'], lines[index])
        lines[index] = mutated
        changed.append(index + 1)
    assert len(changed) == len(names), changed
    mutant = tmp / 'CliqueGuessedOrder.lean'
    mutant.write_text(''.join(lines))
    result = run_certificate(mutant, tmp)
    output = result.stdout + result.stderr
    errors = [int(line.split(':')[1]) for line in output.splitlines()
              if line.startswith(str(mutant) + ':') and ': error' in line]
    assert result.returncode != 0 and errors and errors[0] in changed, output
    log_kill(SELF, 'clique-guessed-motive-order', SELF)
    print(f'clique: rendered {rendered}, compiler {actual}; guessed motive order rejected')


# Functions of slices that call: equal to the program, recursive or not.
VIEW_CALLS = ['alternate', 'chainsFrom', 'countFrom', 'countTwo', 'digitRuns', 'digitSum', 'equal', 'evenFrom',
              'firstDigit', 'oddFrom']

# The functions in `Zig.MemM` that call one of them, or each other (Air2Lean/SemCallers.lean).
VIEW_CALLERS = ['countAll', 'countDown', 'countEither', 'countHalves', 'countHalvesRest', 'countNext', 'countStored',
                'cycleFirst', 'cycleSecond', 'cycleThird', 'digitStored', 'digitsDown', 'halve', 'loopDown',
                'nestedDown', 'roundFirst', 'roundSecond', 'runsDown']

# The fixture in parts, each with its callees: a certificate also quotes and classifies its whole
# program, and one of all functions needs 9 GB.
VIEW_PARTS = [
    ['alternate', 'countAll', 'countDown', 'countEither', 'countFrom', 'countHalves', 'countHalvesRest', 'countNext',
     'countStored', 'countTwo', 'cycleFirst', 'cycleSecond', 'cycleThird', 'evenFrom', 'halve', 'oddFrom'],
    ['digit', 'digitStored', 'digitSum', 'digitsDown', 'equal', 'firstDigit', 'startsWith'],
    # The recursive functions with loops.
    ['branches', 'chainsFrom', 'digit', 'digitRuns', 'loopDown', 'nestedDown', 'roundFirst', 'roundSecond', 'runsDown'],
]

# Mutants of the generated module, in the loop of a recursive function: name -> (function, text,
# mutated text, the theorems that must fail). The loop's equation and the bound of the least
# solution (`_least`) each reject it.
GEN_MUTATIONS = {
    'recursive-loop-add-as-sub': ('nestedDown', 'Zig.addWrap i25 i26', 'Zig.subWrap i25 i26',
                                  ['nestedDown_loop19_body', 'nestedDown_least']),
    'recursive-view-loop-drops-increment': ('chainsFrom', 'Zig.addSat false i30 i34', 'Zig.addSat false i30 i33',
                                            ['chainsFrom_loop7_body', 'chainsFrom_least']),
}


VIEW_AIR = ROOT / 'tests/roadmap/view-calls/air/0.17.1'


def certify_part(binary, names, tmp, namespace):
    """The generated module and the certificate of the functions `names` of the fixture."""
    air = tmp / f'{namespace}-air'
    air.mkdir()
    for name in names:
        shutil.copy(VIEW_AIR / f'view_calls.{name}.json', air)
    gen, cert, certified = certify(binary, air, tmp, namespace, 'view_calls.')
    assert certified == [f'view_calls.{name}' for name in names], certified
    return gen, cert


def check_view_calls(binary, tmp):
    _, cert, certified = certify(binary, VIEW_AIR, tmp, 'ViewCalls', 'view_calls.')
    text = cert.read_text()
    assert certified == sorted(path.stem for path in VIEW_AIR.glob('*.json')), certified
    assert certified == sorted({f'view_calls.{name}' for part in VIEW_PARTS for name in part}), certified
    for name in VIEW_CALLS:
        assert f'theorem {name}_run ' in text and f'theorem {name}_view ' in text, name
    for name in VIEW_CALLERS:
        assert f'theorem {name}_run ' in text and f'theorem {name}_callee ' in text, name
    # `branches` has no memory and no slice. No function has one direction only.
    assert re.findall(r'^theorem (\w+)_sound ', text, re.M) == ['branches'], 'a `_sound` theorem'
    assert 'theorem branches_eq ' in text
    # `equal` passes its two slices on in both orders: two calls of one callee.
    assert '[⟨"view_calls.startsWith", [(0, 0), (1, 1)]⟩, ⟨"view_calls.startsWith", [(0, 1), (1, 0)]⟩]' in text
    for i, part in enumerate(VIEW_PARTS):
        check_module(*certify_part(binary, part, tmp, f'ViewPart{i}'), tmp)
    print('view calls: certificates of functions that pass their slices on check')
    for i, (name, mutation) in enumerate(GEN_MUTATIONS.items()):
        reject_generated(binary, name, *mutation, tmp, f'GenMutant{i}')


def reject_generated(binary, name, fn, old, new, lemmas, tmp, namespace):
    """The certificate of `fn` alone fails at each of `lemmas` over the module with `old` as `new`. Over
    the unchanged module `check_view_calls` checks the same theorems."""
    gen, cert = certify_part(binary, [fn], tmp, namespace)
    text = gen.read_text()
    assert text.count(old) == 1, (name, old, text)
    gen.write_text(text.replace(old, new))
    compile_module(gen, tmp)
    failed = failed_theorems(cert, run_certificate(cert, tmp))
    assert set(lemmas) <= failed, (name, failed)
    log_kill(SELF, name, SELF)
    print(f'generated mutant {name}: {", ".join(lemmas)} rejected')


def failed_theorems(cert, result):
    """The theorems of the certificate `cert` in which its run `result` has an error."""
    lines, failed = cert.read_text().splitlines(), set()
    for line in (result.stdout + result.stderr).splitlines():
        if line.startswith(f'{cert}:') and ': error' in line:
            at = int(line.split(':')[1])
            failed.add(next(m[1] for l in reversed(lines[:at]) if (m := re.match(r'(?:private )?theorem (\S+)', l))))
    return failed


# The functions of tests/roadmap/struct-values without a certificate, and why: a word of the reason.
STRUCT_EXCLUDED = {'where': 'error of a declared set'}
# Each export: what it leaves out, and whether its certificate is elaborated here. Before 0.16.0 the
# padding of a `bool` and of an odd-width integer is not checked, so 0.14.1 has other dictionaries.
STRUCT_EXPORTS = {
    'air/0.14.1': (STRUCT_EXCLUDED, True), 'air/0.15.2': (STRUCT_EXCLUDED, False),
    'air/0.16.0': (STRUCT_EXCLUDED, False), 'air-s390x': (STRUCT_EXCLUDED, True),
    'air/0.17.1': (STRUCT_EXCLUDED, True),
}

# Mutants of that certificate, as in `MUTATIONS`: another field read, another field of a struct in memory, and
# another field of a register local (`swapped` sets its result field by field).
STRUCT_MUTATIONS = {
    'struct-wrong-field': ('(.structFieldVal (.inst 0) 1)', '(.structFieldVal (.inst 0) 0)', 'width_step', 'def'),
    'struct-put-other-field': ('(.fieldPtr (.inst 0) 0)', '(.fieldPtr (.inst 0) 1)', 'put_step', 'def'),
    'struct-path-other-field': ('(.fieldPtr (.inst 1) 1)', '(.fieldPtr (.inst 1) 0)', 'swapped_step', 'def'),
}

# Mutants of the generated code that the certificate is about: name -> (old, new, the first theorem
# that must break). A struct made of its values in the wrong order, one made of a wrong value, a
# struct of another type passed on, a store to the other field of a local, and the two fields' offsets
# exchanged in the memory dictionary.
STRUCT_GEN_MUTATIONS = {
    'struct-swapped-fields': ('{ lo := i1, hi := i2 : Range }', '{ lo := i2, hi := i1 : Range }', 'between_step'),
    'struct-wrong-value': ('hi := (9 : BitVec 32) }', 'hi := (8 : BitVec 32) }', 'origin_step'),
    'struct-field-of-other': ('let i7 ← pure ((i6).x)', 'let i7 ← pure ((i6).y)', 'reach_step'),
    'struct-local-other-field': ('{ s.local1 with y := i6 }', '{ s.local1 with x := i6 }', 'swapped_step'),
    'struct-swapped-offsets': (
        '({ lo := t.1, hi := t.2 } : Range)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (BitVec 32)) (Zig.Enc.Parts.last 4 ',
        '({ lo := t.1, hi := t.2 } : Range)) (Zig.Enc.Parts.cons 4 (inferInstance : Zig.Enc (BitVec 32)) (Zig.Enc.Parts.last 0 ',
        'air_reset_stored2'),
}


def reject_generated_first(name, gen, cert, old, new, theorem, tmp):
    """The generated module `gen` with `old` replaced by `new` has no certificate: `cert` fails, first at `theorem`."""
    source = gen.read_text()
    assert source.count(old) == 1, (name, old)
    here = tmp / f'gen-{name}'
    here.mkdir()
    mutant = here / gen.name
    mutant.write_text(source.replace(old, new))
    compile_module(mutant, here)
    result = run_certificate(cert, here)
    output = result.stdout + result.stderr
    assert result.returncode != 0, f'mutant {name} ({theorem}) still checks'
    lines = cert.read_text().splitlines()
    start = next(i for i, l in enumerate(lines) if l.startswith(f'theorem {theorem} '))
    end = next(i for i in range(start + 1, len(lines)) if lines[i] == '')
    errors = [int(l.split(':')[1]) for l in output.splitlines() if l.startswith(str(cert)) and ': error' in l]
    assert errors and start < errors[0] <= end + 1, (theorem, errors, output[:2000])
    log_kill(SELF, name, SELF)
    print(f'mutant {name}: {theorem} rejected')


def check_struct_values(binary, tmp):
    for export, (excluded, elaborate) in STRUCT_EXPORTS.items():
        air = ROOT / 'tests/roadmap/struct-values' / export
        here = tmp / export.replace('/', '-')
        here.mkdir()
        gen, cert, certified = certify(binary, air, here, 'StructValues', 'struct_values.')
        names = {path.stem.removeprefix('struct_values.') for path in air.glob('*.json')}
        text = cert.read_text()
        assert set(certified) == {f'struct_values.{n}' for n in names - set(excluded)}, (export, certified)
        for name, reason in excluded.items():
            assert re.search(rf'^\* `struct_values\.{name}`: .*{reason}', text, re.M), (export, name, reason)
        if elaborate:
            check_module(gen, cert, here)
        print(f'struct values {export}: {len(certified)} functions {"check" if elaborate else "have a certificate"}')
    # The mutants are of the last export's certificate.
    together([(reject_mutant, name, text, *mutation, here) for name, mutation in STRUCT_MUTATIONS.items()]
             + [(reject_generated_first, name, gen, cert, *mutation, here)
                for name, mutation in STRUCT_GEN_MUTATIONS.items()])


# The functions of tests/roadmap/union-values without a certificate, and why: a word of the reason.
UNION_EXCLUDED = {
    'flagSet': 'a comparison', 'orHigh': 'a parameter', 'orSide': 'in an optional',
    'toggled': 'a loop in a function with a parameter', 'turned': 'place differently',
}
# The certified ones in parts (as `VIEW_PARTS`), each with its callees.
UNION_PARTS = [
    ['coarse', 'lefts', 'score'],
    ['halfOf', 'heldLeft', 'heldValue', 'innerId', 'isHigh', 'isLeft', 'leftOf', 'leftSum', 'levelOf', 'load', 'lowBits',
     'needRight', 'needTwice', 'onlyRight', 'pick', 'same', 'swapArgs', 'tryColor', 'unwrap', 'yes'],
    ['codeOf', 'colorAt', 'colorOr', 'cycle', 'force', 'levelAt', 'modeAt', 'nextColor', 'notOn', 'orOne', 'orZero',
     'pointOr', 'putMaybe', 'sameColor', 'takeMaybe'],
]
# Mutants of the second part's generated module, as in `STRUCT_GEN_MUTATIONS`: a union made of another
# field, another constant of a union, the test of another tag, and a load of a union that claims less alignment.
UNION_GEN_MUTATIONS = {
    'union-made-of-other-field': ('pure (Side.left i1)', 'pure (Side.right i1)', 'leftSum_step'),
    'union-other-constant': ('(yes Unit_air2lean1.no)', '(yes Unit_air2lean1.yes)', 'swapArgs_step'),
    'union-other-tag': ('pure (i1 == Level.high)', 'pure (i1 == Level.low)', 'isHigh_step'),
    'union-load-other-alignment': ('Zig.load (Side) 4 p0', 'Zig.load (Side) 2 p0', 'load_step'),
}


def check_values(binary, tmp, module, parts, excluded, before16=()):
    """tests/roadmap/<module>: at every exported Zig version the functions of `parts` certify and those of
    `excluded` are refused with their reason, but those of `before16` certify before Zig 0.16. The certificate of each part checks at the last version: its generated modules and
    certificates, and their directory."""
    fixture, prefix = module.replace('_', '-'), f'{module}.'
    exports = sorted((ROOT / 'tests/roadmap' / fixture / 'air').iterdir())
    for air in exports:
        more = before16 if air.name in ('0.14.1', '0.15.2') else ()
        expected = sorted([*sum(parts, []), *more])
        here = tmp / f'{fixture}-{air.name}'
        here.mkdir()
        _, cert, certified = certify(binary, air, here, 'AllValues', prefix)
        text = cert.read_text()
        assert certified == [prefix + n for n in expected], (air, certified)
        for name in excluded.keys() - set(more):
            reason = excluded[name]
            assert re.search(rf'^\* `{re.escape(prefix + name)}`: .*{reason}', text, re.M), (air, name, reason)
        assert len(certified) + len(excluded.keys() - set(more)) == len(list(air.glob('*.json'))), air
        print(f'{fixture} {air.name}: {len(certified)} functions have a certificate')
    modules = []
    for i, part in enumerate(parts):
        gen, cert = certify_some(binary, air, prefix, part, here, f'Part{i}')
        check_module(gen, cert, here)
        modules.append((gen, cert))
    print(f'{fixture} {air.name}: the certificates check')
    return modules, here


def certify_some(binary, air, prefix, names, tmp, namespace):
    """The generated module and the certificate of the functions `names` (sorted) of the AIR in `air`."""
    some = tmp / f'{namespace}-air'
    some.mkdir()
    for name in names:
        shutil.copy(air / f'{prefix}{name}.json', some)
    gen, cert, certified = certify(binary, some, tmp, namespace, prefix)
    assert certified == [prefix + name for name in names], certified
    return gen, cert


def reject_together(mutants, gen, cert, tmp):
    """Every function of `mutants` (name -> (function, text, mutated text, and the suffixes of its theorems, by default
    `step`)) is changed at once in the generated module `gen`: its certificate `cert` fails at exactly these theorems.
    In place of a function, a tuple names the theorems."""
    text = gen.read_text()
    theorems = {name: [f'{fn}_{s}' for s in suffixes or ['step']] if isinstance(fn, str) else fn
                for name, (fn, _, _, *suffixes) in mutants.items()}
    for name, (_, old, *_) in mutants.items():
        assert text.count(old) == 1, (name, old)
    changed = {old: new for _, old, new, *_ in mutants.values()}
    gen.write_text(re.sub('|'.join(map(re.escape, changed)), lambda m: changed[m[0]], text))
    compile_module(gen, tmp)
    failed = failed_theorems(cert, run_certificate(cert, tmp))
    assert failed == {t for ts in theorems.values() for t in ts}, failed
    for name, ts in theorems.items():
        log_kill(SELF, name, SELF)
        print(f'generated mutant {name}: {", ".join(ts)} rejected')


def check_union_values(binary, tmp):
    modules, here = check_values(binary, tmp, 'union_values', UNION_PARTS, UNION_EXCLUDED)
    together([(reject_generated_first, name, *modules[1], *mutation, here)
              for name, mutation in UNION_GEN_MUTATIONS.items()])


# The functions of tests/roadmap/array-values without a certificate, and why: a word of the reason.
ARRAY_EXCLUDED = {
    'diagonal': 'local', 'trusting': 'does not check',
    'redAll': 'a constant that is no number',
}
# Of these, the ones that have a certificate before Zig 0.16, whose AIR loads the whole item and has no local.
# Only its text is read here: loop_certificates.py elaborates that of `diagonal` at 0.14.1.
ARRAY_BEFORE_16 = ['diagonal']
# The certified ones in parts, each with its callees: array values, bulk operations, slicings and loops.
ARRAY_PARTS = [
    ['cellAt', 'codeZ', 'colorAt', 'get', 'handles', 'item', 'oneOf', 'oneOfZ', 'pack', 'packZ', 'paint', 'pointAt', 'prime',
     'put', 'ratioAt', 'same', 'setItem', 'third'],
    ['clearAll', 'clearArray', 'copyAll', 'copyMany', 'forget', 'halfAll', 'paintAll', 'placeAll', 'trustingCopy'],
    ['head', 'inner', 'many', 'middle', 'reach', 'reds', 'sides', 'tail', 'tailZ', 'total', 'upTo', 'window'],
]
# Mutants of the generated module of those functions: name -> (function, text, mutated text).
ARRAY_MUTANTS = {
    'array-items-swapped': ('oneOf', '#v[p0, p1, (-(1 : BitVec 16))]', '#v[p1, p0, (-(1 : BitVec 16))]'),
    'array-other-sentinel': ('oneOfZ', '#v[p0, p1, (9 : BitVec 8)]', '#v[p0, p1, (8 : BitVec 8)]'),
    'array-constant-items-swapped': ('paint', '#v[Color.blue, Color.red,', '#v[Color.red, Color.blue,'),
    'memset-count-too-small': ('clearArray', '1 p0 (6 : BitVec 64)', '1 p0 (5 : BitVec 64)'),
    'memset-other-value': ('clearAll', '(some (0 : BitVec 64))', '(some (1 : BitVec 64))'),
    'memset-undefined-as-zero': ('forget', 'p0.ptr p0.len none', 'p0.ptr p0.len (some 0)'),
    'memcpy-direction-swapped': ('copyAll', 'Zig.memcpy 8 4 4 p0.ptr i10', 'Zig.memcpy 8 4 4 i10 p0.ptr'),
    'slice-other-length': ('head', '⟨i3, i4⟩', '⟨i3, p0.len⟩'),
    'slice-end-other-bound': ('middle', 'Zig.checkSliceEnd p0.len p1 i11', 'Zig.checkSliceEnd i11 p1 i11'),
}


def check_array_values(binary, tmp):
    _, here = check_values(binary, tmp, 'array_values', ARRAY_PARTS, ARRAY_EXCLUDED, ARRAY_BEFORE_16)
    names = sorted({fn for fn, _, _ in ARRAY_MUTANTS.values()} | {'codeZ', 'third'})
    air = ROOT / 'tests/roadmap/array-values/air/0.17.1'
    gen, cert = certify_some(binary, air, 'array_values.', names, here, 'Mutated')
    reject_together(ARRAY_MUTANTS, gen, cert, here)


# The functions of tests/roadmap/global-init/escape.zig that certify, at every Zig version.
GLOBAL_CERTIFIED = ['add', 'addressOf', 'bump', 'fineCode', 'finePayload', 'manyItem', 'passConstant', 'passCount',
                    'pick', 'pickCount', 'returned', 'sum', 'sumSlice', 'swapped', 'throughGlobal', 'throughInterface',
                    'uPickBytes', 'uPickCount', 'uPlainCode']
# Mutants of its generated module, as in `BIT_MUTANTS`: another byte of a global, and another global.
GLOBAL_MUTANTS = {
    'global-other-offset': ('manyItem', '⟨some 0, 17⟩', '⟨some 0, 16⟩'),
    'global-other-block': ('fineCode', '⟨some 2, 5⟩', '⟨some 3, 5⟩'),
}


def check_globals(binary, tmp):
    exports = sorted((ROOT / 'tests/roadmap/global-init/air-escape').iterdir())
    for air in exports:
        here = tmp / f'globals-{air.name}'
        here.mkdir()
        gen, cert, certified = certify(binary, air / 'x86_64-linux', here, 'Escape', 'escape.')
        assert certified == [f'escape.{name}' for name in GLOBAL_CERTIFIED], (air.name, certified)
    check_module(gen, cert, here)
    print(f'globals {exports[-1].name}: {len(certified)} certified functions check')
    reject_together(GLOBAL_MUTANTS, gen, cert, here)


# The functions with an integer bit operation, an overflow builtin or a cast of a `bool` that certify: the
# fixture, its exports, the name prefix, and the functions. The last export's certificate is elaborated.
BIT_FUNCTIONS = [
    ('runtime-tags', ['air/0.14.1', 'air/0.15.2', 'air/0.16.0', 'air/0.17.1'], 'runtime_tags',
     ['addOverflow', 'leading', 'mulOverflow', 'population', 'reverseBits', 'shlExact', 'shlOverflow', 'shlPlain',
      'shlSat', 'shrExact', 'subOverflow', 'swapBytes', 'trailing']),
    ('bitops', ['qualified/0.16.0/air'], 'bitops',
     ['cardinality', 'counts8', 'countsNarrow', 'countsOne', 'countsSigned8', 'firstSet', 'shiftNarrow',
      'shiftSigned8', 'shiftSignedNarrow', 'shiftUnsigned8']),
    ('pointer-width', ['air/0.17.1/c_char/wasm32-wasi', 'air/0.17.1/c_char/x86_64-linux'], 'c_char', ['cmpFirst']),
]

# Mutants of those generated modules: name -> (function, text, mutated text). Every function is changed at
# once, and the certificate fails at exactly the theorems of the changed ones.
BIT_MUTANTS = {
    'bits-clz-as-ctz': ('leading', 'Zig.clz 6 p0', 'Zig.ctz 6 p0'),
    'bits-byteswap-as-reverse': ('swapBytes', 'Zig.byteSwap p0', 'Zig.bitReverse p0'),
    'bits-shl-saturates': ('shlPlain', 'Zig.shl p0 i2', 'Zig.shlSat false p0 i2'),
    'bits-shl-sat-signed': ('shlSat', 'Zig.shlSat false p0 i2', 'Zig.shlSat true p0 i2'),
    'bits-shl-exact-signed': ('shlExact', 'Zig.shlExact false p0 i2', 'Zig.shlExact true p0 i2'),
    'bits-shr-exact-signed': ('shrExact', 'Zig.shrExact false p0 i2', 'Zig.shrExact true p0 i2'),
    'bits-add-overflow-signed': ('addOverflow', 'Zig.addWithOverflow false p0 p1', 'Zig.addWithOverflow true p0 p1'),
    'bits-sub-overflow-swapped': ('subOverflow', 'Zig.subWithOverflow false p0 p1', 'Zig.subWithOverflow false p1 p0'),
    'bits-shl-overflow-signed': ('shlOverflow', 'Zig.shlWithOverflow false p0 i2', 'Zig.shlWithOverflow true p0 i2'),
    'bits-count-other-operand': ('firstSet', 'Zig.ctz 7 p0', 'Zig.clz 7 p0'),
    'bits-bool-cast-inverted': ('cmpFirst', 'if i9 then 1 else 0 : BitVec 1', 'if i9 then 0 else 1 : BitVec 1'),
}


def check_functions(binary, tmp, table, what, mutants):
    """Each row (fixture, exports, name prefix, functions) of `table`: its functions certify in every export; the
    certificate of the last one checks, and not over the generated modules of `mutants`."""
    for row, (fixture, exports, module, functions) in enumerate(table):
        for export in exports:
            here = tmp / f'{row}-{fixture}-{export.replace("/", "-")}'
            (here / 'air').mkdir(parents=True)
            for name in functions:
                shutil.copy(ROOT / 'tests/roadmap' / fixture / export / f'{module}.{name}.json', here / 'air')
            gen, cert, certified = certify(binary, here / 'air', here, re.sub(r'[^A-Za-z0-9]', '', module.title()), f'{module}.')
            assert certified == [f'{module}.{name}' for name in functions], (fixture, export, certified)
        check_module(gen, cert, here)
        print(f'{fixture}: the certificates of {len(certified)} functions with {what} check')
        if changed := {name: m for name, m in mutants.items() if m[0] in functions}:
            reject_together(changed, gen, cert, here)


def check_bit_operations(binary, tmp):
    check_functions(binary, tmp, BIT_FUNCTIONS, 'bit operations', BIT_MUTANTS)


# As `BIT_FUNCTIONS`: the functions on parts of a value behind a pointer (the payload and the error code of an
# optional or error union, the parts of a slice, a union's tag and field), casts and a comparison of a `?*T`, parent pointers,
# `threadlocal` globals and vectors of an array's items.
VERSIONS = ['0.14.1', '0.15.2', '0.16.0', '0.17.1']
PART_FUNCTIONS = [
    ('runtime-tags', [f'air/{v}' for v in VERSIONS], 'runtime_tags', ['nonErrPtr', 'setLen', 'setPayload', 'setPtr']),
    ('illegal-behavior', [f'align-air/{v}' for v in VERSIONS], 'aligncast',
     ['optAlign', 'optSame', 'optToOpt', 'optToPtr', 'ptrToOpt']),
    ('illegal-behavior', [f'parent-air/{v}' for v in VERSIONS], 'parents', ['externStructParent', 'structParent']),
    ('global-init', [*(f'air-parts/{v}/x86_64-linux' for v in VERSIONS),
                     *(f'air-parts/{v}/s390x-linux' for v in ('0.14.1', '0.17.1'))], 'parts',
     ['lenOf', 'maybeA', 'resultB', 'uTaggedLen']),
    # At Zig 0.14.1 `localMaybe` stores a constant with an undefined field.
    ('global-init', [f'air-parts/{v}/x86_64-linux' for v in VERSIONS[1:]], 'parts', ['localMaybe']),
    ('global-init', [f'air-tls/{v}/x86_64-linux' for v in VERSIONS[1:]], 'tls', ['currentCount', 'uLocalB']),
    ('big-endian', [f'air/{v}/agg_bytes/s390x-linux' for v in VERSIONS], 'agg_bytes', ['unionByte']),
    ('opaque-pointers', [f'air/{v}' for v in VERSIONS], 'opaque_ptrs', ['optSame']),
    ('zig017', ['tovec/air/0.17.1'], 'tovec', ['toVecBool', 'toVecI16', 'toVecZ16']),
    # Zig 0.17's `@bitCast` goes through the logical bits.
    ('lang-long-tail', [f'air/vector_casts/{v}' for v in VERSIONS[:3]], 'vector_casts',
     ['boolItemToLane', 'bytesToLanes', 'eqlChunk', 'lanesToBytes', 'u24ItemToLane', 'u24LaneToItem']),
]
PART_MUTANTS = {
    'err-code-of-smaller-set': (
        'nonErrPtr', '(⟨#["Bad", "Other"], by decide, by decide⟩ : Zig.ErrorDomain) (BitVec 32) 4 p0',
        '(⟨#["Bad"], by decide, by decide⟩ : Zig.ErrorDomain) (BitVec 32) 4 p0'),
    'slice-length-other-offset': ('setLen', '(Zig.ptrProject p0 (·.add 8))', '(Zig.ptrProject p0 (·.add 0))'),
    'err-set-ok-other-alignment': ('setPayload', 'Zig.errSetOk (Pair) 4 p0', 'Zig.errSetOk (Pair) 1 p0'),
    'optional-cast-unchecked': (
        'optToPtr', '(do Zig.callM ((p0).forM (fun p => Zig.checkAlign 8 p)); Zig.optPtrUnwrap p0)', '(Zig.optPtrUnwrap p0)'),
    'parent-other-size': ('structParent', 'Zig.checkParent 16 8 q', 'Zig.checkParent 8 8 q'),
    'optional-flag-not-set': ('localMaybe', 'Zig.optSetSome (Pair) i0', 'pure i0'),
    'threadlocal-other-global': ('uLocalB', 'Zig.tlsPtr 2', 'Zig.tlsPtr 1'),
    'union-other-tag-written': ('unionByte', '(i3.add 4) UTag.b', '(i3.add 4) UTag.a'),
    'array-to-vector-reversed': ('toVecI16', '(⟨p0⟩ : Zig.Vec (BitVec 16) 3)', '(⟨p0.reverse⟩ : Zig.Vec (BitVec 16) 3)'),
    'vector-to-array-reversed': ('lanesToBytes', '(p0 : Zig.Vec (BitVec 8) 4).lanes', '(p0 : Zig.Vec (BitVec 8) 4).lanes.reverse'),
    'array-to-vector-sentinel-as-lane': ('toVecZ16', '(p0 : Vector (BitVec 16) 4).pop', '(p0 : Vector (BitVec 16) 4).tail'),
}


def check_parts(binary, tmp):
    check_functions(binary, tmp, PART_FUNCTIONS, 'parts behind pointers', PART_MUTANTS)


# The functions of places/places.zig without a certificate, and why: a word of the reason.
PLACE_EXCLUDED = {'getChoice': 'a result of the packed struct'}
# Mutants of the generated modules of Zig 0.17.1, as in `BIT_MUTANTS`, per target: another first bit, host or
# alignment, more undefined bits, a lane read without the rule of its undefined bits, a NaN's bits kept,
# another tag, a nested field without its base's offset, and of packed structs another first bit, alignment
# and constant; at big endian a host without its padding and a lane in little-endian order.
PLACE_MUTANTS = {
    'x86_64-linux': {
        'place-load-other-bit': ('getDelta', 'Zig.loadBits (BitVec 6) 3 4 11 i1', 'Zig.loadBits (BitVec 6) 3 4 10 i1'),
        'place-store-other-bit': ('setCount', '(α := BitVec 5) 3 4 6 i2 p1', '(α := BitVec 5) 3 4 5 i2 p1'),
        'place-store-other-host': ('setFlag', '(α := Bool) 3 4 0 i2 p1', '(α := Bool) 4 4 0 i2 p1'),
        'place-load-other-alignment': ('getFlag', 'Zig.loadBits (Bool) 3 4 0 i1', 'Zig.loadBits (Bool) 3 2 0 i1'),
        'place-undef-other-width': ('forgetCount', 'Zig.storeUndefBits 5 3 4 6 i1', 'Zig.storeUndefBits 6 3 4 6 i1'),
        'place-lane-as-bits': ('getLane', 'Zig.loadLane (BitVec 3)', 'Zig.loadBits (BitVec 3)'),
        'place-nan-bits-kept': ('setFloatLane', '(α := Zig.F32) 16 4 64 i2 p1', '(α := BitVec 32) 16 4 64 i2 p1.bits'),
        'place-enum-other-tag': ('setHigh', '3 4 1 i1 Kind.high', '3 4 1 i1 Kind.mid'),
        'place-nested-base-offset': ('setInner', '(α := BitVec 9) 3 4 7 i3 p1', '(α := BitVec 9) 3 4 4 i3 p1'),
        'packed-place-other-bit': ('wholeInner', 'Zig.loadBits (Inner) 3 4 3 i1', 'Zig.loadBits (Inner) 3 4 4 i1'),
        'packed-store-other-alignment': ('setParts', '(α := P) 4 p0 p1', '(α := P) 2 p0 p1'),
        'packed-constant-other-bits': ('firstParts', 'Zig.Packed.ofBits (4212 : ', 'Zig.Packed.ofBits (4213 : '),
    },
    's390x-linux': {
        'place-padded-load-value-bytes': ('getDelta', 'Zig.loadBitsExt .big 3 (BitVec 6) 4 4 11 i1',
                                          'Zig.loadBitsOf .big (BitVec 6) 3 4 11 i1'),
        'place-padded-store-value-bytes': ('setCount', 'Zig.storeBitsExt .big 3 (α := BitVec 5) 4 4 6 i2 p1',
                                           'Zig.storeBitsOf .big (α := BitVec 5) 3 4 6 i2 p1'),
        'place-padded-undef-value-bytes': ('forgetCount', 'Zig.storeUndefBitsExt .big 3 5 4 4 6 i1',
                                           'Zig.storeUndefBitsOf .big 5 3 4 6 i1'),
        'place-lane-other-order': ('setLane', 'Zig.storeLaneOf .big (α := BitVec 3)', 'Zig.storeLane (α := BitVec 3)'),
    },
}
# The same of `i9Lanes` of strided_lanes.zig: the cell of another lane.
PLACE_CELL_MUTANTS = {
    'place-cell-other-lane': ('i9Lanes', '(i10.add 4) (100 : BitVec 9)', '(i10.add 2) (100 : BitVec 9)'),
}
# Mutants of the generated instances of packed structs, as in `STRUCT_GEN_MUTATIONS`, for the functions
# `PACKED_FUNCTIONS` of places.zig: another first bit of a field in the bits and in the reading, bits read without
# the test of the enum, and a NaN's bits determined, in the instance and in memory.
PACKED_FUNCTIONS = ['getOuter', 'getParts', 'setRatios']
PACKED_GEN_MUTATIONS = {
    'packed-bits-other-offset': ('((Zig.Packed.toBits v.d).setWidth 13 <<< 4)', '((Zig.Packed.toBits v.d).setWidth 13 <<< 3)',
                                 'air_getOuter_packed5'),
    'packed-read-other-offset': ('y := Zig.Packed.get b 16', 'y := Zig.Packed.get b 15', 'air_getOuter_packed1'),
    'packed-tag-untested': ('Zig.Packed.validAt (Kind) b 1 && ', '', 'air_getParts_packed1'),
    'packed-nan-determined': ('((Zig.Packed.mask v.ratio).setWidth 24 <<< 4)', '((BitVec.allOnes 16).setWidth 24 <<< 4)',
                              'air_setRatios_packed1'),
    'packed-nan-bytes-kept': ('encode v := Zig.Packed.encodeOf .little v', 'encode v := Zig.Enc.encode (Zig.Packed.toBits v)',
                              'air_setRatios_stored1'),
}


def check_places(binary, tmp):
    """Accesses through bit-pointers and lane pointers: at every version, both byte orders and both pointer
    widths each function of places.zig but the excluded ones has a certificate, and all of them check."""
    for air in sorted((ROOT / 'tests/roadmap/air-semantics/fixtures/places').glob('*/*')):
        version, target = air.parts[-2:]
        here = tmp / f'{version}-{target}'
        here.mkdir()
        gen, cert, certified = certify(binary, air, here, 'Places', 'places.')
        names = {path.stem.removeprefix('places.') for path in air.glob('*.json')}
        assert set(certified) == {f'places.{name}' for name in names - set(PLACE_EXCLUDED)}, (version, target, certified)
        text = cert.read_text()
        for name, reason in PLACE_EXCLUDED.items():
            assert re.search(rf'^\* `places\.{name}`: .*{reason}', text, re.M), (version, target, name, reason)
        check_module(gen, cert, here)
        print(f'places {version} {target}: {len(certified)} certificates check')
        if version == '0.17.1' and target in PLACE_MUTANTS:
            reject_together(PLACE_MUTANTS[target], gen, cert, here)
    packed = certify_some(binary, ROOT / 'tests/roadmap/air-semantics/fixtures/places/0.17.1/x86_64-linux', 'places.',
                          PACKED_FUNCTIONS, tmp, 'PackedMutated')
    together([(reject_generated_first, name, *packed, *mutation, tmp) for name, mutation in PACKED_GEN_MUTATIONS.items()])
    # A lane at its own stride, which only the self-hosted x86_64 backend has: `i9Lanes` of strided_lanes.zig and the
    # functions that it calls.
    prefix = 'strided_lanes.'
    for air in sorted((ROOT / 'tests/roadmap/vector-layouts/air-strided-lanes').iterdir()):
        here = tmp / f'{air.name}-cells'
        part = here / 'air'
        part.mkdir(parents=True)
        todo = [f'{prefix}i9Lanes']
        while todo:
            source = air / f'{todo.pop()}.json'
            if source.exists() and not (part / source.name).exists():
                shutil.copy(source, part)
                todo += re.findall(rf'{re.escape(prefix)}\w+', source.read_text())
        gen, cert, certified = certify(binary, part, here, 'Cells', prefix, '--allow-unqualified-build-mode')
        assert len(certified) == len(list(part.iterdir())) == 4, (air.name, certified)
        check_module(gen, cert, here)
        print(f'lanes at their stride {air.name}: {len(certified)} certificates check')
        if air.name == '0.17.1':
            reject_together(PLACE_CELL_MUTANTS, gen, cert, here)


# The functions of casts/casts.zig without a certificate, and why: a word of the reason.
CAST_EXCLUDED = {'toBytes': 'a type whose bits have no rule', 'fromChoice': 'the packed struct `casts.Choice`'}
# Mutants of the generated modules of Zig 0.17.1 for x86_64, as in `BIT_MUTANTS`, per source: bits read without the
# test of the enum, a NaN's bits determined in a cast from and to a float field, other bits, another `bool`, and an
# enum's failed check as illegal behaviour in place of Sema's panic.
CAST_MUTANTS = {
    'casts': {
        'cast-tag-untested': ('kindFromInt', 'Zig.Packed.ofBits? (α := P) p0', 'pure (Zig.Packed.ofBits (α := P) p0)'),
        'cast-nan-determined': ('floatToRatio', 'Zig.Packed.bitCast (R) (p0 : Zig.F32)',
                                'Zig.Packed.ofBits? (α := R) p0.bits'),
        'cast-other-bits': ('bump', 'pure (Zig.Packed.toBits i1)', 'pure (~~~(Zig.Packed.toBits i1))'),
        'cast-other-bool': ('toBool', 'Zig.Packed.bitCast (Bool) (p0 : B)', 'pure (p0.bit == 0)'),
    },
    'casts017': {
        'cast-nan-bits-read': ('toMode', 'Zig.Packed.toBits? (p0)', 'pure (Zig.Packed.toBits (p0))'),
        'cast-enum-unchecked': ('toKind', '(Kind.ofInt? (Zig.val false (bits)))',
                                '(Kind.ofInt? (Zig.val false (bits))) (safe := false)'),
    },
}


def check_packed(binary, tmp, excluded, mutants):
    """The sources of `mutants`: at every version, byte order and pointer width of its fixtures
    each function but the `excluded` ones (source -> name -> reason) has a certificate, and all check; the
    `mutants` (per source) of Zig 0.17.1 for x86_64 are rejected."""
    for source in mutants:
        for air in sorted((ROOT / 'tests/roadmap/air-semantics/fixtures' / source).glob('*/*')):
            version, target = air.parts[-2:]
            here = tmp / f'{source}-{version}-{target}'
            here.mkdir()
            gen, cert, certified = certify(binary, air, here, 'Packed', f'{source}.')
            out = excluded.get(source, {})
            names = {path.stem.removeprefix(f'{source}.') for path in air.glob('*.json')}
            assert set(certified) == {f'{source}.{name}' for name in names - set(out)}, (air, certified)
            text = cert.read_text()
            for name, reason in out.items():
                assert re.search(rf'^\* `{source}\.{name}`: .*{reason}', text, re.M), (air, name, reason)
            check_module(gen, cert, here)
            print(f'{source} {version} {target}: {len(certified)} certificates check')
            if version == '0.17.1' and target == 'x86_64-linux':
                reject_together(mutants[source], gen, cert, here)


def check_casts(binary, tmp):
    """`@bitCast` from and to packed structs."""
    check_packed(binary, tmp, {'casts': CAST_EXCLUDED}, CAST_MUTANTS)


# The functions of compares/ without a certificate, and why: a word of the reason.
COMPARE_EXCLUDED = {'compares': {'sameChoice': 'the packed struct `compares.Choice`'}}
# Mutants as in `CAST_MUTANTS`: the other comparison, a NaN's bits compared as the model's, a constant with another
# field, and an item of a `switch` that is missed.
COMPARE_MUTANTS = {
    'compares': {
        'compare-inverted': ('differ', '(p0 != p1)', '(p0 == p1)'),
        'compare-nan-determined': ('differRatio', '(do pure (!(← Zig.Packed.eq? p0 p1)))', 'pure (p0 != p1)'),
        # The lowest bit of `rest`.
        'compare-constant-field': ('isStart', '(46335 : BitVec 24)', '(38143 : BitVec 24)'),
    },
    'compares016': {
        'compare-item-dropped': ('pick', ' || p0 == (Zig.Packed.ofBits (18 : BitVec 8) : P)', ''),
    },
}


def check_compares(binary, tmp):
    """`==` and `!=` of packed structs, and a `switch` on one."""
    check_packed(binary, tmp, COMPARE_EXCLUDED, COMPARE_MUTANTS)


# The functions of constants/ without a certificate, and why: a word of the reason.
CONSTANT_EXCLUDED = {'slices': {'partly': 'an error constant'}}
# Mutants as in `CAST_MUTANTS`: another address, offset, block or length in a constant, at each position of an operand.
CONSTANT_MUTANTS = {
    'constants': {
        'constant-address': ('noBytes', '(.ok (⟨none, 16⟩ : Zig.Ptr)', '(.ok (⟨none, 8⟩ : Zig.Ptr)'),
        'constant-argument-offset': ('pass', 'use (.ok (⟨some 0, 4⟩', 'use (.ok (⟨some 0, 0⟩'),
        'constant-stored-offset': (
            'store', '_i1 ← Zig.store (α := Except Zig.ErrName (Zig.Ptr)) 8 p0 (.ok (⟨some 0, 8⟩',
            '_i1 ← Zig.store (α := Except Zig.ErrName (Zig.Ptr)) 8 p0 (.ok (⟨some 0, 4⟩'),
        'constant-returned-block': ('inferred', '.ret (.ok (⟨some 0, 0⟩', '.ret (.ok (⟨some 1, 0⟩'),
        'constant-optional-null': ('storeOptional', '8 p0 (some (⟨some 0, 8⟩ : Zig.Ptr))', '8 p0 none'),
        'constant-field-error': (
            'row', 'result := (.ok (⟨some 1, 0⟩ : Zig.Ptr)', 'result := (.error "Bad"'),
    },
    'slices': {
        'constant-empty-length': (
            'noItems', '(⟨none, 16⟩ : Zig.Ptr), (0 : BitVec 64)', '(⟨none, 16⟩ : Zig.Ptr), (1 : BitVec 64)'),
        'constant-slice-length': (
            'name', '.ret (.ok (⟨(⟨some 3, 0⟩ : Zig.Ptr), (4 ', '.ret (.ok (⟨(⟨some 3, 0⟩ : Zig.Ptr), (3 '),
        'constant-slice-block': ('storeUnion', '8 p0 (.ok (⟨(⟨some 6, 0⟩', '8 p0 (.ok (⟨(⟨some 5, 0⟩'),
        'constant-slice-argument': (
            'pass', 'size (.ok (⟨(⟨some 5, 0⟩ : Zig.Ptr), (4 ', 'size (.ok (⟨(⟨some 5, 0⟩ : Zig.Ptr), (5 '),
        'constant-item-offset': ('pointers', '8 i1 (⟨some 0, 4⟩', '8 i1 (⟨some 0, 0⟩'),
    },
}


def check_constants(binary, tmp):
    """Constants with pointers and slices in them, at every position of an operand."""
    check_packed(binary, tmp, CONSTANT_EXCLUDED, CONSTANT_MUTANTS)


# The functions of errstores/ without a certificate, and why: the end of the reason, where the error comes from.
ERR_STORE_EXCLUDED = {'errstores': {
    name: f'inst \\d+: a store of a type outside the fragment: an error of a declared set {source}$' for name, source in {
        'inLoop': 'that a loop takes from outside, or gives',
        'narrowed': 'of a larger set',
        'calledLoop': 'from the call of `errstores.search`, which has a loop',
        'unionConstant': 'in a tagged union, which has no test of its errors',
        'unionUndefined': 'in a tagged union, which has no test of its errors',
    }.items()}}
# Mutants as in `CAST_MUTANTS`: another error, another place, a store that is left out, a called function with an error
# outside its set, another argument of a call, and a copy from another place.
ERR_STORE_MUTANTS = {
    'errstores': {
        'err-store-other-error': ('constant', '2 p0 "Bad")', '2 p0 "Other")'),
        'err-store-other-field-error': ('row', '(some "Other"))', '(some "Bad"))'),
        'err-store-block-error': ('choose', 'let i12 ← pure ((.error p2)', 'let i12 ← pure ((.error "Bad")'),
        'err-store-other-payload': ('itemsConstant', '(.ok (7 : BitVec 32)', '(.ok (8 : BitVec 32)'),
        'err-store-other-place': ('rowConstant', '2 i5 none)', '2 i3 none)'),
        'err-store-outside-set': ('source', 'if i2 then (do\n        pure (.ret (.error "Bad"',
                                  'if i2 then (do\n        pure (.ret (.error "Nope"', ['step', 'errs']),
        'err-store-call-other-argument': ('calledWith', 'pick p1 p2', 'pick (p1 + 1) p2'),
        'err-store-copy-other-place': ('copied', '2 p0 i2)\n    pure .ret) : Zig.MM copiedLocals', '2 p1 i2)\n    pure .ret) : Zig.MM copiedLocals'),
        'err-store-dropped': ('cleared', 'Zig.store (α := Option (Zig.ErrName)) 2 p0 none', 'pure ()'),
        'err-store-dropped-concurrent': (
            'publish', 'Zig.store (α := Except Zig.ErrName (BitVec 32)) 4 p0 i3)\n    let _i5', 'pure ())\n    let _i5'),
    },
}


def check_errstores(binary, tmp):
    """Stores in memory of values with an error of a declared set: constants, parameters, results of calls and copies."""
    check_packed(binary, tmp, ERR_STORE_EXCLUDED, ERR_STORE_MUTANTS)


# Mutants of the generated module, as in `BIT_MUTANTS`: another order of an operation on an enum, another
# operation on a packed struct, and another value that is stored in an optional pointer.
ATOMIC_MUTANTS = {
    'atomic-packed-other-op': ('addPacked', 'Zig.RmwOp.add', 'Zig.RmwOp.sub'),
    'atomic-enum-other-order': ('swapTag', 'Zig.AtomicOrder.seqCst 1 p0 p1', 'Zig.AtomicOrder.acquire 1 p0 p1'),
    'atomic-optional-other-value': ('takeOpt', 'Zig.AtomicOrder.release 8 p0 none',
                                    'Zig.AtomicOrder.release 8 p0 (some p0)'),
}
# As `BIT_FUNCTIONS`: atomics on an enum that no other value of the function has, and a switch on an enum before a loop.
EVENT_FUNCTIONS = [
    ('event-reuse', [f'air/{v}' for v in ('0.16.0', '0.17.1')], 'Io.Event', ['reset', 'waitUncancelable']),
]
EVENT_MUTANTS = {
    'atomic-enum-other-tag': ('reset', 'Zig.AtomicOrder.relaxed 4 p0 Io_Event.unset', 'Zig.AtomicOrder.relaxed 4 p0 Io_Event.is_set'),
    'atomic-enum-other-expected': (
        'waitUncancelable', '4 p0 Io_Event.unset Io_Event.waiting', '4 p0 Io_Event.waiting Io_Event.unset'),
}


def check_atomic_arms(binary, tmp):
    fixture = ROOT / 'tests/roadmap/atomic-arms'
    for air in sorted(fixture.glob('air/*')) + [fixture / 'air-s390x']:
        namespace = 'Atomic' + re.sub(r'[^a-z0-9]', '', air.name)
        gen, cert, certified = certify(binary, air, tmp, namespace, 'atomic_arms.')
        names = {path.stem.removeprefix('atomic_arms.') for path in air.glob('*.json')}
        assert set(certified) == {f'atomic_arms.{n}' for n in names}, (air, certified)
        if air.name in ('0.17.1', 'air-s390x'):
            check_module(gen, cert, tmp)
            print(f'atomic arms {air.name}: {len(certified)} certified functions check')
    names = sorted(fn for fn, _, _ in ATOMIC_MUTANTS.values())
    gen, cert = certify_some(binary, fixture / 'air/0.17.1', 'atomic_arms.', names, tmp, 'AtomicMutated')
    reject_together(ATOMIC_MUTANTS, gen, cert, tmp)
    check_functions(binary, tmp, EVENT_FUNCTIONS, 'atomics on an enum', EVENT_MUTANTS)


def reject_definitions(gen, cert, mutants, tmp, imports=()):
    """The certificate `cert` fails against each mutant of the generated module `gen`: name -> (the definition
    that it changes, text, mutated text, the theorem of the certificate that must break). `imports`: the compiled
    modules of `tmp` that `gen` imports."""
    generated, source = gen.read_text(), cert.read_text()

    def reject(name, definition, old, new, theorem):
        start = re.search(rf'^def {definition} ', generated, re.M).start()
        end = generated.index('\n\n', start)
        assert generated[start:end].count(old) == 1, (name, old)
        work = tmp / name
        work.mkdir()
        for module in imports:
            shutil.copy(tmp / module, work)
        (work / gen.name).write_text(generated[:start] + generated[start:end].replace(old, new) + generated[end:])
        compile_module(work / gen.name, work)
        reject_first(name, source, theorem, work)

    together([(reject, name, *mutant) for name, mutant in mutants.items()])


# Mutants of the generated module of `tests/roadmap/spawn-arms` (`reject_definitions`).
SPAWN_MUTANTS = {
    'spawn-other-worker': ('both', 'Zig.spawnC (Tgt.raise i2)', 'Zig.spawnC (Tgt.publish i2)', 'both_step'),
    'spawn-other-argument': ('both', 'let i2 ← pure (p0, p1)', 'let i2 ← pure (p0, p1 + 1)', 'both_step'),
    'spawn-other-dispatch': ('dispatch', 'discard (raise capture0 capture1)', 'discard (publish capture0 capture1)',
                             'dispatch_raise'),
    'spawn-self-dispatch': ('dispatch', 'discard (relay a)', 'discard (publish a 0)', 'dispatch_relay'),
}


def check_spawns(binary, tmp):
    fixture = ROOT / 'tests/roadmap/spawn-arms'
    for air in sorted(fixture.glob('air/*')):
        names = {path.stem for path in air.glob('*.json')}
        for policy in ('available', 'fallible'):
            namespace = 'Spawn' + policy.capitalize() + air.name.replace('.', '')
            gen, cert, certified = certify(binary, air, tmp, namespace, 'spawn_arms.', '--spawn-policy', policy)
            assert set(certified) == names, (air, certified)
            assert f'Spawn policy: `.{policy}`' in cert.read_text(), cert
            if air.name == '0.17.1':
                compile_module(gen, tmp)
                compile_module(cert, tmp)
                print(f'spawn arms {air.name}, {policy}: {len(certified)} certified functions check')
    gen, cert = tmp / 'SpawnAvailable0171Gen.lean', tmp / 'SpawnAvailable0171Cert.lean'
    source = cert.read_text()
    reject_definitions(gen, cert, SPAWN_MUTANTS, tmp)
    # The targets of the certificate itself: none that answers, and those of the other policy.
    never, count = re.subn(r'^(    \| "spawn_arms\.raise", args =>) some .*$', r'\1 none', source, flags=re.M)
    assert count == 1, source
    reject_first('spawn-target-never', never, 'target_raise', tmp)
    law = 'SpawnTargets.policy SpawnAvailable0171.Tgt = .available'
    assert source.count('.ofTask .available') == source.count(law) == 1
    other = source.replace('.ofTask .available', '.ofTask .fallible').replace(law, law.replace('available', 'fallible'))
    reject_first('spawn-other-policy', other, 'both_step', tmp)
    # Its theorems are in the premise index: compiled and audited (axioms, sorry, kernel replay) by
    # `theorem_universe.py gate`.
    whole = fixture.parent / 'air-semantics/WholeProgram.lean'
    audit = subprocess.run([sys.executable, '-B', str(ROOT / 'scripts/theorem_universe.py'), 'gate', str(whole),
                            '--root', str(whole.parent), '--lean-path', str(tmp), '--output-dir', str(tmp / 'universe')],
                           cwd=ROOT, capture_output=True, text=True, timeout=1800)
    assert audit.returncode == 0, audit.stdout + audit.stderr
    print('whole programs: the runs of spawn_arms.both and relay under the semantics are the generated ones')


# Not certified: a wait on a packed struct (`Certificate.concReason`).
SYNC_EXCLUDED = {'waitPair': 'on a word that is no 32-bit integer or enum'}
# Mutants of the generated module of `tests/roadmap/sync-arms` (`reject_definitions`): a wait for another
# value, a wait that a cancelation ends, another number of wakes, the other end of a group, a task of another
# worker, of another group, that the caller runs with another function, and one that does not leave its group.
SYNC_MUTANTS = {
    'sync-wait-other-value': ('waitSigned', 'Zig.futexWaitC p0 i3 p2', 'Zig.futexWaitC p0 i3 (p2 + 1)', 'waitSigned_step'),
    'sync-wait-uncancelable': ('waitState', 'Zig.futexWaitCancelableC p0 i3 p2',
                               '(Except.ok <$> Zig.futexWaitC p0 i3 p2 : Zig.CM Tgt waitStateLocals (Except Zig.ErrName Unit))',
                               'waitState_step'),
    'sync-wake-one': ('wakeAll', 'Zig.futexWakeC p0 i4 p2', 'Zig.futexWakeC p0 i4 1', 'wakeAll_step'),
    'sync-cancel-as-await': ('concurrentTask', 'let _i17 ← Zig.groupCancelC p1 p0', 'let _i17 ← Zig.groupAwaitC p1 p0',
                             'concurrentTask_step'),
    'sync-other-task': ('twoTasks', '(Tgt.put_task p1 i4)', '(Tgt.raise_task p1 p2)', 'twoTasks_step'),
    'sync-other-group': ('twoTasks', '(Tgt.raise_task p1 i6)', '(Tgt.raise_task p2 i6)', 'twoTasks_step'),
    'sync-other-eager': ('twoTasks', 'discard (raise a)', 'discard (put a 1)', 'twoTasks_step'),
    'sync-task-stays': ('dispatch', 'Zig.ConcM.groupTask taskGroup (discard (raise a))', 'discard (raise a)',
                        'dispatch_raise_task'),
}


def check_sync(binary, tmp):
    fixture = ROOT / 'tests/roadmap/sync-arms'
    for air in sorted(fixture.glob('air/*')) + [fixture / 'air-s390x']:
        names = {path.stem.removeprefix('sync_arms.') for path in air.glob('*.json')}
        for policy in ('available', 'fallible') if air.parent.name == 'air' else ('available',):
            namespace = 'Sync' + policy.capitalize() + re.sub(r'[^a-z0-9]', '', air.name)
            gen, cert, certified = certify(binary, air, tmp, namespace, 'sync_arms.', '--spawn-policy', policy)
            assert set(certified) == {f'sync_arms.{n}' for n in names - set(SYNC_EXCLUDED)}, (air, certified)
            text = cert.read_text()
            assert all(why in text for name, why in SYNC_EXCLUDED.items() if name in names), cert
            if air.name != '0.16.0':
                check_module(gen, cert, tmp)
                print(f'sync arms {air.name}, {policy}: {len(certified)} certified functions check')
    reject_definitions(tmp / 'SyncAvailable0171Gen.lean', tmp / 'SyncAvailable0171Cert.lean', SYNC_MUTANTS, tmp)


# Prints the names of the equations of `Sem.valOk` that decide an `Io` argument, by what they state. The last
# equation is the case of no other one, which is not in `air_sem`.
IO_EQUATIONS = '''import Air2Lean.Sem
open Lean Elab Command in
run_cmd
  for eqn in ((← liftTermElabM (Meta.getEqnsFor? ``Air2Lean.Sem.valOk)).getD #[]).pop do
    if (← getConstInfo eqn).type.getUsedConstants.contains ``Air2Lean.Ty.io then
      IO.println s!"equation {eqn}"
'''


def check_io_argument(binary, tmp):
    gen, cert = certify_some(binary, ROOT / 'tests/roadmap/sync-arms/air/0.17.1', 'sync_arms.', ['canceled'], tmp, 'IoArgument')
    check_module(gen, cert, tmp)
    query = tmp / 'IoEquations.lean'
    query.write_text(IO_EQUATIONS)
    equation, = re.findall(r'^equation (\S+)$', check_certificate(query, tmp).stdout, re.M)
    # A command of its own: what a `run_cmd` takes out of `air_sem` is back after it.
    source, first = cert.read_text(), '\nnoncomputable def '
    without = source.replace(first, f'\nattribute [-air_sem] _root_.{equation}\n{first}', 1)
    reject_first('io-argument-equation', without, 'canceled_step', tmp)
    print('io argument: sync_arms.canceled checks')


# Mutants of `Air2Lean/SemTree.lean`: the edits (the definition and the proof about it), and the checks of
# SemArms.lean that must fail.
DISPATCH_MUTANTS = {
    'dispatch-group-as-thread': (
        [('| some (name, args), some g => ConcM.groupTask g (discard (G name args))',
          '| some (name, args), some _ => discard (G name args)'),
         ('  · exact MonoBind.bind_mono_right fun _ => MonoBind.bind_mono_left (MonoBind.bind_mono_left (h _ _))\n',
          '  · exact MonoBind.bind_mono_left (h _ _)\n')],
        {'bound.groupConcurrent.leave', 'bound.groupAsync.leave'}),
    # A registry model runs in the turn of the step before it.
    'model-without-stop': (
        [('  if p.isModel name then ConcM.shared (modelCall p name args)\n',
          '  if p.isModel name then ConcM.liftMem (modelCall p name args)\n'),
         ('G name args = ConcM.shared (H name args)', 'G name args = ConcM.liftMem (H name args)'),
         ('  if p.isModel name then ConcM.shared (H name args)', '  if p.isModel name then ConcM.liftMem (H name args)'),
         ('    ConcM.shared x = others', '    ConcM.liftMem x = others'),
         ('    (if p.isModel name then ConcM.shared (H name args)', '    (if p.isModel name then ConcM.liftMem (H name args)'),
         ('show (if p.isModel name then ConcM.shared (', 'show (if p.isModel name then ConcM.liftMem ('),
         ('exact shared_mono (hH name args)',
          'exact ConcM.monotone_liftMem (fun x : MemM Value => x) monotone_id _ _ (hH name args)'),
         ('name args = ConcM.shared (modelCall p name args) := by', 'name args = ConcM.liftMem (modelCall p name args) := by')],
        {'model.stop'}),
}


def check_dispatcher(tmp):
    """SemArms.lean over each mutant of the module that it imports, compiled under another name."""
    arms = (ROOT / 'tests/roadmap/air-semantics/SemArms.lean').read_text()
    source = (ROOT / 'Air2Lean/SemTree.lean').read_text()
    for name, (edits, checks) in DISPATCH_MUTANTS.items():
        here = tmp / name
        here.mkdir()
        module, mutant = here / 'SemTreeMutant.lean', here / 'SemArms.lean'
        module.write_text(lean_mutant.edit(source, edits, name))
        compile_module(module, here)
        mutant.write_text(lean_mutant.edit(arms, [('import Air2Lean.SemTree\n', 'import SemTreeMutant\n')], name))
        result = run_certificate(mutant, here, '--run')
        failed = set(re.findall(r'^check FAILED (\S+)$', result.stdout, re.M))
        assert result.returncode != 0 and checks <= failed, (name, failed, result.stderr[-2000:])
        log_kill(SELF, name, SELF)
        print(f'mutant {name}: {", ".join(sorted(failed))} rejected')


# The functions of env-boundaries/air/<version> that have a certificate, and the models that they call. Lean checks
# those of the last version here, and those of 0.15.2 in loop_certificates.py. The names of `errno` have the
# number of an instance.
FILES_CERTIFIED = ['fs.File.close', 'fs.File.read', 'fs.File.readAll', 'fs.File.write', 'fs.File.writeAll', 'posix.close',
                   'posix.errno', 'posix.read', 'posix.unexpectedErrno', 'posix.write', 'std_io15.readAllClose',
                   'std_io15.writeAllClose'], ['close', 'read', 'write']
THREADED_CERTIFIED = ['Io.Threaded.closeFd', 'Io.Threaded.recoverableOsBugDetected', 'os.linux.errno',
                      'posix.unexpectedErrno'], ['close']
REGISTRY_CERTIFIED = {'0.14.1': FILES_CERTIFIED, '0.15.2': FILES_CERTIFIED, '0.16.0': THREADED_CERTIFIED,
                      '0.17.1': THREADED_CERTIFIED}
# Mutants of the certificate of extern-calls' `absSum`, which calls the model `extern:abs`: text, mutated text, the
# theorem that must break. The first oracle has no answer, which satisfies every inequality; the second reads
# another argument.
MODEL_MUTANTS = {
    'model-oracle-stuck': ('Models program := ⟨models⟩', 'Models program := ⟨fun _ _ => StateT.lift stuck⟩',
                           'air2lean_model_0_call'),
    'model-other-decoder': ('air2lean_model_0 ((args.getD 0 .void).toBV 32)', 'air2lean_model_0 ((args.getD 1 .void).toBV 32)',
                            'models_air2lean_model_0'),
}
MODEL_DEFINITIONS = {
    'model-other-argument': ('absSum', 'air2lean_model_0 p1', 'air2lean_model_0 p0', 'absSum_step'),
}
# The functions of interfaces/air/<version>/pair that certify, and two of atomic-arms: in one program with
# the open interface, they are concurrent and their generated definitions take the environment.
OPEN_CERTIFIED = ['debug.assert', 'math.isPowerOfTwo', 'mem.Alignment.fromByteUnits',
                  'mem.Allocator.allocBytesWithAlignment', 'mem.Allocator.create', 'mem.Allocator.destroy', 'pair.first',
                  'pair.make', 'pair.swap', 'pair.take']
OPEN_CERTIFIED_017 = ['debug.assert', 'math.isPowerOfTwo', 'mem.Alignment.fromByteUnits', 'mem.Allocator.allocBytesAligned',
                      'mem.Allocator.destroy', 'pair.swap', 'pair.take']
OPEN_CONCURRENT = ['atomic_arms.addSub', 'atomic_arms.storeRelease']
# Mutants of that program's generated module, as in `SPAWN_MUTANTS`.
REGISTRY_MUTANTS = {
    'open-atomic-other-value': ('atomic_arms_addSub', 'Zig.AtomicOrder.relaxed 1 p0 p1', 'Zig.AtomicOrder.relaxed 1 p0 (p1 + 1)',
                                'atomic_arms_addSub_step'),
    'open-store-other-value': ('swap', '4 i3 i5', '4 i3 i2', 'swap_step'),
}


def check_registry(binary, tmp):
    plain = lambda names: [name.split('__anon_')[0] for name in names]
    fixtures = ROOT / 'tests/roadmap'
    for version, (expected, called) in REGISTRY_CERTIFIED.items():
        namespace = 'Models' + version.replace('.', '')
        registry = fixtures / f"env-boundaries/registry/std{version.split('.')[1]}.json"
        models, cert, certified = certify(binary, fixtures / 'env-boundaries/air' / version, tmp, namespace, 'std_io16.',
                                          '--model-registry', str(registry))
        assert plain(certified) == expected, (version, certified)
        assert equations(cert) == [f'os.linux.{name}' for name in called], (version, equations(cert))
        air, here = tmp / f'open-{version}', f'Open{version.replace(".", "")}'
        shutil.copytree(fixtures / 'interfaces/air' / version / 'pair', air)
        for name in OPEN_CONCURRENT:
            shutil.copy(fixtures / 'atomic-arms/air' / version / f'{name}.json', air)
        gen, open_cert, certified = certify(binary, air, tmp, here, 'pair.', '--model-registry',
                                            str(fixtures / 'interfaces/registry-alloc.json'))
        names = OPEN_CERTIFIED_017 if version == '0.17.1' else OPEN_CERTIFIED
        assert plain(certified) == OPEN_CONCURRENT + names, (version, certified)
        assert f'\nvariable [{here}.Ext]\n' in open_cert.read_text(), open_cert
    source = cert.read_text()
    check_module(models, cert, tmp)
    check_module(gen, open_cert, tmp)
    print(f'model registries: {len(expected)} certified functions beside models and {len(certified)} '
          'beside an open interface check')
    # The program of the certificate without its models: a call of one is no step on memory any more.
    dropped, count = re.subn(r'(?s)(\ndef program : _root_\.Air2Lean\.Program := \{ funcs := #\[[^\]]*\], models := ).*? \}\n\n',
                             r'\1#[] }\n\n', source)
    assert count == 1, source[:2000]
    target, count = re.subn(r'(\ntheorem policies_targets_0 :\n.*\n      \[)(\] :=\n)', r'\1"pair.swap"\2', open_cert.read_text())
    assert count == 1, open_cert
    together([(reject_first, 'registry-models-dropped', dropped, 'air2lean_model_0_isModel', tmp),
              (reject_definitions, gen, open_cert, REGISTRY_MUTANTS, tmp),
              # A target of an indirect call that the program does not have (`Eval.targets_of`).
              (reject_first, 'policy-target-other-function', target, 'policies_targets_0', tmp)])
    check_model_calls(binary, tmp)


def equations(cert):
    """The registry models whose equation the certificate states."""
    return sorted(json.loads(name) for name in re.findall(
        r'^theorem air2lean_model_\d+_call .*:\n    modelCall program ("[^"]*") ', cert.read_text(), re.M))


def check_model_calls(binary, tmp):
    fixture = ROOT / 'tests/roadmap/extern-calls'
    shutil.copy(fixture / 'ExternModel.lean', tmp)
    compile_module(tmp / 'ExternModel.lean', tmp)
    air = tmp / 'model-calls-air'
    air.mkdir()
    shutil.copy(fixture / 'air/0.16.0-trusted/trusted.absSum.json', air)
    gen, cert, certified = certify(binary, air, tmp, 'ModelCalls', 'trusted.', '--model-registry',
                                   str(fixture / 'registry.json'))
    source = cert.read_text()
    assert certified == ['trusted.absSum'] and equations(cert) == ['extern:abs'], (certified, equations(cert))
    assert 'theorem absSum_run ' in source, 'an equality with the generated definition'
    check_module(gen, cert, tmp)
    for old, _, _ in MODEL_MUTANTS.values():
        assert source.count(old) == 1, old
    together([(reject_first, name, source.replace(old, new), theorem, tmp)
              for name, (old, new, theorem) in MODEL_MUTANTS.items()] +
             [(reject_definitions, gen, cert, MODEL_DEFINITIONS, tmp, ['ExternModel.olean'])])


def check_modeled_panic_cycle(binary, tmp):
    gen, cert = translate_fixture(binary, tmp, 'panic', 'PanicCycle')
    source, generated = cert.read_text(), gen.read_text()
    assert 'theorem f_run ' in source and 'theorem f_complete ' in source, source
    body = re.search(r'^def f [^\n]*\n(?:[ \t].*\n|\n)*', generated, re.M)
    assert body and re.search(r'throw \(\.site \w+ \d+ \.overflow\)', body[0]), generated
    assert 'partial_fixpoint' not in generated, generated
    assert 'PanicCycle.f.fixpoint_induct' not in source, source
    # Check the actual certificate plus independent kernel-computed facts about its complete
    # original Program. The executable graph is acyclic; native recursion and D5 stay original.
    # This pure case does not cover a positive MM/CM entry charge.
    handler = "debug.FullPanic((function 'defaultPanic')).integerOverflow"
    checks = tmp / 'PanicCyclePolicy.lean'
    program = 'PanicCycle.AirCert.program'
    checks.write_text(source + '\n' + '\n'.join([
        f'example : ({program}.lookup {json.dumps(handler)}).isSome = true := by decide +kernel',
        f'example : {program}.recursive {json.dumps(handler)} = true := by decide +kernel',
        f'example : {program}.recursive "panic.f" = true := by decide +kernel',
        f'example : {program}.usesMemory "panic.f" = false := by decide +kernel',
        f'example : {program}.ticked "panic.f" = false := by decide +kernel',
        f'example : {program}.entryTicked "panic.f" = false := by decide +kernel',
    ]) + '\n')
    check_module(gen, checks, tmp)
    assert compiler_metadata(gen, tmp) == [], 'modeled panic must remove the executable cycle'
    print('modeled panic: acyclic executable certificate checks; original recursive policy retained')


def check_regressions():
    """Audit regressions for the placement and same-arbitrary-oracle boundaries, for an integer
    with padding bits in memory and for a packed local stored field by field."""
    for name in ('PlacementCounterexample', 'RenumberOracle', 'PaddedInt', 'PackedLocalCounterexample'):
        result = lean(ROOT / f'tests/roadmap/air-semantics/{name}.lean')
        assert result.returncode == 0, result.stdout + result.stderr


# The options of a deep quotation of an exported function after its comment, which is no Lean syntax.
COMMENT_FIRST = re.compile(r'^(set_option maxRecDepth \d+ in\n)(/-- .* -/\n)(?=noncomputable def raw_)', re.M)


def check_long_quotation(binary, tmp):
    """A certificate reduces its quoted functions and never runs them (`noncomputable`): Lean's compiler does not
    get through the quotation of a long function, here the compression functions of SHA-2."""
    _, cert, _ = certify(binary, ROOT / 'tests/roadmap/std-sha2/air/linux/0.15.2', tmp, 'LongQuotation', 'sha2.')
    source = re.sub(r'^import LongQuotationGen\n', '', cert.read_text(), flags=re.M)
    program = source.index('\n\n', source.index('\ndef program : '))
    exported = re.findall(r'^(?:set_option maxRecDepth \d+ in\n)?/-- [^\n]* -/\nnoncomputable def raw_\d+ : .*?\n\n', source, re.M | re.S)
    assert len(exported) == len(re.findall(r'def raw_\d+ : ', source)), 'every exported function'
    text = '\n\n'.join((source[:program], *exported, 'end LongQuotation.AirCert\n'))
    quotations = tmp / 'Quotations.lean'
    quotations.write_text(text)
    check_certificate(quotations, tmp)
    print(f'long quotations: std-sha2 elaborates, with {len(exported)} exported functions')
    after_comment, count = COMMENT_FIRST.subn(r'\2\1', text)
    assert count, 'no deep quotation of an exported function'
    for name, mutated, error in (
            ('quotation-compiled', text.replace('noncomputable ', ''), 'maximum recursion depth has been reached'),
            ('quotation-option-after-comment', after_comment, "unexpected token 'set_option'")):
        mutant = tmp / f'Mutant-{name}.lean'
        mutant.write_text(mutated)
        result = run_certificate(mutant, tmp)
        assert result.returncode != 0 and error in result.stdout, (name, result.stdout[-2000:], result.stderr[-2000:])
        log_kill(SELF, name, SELF)
        print(f'mutant {name}: rejected')


def check_round_trip():
    fixture = ROOT / 'tests/roadmap/air-semantics/RoundTrip.lean'
    result = lean(fixture)
    assert result.returncode == 0, result.stdout + result.stderr
    tables = fixture.read_text().count('\n#eval checkTable ')
    # RoundTrip's line per table: the complete original program binds the certified names.
    assert len(re.findall(r'original AIR terms and \d+ certified names bound', result.stdout)) == tables, \
        result.stdout
    assert result.stdout.count('another shared layout rejected') == 1, result.stdout
    log_kill(SELF, 'shared-layout-other', SELF)
    print(result.stdout, end='')


def main():
    global LEAN_SLOTS
    parser = argparse.ArgumentParser()
    parser.add_argument('binary', type=Path)
    parser.add_argument('--native-binding-only', action='store_true',
                        help='run only complete native debug-ID binding and rejection controls')
    parser.add_argument('--jobs', type=int, default=1, help='Lean processes at once (3 to 5.5 GB each)')
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error('--jobs needs at least 1')
    if args.native_binding_only:
        check_native_binding()
        return
    LEAN_SLOTS = threading.Semaphore(args.jobs)
    with tempfile.TemporaryDirectory() as tmp:
        def apart(check, *inputs):
            """`check` with a directory of its own."""
            check(*inputs, Path(tempfile.mkdtemp(dir=tmp)))

        together([(check_regressions,), (check_round_trip,), (check_native_binding,), (apart, check_dispatcher)]
                 + [(apart, reject_mutant, name, (ROOT / 'Proofs' / ex / 'AirCert.lean').read_text(), *mutation)
                    for name, (ex, *mutation) in MUTATIONS.items()]
                 + [(apart, check, args.binary) for check in (
                     check_caller, check_runner, check_slices, check_clique_order, check_view_calls, check_null_pointers,
                     check_carried, check_struct_values, check_union_values, check_array_values, check_bit_operations,
                     check_globals, check_atomic_arms, check_spawns, check_sync, check_io_argument, check_modeled_panic_cycle,
                     check_places, check_registry, check_casts, check_compares, check_constants, check_errstores, check_parts,
                     check_long_quotation)])
    print('AIR semantics Lean checks passed')


if __name__ == '__main__':
    main()
