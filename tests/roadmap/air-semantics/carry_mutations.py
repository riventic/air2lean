#!/usr/bin/env python3
"""Mutants of the values carried as bytes (V01): the interpreter's arms (`Air2Lean/Sem.lean`) and the pass that
writes the translator's decision out (`Air2Lean/SemCarry.lean`); Q02, docs/mutation-map.md.

    python3 -B tests/roadmap/air-semantics/carry_mutations.py [--list] [--only NAME]... [--jobs N]

Each mutant is one well-typed change: an undefined byte that becomes a value or an error too many, a shape or type
check, a part of the wrong place, or a rule of the pass. The runner is mutations.py's: the mutated module must build
in a check tree, and then `SemArms.lean` must fail every check that the mutant names.
"""
from pathlib import Path
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import mutations  # noqa: E402
from mutations import one  # noqa: E402

# name -> the edit of Air2Lean/Sem.lean, and the SemArms checks that must fail.
CARRIED = {
    # The arguments: as many bytes as the type has, the parts of its shape, a carried type of the table only.
    'carried-size-unchecked': one('    | _, .bytes bs => (layoutOf f t).all (·.1 == bs.size)\n', '    | _, .bytes _ => true\n',
                                  'carried.arg.size carried.arg.part.size'),
    'carried-error-set-unchecked': one(
        '    | some (.errorUnion s _), .errErr name => errIn f s name\n    | some (.errorUnion _ p), .errOk w => carriedOk',
        '    | some (.errorUnion _ _), .errErr _ => true\n    | some (.errorUnion _ p), .errOk w => carriedOk',
        'carried.arg.error'),
    'carried-count-unchecked': one('      | some ts => w.hasCount ts.length && ', '      | some ts => ', 'carried.arg.count'),
    'carried-id-unbounded': one('if f.types.size < t && t ≤ 2 * f.types.size then', 'if f.types.size < t then',
                                'carried.arg.past'),
    # A read of an undefined part is `.unspecified`, never a value, and a carried part keeps its bytes.
    'settled-undefined-zero': one('if bs.size == e.size then e.decode bs else stuck',
                                  'if bs.size == e.size then e.decode (bs.map fun | .undef => .int 0 | b => b) else stuck',
                                  'carried.field.undef carried.item.undef carried.payload.undef '
                                  'carried.err.payload.undef carried.union.field.undef'),
    'part-not-settled': one('then pure v else settled f.noBody (f.types.size + 1) rt v', 'then pure v else pure v',
                            'carried.field.undef carried.field.nested.undef'),
    'part-always-settled': one('  if (carriedTy? f rt).isSome then pure v else',
                               '  if (carriedTy? f rt).isSome then settled f.noBody (f.types.size + 1) (rt - f.types.size - 1) v else',
                               'carried.field.kept carried.payload.kept carried.err.payload.kept carried.union.field.kept'),
    'part-null-negated': one('(ptrOpt f t)) != neg))', '(ptrOpt f t)) == neg))',
                             'carried.null.test carried.nonnull.test carried.nonnull.part'),
    'part-err-negated': one('(← v.errIsErr) != neg))', '(← v.errIsErr) == neg))',
                            'carried.err.test carried.err.test.err carried.nonerr.test'),
    'part-code-as-payload': one('    | .errCode => v.errGetErr\n', '    | .errCode => v.errGet\n', 'carried.err.code'),
    'part-tag-as-payload': one('    | .tag => if unionTy f t then v.field 0', '    | .tag => if unionTy f t then v.field 1',
                               'carried.tag'),
    'part-inactive-field': one('do partVal f rt (← unionField f t idx v)', 'do partVal f rt (← v.field 1)',
                               'carried.union.field.inactive'),
    'part-extern-whole': one('| some e, .bytes bs => pure (.bytes (Zig.Raw.ofArray e.size bs).toArray)',
                             '| some _, .bytes bs => pure (.bytes bs)', 'carried.extern.field.kept'),
    'part-item-first': one('do partVal f rt (← v.item (← k))', 'do partVal f rt (← v.item (← k *> pure 0))',
                           'carried.item carried.item.past'),
    # An instruction that makes a carried value.
    'made-undefined-zero': one('(((layoutOf f t).map (·.1)).getD 0) .undef))', '(((layoutOf f t).map (·.1)).getD 0) (.int 0)))',
                               'carried.make.some carried.make.ok carried.make.union carried.make.struct'),
    'made-nan-canonical': one('      if exact && (Zig.Float.ofBits', '      if false && (Zig.Float.ofBits', 'carried.make.nan'),
    'made-optional-unchecked': one('if optTy f t then pure (.optSome v)', 'if true then pure (.optSome v)',
                                   'carried.make.some.type'),
    'made-errunion-unchecked': one('if isErrorUnion f t then pure (.errOk v)', 'if true then pure (.errOk v)',
                                   'carried.make.ok.type'),
    'made-count-unchecked': one('(partTys? f t .void).isSome && initCount? f t == some vs.length then',
                                '(partTys? f t .void).isSome then', 'carried.make.struct.count'),
    'made-sentinel-dropped': one('pure (.ofList (vs ++ (sentinelValue? f t).toList))', 'pure (.ofList vs)',
                                 'carried.make.sentinel'),
    'made-extern-pointer-bytes': one('if bs.any (·.isPtrFrag) then stuck else', 'if false then stuck else',
                                     'carried.make.extern.ptr'),
    'made-extern-pointer-covered': one('(base a).isNone || !tyHoldsPtr f.types ft', 'true',
                                       'carried.make.extern.ptr.outside'),
    # Memory: a part without a value is undefined in the copy, and stays undefined when it is stored.
    'load-part-decoded': one('      | none => orUndef e (@Zig.decodeLoad Value e blocks bs)',
                             '      | none => @Zig.decodeLoad Value e blocks bs',
                             'carried.load carried.load.value carried.store.parts'),
    'load-flag-decoded': one('match ← orUndef e (s.decode bs) with', 'match ← s.decode bs with', 'carried.load.flag'),
    'store-undefined-zero': one('    | .bytes bs => pure bs\n    | v => match shell? f t with',
                                '    | .bytes bs => pure (bs.map fun | .undef => .int 0 | b => b)\n    | v => match shell? f t with',
                                'carried.load.flag carried.make.extern'),
    'store-undefined-part-zero': one(
        '      | .bytes bs => (Zig.Raw.ofArray e.size bs).toArray\n      | v => e.encode v',
        '      | .bytes bs => (Zig.Raw.ofArray e.size bs).toArray.map fun | .undef => .int 0 | b => b\n'
        '      | v => e.encode v', 'carried.store.parts carried.store.undef'),
}

# name -> the edit of Air2Lean/SemCarry.lean, and the SemArms checks that must fail.
PASS = {
    'carry-operand-left': one('  if c.undefd v || nan && c.exactNan v then', '  if false then',
                              'carry.arg.unread carry.arg.part carry.result'),
    # A NaN constant: exact bits where the emitter writes them, undefined ones elsewhere.
    'carry-nan-defined-left': one('  if c.undefd v || nan && c.exactNan v then', '  if c.undefd v then', 'carry.nan.defined'),
    'carry-nan-exact-in-optional': one('if !exact && c.exactNan e then viaTuple is t e false', 'if false then viaTuple is t e false',
                                       'carry.nan.opt carry.nan.wrap'),
    'carry-unread-parameter-plain': one('if a.hasUndefExcept f.admitsUndefPtr || a.insts', 'if a.insts', 'carry.arg.unread'),
    'carry-result-kept': one('    if raw || !targets.any c.facts.rets.contains then', '    if true then',
                             'carry.result.decoded'),
    'carry-try-swapped': one('.condBr err (← body e) ok', '.condBr err ok (← body e)', 'carry.try.value carry.try.err'),
    'carry-retload-left': one('  | .retLoad p =>\n    if !raw then', '  | .retLoad p =>\n    if true then', 'carry.retload'),
    'carry-local-register': one('    if c.blocks.contains i.id then', '    if false then',
                                'carry.local.undef carry.local.value'),
    # A load that nothing uses: no value, but an access.
    'carry-unused-load-decoded': one('if c.unused.contains i.id then', 'if false then',
                                     'carry.load.unused carry.load.unused.debug'),
    'carry-used-load-as-unused': one('      if !used.contains i.id && ', '      if ', 'carry.load.used'),
}

# mutations.py's runner over this family alone.
mutations.SELF = 'tests/roadmap/air-semantics/carry_mutations.py'
mutations.GROUPS = {'carried': ('Air2Lean/Sem.lean', 'tests/roadmap/air-semantics/SemArms.lean'),
                    'pass': ('Air2Lean/SemCarry.lean', 'tests/roadmap/air-semantics/SemArms.lean')}
mutations.COMPILED = ['Air2Lean/Sem.lean', 'Air2Lean/SemCarry.lean']
mutations.MUTANTS = {name: (group, mutant) for group, family in (('carried', CARRIED), ('pass', PASS))
                     for name, mutant in family.items()}


if __name__ == '__main__':
    sys.exit(mutations.main())
