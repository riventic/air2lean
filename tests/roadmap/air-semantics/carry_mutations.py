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
    # The arguments: bytes, of a carried type of the table only.
    'carried-id-unbounded': one('if f.types.size < t && t ≤ 2 * f.types.size then', 'if f.types.size < t then',
                                'carried.arg.past'),
    # A read of an undefined part is `.unspecified`, never a value, and a carried part keeps its bytes.
    'settled-undefined-zero': one('@Zig.Bytes.get Value e Value bs 0',
                                  '@Zig.Bytes.get Value e Value (bs.map fun | .undef => .int 0 | b => b) 0',
                                  'carried.field.undef carried.item.undef carried.payload.undef '
                                  'carried.err.payload.undef carried.union.field.undef'),
    'part-not-settled': one('then pure v else settled f rt v', 'then pure v else pure v',
                            'carried.field.undef carried.field.nested.undef'),
    'part-always-settled': one('  if (carriedTy? f rt).isSome then pure v else',
                               '  if (carriedTy? f rt).isSome then settled f (rt - f.types.size - 1) v else',
                               'carried.field.kept carried.payload.kept carried.err.payload.kept carried.union.field.kept'),
    'part-size-unchecked': one('decode := fun bs => pure (.bytes (bs.extract 0 e.size)) }',
                               'decode := fun bs => pure (.bytes bs) }', 'carried.payload.kept'),
    'part-null-negated': one('(ptrOpt f t)) != neg))', '(ptrOpt f t)) == neg))',
                             'carried.null.test carried.nonnull.test'),
    'part-err-negated': one('(← v.errIsErr) != neg))', '(← v.errIsErr) == neg))',
                            'carried.err.test carried.err.test.err carried.nonerr.test'),
    'part-code-as-payload': one('    | .errCode => v.errGetErr\n', '    | .errCode => v.errGet\n', 'carried.err.code'),
    'part-tag-as-payload': one('    | .tag => if unionTy f t then v.field 0', '    | .tag => if unionTy f t then v.field 1',
                               'carried.tag'),
    'part-inactive-field': one('do partVal f rt (← unionField f t idx v)', 'do partVal f rt (← v.field 1)',
                               'carried.union.field.inactive'),
    'part-extern-whole': one('| some e, .bytes bs => pure (.bytes (bs.extract 0 e.size))',
                             '| some _, .bytes bs => pure (.bytes bs)', 'carried.extern.field.kept'),
    'part-item-first': one('do partVal f rt (← v.item (← k))', 'do partVal f rt (← v.item (← k *> pure 0))',
                           'carried.item carried.item.past'),
    # An instruction that makes a carried value.
    'made-undefined-zero': one('(((layoutOf f t).map (·.1)).getD 0) .undef))', '(((layoutOf f t).map (·.1)).getD 0) (.int 0)))',
                               'carried.make.some carried.make.ok carried.make.union carried.make.struct'),
    'made-nan-canonical': one('      if exact && (Zig.Float.ofBits', '      if false && (Zig.Float.ofBits', 'carried.make.nan'),
    'made-optional-unchecked': one('if !(optTy f t && partOk f c v) then stuck', 'if !(optTy f t) then stuck',
                                   'carried.make.some.part'),
    'made-optional-pointer-flag': one('else if ptrOpt f t then match v, itemEnc? f t with',
                                      'else if false then match v, itemEnc? f t with', 'carried.make.some.ptr'),
    'made-errunion-unchecked': one('if partOk f c v then made (.errOk v) else stuck', 'made (.errOk v)',
                                   'carried.make.ok.part'),
    'made-count-unchecked': one('if initCount? f t == some vs.length &&\n', 'if\n',
                                'carried.make.struct.count carried.make.sentinel.unknown'),
    'made-count-covered': one('shelled t && initCount? f t == some elems.size &&', 'shelled t &&',
                              'carried.make.sentinel.unknown.outside'),
    'made-part-unchecked': one('(ts.zip vs).all fun (c, v) => partOk f c v)', '(ts.zip vs).all fun _ => true)',
                               'carried.make.struct.part'),
    'made-sentinel-dropped': one('made (.ofList (vs ++ (sentinelValue? f t).toList))', 'made (.ofList vs)',
                                 'carried.make.sentinel'),
    'made-extern-pointer-bytes': one('if bs.any (·.isPtrFrag) then stuck else', 'if false then stuck else',
                                     'carried.make.extern.ptr'),
    'made-extern-pointer-covered': one('(base a).isNone || !tyHoldsPtr f.types ft', 'true',
                                       'carried.make.extern.ptr.outside'),
    # Memory: a load copies part by part, so a part without a value is undefined in the copy, and stays so when it is stored.
    'load-struct-whole': one('if layout == "packed" then @Zig.Bytes.Copy.leaf Value e else',
                             'if true then @Zig.Bytes.Copy.leaf Value e else', 'carried.store.parts'),
    'load-array-whole': one('Zig.Bytes.Copy.items (len + if sentinel then 1 else 0) (byteSize f c) (copyOf f n c)',
                            '@Zig.Bytes.Copy.leaf Value e', 'carried.load carried.load.value'),
    'load-optional-whole': one('Zig.Bytes.Copy.option (byteSize f t) (byteSize f c) (copyOf f n c)',
                               '@Zig.Bytes.Copy.leaf Value e', 'carried.load.some'),
    'load-errunion-whole': one('=> Zig.Bytes.Copy.errUnion b d (byteSize f t) size align (copyOf f n p)',
                               '=> @Zig.Bytes.Copy.leaf Value e', 'carried.load.ok'),
    'load-variant-dropped': one('| some k => let c := (fs[k]?.map (·.2)).getD f.types.size; (byteSize f c, copyOf f n c)',
                                '| some _ => (0, Zig.Bytes.Copy.fields 0 [])', 'carried.load.variant'),
    'load-slice-carried': one('  (itemEnc? f t).isSome && sliceFree f.noBody (f.types.size + 1) t\n',
                              '  (itemEnc? f t).isSome\n', 'carried.load.slice'),
    'store-undefined-zero': one('  | some _, .bytes bs => Zig.storeBytes p align bs',
                                '  | some _, .bytes bs => Zig.storeBytes p align (bs.map fun | .undef => .int 0 | b => b)',
                                'carried.store.parts carried.store.undef'),
}

# name -> the edit of Air2Lean/SemCarry.lean, and the SemArms checks that must fail.
PASS = {
    'carry-operand-left': one('  if c.undefd v || nan && c.exactNan v then', '  if false then',
                              'carry.arg.part carry.result'),
    # A NaN constant: exact bits where the emitter writes them, undefined ones elsewhere.
    'carry-nan-defined-left': one('  if c.undefd v || nan && c.exactNan v then', '  if c.undefd v then', 'carry.nan.defined'),
    'carry-nan-exact-in-optional': one('if !exact && c.exactNan e then viaTuple is t e false', 'if false then viaTuple is t e false',
                                       'carry.nan.opt carry.nan.wrap'),
    'carry-unread-parameter-plain': one('if a.hasUndefExcept f.admitsUndefPtr || a.insts', 'if a.insts', 'carry.arg.unread'),
    'carry-result-kept': one('    if raw == rawRet then', '    if true then', 'carry.result.decoded carry.plain.call'),
    'carry-shared-result-plain': one('if ns.any rs.contains then rs.insertMany ns else rs', 'if false then rs.insertMany ns else rs', 'fn.carried.value'),
    'carry-plain-left': one('  if c.isCarried v then return (is, v)\n', '  if true then return (is, v)\n',
                            'carry.plain.result carry.plain.arg carry.plain.block'),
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
