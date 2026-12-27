#!/usr/bin/env python3
"""Mutants of the memory at program start (`Air2Lean/SemGlobals.lean`, V01); Q02, docs/mutation-map.md.

    python3 -B tests/roadmap/air-semantics/start_mutations.py [--list] [--only NAME]... [--jobs N]

Each mutant is one well-typed change: the bytes of a kind of initial value, the environment's part
(`extern`), the instances of a `threadlocal` global, or a condition of the block table. The runner is
mutations.py's: the mutated module must build in a check tree, and then `SemArms.lean` must fail every
check that the mutant names.
"""
from pathlib import Path
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import mutations  # noqa: E402
from mutations import one  # noqa: E402

# The key of an unnamed constant's block: its type's alignment and its bytes.
KEY_ALIGN = 'fun f ids g => (((f.layouts[g.ty]?).bind (·.align)).getD 1,\n'
KEY_BYTES = '      match initBytes f (blockOf f ids) g with\n      | some bs => .inl bs\n'
KIND = 'if g.name.isSome && !g.isConst then .global else .constGlobal'

# name -> the edit of Air2Lean/SemGlobals.lean (of `BYTES`: Air2Lean/Sem.lean), and the SemArms checks that must fail.
GLOBALS = {
    'global-const-writable': one(KIND, 'if g.name.isSome then .global else .constGlobal', 'global.const.store'),
    'global-var-read-only': one(KIND, 'if false then .global else .constGlobal', 'global.var.store'),
    'global-lit-key-bytes-ignored': one(KEY_BYTES, KEY_BYTES.replace('.inl bs', '.inl (bs.extract 0 0)'),
                                        'global.lit.distinct'),
    'global-lit-key-align-ignored': one(KEY_ALIGN, 'fun f ids g => (1,\n', 'global.lit.align'),
    'global-cycle-accepted': one('  if let some (k, j) := gb.cyclic[0]? then\n',
                                 '  if let some (k, j) := (none : Option (Nat × Nat)) then\n', 'global.lit.cycle'),
    # What has no bytes: no initial value, a part of another type than its place.
    'global-noinit-accepted': one('  | some v => constBytes f.noBody blockOf true g.ty v\n  | none => none\n',
                                  '  | some v => constBytes f.noBody blockOf true g.ty v\n  | none => some #[.undef]\n',
                                  'global.noinit global.none.reach'),
    'global-noaddr-reach-ignored': one('    if bad\' == bad then bad else closeRefs refs n bad\'\n', '    bad\n',
                                       'global.none.reach'),
    # A function's type has no size in an export, and its address is a block all the same.
    'global-func-needs-size': one('  | some (.func ..) => some #[.undef]\n',
                                  '  | some (.func ..) => (layoutOf f g.ty).map fun l => Array.replicate l.1 .undef\n',
                                  'global.func.distinct global.func.of.block'),
}

# The bytes of a constant (`constBytes`, `Air2Lean/Sem.lean`): an initial value's and a stored one's.
BYTES = {
    'global-init-type-unchecked': one('  if valOkIn f (f.types.size + 1) t w then some w else none\n', '  some w\n',
                                      'global.init.type init.part.type store.part.type'),
    'global-agg-length-unchecked': one('      if aggCount? f t != some elems.length then none\n',
                                       '      if false then none\n', 'init.agg.short store.part.short'),
    # `undefined` parts: undefined bytes and bits, and the defined parts around them.
    'global-undefined-zero': one('  | .undef _ => (layoutOf f t).map fun l => Array.replicate l.1 .undef\n',
                                 '  | .undef _ => (layoutOf f t).map fun l => Array.replicate l.1 (.int 0)\n',
                                 'global.undefined init.struct.undef init.array.undef init.opt.undef '
                                 'init.errunion.undef init.union.undef store.part.struct.undef '
                                 'store.part.local.undef'),
    'global-undefined-bits-zero': one('mask := fun _ => 0 }\n', 'mask := fun _ => BitVec.allOnes _ }\n',
                                      'init.packed.undef init.vec.bits.undef store.part.packed.undef'),
    'global-undefined-payload-spreads': one(
        '      let payload := constBytes f blockOf false c v\n',
        '      if v.isUndef then (layoutOf f t).map fun l => Array.replicate l.1 .undef else\n'
        '      let payload := constBytes f blockOf false c v\n', 'init.opt.flag store.part.opt.flag'),
    'global-undefined-slice-pointer-spreads': one('(part n.isUndef f.dialect.ptrBytes', '(part true f.dialect.ptrBytes',
                                                  'init.slice.len store.part.slice.len'),
    'global-packed-fields-reversed': one('  constPacked (structPacked ds) ', '  constPacked (structPacked ds.reverse) ',
                                         'init.packed init.packed.part'),
    'global-vec-bits-as-strides': one('    | none => false\n  if strided then\n',
                                      '    | none => true\n  if strided then\n', 'init.vec.bits init.be.vec.bits'),
    'global-vec-lanes-unreversed': one('(if f.dialect.bigEndian then ds.reverse else ds)', 'ds', 'init.be.vec.bits'),
    # What has no bytes at another target.
    'global-packed-undef-extended': one('Bool := !f.dialect.packedExt\n', 'Bool := true\n',
                                        'init.be.packed.undef.extended'),
    'global-slice-length-unchecked': one(" && f.sliceTy t && sliceFits f v then", ' && f.sliceTy t then',
                                         'init.32.slice.length'),
    'global-nan-words-ignored': one('(f.layouts[t]?.getD {}).floatWords.isEmpty', 'true', 'init.be.f80.nan'),
    'global-nan-little-endian': one('(Zig.intBytesOf (byteOrder f) (BitVec.ofNat', '(Zig.intBytesOf .little (BitVec.ofNat',
                                    'init.be.nan'),
    # A NaN's exact bits: where the generated code has them, and nowhere else.
    'global-nan-bits-dropped': one('      if exact && sameTy f t\' t', '      if false && sameTy f t\' t', 'init.nan'),
    'global-nan-bits-under-optional': one('      if exact && sameTy f t\' t', '      if sameTy f t\' t', 'init.nan.opt'),
}

GLOBALS |= {
    # `extern` globals: the environment's value, of the global's type, and its storage.
    'global-extern-ignored': one('  match g.isExtern, bytes with\n', '  match false, bytes with\n', 'global.extern'),
    'global-extern-type-unchecked': one('if ok w then some (e.encode w) else none', 'some (e.encode w)',
                                        'global.extern.type'),
    'global-extern-storage-dropped': one('(blocks ++ ext.storage.map Zig.ExternBlock.global)', 'blocks',
                                         'global.extern.storage'),
    # `threadlocal` globals: no constant points into one, and each thread has its own instance.
    'global-tls-const-accepted': one('block := if g.threadlocal then none else id', 'block := id', 'global.tls.const'),
    'global-tls-const-in-init': one(
        '    if f.globals[g]?.any (·.threadlocal) then none else (ids[g]?)', '    (ids[g]?)', 'global.tls.init'),
    'global-tls-main-missing': one('    if tls.isEmpty then m else', '    if true then m else',
                                   'global.tls global.tls.store'),
    'global-tls-thread-missing': one('  | inits => Zig.ConcM.tlsThread inits x\n', '  | _ => x\n',
                                     'bound.tls.initial bound.tls.own'),
}

# mutations.py's runner over this family alone.
mutations.SELF = 'tests/roadmap/air-semantics/start_mutations.py'
mutations.GROUPS = {'globals': ('Air2Lean/SemGlobals.lean', 'tests/roadmap/air-semantics/SemArms.lean'),
                    'bytes': ('Air2Lean/Sem.lean', 'tests/roadmap/air-semantics/SemArms.lean')}
mutations.COMPILED = ['Air2Lean/Sem.lean', 'Air2Lean/SemGlobals.lean']
mutations.MUTANTS = {name: (group, mutant) for group, family in (('globals', GLOBALS), ('bytes', BYTES))
                     for name, mutant in family.items()}


if __name__ == '__main__':
    sys.exit(mutations.main())
