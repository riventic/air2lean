# Two assembly blocks with one generated definition (2026-12-30)

Status: fixed in the same change. Found while the AIR semantics got its assembly blocks (V02).

## The fact

A generated module has one definition (`airIsa_<hash>`) per distinct inline-assembly block, and every
occurrence of the block calls it. "Distinct" was decided by a key (`asmKey` in `Air2Lean/Emit.lean`) of
the template, the constraints and the operand widths. The names of the operands were not in it, nor were
the clobbers, but the names decide which register each `%[name]` of the template is. The translator
decoded the first block with a key and dropped every later one with the same key.

## Failure scenario

`tests/roadmap/asm-identity/pack.zig` (aarch64) has two functions with the same template and constraints.
`rgb565` names its inputs `r`, `g`, `b`; `bgr565` names the same parameters `b`, `g`, `r`. Both generated
functions called one definition, that of the function translated first (`bgr565`). The kernel accepted a
proof of `rgb565 255 0 0 = pure 0x1F` over that translation. The instructions give `0xF800`.

`divide.zig` is the pair for x86_64: with the names `a` and `b` of `xorl %edx, %edx; divl %[b]` exchanged
the block divides `a` by itself, and it faults for `a = 0`, not for `b = 0`.

The translator gave no diagnostic, and the module built: the preamble held one definition only.

## Reach

Since the first inline assembly (`5a849265f4`, 2026-10-02) for an `opaque` block. There a caller's
hypothesis about the opaque (ASM-02) spoke about both blocks. Since the instruction model (A02) the wrong
definition was a computed value, on every architecture and version with inline assembly.

No committed translation was wrong. Every `assembly` instruction in the tracked AIR files (`*.json`) was
read: 38 distinct combinations of template, constraints and operand names, no two of which differ in the
names only.

A clobber alone changed no result: the same instructions compute the same values. But the footprint check
(`airIsa_<hash>_wf`) covered only the first block's clobbers. The checker ran it for each block.

## The fix

`Air2Lean/AsmIdentity.lean` has one function for the identity of a block (`AsmIdentity.ofInst?`): the
architecture, the template, each operand's name, constraint, width and pointer flag, the clobbers, the
memory regions, and whether the block is defined or opaque. The definition is a function of the identity
alone (`AsmIdentity.def?`), and the preamble and the call sites both use it. The hashed text has the length
of every string and list before it, so two identities never have the same text.

The hash has 32 bits, so two identities can share a name. The translator compares the identities, and
stops with `ASM_NAME_COLLISION` if two have one name (`collide.zig` is such a pair). Before, a collision of
two keys gave two declarations of one name, which only the Lean build refused.

Checks: `tests/roadmap/asm-identity/check.sh` (both pairs and the collision, exported from Zig 0.15.2,
0.16.0 and 0.17.1; 0.14.1 exports no inline assembly). `mutations.py` drops the names from the key again,
among other mutants.
