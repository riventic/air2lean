# Integer bit operations

`clz`, `ctz`, `popcount`, and `shl_with_overflow` AIR normalize to explicit typed operations.
The existing exporter already emits their operands. The dedicated gate exports compiler-generated
fixtures for Zig 0.16.0 on reference x86_64-linux with baseline CPU and ReleaseSafe. It compares
the generated Lean with stock Zig execution on the current host, whose OS and architecture
are recorded separately in the manifest. This establishes observations for these integer
kernels; it does not qualify the full foreign target backend or ABI. The same tag spelling exists in the older
exporters; it does not establish their differential qualification.

`Zig.clz m a` counts leading zero bits, `Zig.ctz m a` counts trailing zero bits, and
`Zig.popcount m a` counts one bits in the fixed-width representation. Signed operands use their
two's-complement bits, so `popcount(-1)` equals the source width. Both zero-count operations
return the source width for zero, including u1 and u0. The result is the smallest unsigned
integer that can represent the source width: zero bits for u0 and `floor(log2(n)) + 1` otherwise.
Malformed result widths, signed count results, and non-integer operands fail before emission.

`Zig.shlWithOverflow s a b` returns a `Zig.Result` containing `(a << b, flag)` with wrapped
result bits and a u1 flag when the shift count is valid.
The flag is zero exactly when shifting the result back recovers `a`. The reverse shift is
arithmetic for signed inputs and logical for unsigned inputs. In particular, unsigned `1:u8`
shifted by 7 gives `(128,0)`, while signed `1:i8` gives `(128,1)`. Signed `-1:i8` shifted by 7
gives `(-128,0)`. For a valid count, a zero operand never loses bits. The shift-count type is the unsigned
`Log2Int` type for the operand. Although a u2 count can represent 3 for a u3 operand, count
3 is illegal behavior. The runtime returns `.illegal` whenever a nonzero count reaches or
exceeds the width, including for a zero operand. A zero count preserves the operand and a
zero flag, including the compiler-folded u0 case. Native differential execution excludes
those illegal inputs explicitly; model tests assert the illegal result. Ordinary lost-bit
overflow returns a flag and does not raise an overflow panic.

The checker applies the same count rule to every shift (`CheckCtx.checkShiftCount`): `<<`,
`>>`, `@shlExact` and `@shrExact` take the unsigned `Log2Int` count with the operand's lane
count, and the result has the operand's type. The runtime reads a count as a natural number and
relies on the `Log2Int` count of a power-of-two width being in range, so a signed or wider
count is rejected, never translated (`docs/architecture-audit/2026-11-26-shift-count-guard.md`,
"The amount's type"). `<<|` is defined for every count and takes an unsigned count of any width
(Zig 0.15 and later pass a wider one on; 0.14.1 limits it to the operand's type first) or a
constant that is not negative (0.14.1 gives a comptime-known count the operand's type, signed
or not). Zig 0.14.1 also compiles `x <<| c` with a signed `c` that is not a constant, which
later versions reject; the translator rejects it, since the runtime would read a negative count
as a large one.

Integer vectors use these scalar definitions independently on each lane. Count results keep
the input lane count, and shift overflow returns a pair of vectors (wrapped values and u1
flags). Any invalid count in one lane makes the whole result `.illegal`. The checker validates
every shape and the emitter uses the existing `Zig.Vec.mapM`,
`map2M`, and `unzip` semantics. Malformed mixed scalar/vector shapes and mismatched lane counts
are rejected. Accepting vectors as values does not expand the separate memory-layout subset.

`ZigLean/Bit.lean` exposes zero-count lemmas, exact numeric count lemmas under a result-width
bound, shift result/overflow rules, and a connection to the checked exact-shift operation.
Width-generic lemmas cover wider and non-power-of-two representations: the checker's count
width `log2 n + 1` holds every count, so counts are exact at every width; a set top bit
(negative signed values) has no leading zeros; all-ones has no leading or trailing zeros;
every `Log2Int` count of a power-of-two width is valid; a zero count and a zero operand never
overflow; and `x & (x -% 1)` strictly decreases a nonempty word.
These are executable bitvector semantics and kernel-checked rules; they do not prove Zig Sema,
the exporter, normalization, emission, or backend preservation. Compiler-generated fixtures,
differential observations, shape rejection cases, loop-capture cases, and eight semantic mutants
supply separate evidence. See `tests/roadmap/bitops/README.md` for the qualification commands.

Wider representations (u16, u32, u64, u128, i128, u24, u40, i7, u3 and u64 vector lanes,
u24 lanes with an invalid lane) are checked by kernel assertions and generated-fixture
assertions on synthetic AIR at the zero, all-ones, lowest-bit, top-bit and shift-count
boundaries, including representable but illegal counts of non-power-of-two widths. Their
compiler-generated export and native differential qualification is still pending; only the
8-bit, u3/i3, u1, four-lane u8/i8 and u64 bitset (`firstSet`, `clearLowest`, `cardinality`)
kernels are differentially qualified. A
`std.bit_set`-style client (`tests/roadmap/bitops/Bitset.lean`) proves `isSet`/`set`/`unset`/
`toggle`/`count`/`findFirstSet` for every `IntegerBitSet(2^k)` word and for `ArrayBitSet` over
`[N]u64`; `GeneratedBitset.lean` proves the generated `firstSet`, `clearLowest` and
`cardinality` fixtures correct, bounded and terminating.
