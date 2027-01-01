# Generated Lean code

`lake exe air2lean <air-dir> -o <File.lean> --namespace <Ns> [--prefix <p>] [--float-semantics ieee|compiler-rt]` writes one Lean file for all JSON files in `<air-dir>`.

`--help` or `-h` prints usage and exits successfully. `--namespace` accepts dot-separated
Lean identifiers (for example `My.Program`); empty components, keywords, and names requiring
quoting are rejected before writing output. Filesystem errors identify the input directory,
input file, or output path. A spawned worker needs its own AIR file, just like a direct callee.

`--float-semantics` (default `ieee`) picks the model behind `@divExact`/`/`/`@divTrunc`/`@divFloor`/`@mulAdd` on a float operand: `ieee` (what a proof assumes) or `compiler-rt` (bit-exact port of the compiler_rt routines the reference target, `x86_64-linux -mcpu=baseline`, actually calls; `docs/floats.md` §Semantics).

Example options are whitespace-separated arguments in `examples/<ex>/translate.args`.
When `translate-<os>.args` exists it replaces the entire list, even when empty. For example,
`translate-darwin.args` applies to Darwin on every architecture. An omitted admission is
therefore absent on that OS. Golden regeneration, stage2 checks and the premise and float
audits use the same rule. The public headerless body uses Linux options.

## Names

| Zig | Lean |
|---|---|
| function `basic.scale` (with `--prefix basic.`) | `Ns.scale` |
| any other `.` in a name | `_` |
| a generic instance `array_list.Aligned(u32,null).append` | `array_list_Aligned_u32_null_append` (each character other than a letter, a digit or `_` is `_`; `)` is dropped) |
| struct type `basic.Job` | `Ns.Job` (a `structure`, same field names) |
| enum or union type `variants.Shape` | `Ns.Shape` |
| tag enum of `union(enum)` `variants.Shape` | `Ns.ShapeTag` |
| a name that is a Lean keyword | `«name»` |

Declarations that collide with another emitted name receive a stable `_air2leanN` suffix.
Named types and functions also avoid the emitter's local binders, such as `v`, `g`, `p0` and
the instruction result names `iN`/`vN`, because type references and calls in generated helpers
and bodies are unqualified. For example, an enum named `v` becomes `v_air2lean1`, and a
function named `p0` becomes `p0_air2lean1`. Source fields and local fields likewise avoid allocated
type names so that one field cannot shadow the type of a later field.

## Types

| Zig | Lean |
|---|---|
| `uN`, `iN`, `usize`, `isize` | `BitVec N` (`usize`/`isize` = `BitVec 64`) |
| `f16`, `f32`, `f64`, `f80`, `f128` | `Zig.F16`, `Zig.F32`, `Zig.F64`, `Zig.F80`, `Zig.F128` (`Zig.Float .f16` … `.f128`; docs/floats.md) |
| `bool` | `Bool` |
| `void` | `Unit` |
| `noreturn` | `Empty`: in memory it has no bytes, `?noreturn` is `Option Empty` with no bytes, always `none`, and `E!noreturn` is its error code (§Memory) |
| `[N]T` | `Vector T' N` |
| `[N:s]T` | `Vector T' (N+1)`: the sentinel is the last item, as in the AIR (a constant's `elems`, `docs/air-json.md`). A load or store copies all `N+1` items; a slice of it has length `N`. |
| `@Vector(N, T)` (`T` an integer, a float or `bool`) | `Zig.Vec T' N` (`ZigLean/Vec.lean`) |
| `[]const T` in a pure function (§Memory) | `Array T'` |
| `[]T`, `[:s]T`; `[]const T` in a function that uses memory | `Zig.Slice` (an item pointer and a `BitVec 64` length; §Memory) |
| `*T`, `*const T`, `[*]T`, `[*:s]T`, `*[N]T` | `Zig.Ptr` (a block and a byte offset; §Memory) |
| `?T` | `Option T'` (`?*T` is `Option Zig.Ptr`, `?[]T` is `Option Zig.Slice`) |
| `struct` (layout `auto` or `extern`) | `structure … deriving Repr, Inhabited, DecidableEq` |
| `E!T` (error union) | `Except Zig.ErrName T'` |
| exhaustive `enum` | `inductive` with one constructor per name |
| non-exhaustive `enum(T) { …, _ }` | `structure` with `bits : BitVec N` (every value of `T`) |
| `union(enum)` | `inductive` with one constructor per field (no argument for a `void` field) |
| error set (`error{A, B}`, `anyerror`) | `Zig.ErrName` (`abbrev ErrName := String`; an error's identity is its name) |
| `std.mem.Allocator` | the ordinary struct `{ptr, vtable}` ([allocator-model.md](allocator-model.md)) |

The file gets a named type (struct, enum, union) only if a function uses it: through a parameter, the result, an instruction, a constant or a global, directly or through the types that these name (`usedTys`). The AIR type table also has types that no code uses, for example the fields of `std.Thread`, which differ by host OS. They are not in the file, so the translation is the same on every host.

### Enums and unions

Each enum `E` also gets:

| Def | What |
|---|---|
| `E.toBits : E → BitVec N` | the tag value (`@intFromEnum`) |
| `E.tags : Zig.TagTree E` | the named values by their tags (`Zig.val` of the tag type), a balanced search tree |
| `E.ofInt? : Int → Option E` | the value with that tag, or `none` (`@enumFromInt` → `Zig.enumOf (E.ofInt? …)`, which throws `.panic` on `none` for `intcast_safe`, Sema's `invalidEnumValue` check in the op, and `.illegal` for the unchecked `intcast`: `Zig.enumOf … (safe := false)`); exhaustive: `Zig.TagTree.find? E.tags`, non-exhaustive: every tag of the tag type |
| `E.isNamed : E → Bool` | `is_named_enum_value`: exhaustive `true`, non-exhaustive a lookup in `E.tags` |
| `E.<name> : E` | a named value (non-exhaustive enum only; an exhaustive one has the constructor) |

The tags are one search tree (`Zig.TagTree`, `ZigLean/TagTree.lean`) for every enum, whatever its
size, tag width or signedness, and whether its tags are dense, sparse or declared out of order:
the translator sorts them and puts the middle one at each root, so the term's depth, its
elaboration and a lookup are logarithmic in the number of names (an enum of 256 items is 9 levels
deep). A non-exhaustive enum's `tagName` (`@tagName`) is a tree of its own: the name slices, keyed
by the tag's bits read unsigned. The proofs read the tree through library lemmas only:
`Zig.TagTree.find?_tag` (what a tree finds at `x` has the tag `x`, once one evaluation checks every
node, `tagged`) and `find?_eq_none`. `fsym` derives an exhaustive enum's `LawfulEnc` by one lookup
per value and its `LawfulPacked` with `find?_tag` (`tests/roadmap/emit-large`, `big_enum.py`:
enums of 3 to 256 items).

Each tagged union `U` with tag enum `UTag` also gets, per field `f`:

| Def | What |
|---|---|
| `U.tag : U → UTag` | `get_union_tag` |
| `U.get_f : U → Zig.Result T` | the payload of `f` (`struct_field_val`); throws `.illegal` if `f` is not active. With safety Sema checks the tag first (`inactiveUnionField`), so the throw is reached only without that check: unchecked illegal behaviour. |
| `U.modify_f : (T → T) → U → U` | a store into part of the payload of `f`: `g` applied to the payload; if another field was active, `f` becomes active with an undefined payload (`undef_f`) |
| `U.setTag_f : U → U` | `set_union_tag`: `f` becomes active; its payload stays if `f` was active, else it is undefined (`undef_f default []`, MM-13) |
| `U.undef_f (v : T) (written : List String)` | a constructor: `f` is active and its payload is not defined yet; `v` holds the struct fields named in `written`. `get_f` of it throws `.unspecified`; its `Zig.Enc` encoding has undefined payload bytes. Only for a union with another field and a payload with bits |
| `U.set_f : T → U → U` | a store of the whole payload of `f`: `f` becomes active with a defined payload |
| `U.setField_f : String → (T → T) → U → U` | a store of the whole struct field `k` of the payload of `f`: once every field is written, the payload is defined (`.f v`) |

Zig keeps the payload bytes when the tag changes, and the Zig versions write a union result in different orders: 0.15.2 and 0.16.0 set the tag first, then store the payload; 0.14.1 stores the payload first. `modify_f` and `setTag_f` give the same value for both orders.

A `switch` on an exhaustive enum that names every value becomes a `match` with one arm per case and no `else` arm (its `corruptSwitch` panic cannot happen). Any other `switch` is an `if` chain.

A bare union has a hidden tag in `ReleaseSafe` (the exporter's `safety_tag`): it is a tagged union, and a read of a field that is not active panics (`inactiveUnionField`). An `extern` or `packed` union is its bytes (§Casts, layout and function pointers).

A `noreturn` field (`std.Io.Terminal.Mode.windows_api` off Windows) is never active: it has no constructor and no accessors, adds no payload bytes, and its tag value stays in the tag enum. An instruction that activates, reads or points to it, and a constant with it active, are rejected; in memory its tag throws `.illegal` (`tests/roadmap/noreturn-variants`).

### Vectors

The checked vector subset has integer, float, or bool lanes. Vectors of pointers and bitcasts
to, from, or between different vector types are rejected: no corresponding packing or
pointer-aware lane semantics is claimed. Identity casts keep the same vector value.

`Zig.Vec T' N` (`ZigLean/Vec.lean`) wraps a `Vector T' N`; `.lanes` is the only field. Lane 0 is
first. AIR op → generated code:

| AIR op | Generated code |
|---|---|
| `add`/`sub`/`mul`, checked/wrapping/saturating | `Zig.Vec.map2M`/`Zig.Vec.map2`, lane-wise, the same scalar function as the non-vector case |
| `splat` | `Zig.Vec.splat`; Zig 0.17.1's `splat` to an array `[n]T` (a runtime `@splat`) is `Vector.replicate n a`, and to a sentinel-terminated array `[n:s]T` `(Vector.replicate n a).push s` (the type's `sentinel_value`, `docs/air-json.md`; rejected without it) |
| `select` (a vector of `bool` predicate) | `Zig.Vec.select` |
| `shuffle` | a `Zig.Vec` literal picked from the comptime-known mask, `#v[a.lanes[i]!, …]` — not a runtime shuffle function, since AIR gives the mask at translation time |
| every other lane-wise op: `div_*`, `rem`, `mod`, `div_float`, `min`/`max`, `add_with_overflow` family, `bit_and`/`bit_or`/`xor`, `not`, `abs`, shifts, `cmp_vector`, `bool_and`/`bool_or`, `intcast`, `trunc`, float rounding, `sqrt`, libm ops (one call per lane), `mul_add`, float/int conversions | the scalar op's expression on lane variables in `Zig.Vec.mapM`/`map2M`/`map3M` (`Emit.lean`'s `emitLaneWise`): each lane has the scalar semantics, and the first lane that throws gives the error. `@addWithOverflow` gives a vector of pairs, and `Zig.Vec.unzip` makes the tuple |
| `reduce` | `Zig.Vec.reduce` (int `.Add`/`.Mul` wrap: safe, since wraparound `+`/`*` stay associative; `.And`/`.Or`/`.Xor`/`.Min`/`.Max`; `bool` `.And`/`.Or`/`.Xor`, the safety checks of a vector op) or `Zig.Vec.reduceM` (float `.Min`/`.Max`: `Float.minChk`/`maxChk`, throws `.unspecified` on the `+0`/`-0` tie, docs/floats.md §+0 and −0 in `@min` / `@max`) |

A float `reduce`'s lane order is exactly Zig's (`Vec.reduce_four`-style, lane 0 first for a
4-lane vector) — float addition is not associative, so a proof about a float `reduce` states this
order rather than a lane-independent scalar sum (`Proofs/Vectors/Proofs.lean`'s `fDot_body`).

Sema writes the safety checks of a vector op (division by zero, overflow) as a `cmp_vector` and
a `reduce` of the `bool` vector, before the op.

In memory, a vector of integers or floats whose lane width is `8 * Enc.size T` (`u8`, `u32`,
`f64`, …) is its lanes, as an array, with the size rounded up to a power of 2 (`vecLayout`); every
backend lays these bytes out alike. A vector whose lanes have a non-byte width (`u9`) or scalar
ABI padding (`u24`, `u40`, `f80`) is bit-packed by the LLVM backend: lane `i` is bits
`[i * w, (i + 1) * w)` of one `n * w`-bit little-endian integer (`w = @bitSizeOf(T)`), with size and
alignment `⌈n * w / 8⌉` rounded up to a power of 2 (`packedVecLayout`, `Vec.packedEnc`; observed by
`tests/roadmap/vector-layouts/probe.zig`). The checker admits such a vector in memory only for an
AIR file whose schema-12 profile names `stage2_llvm` (other backends, and legacy profiles without
a backend, are rejected). Value-only vectors of every lane type still support the lane-wise
operations above.

A `@Vector(n, bool)` is bit-packed: lane `i` is bit `i`, the
size is `⌈n / 8⌉` bytes rounded up to a power of 2 (`boolVecLayout`), and the bits above `n`
are padding (`Byte.part`, as a `uN`): a load that meets a set padding bit throws `.unspecified`.
A lane pointer (`&v[i]`, `ptr_elem_ptr` through a `*@Vector`) of a byte-strided integer or float
vector is an item pointer, as for an array. Zig gives `&v[i]` of a `bool` vector or of a vector
whose lanes are not a power-of-two number of bytes the type `*align(a:0:n:i) T`: the vector's
address, with the lane in the type (`vector_index`). For integer and `bool` lanes of an AIR file
whose schema-12 profile names `stage2_llvm` on a target with a native vector-layouts probe
(`Target.lanePtrProbe`: x86_64-linux, aarch64-macos, aarch64-linux, s390x-linux, mips64-linux),
the translator makes it a bit-pointer into the vector's `n * w`-bit integer, as for a packed field:
host `⌈n * w / 8⌉` bytes (LLVM's store size of the vector), bit offset `i * w` (`(n - 1 - i) * w`
on a big-endian target, §Byte order). The `ptr_elem_ptr` is the vector pointer
itself, and a load or store through it is `Zig.loadLane`/`Zig.storeLane`, which read or write
only the lane's bits of the host bytes (`docs/vector-proofs.md` §Lane pointers). Float lanes
(`f80`), runtime lanes (0.14.1/0.15.2), other backends and other targets stay rejected.

The self-hosted x86_64 backend (`Layout.stridedLanes`, at every CPU: AVX and AVX-512F change
only the alignment, `Zig.X86VecCpu`) keeps integer and float lanes at their ABI stride
(`Vec.stridedEnc`) and bit-packs `bool` lanes
(`Vec.x86BoolEnc`). There a lane pointer `*align(a:0:n:i) T` of an integer or float lane on
x86_64-linux (`Layout.laneStridePtr`) is also the vector's address, and a load or store through it
is `Zig.load`/`Zig.store` of `T` in its storage encoding (a padded integer extended) at the
lane's cell `p.add (i * @sizeOf(T))`, at the cell's alignment (`FCtx.accessAt`); a `bool` lane
pointer is the bit-pointer above. Zig 0.15.2's runtime-index store `v[i] = x`
(`vector_store_elem`) there is `Zig.storeCellAt n size align p i x`: lane `i`'s cell, `.illegal`
past the lanes (`Zig.storeLaneAt` for `bool` lanes) (`docs/vector-proofs.md` §Element-stride
layout).

### Places

A pointer into a local is a **place**: an `alloc` (a `var`, or `ret_ptr`, the local the result is built in), a field pointer of a place (`struct_field_ptr*`; `ptr_slice_len_ptr`, `ptr_slice_ptr_ptr` of a slice), or a `bitcast` of a place. If every place of an `alloc` is used only as the pointer operand of `load`, `store`, a field pointer, `bitcast`, `set_union_tag` and `ret_load` (`Air2Lean/Memory.lean`), the local is a `Locals` field plus a path of struct fields and union payloads. Any other use (a call argument, a stored value, a returned pointer, `optional_payload_ptr`, an item pointer of a local array, the pointer of an atomic op: the model's atomic ops act on memory) makes the address escape: the local is then a stack block in memory (§Memory).

```lean
-- store to rect.w in the result local (a union): write the field `w` of the payload of `rect`
modify (fun s => { s with local2 := (Shape.setField_rect "w" (fun x => { x with w := i19 }) s.local2) })
```

## Memory

`ZigLean/Mem/` models memory as blocks of bytes (CompCert style), using a little-endian ABI with 64-bit pointers, or 32-bit pointers for a wasm32 profile (§Pointer width); a qualified big-endian profile selects the big-endian encodings (§Byte order). The optional AIR field `target_endian` records `"little"` or `"big"`; the parser rejects a value that differs from the schema-12 profile's `endian`, big endian without such a profile, or a malformed field. This additive schema-11 field is optional for older exports: if absent, little-endian is assumed, not verified. The memory layout checker compares exported sizes and alignments with the model, including its 8-byte pointers and 16-byte slices (4 and 8 bytes for a 32-bit profile). A block has its bytes, an alignment, a kind (`stack`, `heap`, `global`), a live flag and an address. A byte is `undef`, `int b`, `ptrFrag p i` (byte `i` of the pointer `p`, so a pointer in memory keeps its block), `errFrag e i` (byte `i` of the code of the error `e`, §Casts, layout and function pointers), `handle h i` (byte `i` of a value the model keeps as a handle: a `std.mem.Allocator`, `std.Io` or `std.Thread`, whose target bytes are addresses the model does not have; only that type's decoder reads them, every other view is `.unspecified`, `docs/architecture-audit/model-handle-bytes.md`), or `part m b` (only the low `m` bits of `b` are defined). A `Zig.Ptr` is a block and a byte offset. A typed `load` decodes with `Zig.decodeLoad` (MM-11): if the plain decode is `.unspecified` and the bytes hold pointer bytes, they are read as the bytes of their pointer's address (`Zig.exposeBytes`), so the bytes of a pointer read as an integer give its address. Integer bytes read as a pointer are no pointer value: `Enc Ptr` (and the 32-bit `Zig.ptrEnc`) decodes them as `.illegal`, at every address, while zero bytes stay the null of `?*T`, `*allowzero T` and `[*c]T` (their storage reads them first). This over-approximates native code, where only address 0 of a non-`allowzero` type and an address that is not a multiple of the type's alignment are illegal behaviour ([audit note](architecture-audit/2026-12-08-pointer-from-int-bytes.md)); a pointer's own bytes read back with its block. Atomic loads, `readSlice` and byte locals keep the strict decode.

### Pointer width

The profile's `pointer_bits` (`docs/profiles.md`) selects a `Zig.PtrWidth` (`ZigLean/Mem/Width.lean`): `.w64` for x86_64-linux and aarch64-macos, `.w32` for wasm32-freestanding and wasm32-wasi. It fixes the size and alignment of a pointer, `?*T`, `usize` and `isize` (`bytes`: 8 or 4), a slice (pointer at offset 0, length at offset `bytes`), `std.mem.Allocator` (two pointers) and the bound `2 ^ bits` of every address and byte count. The checker computes these sizes from the profile (`Layout.ptrBytes`, set by `normalize`, never by the exporter) and compares them, and every struct, optional and error-union layout built from them, with the exporter's sizes for that target.

A 64-bit translation is unchanged: it uses the definitions of `ZigLean/Mem/Basic.lean`, `Enc.lean` and `Alloc.lean`, and each width-parameterized definition is proved equal to them at `.w64` (`ptrEnc_w64`, `optPtrEnc_w64`, `sliceEnc_w64_encode`/`_decode`, `threadEnc_w64`, `Ptr.elemOf_64`, `memsetOf_64`, `memmoveOf_64`, `readSliceOf_64`, `indexOf_64`, `lenOf_64`; proof-only, in `ZigLean/Mem/WidthLemmas.lean`). A 32-bit translation:

| 64-bit | 32-bit |
|---|---|
| `usize` is `BitVec 64` | `BitVec 32` (the AIR's own integer type) |
| `Zig.Slice` | `Zig.Slice32` (`Zig.SliceOf 32`; pointer, then a 4-byte length) |
| `Enc Ptr`, `Enc (Option Ptr)`, `Enc Allocator`, `Enc ThreadId` (8, 8, 16, 8 bytes) | `open scoped Zig.Wasm32` after the namespace: 4, 4, 8, 4 bytes |
| `p.elem`, `p.elemSub`, `Zig.index`, `Zig.vindex`, `Zig.len` | `p.elemOf`, `p.elemSubOf`, `Zig.indexOf`, `Zig.vindexOf`, `Zig.lenOf 32` |
| `Zig.memset`, `Zig.memmove`, `Zig.readSlice` | `Zig.memsetOf`, `Zig.memmoveOf`, `Zig.readSliceOf` |
| `@intFromPtr`: `BitVec.ofInt 64 (← Zig.ptrAddr p)` | `Zig.ptrAddrOf .w32 p`: `.unspecified` for a model address outside `0 ≤ a < 2 ^ 32` |
| a slice's length field at offset 8 | offset 4 |
| `<E>.tagName`, `errorNameOf : … → Zig.Result Zig.Slice` | `… → Zig.Result Zig.Slice32` (the same name blocks in `mem0`) |

`alloc(T, n)` returns `error.OutOfMemory` when `n * @sizeOf(T) ≥ 2 ^ bits` before it calls the allocator: std's translated `math.mul` (`zeros_overflow_*`, `tests/roadmap/pointer-width/`). The model's block addresses are not bounded by the target's address space: a proof about a 32-bit `@intFromPtr` shows that the address fits.

An atomic op on an integer, an enum, a `bool` or a packed struct is the same op at both widths (`Zig.atomicLoadC`, …: the location's bytes at a `Zig.Ptr`, no pointer width), up to the target's 32-bit atomics on wasm32 (`Target.atomicBits`; Zig rejects a wider one); a `usize` op is the `BitVec 32` op. C and `allowzero` pointers are values at both widths (null tests, `@ptrFromInt` with `Zig.checkAddr`, offsets, ordering, conversions to and from optional pointers, dereferences); `@intFromPtr` of a `?*T` at 32 bits is `Zig.optPtrAddrOf` (`Zig.ptrAddrOf` of the payload: an address must fit, as for `*T`; 0 for `null`); a C/allowzero pointer in memory is rejected at 32 bits. `main` refuses a 32-bit output that still names a 64-bit runtime term (`width64Leak`). A vector in memory has the 64-bit model's lane layout (§Vectors) at both widths: L09's probe prints the model's images under Node's WASI for every version (`tests/roadmap/vector-layouts/wasm32-wasi-0.17.1.txt`; Zig 0.17.1's `f80` vector alignment 8 is rejected by the layout comparison, as on aarch64), and comptime lane pointers are admitted there (`Target.lanePtrProbe`); on a 32-bit profile only the LLVM backend's layout is admitted (the self-hosted wasm backend keeps lanes at their ABI stride and a `bool` lane in a byte). A `std.Thread` handle is a value in memory at both widths, one pointer wide (`Zig.threadEnc`, `ZigLean/Mem/ThreadWidth.lean`: 4 bytes on wasm32-wasi; wasm32-freestanding has an empty handle, which the layout comparison rejects). The checker rejects, for a 32-bit profile, `std.Io` values in memory and every thread, futex, future and `Io.Group` call, an atomic op on a pointer (its messages are eight bytes, `ZigLean/Mem/AtomicPtr.lean`), inline assembly, and external model registries. An allocator's own code is translated at 32 bits like any other code: `dupe`, `allocSentinel`, `realloc` and the vtable's `remap`/`resize` run through the translated allocator (`@returnAddress` is a 32-bit `usize`, `Zig.returnAddressOf`: the low half of the oracle's word; `Zig.checkSliceEnd` takes counts of either width); `tests/roadmap/alloc-fba/` checks the FixedBufferAllocator's wasm32 translation against its native run. Fixtures and proofs: `tests/roadmap/pointer-width/`.

A function **uses memory** if a parameter or the return type contains a pointer (a top-level `[]const T` with a pointer-free `T` does not count), an `alloc` escapes (§Places), it has a pointer constant (a global, a string literal), a pointer value or a memory op (pointer arithmetic, an item pointer, `@memset`, `@memcpy`, `@tagName`, a call of `mmap` or `malloc`, …; `memoryOp`), or it calls a function that uses memory (`Air2Lean/Memory.lean`). Every other function is **pure**: its translation does not change.

A **pointer value** is an instruction of pointer or optional pointer type that is neither a place nor a parameter (`Func.ptrValueAt`): `@ptrFromInt`, and a pointer read out of a pointer-free source such as an extern union local (`const w: Word = .{ .int = x }; w.ptr`). It is a `Zig.Ptr`, and every operation on one reads `Zig.Mem`: `@intFromPtr` (`Zig.ptrAddr`, `Zig.optPtrAddr`), `==` and the order (`Zig.ptrEqAddr`, `Zig.ptrLt`), a null test (`Zig.ptrIsNull`), a field or item pointer (`Zig.ptrProject`), an alignment check (`Zig.checkAlign`), a load or store through it. So the one fact both decides the classification and is what the emitter's pointer routes (`FCtx.isPtr`) need; a function with only the union's integer field stays pure. Fixture: `tests/roadmap/lang-long-tail` (`ptr_values.zig`, all four versions; `purity_mutants.py`'s `address_read_pure` is the earlier pure classification, which Lean rejects).

| | Pure | Uses memory |
|---|---|---|
| result | `Zig.Result α` | `Zig.MemM α` (`StateT Zig.Mem Zig.Result α`) |
| body | `Zig.M Locals Exit` | `Zig.MM Locals Exit` (`StateT Locals Zig.MemM`) |
| call of a function that uses memory | — | `Zig.callM` |
| call of a pure function | `Zig.call` | `Zig.callR`; a `[]const T` argument is `Zig.readSlice T align s` |

Scalar nonoptional C/allowzero pointer values have an explicit [qualified fragment](null-pointers.md): address null tests, casts and direct accesses under the existing live-block rule. Nullable pointer temporaries classify a function as using memory even when its inputs/output are integers or bools, because address observations read the block-address state. A stored C/allowzero pointer (a `*[*c]T` target, struct field, array item or global) binds the storage dictionary `Zig.nullablePtrEnc` (null is eight zero bytes; on a 32-bit profile `Zig.nullablePtrEncOf .w32`, four zero bytes, and `Zig.nullableSliceEncOf .w32` for `[]allowzero T`), and a projection from a C/allowzero base is the checked `Zig.ptrProject` of every derived pointer (offset 0 from address zero is defined, any other offset from it is illegal; `Zig.ptrProjectNonnull` when the result type is nonnullable). Optionals of nullable pointers, nullable pointers in unions/tuples/error-union payloads, and nullable slicing/bulk memory/parent recovery remain rejected.

| AIR, through a pointer to memory | Lean |
|---|---|
| `load` | `Zig.load T align p` |
| `load`, `store`, `ptr_elem_val`, `slice_elem_val` through a volatile pointer (only with `--device-contract`; rejected otherwise) | `Zig.vload air2lean_device bits align p`, `Zig.vstore air2lean_device bits align p v`: one event of the device trace ([volatile-effects.md](volatile-effects.md#device-contract)) |
| `store` | `Zig.store (α := T) align p v`; a store of `undefined` is `Zig.storeUndef T align p`; a partly `undefined` constant is `Zig.storeBytes p align (Zig.writeBytes (Zig.Enc.encode (v : T)) off (Array.replicate len .undef))`, one `writeBytes` per `undefined` part (below) |
| `struct_field_ptr*` | `Zig.callM (Zig.ptrProject p (·.add <offset>))` (the exporter's field offset); `pure p` for offset 0. `Zig.ptrProject` is `.illegal` unless base and result lie in `[0, size]` of the base's block (`getelementptr inbounds`, MM-3); in concurrent code `Zig.callMC` |
| `is_null_ptr`, `is_non_null_ptr` | `?*T`, `?[]T`: `Zig.optPtrIsNull`/`Zig.optPtrIsSome` of the loaded pointer (`null` is address 0, so an `undefined` pointer is `.unspecified`), as `is_null`/`is_non_null` of a value. `?T`: `Zig.optIsSome T p`, the flag byte after the payload. `?noreturn` has no flag byte: a load of its zero bytes, always `none` |
| `optional_payload_ptr`, `optional_payload_ptr_set` | `p` (the payload is at offset 0); `_set` of a `?T` sets the flag: `Zig.optSetSome T p`, except for `?noreturn` (no flag). Without a flag write, a C/allowzero base with a nonnullable result runs `Zig.ptrRequireNonNull p` (null: `.illegal`; [audit](architecture-audit/nonnull-from-allowzero.md)) |
| `noreturn` in memory | `Zig.Enc Empty` (0 bytes, decodes `.illegal`) and a high-priority `Zig.Enc (Option Empty)` (0 bytes, always `none`), both `LawfulEnc`. A load or store through a `*noreturn` is rejected, and an `optional_payload` of a `?noreturn` or an `unwrap_errunion_payload` of an `E!noreturn` is `unreach` (`.illegal`; `tests/roadmap/noreturn-memory`) |
| `cmp_eq`, `cmp_neq` on pointers, `switch_br` on a pointer | Every pointer kind: address comparison through `Zig.ptrEqAddr` (`Zig.optPtrEqAddr` for `?*T`); provenance does not count ([address-placement.md](address-placement.md)). |
| `cmp_lt`, `cmp_lte`, `cmp_gt`, `cmp_gte` on pointers | `Zig.ptrLt`, `Zig.ptrLe`: the order of the addresses (`Zig.ptrAddr`) |
| `ptr_add`, `ptr_sub` | `Zig.callM (Zig.ptrProject p (·.elem size n))`, `(·.elemSub size n)` (`size`: the item's `abi_size`); `pure p` for a constant 0 or `size` 0. From a C pointer, here and in the item tags below, the index is signed: `p.elemSigned size n`, `p.elemSubSigned size n` at every width, unless it is a constant nonnegative as signed ([null-pointers.md](null-pointers.md#item-offsets-of-c-pointers)) |
| `ptr_elem_ptr`, `slice_elem_ptr` | `Zig.callM (Zig.ptrProject p (·.elem size i))`; of a slice the base is `s.ptr`; `pure p` for a constant 0 or `size` 0. Of a slice, array pointer or vector pointer it first runs the item bounds check of `ptr_elem_val`/`slice_elem_val`, `Zig.callM (Zig.checkIndex len i) >>= fun _ => …` (`Zig.checkSentinelIndex` with a sentinel): forming `&s[len]` is `.illegal` with no access through it |
| `ptr_slice_ptr_ptr`, `ptr_slice_len_ptr` (in memory) | `pure p`, `Zig.callM (Zig.ptrProject p (·.add w))` (`w`: the pointer width in bytes, 8 or 4) |
| `ptr_elem_val`, `slice_elem_val` | `Zig.load T align (p.elem size i)` (`align`: the pointer's `align(N)`, at most `T`'s alignment). Of a slice, array pointer or vector pointer it first runs `Zig.checkIndex len i` (`len`: `s.len`, or the array's or vector's count): an index at or past the length is `.illegal` (`Zig.checkSentinelIndex` for `[:s]T` and `*[n:s]T`, whose sentinel item at the length is an item). No check for a many-item or C pointer (no length), nor for a constant index in bounds of an array or vector (Sema checked it) |
| `slice`, `slice_ptr`, `slice_len`, `array_to_slice` | `⟨p, len⟩`, `s.ptr`, `s.len`, `⟨p, N⟩` (`array_to_slice` of an `*allowzero [N]T` to a `[]T` first runs `Zig.ptrRequireNonNull p`). A `slice` of a slice or an array pointer first runs `Zig.checkSliceEnd` (end past the operand's length: `.illegal`), and a `u8` sentinel slicing without Sema's check runs `Zig.checkSentinelByte`. An unchecked `for` length mismatch is the patched Sema's `unreach` (`.illegal`) ([illegal-behavior.md](illegal-behavior.md) row 27) |
| `memset`, `memset_safe` | `Zig.memset (α := T) align p n (some v)`; `none` for `undefined` |
| `memmove` | `Zig.memmove size dstAlign srcAlign dst src n` (all bytes are read before the first write), after `Zig.checkCopyLen n m` when the source's item count `m` is another term (unequal counts: `.illegal`) |
| `memcpy` | `Zig.memcpy size dstAlign srcAlign dst src n m` (`m`: the source's item count, `n` if it has none): unequal counts or overlapping ranges are `.illegal`, else `Zig.memmove` |
| `tag_name` | `E.tagName e` (below) |
| `error_name` | `errorNameOf e` (below) |

**`undefined` operands.** `undefined` is never read as a default (`0`, `false`) that a later read could observe. An `undefined` item or field of a constant whose type has no bits (`u0`, `void`, `enum(u0)`, `[n]u0`, a struct of these; Zig 0.15.2–0.17.1 export such a field so) is not undefined: the type has one value, and the constant has it there (`Json.lean`'s `zeroBitVal?`). A store writes it as undefined bytes: a wholly `undefined` value with `Zig.storeUndef`, and a partly `undefined` constant (an `undefined` item, lane, field or payload of any kind of value, at any depth) as the bytes of the value with the bytes of each `undefined` part undefined (`undefParts` in `Air2Lean/Check.lean`, from the exporter's sizes and offsets; the bits of a `packed` field or of a lane with `Zig.writeField`. Zig 0.16 and later export a `packed` constant as its backing integer, which has no undefined bits). A load that reads one of those bytes throws `.unspecified`. A local that receives such a store is a stack block, not a `Locals` field (`escapingAllocs`). `memset` of a wholly `undefined` item writes undefined bytes. Every other `undefined` operand is outside the subset (`unsupported_semantics`): an `undefined` part whose place the export does not give (in a std model handle or a type without layout), a store of a partly `undefined` value to a packed struct field, a partly `undefined` `memset` item, an `undefined` `shuffle` lane, and `undefined` (wholly or partly) as an arithmetic, `select` or atomic operand. `undefined` (wholly or partly) as a return or block result or as a part of an optional, error union, union or aggregate is carried as bytes where every use takes bytes, and rejected otherwise (**Values with undefined parts** below). Any other `undefined` call argument (wholly or partly, of any type) is `Zig.undefArg` where no function that the call can reach reads the parameter (`readParams`, `undefArgIssues`), and is rejected otherwise, naming the function that may read it (`Thread.spawn`'s `SpawnConfig`, which the model does not read, is exempt). A local that receives a store of a wholly `undefined` value is one of three kinds (`Air2Lean/Memory.lean`): if the next access to the local in the same body overwrites all of it with a defined value (a `store`, an output-only asm output) and nothing before it can leave the body (a `br`, `repeat` or dispatch to an enclosing block or loop), the `undefined` store is dead (no read can observe it) and the local stays a typed `Locals` field; else, if its type has no pointer and its places are the local and fields of non-`packed` structs, used only by `load`, `store`, `struct_field_ptr` and `dbg`, it is a **byte local** (`byteLocals`): a `Locals` field of type `Zig.Bytes T` (`ZigLean/Mem/Basic.lean`), the bytes of its value, all undefined at entry; every other such local is a stack block. In a byte local, a store writes the stored value's bytes at the place's offset (`Zig.Bytes.set`, `Zig.Bytes.setUndef`) and a load of a place decodes only its bytes (`Zig.Bytes.get`, which throws `.unspecified` if one is undefined). A load of the whole local whose every use copies it keeps its bytes, undecoded.

**Values with undefined parts.** A value of which a part can be `undefined` is no Lean value of its type. The translation carries it as its bytes, `Zig.Bytes T`, in which the undefined part stays undefined (`Air2Lean/UndefFlow.lean`; `Func.raw` lists what a function carries so; [the fixture](../tests/roadmap/undef-values/README.md) has every case). An analysis of the whole program finds these values: it follows the bytes known undefined from each `undefined` constant or store through locals, block results, results and arguments of calls, and the values made of them. A `load` of an array of which only items are read (`a[i]` of a local, as Zig 0.14.1 and 0.15.2 lower it) is carried as bytes also where a byte *may* still be undefined, for example in a loop that fills the array. The analysis only chooses the representation: a value that it misses is decoded where it is made, and an undefined byte in it throws `.unspecified`.

| Zig | Translation of a value `v` carried as bytes |
|---|---|
| a constant with undefined parts; an optional, error union, union, struct, tuple or array made of `v` | the encoding of the value with the undefined parts undefined and the bytes of `v` copied to its place (`Zig.writeBytes`, `Zig.Bytes.copy`) |
| `return v`; an argument `v`; a block result | `Zig.Bytes T` in the signature of the function or of the block |
| a store of `v` | `Zig.storeBytes p align v`; to a byte local `Zig.Bytes.copy` |
| a load of a local that holds such a value | `Zig.loadCopy T size align p copy`: a copy of the value, part by part (`Zig.Bytes.Copy`), so padding and the payload of `null`, of an error or of an inactive variant are undefined in it |
| a field, item or payload with parts of its own | `Zig.Bytes.part`, `Zig.Bytes.item`, `Zig.Bytes.variant`: bytes again |
| any other field, item or payload (an integer, a pointer, a vector) | read as before: `Zig.Bytes.get F v off`, `.unspecified` if one of its bytes is undefined |
| a null test, an error test, `try`, a union's tag | the flag, code or tag decoded (`Zig.Bytes.option`, `Zig.Bytes.errUnion`), `.unspecified` if it is undefined |

A value is carried so only if every use of it is one of these. If some use needs the whole value (arithmetic, a comparison, a cast, a null test of a pointer), it is decoded where it is made, and an `undefined` constant is rejected, naming the operand. A call of a function that returns bytes decodes them (`Zig.Bytes.get T (← call) 0`) where a use needs the value. An indirect call has one representation for its result; each arm converts its function's. The signature of a function that other code fixes stays as it is: the target of a thread, a task or a future, a function called through a C ABI conversion, one whose address the environment of an open interface can have, and a `noalias` parameter. A load through a pointer that is not known to point to a local of the function decodes the value, as before. So `Thread.Futex.Deadline.init(null)` returns the bytes of `timeout = null` with `started` undefined, `Condition.wait`'s store of it into its deadline block is `Zig.storeBytes`, and std's `Sha256.init` returns its state with an undefined buffer.

`align` is the pointer type's `align(N)` (`ptr_align`, `docs/air-json.md`). An access throws `.illegal` if the block is dead, a byte is outside the block, or the address is not a multiple of `align`.

`Zig.Enc T` gives the size, alignment and bytes of a value (little-endian, x86_64 ABI). `ZigLean/Mem/Enc.lean` has the instances for integers, `bool`, floats, `Zig.Ptr`, `Zig.Slice`, optionals and arrays (`Vector`); each struct and enum that a pointer can point to gets a generated instance from the exporter's offsets. `Check.lean` compares the model's size and alignment of each type in memory with the exporter's `abi_size`/`abi_align`, and rejects a difference. Padding bytes are `undef`. A float NaN's bytes are `undef` too (`Float.detMask`): the model's canonical NaN stands for every NaN, so its bits are not the native ones; a store, `@memset` item or global initializer that is a NaN constant writes the constant's exact bytes (`Air2Lean/Memory.lean`'s `nanConstParts`; [floats.md](floats.md#nan-in-memory)). A `uN` with `N % 8 ≠ 0` has padding bits: its last byte is `part (N % 8) b`, because Zig stores it as its integer type and the bits above are undefined. A load that reads an `undef` byte or bit of the value throws `.unspecified` (a `uM` read of a `part m` byte needs its bits in that byte to be at most `m`). A set bit above a `uN` in its last byte also throws `.unspecified`: LLVM makes a load of `iN` undefined if no `iN` store wrote it (a union tag byte 2 of a 1-bit tag). A `packed` union field read is a bit-cast of the backing integer and truncates; a byte other than 0 or 1 as a `bool`, or a tag value without a name of an exhaustive enum, throws `.illegal`. Packed structs, tagged unions and error unions in memory: §Casts, layout and function pointers.

`@memset`, `@memcpy` and `@memmove` do nothing for 0 bytes, also through a pointer that is not valid; this includes a positive count of zero-size items. `Zig.readSlice` does nothing for 0 items. For a positive count of zero-size items it decodes the empty encoding once and returns that many decoded values, preserving decoder errors without accessing memory. For nonzero-size items, `Zig.readSlice` (a `[]const T` argument of a pure function) throws `.unspecified` if any item has an `undef` byte, also an item that the callee does not read.

`Zig.ptrFromAddr` recovers a block's provenance for addresses inside it or exactly one byte past its last byte, including dead blocks. The one-past pointer can be moved back into the block; it cannot be dereferenced, and recovering provenance does not revive a freed block. Addresses in allocation gaps retain no block. When the placement reuses a freed block's address or puts two blocks next to each other, two blocks can cover the same address; then the recovery gives the provenance-free pointer `⟨none, n⟩` (its address is kept; accesses are `.illegal`) unless the program declares the address-sensitive contract `ProvenanceMode.liveBlock` ([address-reuse.md](address-reuse.md)).

Two pointers into different blocks have the order of the model's addresses, which can differ from the compiled code. The `@memcpy` overlap check of `ReleaseSafe` compares pointers: for two blocks, the model and the compiled code both find no overlap.

### Byte order

A big-endian profile (`profile.endian = "big"`, s390x-linux, [profiles.md](profiles.md#byte-order-big-endian)) generates the same terms as a little-endian one, with three differences. The file opens `Zig.BigEndian` after its `namespace`: its scoped `Zig.Enc` instances for `BitVec n`, `Zig.Float fmt`, `Zig.Slice`, `Option Zig.Slice` and the vectors of integer, float or `bool` lanes (`ZigLean/Endian.lean`) take priority over the global little-endian ones, so every struct, enum, optional, array, error-union and `extern` union encoding that the file builds from them stores integers most significant byte first. Bit-pointer accesses are `Zig.loadBitsOf .big`, `Zig.storeBitsOf .big` and `Zig.storeUndefBitsOf .big`: the host bytes in little-endian order, then the field's bits as in `ZigLean/Packed.lean`. Lane pointers are `Zig.loadLaneOf .big`, `Zig.storeLaneOf .big` and `Zig.storeLaneAtOf .big` the same way, lane `i` at bit `(n - 1 - i) * w`. A packed union of `w` bits uses `Zig.PackedU.getOf .big w`, `setOf`, `initOf`, `bitsAt` and `maskAt`, and its `ofBits` is `Zig.intBytesOf .big`: the little-endian ops on its value bytes reversed (`ZigLean/PackedRepr.lean`). A packed struct with a float or packed-union field encodes as `Zig.Packed.encodeOf .big`. From Zig 0.17, where the backing integer has whole padding bytes (`packed struct(u24)`), those come first: the struct encodes as `Zig.backingEncExt .big w` or `Zig.Packed.encodeExt .big`, the union as `Zig.Packed.encodeExt .big` with its ops at the ABI integer's width, and a bit-pointer into such a host is `Zig.loadBitsExt .big h`, `storeBitsExt` or `storeUndefBitsExt` with the ABI size (`ZigLean/PackedExt.lean`). An atomic load or store of an integer with padding bits (`u12`, `u24`) is the op on its ABI integer, truncated or extended (`atomicCell?`). A little-endian profile emits none of these, so its output is unchanged. Each `…Of .little` definition is the little-endian one by `rfl` (`intEncOf_little`, `loadBitsOf_little`, …).

A target that aligns a type below its natural alignment ([profiles.md](profiles.md#alignment-caps): integers above 64 bits, `f128` and from Zig 0.17 vectors of 16 bytes or more on s390x; integers on mips64 at Zig 0.14.1; from Zig 0.17 `f80` on aarch64 and `f128` on aarch64-macos) gets an explicit storage dictionary with the cap as its last argument, for example `letI : Zig.Enc (BitVec 128) := Zig.intEncOf .big 128 (some 8)`, `Zig.floatEncOf .big .f128 (some 8)`, `Zig.floatEncOf .little .f80 (some 8)` or `Zig.Vec.packedEncOf .big 4 32 id id (some 8)`, and a packed struct's backing integer `Zig.Packed.encodeOf .big v (some 8)`. The cap is normalize's `Layout.alignCap` from the dialect (`Dialect.intAlignCap`, `floatAlignCap`, `vecAlignCap`); the layout checker compares the capped size and alignment (`Zig.intSizeAt`, `Zig.intAlignAt`) with the exported ones. A cap is emitted only where it is below the natural alignment, so x86_64 output and aarch64 output up to Zig 0.16 are unchanged; without a cap each dictionary is the uncapped one by `rfl` (`intSizeAt_none`).

### Globals

A function file lists the globals that its pointer constants point into (`docs/air-json.md` §Global). The translator makes one program-wide table: a named global is one block, shared by name; an unnamed constant (a string literal) with the same type and value as another one shares its block. Then one block per name of each enum that a function reads with `@tagName`, and one per name of each error of the program's error sets if a function reads `@errorName`. `mem0 σ` is the memory at program start: block `k` is global `k`, with its initial bytes, at the address that the placement `σ` gives it ([address-placement.md](address-placement.md)); a theorem about the program start quantifies over `σ`. A pointer constant is `⟨some k, off⟩`. An array with a sentinel (`[12:0]u8`) is stored with its sentinel.

```lean
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := [
  -- 0: slices.counter
  (Zig.Enc.encode ((0 : BitVec 32) : BitVec 32), 4, .global),
  ...]

def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

def Color.tagName (e : Color) : Zig.Result Zig.Slice :=
  match e with
  | .red => pure ⟨⟨some 2, 0⟩, 3⟩
  ...
```

The globals are named: `globals0` (reducible and `simp`; `globals0 ext` with an `ExternInit`) is the list
`mem0` places, so a proof from `mem0` states the globals it uses as a prefix
(`mem0 σ = Mem.ofGlobals σ (gs ++ globals0.drop gs.length)`, by `rfl` or by evaluating both lists) and frames the others with
`FTotalTriple.run_init_stack_claims_prefix` (ZigLean/Sep/Core/WitnessStart.lean), however many
there are: their number differs between Zig versions (`tests/roadmap/alloc-fba/AllocFba/Start.lean`).
`decide +kernel` proves `Mem.GlobalsFit globals0` by computing every byte. With a large struct or
`undefined` parts, take `Mem.GlobalsFit.of_sizes` and the size rules of
`ZigLean/Sep/Core/StartSize.lean` (`tests/roadmap/io-threaded/IoThreaded/Client.lean`).

**The oracle.** A program with a function that reads an arbitrary word of the oracle
`Mem.arbitrary` (`@returnAddress()` and an `undefined` pointer,
an environment read of inline assembly, ASM-05, a transcendental call,
[floats.md](floats.md#transcendental-functions), and a flagged float operation, whose result is one of many,
MTH-09) gets the words as `mem0`'s last parameter:
`def mem0 (σ : Zig.Placement) (arbitrary : Array (BitVec 64)) : Zig.Mem`. The parameter has no
default: with the empty array every query answers 0, so a theorem about the program start
quantifies over the words, and only one concrete run names them (`mem0 .fresh #[]`).
`FTotalTriple.run_init_stack_claims` and `Holds.withOracle` carry a triple to every sequence. A
program that never reads the oracle has no such parameter (`Air2Lean.readsOracle`).

`mem0` holds the globals of every function, also of a pure one, so each global's type has a `Zig.Enc` instance when the program has `mem0`. A comptime-resolved local (`const u: U = .{ .b = 0 }; _ = &u;`) is such a constant global: Sema points its live uses at the global (`⟨some k, 0⟩`) and leaves its dead `alloc` and stores as `bitcast`s of address 0, which the translator drops; a read one is rejected (`tests/roadmap/const-locals`).

`errorNameOf e` throws `.unspecified` for an error whose name no error set of the program has. A `const` global, a string literal, a tag or error name and a function block are read-only (`Zig.BlockKind.constGlobal`): a store, an atomic read-modify-write or a `cmpxchg` to one throws `.illegal` (`Zig.Mem.accessW`), for example a write through `@constCast`, and so does a `free` of one (`Zig.free`; no generated `free` reaches a `const` global). A `threadlocal` global has one instance per thread (§Thread-local storage).

**Initial values are never defaulted.** A wholly `undefined` global (`var x: T = undefined`) is
`Zig.Enc.size T` undefined bytes, so a load before the first store throws `.unspecified`. The
`undefined` parts of an initial value, in any kind of value and at any depth, are undefined bytes
at their places, as in a store of such a constant (§Memory, `undefined` operands); a part whose
place the export does not give is rejected (`tests/roadmap/global-init/parts.zig`). A global
without an `init` that is not `extern` (Sema had not resolved it) is rejected with "the AIR
file has no initial value".

**External initial state.** An `extern` global (`extern var x: T;`, `extern const`) has no
initial value in the program. If the program has one, the translator emits a structure
`ExternInit` with one field per `extern` global, named after it without the prefix, in block
order, and `mem0` takes it explicitly after the placement:

```lean
structure ExternInit where
  /-- Block 0: `global_init.counter` (`var`, writable). -/
  counter : BitVec 32

@[simp] abbrev globals0 (ext : ExternInit) : List (Array Zig.Byte × Nat × Zig.BlockKind) := [
  -- 0: global_init.counter (extern: initial value `ext.counter`)
  (Zig.Enc.encode (ext.counter : BitVec 32), 4, .global),
  ...]

def mem0 (σ : Zig.Placement) (ext : ExternInit) : Zig.Mem := Zig.Mem.ofGlobals σ (globals0 ext)
```

The blocks of `mem0` are added in order (`Mem.ofGlobals`), which fixes the initialization
order; their addresses are the placement's and do not depend on the external values. Every
statement about the program start is therefore about `mem0 σ ext` for a `σ` and an `ext` that the
proof quantifies
over; assumptions about external storage are hypotheses on `ext`
(`tests/roadmap/global-init/GlobalInit/Proofs.lean`). The field type is the contract: the
external definition must hold a valid encoding of that type (padding bytes undefined) before the
program starts; external writes during the run are not modelled (premise EXT-06). A named,
union-free and error-free type qualifies (integers, floats, `bool`, enums, data pointers, slices, arrays,
vectors, structs, tuples and optionals of these); an `extern` function, function pointer, union
or error storage, an `extern` with an `init`, and an unnamed `extern` are rejected
(`GLOBAL_FAILURE`). A name shared by several files must agree on `extern`. Without an `extern`
global, `mem0` takes only the placement.

**External storage (L12).** A pointer in an `extern` global's initial value is a `Zig.Ptr` field of
`ext`. What it points to is usually storage that another object defines (C's `environ`, a
provider's list). If an `extern` global holds a pointer, `ExternInit` also has the field
`storage : List Zig.ExternBlock`: the external blocks, each its bytes, alignment and whether it
is writable, which `mem0` adds after the program's globals, so block `gs.length + i` is
`ext.storage[i]` (`Mem.ofGlobals_extern`). A pointer field may point into one of them, into a
program global, or nowhere; which, and what the blocks hold, are hypotheses on `ext`
(`tests/roadmap/lang-long-tail/ProofsExternStorage.lean`: `slotValue` reads the cell
`ext_slot` points to, for every placement and every external state of that shape). External
blocks are static storage: never freed, a `const` one read-only. `tests/roadmap/lang-long-tail` links `extern_storage.zig` natively with
`provider_extern_storage.c` and runs the translation with the provider's definitions as `ext`
(`ModelExternStorage.lean`): the outputs agree on Zig 0.14.1 to 0.17.1.

### Thread-local storage

A `threadlocal var` is a block of `mem0` like any global: that block is the **main thread's
instance**, and its index is the global's **key**. The exporter writes each use as
`runtime_nav_ptr` with the global's entry (`docs/air-json.md`); the translator emits
`Zig.tlsPtr key`, the current thread's instance at offset 0 (`ZigLean/Mem/Tls.lean`):

```lean
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := [
  -- 0: thread_locals.counter (threadlocal: the main thread's instance)
  (Zig.Enc.encode ((7 : BitVec 32) : BitVec 32), 4, .global)]

def mem0 (σ : Zig.Placement) : Zig.Mem := (Zig.Mem.ofGlobals σ globals0).mainTls #[0]

def tlsInit : List (Zig.BlockId × Array Zig.Byte × Nat) := [
  -- thread_locals.counter
  (0, Zig.Enc.encode ((7 : BitVec 32) : BitVec 32), 4)]

  | .bumpTwice a => Zig.ConcM.tlsThread tlsInit (discard (Zig.ConcM.liftMem (bumpTwice a)))
```

- **Per-thread instances and initialization.** `Mem.mainTls` registers the key blocks as the
  main thread's instances (`ThreadRec.tls`). Every spawned thread first runs `tlsEnter tlsInit`
  (`Zig.ConcM.tlsThread`, the dispatcher): one new block per `threadlocal` global, written by
  the thread with the global's initial bytes. Instances are never shared: the same name in two
  threads is two blocks (`TlsWF.no_alias`), and a new thread's instances hold exactly the initial
  bytes whatever other threads did to theirs (`tlsEnter_init`,
  `ZigLean/Conc/Base/Tls.lean`).
- **Address identity.** `tlsPtr` reads only the thread's record; it is not a memory access.
  The pointer it returns is an ordinary pointer to the instance's block: it can be stored,
  compared and passed to another thread. Every access through it is an ordinary access with
  the race check, liveness, bounds and alignment checks.
- **Lifetime.** A spawned thread's instances are freed when its target returns (`tlsExit`), so
  a pointer that escaped to another thread and is used after the owner ended throws `.illegal`
  (a use after free). The main thread's instances live until the run ends. A target that throws
  ends the run.
- **Ownership.** An instance belongs to its thread. Passing its address to another thread
  transfers nothing: a concurrent access without a happens-before edge is a data race
  (`.illegal`), and a proof hands the cells over explicitly, as for any captured pointer
  (`Zig.FCapture.grant`, `ZigLean/Sep/Thread/ThreadSpawn.lean`).

The checker accepts a named, non-`extern` `threadlocal var` with an initial value (wholly
defined or wholly `undefined`) of an error-free type that the model encodes, and a
`runtime_nav_ptr` that is a plain single-item pointer to such a global's type with at most its
alignment. The type may hold pointers (`std.Io.Threaded`'s `threadlocal var current: ?*Thread =
null`, L12): every thread's instance starts with the same initial bytes, so a pointer in the
initial value names storage that is one object in every thread, an ordinary global, a constant or
a function, and passes the checks of any global initializer. A pointer a thread stores into its
instance is an ordinary pointer to the thread's storage (a stack object, a heap block); it dies
with that storage, and the instance itself dies with the thread. It rejects with `GLOBAL_FAILURE` an `extern threadlocal`, a `threadlocal` global of
any other type, a constant pointer into a `threadlocal` global (0.14.1 writes the address of a
thread-local as a constant; a constant has one address in every thread), and a
`runtime_nav_ptr` of a global that is not `threadlocal` (an `extern` the compiler reaches at run
time, a DLL import, a PC-relative `@extern`). An AIR file from an exporter without the
`runtime_nav_ptr` operand keeps the earlier rejection. A function that an `Io.Group` or
`Io.async` task reaches must not use `threadlocal` storage (`checkIoTaskThreadlocals`,
`PROGRAM_FAILURE`): `std.Io.Threaded` runs such tasks on pooled worker threads, each running
task after task, or on the caller's thread, so a task's instances hold what earlier tasks left
there, not the initial value. Only `Thread.spawn` threads get the per-thread instances above.
A detached thread is outside the subset. `tests/roadmap/thread-locals` has the proofs over all schedules.

### Casts, layout and function pointers

| Zig | AIR | Lean |
|---|---|---|
| `@intFromPtr(p)` | `bitcast` pointer → integer | `Zig.ptrAddr p` (the block's address plus the offset) |
| `@ptrFromInt(a)` | `bitcast` integer → pointer, after the `castToNull` and `incorrectAlignment` checks | `Zig.checkAddr align nonNull a` (address zero for a type without `allowzero`, or a misaligned address: `.illegal`), then `Zig.ptrFromAddr a`: the block whose bytes contain `a`, else `⟨none, a⟩` |
| `@ptrCast`, `@constCast`, `@volatileCast`, `@alignCast` | `bitcast` pointer → pointer (`@alignCast` after its `incorrectAlignment` check) | the same `Zig.Ptr`. A load through the new type reads the same bytes as the new type. A cast to a stricter alignment first runs `Zig.checkAlign align p` (misaligned: `.illegal`), in every shape of the cast: an optional operand checks its payload (`(o).forM (fun p => Zig.checkAlign align p)`, null passes), a slice its item pointer, and a cast that also unwraps, wraps or converts null (`Zig.optPtrUnwrap`, `Zig.ptrRequireNonNull`, `Zig.ptrOfOptional`, `Zig.ptrToOptional`) checks before that. A cast between a vector and another pointee is rejected |
| `@fieldParentPtr("f", p)` | `field_parent_ptr` | memory: `Zig.callM (Zig.ptrProject p (·.add (-offset)))`, then `Zig.checkParent` for a parent without a defined layout, an `auto` struct or union or a tuple (no live, aligned parent object there: `.illegal`); local place: remove the proven terminal struct field |
| `@bitCast` of a packed struct | `bitcast` packed struct ↔ backing integer | `Zig.Packed.toBits`, `Zig.Packed.ofBits?` |
| `@bitCast` of a packed union | `bitcast` packed union ↔ backing integer | `Zig.Packed.toBits?`, `Zig.PackedU.init` |
| `@bitCast` with an array, vector or enum side (Zig 0.17.1 only: logical bit order, [bitcast-semantics.md](bitcast-semantics.md)) | `bit_cast`/`bit_cast_safe` (canonical `bitcast`) | `Zig.BitCast.ofLanes`/`toLanes`/`ofBools`/`toBools`, enum tag bits with `Zig.enumOf`; ≤0.16 translates array and `extern` casts and vector casts by the rows below and rejects enum casts |
| `[n]T` ↔ `@Vector(n, T)` (Zig ≤0.16) | `bitcast` | lane-wise: `⟨a⟩ : Zig.Vec T n`, `v.lanes` (lane `i` is item `i`, also for padded items) |
| `@bitCast` with another vector side (Zig ≤0.16) | `bitcast` | `Zig.reprCast T x` through the vector's bit-packed memory image (`Vec.packedEnc`; `ZigLean/VecCast.lean`) |
| `@bitCast` of an array, `extern` struct or `extern` union (Zig ≤0.16) | `bitcast` with one on either side | `Zig.reprCast T x`: the memory bytes of `x`, padding undefined, decoded as `T` (`docs/aggregate-casts.md`) |
| `@ptrCast` `?*T` → `*U`; `@intFromPtr`/`@ptrFromInt` of `?*T` (Zig ≤0.16) | `bitcast` | `Zig.optPtrUnwrap` (null: `.illegal`), `Zig.optPtrAddr` (null: 0), `Zig.optPtrFromAddr` (0: null) |
| `f(x)`, `f: *const fn` | `call` of an instruction or a constant address | `if f == ⟨some k, 0⟩ then g x else …` for each function `g` of the type of `f` whose address the program takes; any other pointer throws `.illegal` |

A local-place `@fieldParentPtr` recovers the original local allocation and its enclosing
path by removing exactly the matching terminal field of an ordinary (`auto` or `extern`)
struct. The field index, container and child types must match the recorded projection.
Same-pointee qualifier casts preserve the path, and a mutation through the recovered parent
updates the original local. A later escaping use still lowers that allocation to stack
memory. Packed/union parents, bit-pointers, slice-field recovery, nullable or nonsingle
pointers and pointee reinterpretation are outside this local fragment. Recovery preserves
const and volatile qualifiers. A local whose place escapes, for example through an array
element inside a struct (`&s.items[i].f`), is a stack block: its fields and parents use the
memory lowering, any depth, in the original block. `ZigLean/Mem/Parent.lean` proves that this
recovery gives the container pointer (`Ptr.parent_field`, `Ptr.parent_path`,
`Ptr.parent_elem_field`) and that a write through the recovered parent is visible through the
field pointer and conversely (`parent_store_visible`, `field_store_visible`). The source and
synthetic qualification recipe is in
[`tests/roadmap/local-parent/README.md`](../tests/roadmap/local-parent/README.md).

A **packed struct** is a Lean `structure` with a generated `Zig.Packed S n` instance (`ZigLean/Packed.lean`): `toBits` puts field 0 in the lowest bits, `ofBits` reads the fields back. A field is an integer, a `bool`, a float, an enum (its tag integer; each enum has a `Zig.Packed` instance), a packed struct, a packed union (its widest field; a packed union gets a generated `Zig.Packed U w` instance, the first `w` bits of its bytes), or, on Zig 0.14.1 and 0.15.2, a vector of these (`ZigLean/PackedRepr.lean`); pointer fields (0.14.1, 0.15.2) and other fields are outside the subset. `Zig.Packed.mask` gives a value's determined bits: a float NaN has none (the model's canonical NaN stands for any NaN) and a packed union's undefined bits are not determined. A packed struct with such a field gets a generated `mask`, and its memory image (`Zig.Packed.encodeOf`) makes those bits undefined; a bit-pointer store of a value with an undetermined bit makes the field undefined, and `Zig.Packed.toBits?` (a `@bitCast` to bits) throws `.unspecified`. A packed struct constant is its backing integer (`Zig.Packed.ofBits`); the exporter writes some as `.{ .f = v, … }`, which `Json.lean`'s `parsePackedLit` reads. `valid` is `false` for bits with a tag value without a name of an exhaustive enum, in any field: where bits become a value (a load, `@bitCast`, a bit-pointer or a `packed` union read), `Zig.Packed.ofBits?` throws `.illegal` for them, as the `Enc` of an enum does. In memory, a packed struct is its backing integer. A **bit-pointer** (`&p.f` of a packed struct field, `*align(a:o:h) T`) points to the host integer: `Zig.loadBits T h align o p` and `Zig.storeBits` read and write the `n` bits at bit `o` of the `h` bytes at `p`, any `h` (the exporter's `host_size`: `(bits + 7) / 8` on LLVM, the ABI size on the self-hosted x86_64 backend). Both read the whole host (provenance, bounds, alignment, races) but use **defined-bit masks** (`ZigLean/Packed.lean` §Defined bits): each host byte is a defined-bit mask and a value (`Byte.int`, `.undef`, `.part m`, and `.mask d` for any other mask), a load needs only the field's bits to be defined (else `.unspecified`), and a store replaces only the field's bits: every other bit keeps its state, defined or undefined. A store of `undefined` to a packed field is `Zig.storeUndefBits n h align o p`: only the field's bits become undefined, never the whole byte and never a default; a local with such a store is a stack block (`escapingAllocs`). `ZigLean/PackedLemmas.lean` proves the frame (other bits unchanged, the field reads back, a disjoint field reads as before, `undefined` makes the field undefined). A byte-aligned field whose bit size fills its ABI size can have a byte pointer instead, at byte `(o_base + bit) / 8` of the host when its base is a bit-pointer. The checker compares every exporter pointer to a packed struct field (and `@fieldParentPtr` back) with the model's layout (`Check.lean`'s `packedFieldPtr?`: the field's bit offset is the sum of the earlier fields' bit sizes plus a bit-pointer base's offset, whose host it keeps) and rejects a mismatch with `PACKED_LAYOUT` (`docs/diagnostics.md`); a field past its host is a type error. A store of a partly `undefined` value to a packed field stays outside the subset (`tests/roadmap/packed-fields`).

An **`extern` struct** uses the exporter's field offsets, as every struct does. The checker
compares what it can recompute (`modelLayout` in `Air2Lean/Check.lean`): every field of a struct
or untagged union must have the layout the model gives its type, also a field that no
instruction loads (the struct's encoding holds the field's model encoding at the exporter's
offset); and the offsets of an `extern` struct must be a C layout (`externLayoutError?`): fields
in declaration order, each at its predecessor's end rounded up to a power-of-two alignment of
at most the struct's (the field type's, or an explicit `align(N)`, which the AIR file does not
state), the size the last end rounded up to the struct's alignment; an `extern` union is its
largest field rounded up. An `auto` struct's order and padding are the compiler's choice
(`tests/roadmap/pointer-width/layouts.zig`, `LayoutChecker.lean`).

A **tagged union** in memory has its tag and the active field's payload at the compiler's offsets: the part with the larger alignment first, the tag if the alignments are equal (`Check.lean`'s `unionLayout`). The translator compares the resulting size and alignment with the exporter's. A tag value without a name throws `.illegal`. A bare union is a tagged union (§Enums and unions).

An **error union** `E!T` in memory is `Zig.Enc (Except Zig.ErrName T)` (`ZigLean/Mem/Enc.lean`): a 2-byte error code and the payload, the payload first if its alignment is more than 2. The compiler numbers the errors per compilation, so the model does not know the code of an error. The code of error `e` is the 2 bytes `errFrag e 0`, `errFrag e 1`; 0 is no error; any other integer code throws `.unspecified`. The differential test compares an `errFrag` byte as a wildcard. `is_err_ptr`, `unwrap_errunion_payload_ptr`, `unwrap_errunion_err_ptr` and `errunion_payload_ptr_set` are `Zig.errIsErrAt`, `Zig.callM (Zig.ptrProject p (Zig.errPayloadPtr T))` (checked formation, MM-3), `Zig.errCodeAt` and `Zig.errSetOk`; `try_ptr` is `Zig.tryPayloadPtr`. `Zig.errSetOk` and `Zig.tryPayloadPtr` form the payload pointer with `Zig.ptrProject` too.

An **`extern` or `packed` union** is a Lean `structure` with the one field `bytes : Vector Zig.Byte n` (`n`: its size; `ZigLean/Union.lean`). Every field starts at byte 0. `U.get_f` reads field `f` from the first bytes; `U.set_f` writes it whole, without reading it, and keeps the bytes after it. A place inside a field (`u.w.lo`, at any depth) makes the local memory (`Air2Lean/Memory.lean`'s `rawFieldPtrs`): its store writes only the bytes or bits it covers, also where the other bytes are no value of the field's type (`docs/architecture-audit/2026-12-17-union-field-write-default.md`). An `extern` field is its `Zig.Enc` encoding (`Zig.Raw`): a read that meets an `undef` byte throws `.unspecified`. This is the rule of every value load: a read of an array field decodes all items, so one `undef` item throws, also if the code then uses only another item (0.15.2 and 0.14.1 read `w.bytes[0]` of a union value this way; 0.16.0 reads it through memory). A `packed` field is its `Zig.Packed` bits at bit 0 (`Zig.PackedU`); in 0.16.0 all fields have the same bit width. A `packed` write, as a store of a `uN`, makes the bits above the field in its last byte undefined (`Byte.part`). A `packed` union whose backing integer has padding bits is stored as that integer (`Zig.Packed.encodeOf`), so a copy never carries the padding of the bytes it was loaded from. `union_init` (a union built as a value, e.g. as a call argument) is `U.init`; 0.16.0 builds a `packed` union from its field with a `bitcast`, which is `Zig.PackedU.init` of the backing integer. A `packed` union constant without an active field is `Zig.Packed.ofBits` of its backing integer: one made from bits (0.14.1, 0.15.2: `uval` without `utag`) and every one from 0.16 on, which the export prints as `@bitCast(@as(T, k))` or, with an explicit backing integer on 0.17, `@fromBackingInt(k)` (`Json.lean`'s `parsePackedUnionLit`, `tests/roadmap/packed-casts/packed_const016.zig`). An `extern` union constant without an active field is outside the subset.

A **function pointer** points to a 1-byte global block of its function in `mem0`, aligned as the target's functions are (`fnAlign?`). Only the functions whose address the program takes (a global whose initial value is a function) have a block. These blocks and their function types form one callable-address table (`fnRefs`). Every function-pointer value resolves through it, whatever its origin: a constant (also a constant callee), a global initializer, a struct field, a parameter or memory. A call through a pointer of type `T` dispatches over exactly the table's functions of type `T`, and the program check validates each of their signatures against the call. A function whose type a bound extern call converts to `T` is a target too, with its arguments and result converted ([c-frontend.md](c-frontend.md#function-pointers)). A fixed callee address (`fixedGlobalOrigin?`) that is not the zero-offset block of a function of type `T` is rejected statically, as an unknown executable address or an incompatible signature. At runtime, a pointer to a function of another type, to data or to no block throws `.illegal`. A stored or cast function pointer carries no data storage; a data view of a function block stays outside the subset. Where a data read through an erased function pointer is admitted (translated std code, the opaque round trip), it reads the 1-byte undefined block or past it: `.unspecified` or `.illegal`, where native code reads machine code. An over-approximation, never a wrong value (`docs/architecture-audit/2026-12-17-union-field-write-default.md`). The call graph and the memory analysis count each table function as a callee of every indirect call through a pointer of its type. `ZigLean.External.Callback` states the table rules (`resolve_complete`, `resolve_incompatible`, `resolve_unknown`); [`tests/roadmap/indirect-calls/README.md`](../tests/roadmap/indirect-calls/README.md) proves that an emitted call is that dispatch.

### Atomics and threads

A function is a **concurrent function** (`Air2Lean/Memory.lean`'s `concFunctions`) if it has a sync op (an atomic op, `Thread.spawn`, `Thread.join`), if it has a step on shared state (`Zig.callSharedC`, below) and concurrent code can reach it, or if it calls a concurrent function. Concurrent code reaches every task and every function that a concurrent function can call, also through a function pointer: a call through a pointer of type `T` reaches every function of type `T` whose address the program takes, and a call into the environment of an open interface reaches every function whose address the program takes. So a function that only frees is a memory function in a sequential program and a concurrent one where a thread runs it. A concurrent function returns `Zig.ConcM Tgt α`, and its body runs in `Zig.CM Tgt σ` (`ZigLean/Conc/`). Calls from it: to a concurrent function `Zig.callC`, to a memory function `Zig.callMC` (no stop), to a pure function `Zig.callRC`. A step on state that other threads change and no race check covers (a std allocator call, `mmap`/`munmap`/`mremap`, a `volatile` access, `asm volatile`, or a call of a registry model, whatever its `effects`, directly or through a function pointer) is `Zig.callSharedC`: a stop, then the step (`Zig.ConcM.shared`). The scheduler runs it ([std-models.md](std-models.md) §Thread model).

| AIR | Lean |
|---|---|
| `atomic_load` | `Zig.atomicLoadC (n := N) ord align p` |
| `atomic_store_monotonic`/`release`/`seq_cst` | `Zig.atomicStoreC ord align p v` |
| `atomic_rmw` | `Zig.atomicRmwC op signed ord align p v` (`op`: `Zig.RmwOp`) |
| `cmpxchg_strong` | `Zig.cmpxchgC succ fail align p expected new` (typed Packed: `cmpxchgAsC`) |
| `cmpxchg_weak` | `Zig.cmpxchgWeakC succ fail align p expected new` (typed Packed: `cmpxchgWeakAsC`); matching-value failure is an additional read-only choice |
| an atomic op on an enum, a `bool` or a packed struct | the same with `Zig.atomicLoadAsC (T)`, `atomicStoreAsC`, `atomicRmwAsC`, `cmpxchgAsC`: the op on the value's `Zig.Packed` bits |
| an atomic op on a `*T`, `[*]T` or `?*T` | `Zig.atomicLoadPtrC (T)`, `atomicStorePtrC (α := T)`, `atomicXchgPtrC` (`.Xchg` only), `cmpxchgPtrC`, `cmpxchgWeakPtrC` (`T`: `Zig.Ptr` or `Option (Zig.Ptr)`): messages keep the pointer's block; `cmpxchg` compares identities ([pointer-atomics.md](pointer-atomics.md)) |

`ord` is a `Zig.AtomicOrder` (`monotonic` is `.relaxed`). An `unordered` load or store has its own op without `ord`: `atomicLoadUnorderedC`, `atomicStoreUnorderedC`, their `…AsC` forms for an enum, a `bool` or a packed struct, and their `…EncC` forms for a pointer (`ZigLean/Conc/AtomicWord.lean`). Each `*C` op is a `Zig.pickC` (the oracle picks the message to read or the place of the write, RC11, std-models.md §Thread model), then the op in `MemM` (`Zig.atomicLoadAt c …`).
| `call` of `Thread.spawn(config, f, args)` | `Zig.spawnC (Tgt.f args)` |
| `call` of `Io.Group.async(g, io, f, args)` (0.16.0) | `Zig.groupAsyncWithPolicyC … g io (Tgt.f_task g args) …`; `concurrent`: `Zig.groupConcurrentC g io (Tgt.f_task g args)` |
| `call` of `Thread.join(handle)` | `Zig.joinC handle` |
| `call` of `Io.futexWaitUncancelable(T, ptr, expected)` / `Io.futexWait` / `Io.futexWake(T, ptr, n)` (0.16.0) | `Zig.futexWaitC io ptr expected` / `Zig.futexWaitCancelableC …` / `Zig.futexWakeC io ptr n` |

A program with a concurrent function gets the type `Tgt`, one constructor per spawned function with its complete captured argument tuple, and `dispatch : Tgt → Zig.ConcM Tgt Unit`, which runs a target (a memory function through `Zig.ConcM.liftMem`):

```lean
inductive Tgt where
  | bump (a : Zig.Ptr)
  | writeFlag (a : Zig.Ptr)

def dispatch : Tgt → Zig.ConcM Tgt Unit
  | .bump a => discard (bump a)
  | .writeFlag a => discard (Zig.ConcM.liftMem (writeFlag a))
```

What a thread does besides its function is in its dispatcher case. A function that a task of an `Io.Group` runs has a case of its own, which also takes the group and leaves it at the task's end: `| .add_task taskGroup a => Zig.ConcM.groupTask taskGroup (discard (add a))`. The case of an `Io.async` task (`add_future futureSlot a`) also writes the result.

An empty capture has type `Unit`; a single field preserves the scalar constructor shown above. A four-field mixed capture has type `BitVec 32 × Zig.Ptr × BitVec 32 × Zig.Ptr`; the dispatcher calls `worker a.1 a.2.1 a.2.2.1 a.2.2.2` in source order. Pure workers receive a `Zig.readSlice` conversion for each captured slice. For programs containing an empty or multi-field capture, `Tgt.spawnInit P target ghost` is an alias of `P.init target ghost` for expressing the ownership or sharing obligation over the full capture. Such programs also get `Tgt.captures : Tgt → List Zig.Conc.Capture`, which classifies each field in source order from its AIR type. A pointer-free value is `.value`, a pointer is `.ptr p`, a slice is `.slice s`, and any other field is `.other`, for example an aggregate holding a pointer, an allocator, `Io`, or a thread handle. `Zig.FCapture.grant` (`ZigLean/Sep/Thread/ThreadSpawn.lean`) turns this list into the per-argument ownership obligation; see [proofs.md](proofs.md#concurrent-separation-logic).

Every access, plain or atomic, is one `Zig.AccessKind`: `.read`, `.write`, `.atomicRead` or `.atomicWrite`. Each access is one `Zig.FootprintEntry` (block, byte range, kind, and the thread's vector clock at the time), kept in `Zig.Mem.footprint`. `Zig.recordAccess` checks a new access against every earlier entry that overlaps its bytes with a concurrent clock (`Zig.VClock.concurrent`: neither clock is `≤` the other) via `Zig.racePair`: at least one write and at least one plain access is a data race, `.illegal`; anything else is no race. The spawn and join edges, and the release and acquire edges of atomics, are in std-models.md §Thread model. `Thread.yield` is translated from std; its OS call is `Zig.callC Zig.Os.Linux.sched_yield` (or `Zig.Os.Darwin.sched_yield`, OSY-01). Audited inline `std.atomic.spinLoopHint` instructions emit `Zig.spinLoopHintC`; both expose scheduling opportunities with no fairness guarantee ([progress-hints.md](progress-hints.md)). `Thread.detach` (0.16.0) emits `Zig.detachC`, which consumes the handle without a stop ([std-models.md](std-models.md#thread-model)). `Io.futexWaitTimeout` is rejected at translation time (`stdModels`, `Air2Lean/StdModels.lean`) with its reason. `Thread.Futex`, `Thread.Mutex` and `Thread.Condition` are translated from std code down to the OS rows of the futex and of the macOS lock ([std-models.md](std-models.md#thread-model)).

An escaping `alloc` gets a stack block at function entry. Its `Locals` field holds the pointer, and the block is freed when the function returns:

```lean
def sumTo (p0 : BitVec 32) : Zig.MemM (BitVec 64) := do
  let s1 ← Zig.allocStack 8 8
  let e ← ((do ...) : Zig.MM sumToLocals sumToExit).run' { (default : sumToLocals) with acc := s1 }
  Zig.free s1
  match e with ...
```

The stack blocks are freed in reverse order of their allocation, so every free is of the top of
the thread's stack (MM-18).

**Stack budget (MM-5, MM-18).** A function of a recursive call group (`callGroups`) that uses
memory charges its frame to the current thread's stack budget: `Zig.enterFrame` first
(`Zig.frameBase`, 16 bytes, for the return address and frame pointer) and `Zig.leaveFrame` after
the frees; its escaping locals are charged by their own stack blocks (`size + align` each). Under
a budget (`Mem.withStack`) a frame or a stack block that does not fit throws `.stackOverflow`;
the generated `mem0` has none, and its statements carry premise [STK-01](premises.md#stk-01).
Non-recursive and pure functions charge no frame (their depth is bounded by the call graph, or
they have no memory state); STK-01 covers them too. AIR has no frame size, so the charge is an
estimate, not the native frame:

```lean
def depth (p0 : BitVec 64) : Zig.MemM (BitVec 64) := do
  Zig.enterFrame
  let s1 ← Zig.allocStack 64 1
  ...
  Zig.free s1
  Zig.leaveFrame
  match e with ...
```

`ZigLean/Sep/` (separation logic, [proofs.md](proofs.md)) and `ZigLean/Mem/Lemmas.lean` (generated code imports neither) have the lemmas for proofs: a load after a store at the same pointer, a load of bytes that a store does not touch, and `LawfulEnc` (`u32`). It adds `Zig.callM` and `Zig.callR` to the `zig_unfold` simp set.

## Signature

```lean
import ZigLean
namespace Ns
def scale (a : BitVec 32) (b : BitVec 8) : Zig.Result (BitVec 32) := ...
```

- Parameters keep the Zig order. Their names are `p0`, `p1`, … unless a `dbg_arg_inline` gives the source name.
- A function that panics (overflow, bounds, `unreachable`) returns `throw e`; for the error values see `Zig.Error`. The `throw` of a panic call, `unreach` or `trap` names its instruction: `throw (.site <fn>Locals <id> e)`, where `Zig.Error.site` is `e` (reducible); a residual proof goal at it maps to its Zig line ([counterexamples.md](counterexamples.md) §Residual goals).
- A function that uses memory (§Memory) returns `Zig.MemM T`; `(f args).run m` is its result with the memory after the call.
- A function that does not terminate returns `none` (the `Option` layer of `Zig.Result`).
- Functions come in dependency order: a callee before its caller.
- A recursive group (a function that calls itself, or functions that call each other) becomes one `mutual` block. The group's `Locals`/`Exit` types and `again<k>` defs come before the block. In the block, every function def and every `loop<k>` def has `partial_fixpoint`: a loop body can call a group member. The monotonicity lemmas in `ZigLean/Basic.lean` (`Zig.call`, `run'`, `Zig.loop`) let Lean accept these defs.

## Loops

Each AIR `loop` body is its own top-level def, named `<fn>.loop<id>` (instruction ID of the `loop`: its position in the function, debug instructions not counted, so the same in every Zig version; `Air2Lean/Air/Canon.lean`), emitted just before `def <fn>` — so a proof can name the loop body directly (`Zig.loop_spec (body := <fn>.loop<id> …) …`), instead of only the anonymous term `Zig.loop` used to take inline.

```lean
def sum.again7 : sumExit → Bool
  | .rep7 => true
  | _ => false

def sum.loop7 (p0 : Array (BitVec 32)) (i5 : BitVec 64) : Zig.M sumLocals sumExit := do
  ...

def sum (p0 : Array (BitVec 32)) : Zig.Result (BitVec 64) := do
  ...
    Zig.loop (sum.loop7 p0 i5) sum.again7
  ...
```

- Parameters are the loop body's captures: every SSA value (`p<i>`/`i<id>`) it reads that is bound outside it; order is params first (param order), then by id. The call passes the caller's name of each value (the payload of a `try` is `v<id>` there).
- A `Locals` field (`total`, `local3`, …) is not a capture: it goes through `get`/`modify`, unaffected by which def the code sits in.
- A nested loop gets its own def too, emitted before its enclosing loop's def; the enclosing loop's body calls it the same way `<fn>` calls the outer one.
- The repeat test is a named def `<fn>.again<id>` too. An inline `fun e => match …` would get a new matcher each time it is elaborated, so a proof could not restate it.

## Split bodies

Lean's code generator spends time quadratic in the number of effectful statements of one definition (the first `simp` pass of its base phase), and its elaborator recurses once per nested `do` block. A large function would exceed Lean's default `maxHeartbeats` (`(deterministic) timeout at «LCNF simp»`) or `maxRecDepth`. So the emitter bounds every definition it writes (`SplitBound`, `Air2Lean/Emit.lean`): a statement list that would take a definition over the bound becomes its own definition, `<fn>.part<id>` (`id`: its first instruction), and a long `if`/`else if` switch chain continues in `<fn>.part<sw>_<k>` (`sw`: the `switch_br`, `k`: its first remaining case).

```lean
def work.part412 (p1 : BitVec 32) (i398 : BitVec 32) : Zig.MM workLocals workExit := do
  ...

def work (p0 : BitVec 32) (p1 : BitVec 32) : Zig.MemM (BitVec 32) := do
  ...
    let i398 ← Zig.add false i397 p1
    work.part412 p1 i398
```

- A part is a continuation: the caller's code from that point on, unchanged, behind a call. It has a loop body's type (`Zig.M`/`Zig.MM`/`Zig.CM` over the function's `Locals` and `Exit`), so the locals and every exit (`ret`, `br<k>`, `rep<k>`) pass through it; it ticks nothing.
- Its parameters are the SSA values it reads that are bound before it, under the caller's names (`p<i>`, `i<id>`, `v<id>`), parameters first, then by id, as a loop's captures; a switch tail also takes the selector.
- The weight of a definition counts its effects: each bind `←`, each statement that is neither a `let` nor a `pure` result, each `if`/`match`, each loop or part call; `let x ← pure e` counts none. The lowering states them as data where it writes the code (`Rhs`, `Line` and `EmittedCode.weight` in `Air2Lean/Emit.lean`): `Rhs.val e` writes `pure e` and weighs nothing, `Rhs.act e` weighs one, and a producer that writes a nested `(← …)` counts it; the emitted text is never scanned. Its depth counts nested `do` blocks. Lowering is bottom up: when a statement with nested lists would exceed the bound, its heaviest list (the deepest, for depth) is split off, until it fits. So each definition stays within the bound and the output grows linearly with the function.
- The bound is fixed: weight 200 in `Zig.M`/`Zig.MM`, 480 in `Zig.CM`, depth 97. Each sits below the smallest shape measured to fail under Lean's default limits (a 128-load `MM` chain, weight 256; nested `CM` ifs of weight about 690; a nesting depth of about 112), and at or above every committed translation (largest weights 107 in `MM` and 459 in `CM`, depth 97), which is therefore emitted whole, byte for byte as before. `--split-weight <n>` sets both weight bounds to `n` (tests exercise the split on small functions); the default is the measured one.
- The same cut bounds the nesting depth, so a deeply nested function no longer hits `maximum recursion depth`.
- A recursive declaration group (an SCC of the declaration graph: functions, loops and parts that call each other) is one `mutual` block of `partial_fixpoint` definitions, and Lean elaborates and compiles the block as one command under one heartbeat budget. Its definitions share that budget, so the bound per definition does not suffice: a ring of four members that each fit times out in `«LCNF simp»`. The cost of a block grows with its total weight (the sum of its definitions' weights) and, through the fixpoint construction, with the number of its definitions; a continuation part does not lower it, since a part that tail-calls the group joins the block with its weight. So the translator bounds each recursive declaration group, not each definition:
  - its total weight by 256 in `Zig.M`/`Zig.MM` and by 520 in a group with a member in `Zig.CM` (`SplitBound.groupWeight`, `groupConcWeight` in `Air2Lean/Emit.lean`), and
  - its number of definitions by 64 (`SplitBound.groupMembers`).

  A source group whose block is above either bound as first lowered is lowered again with prefix parts (the next item), and a group still above a bound is rejected before anything is written (`RECURSIVE_GROUP_LIMIT`, [diagnostics.md](diagnostics.md)): the translator never writes a module that times out. The bounds are measured (`tests/roadmap/emit-large/measure_groups.py`, which generates rings of straight-line members, translates them with the bounds off and elaborates them under Lean's default limits; heartbeats are deterministic, so the results do not depend on machine load):

  | shape | elaborates | fails |
  |---|---|---|
  | `Zig.MM`, 1 member (5 or 6 definitions) | weight 291 | 298 |
  | `Zig.MM`, ring of 2 / 4 / 8 | 302 / 312 / 328 | 314 / 336 / 376 |
  | `Zig.M`, ring of 1 / 2 / 4 / 8 | 857 / 872 / 868 / 896 | 861 / 880 / 884 / 928 |
  | `Zig.CM`, ring of 1 / 2 / 4 / 8 | 573 / 618 / 608 / 568 | 613 / 658 / 628 / 608 |
  | members of one statement, `Zig.MM` / `Zig.CM` / `Zig.M` | 83 / 77 / 92 definitions | 84 / 78 / 93 |
  | 1 `Zig.MM` member split finer (`--split-weight 4`, `3`) | 81 definitions, weight 324; 122, 365 | 242 definitions, weight 485 |
  | ring of 8 `Zig.CM` members split finer (`--split-weight 8`, `6`) | 80 definitions, weight 592 | 104 definitions, weight 616 |

  Each bound lies about 14% under the smallest failing shape (298, 608 and 78), and the corner, both bounds at once, elaborates (81 definitions of weight 324 in `Zig.MM`, 80 of weight 592 in `Zig.CM`). The rejection is a conservative over-approximation: a group between a bound and its failing shape may still compile (a finer split lowers the cost of one heavy definition, as the last row shows), but no measured shape within the bounds fails. Every committed translation is within them (largest recursive group: weight 475 in `Zig.CM`, `heap.ArenaAllocator.alloc` in `tests/roadmap/alloc-arena`; at most 8 in `Zig.M`/`Zig.MM`), and so translates byte for byte as before. `--split-group-weight <n>` (both weight bounds) and `--split-group-members <n>` set them for a build that raises `maxHeartbeats`; `--split-weight` does not change them, since Lean's budget does not change with the split.
- **Prefix parts.** In a source group above a bound, the head of each statement list (the longest run of statements that fall through to the next: straight-line lines, blocks a branch continues after, `try`; nothing that calls a function of the group or calls through a pointer) is split off into `<fn>.prefix<id>` (`id`: its first instruction; `lowerPrefix` in `Air2Lean/Emit.lean`), unless it weighs at most 2 (the cost of its call). It calls no group member, so it lies outside the `mutual` block, and is split further like any definition. It has the type of a part and ends in a constructor of the function's `Exit` of its own, `res<id>`, whose fields are the head's values that the rest reads; the rest runs in that constructor's arm, the shape of a block, and every other exit of the head (a `ret` in it, a `br` out of it) passes through the `e => pure e` arm unchanged:

  ```lean
  inductive tallyExit where
    | ret (v : BitVec 32)
    | br6
    | res0 (x0 : BitVec 32) (x1 : BitVec 32)

  def tally.prefix0 (p0 : BitVec 32) (p1 : BitVec 32) : Zig.M tallyLocals tallyExit := do
    ...
    | .br6 => (do
      let i11 ← Zig.sub false p0 (1 : BitVec 32)
      pure (.res0 i5 i11))
    | e => pure e

  mutual
  def tally (p0 : BitVec 32) (p1 : BitVec 32) : Zig.Result (BitVec 32) := do
    let e ← ((do
      match ← tally.prefix0 p0 p1 with
      | .res0 i5 i11 => (do
        let i12 ← Zig.call (tally i11 p1)
        ...
  ```

  The block keeps the code around the recursive calls; a ring member's body is then a prefix call, the call and its result (weight 3). What this accepts (default bounds; the group after splitting; each elaborates under Lean's default limits, `check.sh`):

  | shape | whole (first lowering) | split |
  |---|---|---|
  | `clique.zig`, rings of 4 and 8 members of 40 `inline for` steps | rejected | accepted: a prefix part per member, agrees with native |
  | `measure_groups.py` `Zig.MM`, 1 member of 42 statements | 5 definitions, weight 261 | 1 definition, weight 3 |
  | `Zig.MM`, 1 member of 26 statements, `--split-weight 3` | 80 definitions | 1 definition, weight 3 |
  | `Zig.CM`, ring of 8 members of 40 statements | 24 definitions, weight 1656 | 8 definitions, weight 24 |
  | `Zig.M`, ring of 8 members of 200 statements (a value passed to the call) | 88 definitions, weight 6552 | 8 definitions, weight 24 |
  | `Zig.MM`, ring of 64 members of one statement | 64 definitions, weight 704 | 64 definitions, weight 192 |
  | `Zig.MM`, ring of 65 members of one statement | 65 definitions | 65 definitions, weight 195: rejected (member bound) |

  A group within the bounds as first lowered is emitted as before: no committed translation contains a prefix part. What still fails closed: a group of more than 64 definitions after splitting, and a group whose weight sits around its recursive calls (in the statements that call the group, or in a list whose head is too light to split off).
- `tests/roadmap/emit-large/check.sh` checks it: the split and whole translations agree with each other and with the native run (compiled and in the kernel), the split output grows linearly (1×, 2×, 4× the same body), global-init's unchanged `fsym` proofs hold for a split `bump`, and the Q01 fuzz reproducers translate and elaborate. For recursive groups: the rings of 4 and 8 straight-line members of `clique.zig` translate with a prefix part per member outside each block, elaborate and agree with native (`CliqueAgree.lean`); without the bounds they are emitted whole and time out (the designated mutant `recursive-group-bound-ignored`); `tally.zig`'s value contract (`TallySpec.lean`, `FTotalTriple.rec_group` and `fsym`, existing rules) holds, unchanged, against its whole translation and against the one split into `tally.prefix0` (`--split-group-weight 3`), both agree with native (`TallyAgree.lean`), and the split one with its returned values swapped fails it (the designated mutant `prefix-resume-order`); and the rings of the table above translate as listed and elaborate, the 65-member ring rejected with `RECURSIVE_GROUP_LIMIT` (nothing written, the same code in `--diagnostics-json`).
- Parts go before the definition that calls them, in the same declaration graph as loops: in a recursive group they are members of its `mutual` block with `partial_fixpoint`, and each has `zig_run`. `fsym` inlines a part call like any generated definition, so a proof about a split function is the proof about the whole one.
- A function with a split body (a part or a prefix part) is outside the AIR certificate fragment (`Certificate.fragment`: "a split body"): the semantics' run of a body has no step for a continuation definition.

## Panics

`Zig.Error` has 10 constructors: `overflow`, `outOfBounds`, `divByZero`, `unreachable`, `panic`, `unspecified`, `illegal`, `deadlock` (every thread that has not ended waits, std-models.md §Thread model), `unsupportedTimer` (a clock or timed wait the model has no semantics for: the opt-in timed scheduler's no-clock paths; premises.md TMR-02), `trap` (an allowlisted inline-asm instruction faults on its input, `Zig.asmTrap`; premises.md ASM-04). `unspecified` = Zig leaves the result open and the model does not choose one (the bits of a NaN, an `undef` byte in a loaded value). `illegal` = illegal behaviour that no safety check before the op catches: every op's model checks its own precondition ([illegal-behavior.md](illegal-behavior.md); §Memory: an access to a dead block, out of bounds or misaligned; a double free; `@rem`/`@mod` of `minInt` by `-1`, where x86_64's `idiv` traps; an inexact float `@divExact`; `@intFromFloat` of a NaN). Checked arithmetic (`add_safe`/`sub_safe`/`mul_safe`, `intcast_safe`) maps directly to `.overflow`; the plain form (`add`, `intcast`) passes `(safe := false)` and throws `.illegal` (`Zig.Error.ifSafe`, illegal-behavior.md §Checked AIR forms). A bare `unreach` (no panic call before it) is `unreachable` without its check: `.illegal`; a `call` to a noreturn function (AIR's `func` field, e.g. `debug.FullPanic((function 'defaultPanic')).outOfBounds`) is a Zig std lib panic-handler function named by its trailing `.`-segment — `Air2Lean/Air/Op.lean`'s `panicErrorFor?` maps that segment to a constructor, and `Check.lean` rejects a noreturn callee outside the table:

| segment | constructor |
|---|---|
| `integerOverflow`, `integerOutOfBounds`, `integerPartOutOfBounds`, `shlOverflow`, `shrOverflow`, `shiftRhsTooBig` | `.overflow` |
| `divideByZero` | `.divByZero` |
| `reachedUnreachable` | `.unreachable` |
| `outOfBounds`, `startGreaterThanEnd` | `.outOfBounds` |
| `exactDivisionRemainder`, `unwrapNull`, `unwrapError`, `forLenMismatch`, `invalidEnumValue`, `inactiveUnionField`, `corruptSwitch`, `sentinelMismatch`, `copyLenMismatch` (0.14.1: `memcpyLenMismatch`), `memcpyAlias`, `sliceCastLenRemainder` (a `@ptrCast` of a slice whose byte length the new item size does not divide), `call` (`@panic`) | `.panic` |

`shiftRhsTooBig` is the shift-count check of `<<`, `>>`, `@shlExact` and `@shrExact` on an integer whose width is not a power of two (its count type can hold counts at or above the width; for a power-of-two width it cannot, and Sema emits no check). 0.14.1, 0.15.2 and 0.16.0 emit it in the same safety block as `shlOverflow`/`shrOverflow`, so it shares their constructor; `@shlWithOverflow` has no count check, and an oversized count there stays `.illegal` (`tests/roadmap/bitops-native`).

The exact noreturn callee `debug.defaultPanic` maps to `.panic` as well. Pinned std sources for 0.14.1, 0.15.2 and 0.16.0 define this standard panic handler as noreturn; fresh 0.16.0 adapter-fixture AIR calls it directly. This is an exact-name compatibility rule: foreign names and suffix variants remain rejected, and a returning call with this name has no external-call model. The existing `FullPanic` table is unchanged.

A generic member (`inactiveUnionField`, `sentinelMismatch`) is an instance named `<member>__anon_<n>`; the suffix is not part of the segment.

`tests/diff/common.zig` installs a matching `std.builtin.panic` override (same member names, one per Zig safety check), shared by every example's `tests/diff/<ex>/harness.zig`, so the Zig side reports which check tripped instead of aborting; `scripts/diff.sh` (its classifier `scripts/diff-report.py`) compares that name — via the same table (`scripts/panic-policy.tsv`) — against the `Zig.Error` constructor the Lean side actually threw. A `fail`/`fail` line only counts as a match when the kinds agree; a Zig kind with no table entry, or `unknown` (the child died without reporting one, e.g. a signal), is always a mismatch. A Lean `unspecified` or `illegal` is excluded only on an input pinned for it in `tests/diff/<ex>/unspecified.txt` (`<fn> <input_sha256> <count> <reason>` lines; the SHA-256 of the input line, newline included); on any other input it is a mismatch. The number of such cases per pinned input must equal its count, or lie in a range `<min>-<max>` for an input whose result depends on the timing of the compiled threads (`atomics`' `mpRelaxed`: the real run sees the flag on some inputs, and then the model has a data race). A native `SIGFPE` (a CPU fault during the call) matches a Lean `trap` (`scripts/panic-policy.tsv`).

## Inline asm

M21 (register operands, x86_64): one pure function per distinct *identity* (`Air2Lean/AsmIdentity.lean`): the architecture, the source template, each operand in order with its name, constraint, width and whether it is a region's pointer, the clobbers, the memory regions, and whether the instruction model defines the block. The names count: they decide which register each `%[name]` of the template is, so two blocks that differ only there compute different results. Two occurrences with equal identities share one function. Its name carries a 32-bit hash of the identity (not Lean's own `hash`); two identities with one hash stop the translation (`ASM_NAME_COLLISION`, [diagnostics.md](diagnostics.md)). Every operand is a register or a declared memory location, so the function is `BitVec` in, `BitVec` out (`Unit` for no output). An input may also carry a matching constraint (`0`) tying it to the sole output register — the standard idiom for a register-modify-in-place instruction (`bswap32`'s `bswap`).

**Defined blocks (A02, premise [ASM-07](premises.md#asm-07)).** When the template's statements are all instructions of the target's instruction model (`ZigLean/Isa/X86.lean`, `ZigLean/Isa/A64.lean`; `air2lean --print-asm-isa-table`) and, on x86_64, the reviewed allowlist entry is `semantics := .isa`, the translator decodes the template at this op's operand widths (`Air2Lean/AsmIsa.lean`, `Air2Lean/AsmIsaA64.lean`, `Air2Lean/AsmIsaBlock.lean`) into a `Zig.Isa.X86.Block` (`Zig.Isa.A64.Block`) with its declared inputs, outputs, early-clobber outputs and clobbers, and emits:

- `airIsa_<hash>_block`, the decoded block;
- `airIsa_<hash>_wf : airIsa_<hash>_block.check = none := by decide`, the kernel-checked footprint check (no read of undefined bits, no write outside the outputs and clobbers, no read of an input, and no access to a memory operand (its address is in a register), after a write to an output that may share that register, every output written at its width). `Block.check_placement` (`ZigLean/Isa/Placement.lean`, for every architecture's model) proves once for all blocks that a block which passes it has the same outputs and fault under every admissible operand placement, whatever the registers held besides the inputs;
- `def airIsa_<hash>`, the declared outputs after running the block from the inputs;
- `airIsa_<hash>_fault` when an instruction can fault (`div`'s #DE); the wrapper then guards the call with `Zig.Asm.isaFault`, the instructions' own condition, not the allowlist entry's.

A proof unfolds the definition (`@[zig_unfold]`); no instruction fact is a hypothesis. A template the model does not decode, or a block whose instructions do not match the declared operands at these widths (for example `incl` on a 64-bit memory operand), is rejected with the instruction and the location; an `isa` entry never falls back to an opaque. An entry whose `fault` disagrees with the model on whether the block can fault is rejected too.

**Syntax and semantics.** The model is in two layers of modules, and only the second one carries ASM-07 (`runtime_modules` of [assurance/premises.json](../assurance/premises.json)):

| Layer | Modules | Definitions |
|---|---|---|
| Syntax: no premise | `ZigLean/Isa/Syntax.lean`, `X86Syntax.lean`, `A64Syntax.lean` | operand sizes and locations (`Width`, `Loc`), `Reg`, `Reg.reserved`, `Src`, the operation and instruction types (`Op`, `Instr`, `StrOp`, …), the flag and condition codes (`Flags`, `Cond`, `Cond.invert`), aarch64 `Instr.encodable` |
| Semantics: ASM-07 | `ZigLean/Isa/Core.lean`, `X86.lean`, `X86String.lean`, `A64.lean`, `Placement.lean`, `X86Placement.lean`, the `*Vectors.lean` | `State`, `step`, `eval`, `fault`, `Cond.holds`; the footprint `reads`, `writes`, `mayFault` (`Op.srcWidths`, `Op.setsFlags`, `Op.readsFlags`), x86_64 `Instr.encodable` (it also excludes undefined results); `InstrSet` and its instances, `Block`, `Block.check`, `StrBlock` |

The decoder and the question whether the model covers a block (`Air2Lean/AsmIsaCore.lean`, `AsmIsa.lean`, `AsmIsaA64.lean`; `asmIsaEntry?`) need the syntax alone, the checked block (`Air2Lean/AsmIsaBlock.lean`) both. The memory analysis imports only the first group, so a certificate or a theorem about a function without inline asm does not rest on an instruction model; every theorem about a block does, because its value, fault and `_wf` theorem are defined over the instance of `InstrSet`. `ZigLean/Isa/X86Arith.lean` has the `BitVec` facts of the x86_64 simp set and no instruction, so it carries no premise either. `tests/roadmap/premises/test_premises.py` checks the imports.

```lean
def airIsa_4047002312_block : Zig.Isa.X86.Block where
  instrs := [.un .bswap .w32 (.vreg 0)]
  inputs := [(.vreg 0, .w32)]
  outputs := [(.vreg 0, .w32)]
  early := []
  clobbers := []

theorem airIsa_4047002312_wf : airIsa_4047002312_block.check = none := by decide

def airIsa_4047002312 (i0 : BitVec 32) : BitVec 32 :=
  (airIsa_4047002312_block.out [i0.setWidth 64] 0).setWidth 32

def bswap32 (p0 : BitVec 32) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let i1 ← pure (airIsa_4047002312 p0)
    pure (.ret i1)) : Zig.M bswap32Locals bswap32Exit).run' (default : bswap32Locals)
  match e with
  | .ret v => pure v
```

**Opaque blocks (premise [ASM-01](premises.md#asm-01)).** An allowlisted block the model does not cover (today none: `air2lean --print-asm-isa-table`) is an `opaque airAsm_<hash>` (`airAsmFx_<hash>` with an effect contract): a proof gets only what the caller states about it (ASM-02), no built-in axiom for what it computes.

**Vector operands.** In a defined block an operand of a 128-bit vector of 8-, 16-, 32- or 64-bit integers may be in a vector register (`x`, `{xmmN}` on x86_64; `w`, `{vN}` on aarch64). Its location carries the register file (`Loc.vec`), so an instruction of general registers rejects it, and a value of any other width in a vector class is rejected. The block's function takes and returns `BitVec 128`, lane 0 lowest; the translation converts the vector with `Zig.BitCast.ofLanes` and `toLanes`.

**More than one output.** Each output is a register output (`=r`, `={reg}`) of an integer, or in a defined block of a 128-bit vector (below). At most one is the expression's result (`-> T`); every other one is an lvalue output: the asm writes it to its operand, a pointer. The function then returns a tuple of all outputs, in output order. The translation binds the result output, and writes each lvalue output with the code of a `store` (a local's field, or `Zig.store` through a pointer). A matching input constraint (`"1"`) can name any output. `examples/asm/asm.zig`'s `divmod` (`xorl %edx, %edx; divl`: the quotient is the result, the remainder goes to the local `rem`; the block faults on a zero divisor):

```lean
    let a4 ← Zig.Asm.isaFault (airIsa_1427710073_fault p0 p1) (airIsa_1427710073 p0 p1)
    let i4 ← pure a4.1
    modify (fun s => { s with rem := a4.2 })
```

`Proofs/Asm/Proofs.lean` proves the wrappers from these definitions; the diff test runs them against the compiled inline asm (below).

### Effect contract: read-write and memory operands, aliases, clobbers (A01)

A01 extends the accepted constraints only where the effect is explicit (`Air2Lean/AsmContract.lean`, `ZigLean/Asm.lean`, premise [ASM-03](premises.md#asm-03)). Register-only ops keep their translation and name. An op with a read-write output, a memory output or a registry-approved `"memory"` clobber is named `airIsaFx_<hash>` when the instruction model covers it (`airAsmFx_<hash>` as an opaque otherwise):

| Constraint | Operand | Translation |
|---|---|---|
| `+r`, `+{reg}` | lvalue output | the old value is read before the call (a local's field, or `Zig.load` through a pointer), passed after the inputs, and the new value is stored after |
| `=m` | lvalue output | the opaque's output is stored to the pointee: the footprint is exactly `Enc.size` bytes at the pointer (a 1, 2, 4 or 8 byte integer) |
| `+m` | lvalue output | as `+r`, through the memory operand |

The function's type is the contract: it takes the register inputs and the old values of the read-write outputs and returns the outputs, so it cannot touch memory or the locals. Every memory effect is in the wrapper, in this order: `Zig.Asm.guard` (when two or more outputs are written through memory pointers), the read-write loads in output order, the call, the stores in output order (here the two-`+m` swap through `eax`, a defined block):

```lean
    Zig.Asm.guard [(p0, 4), (p1, 4)]
    let a2o0 ← Zig.load (BitVec 32) 4 p0
    let a2o1 ← Zig.load (BitVec 32) 4 p1
    let a2 := airIsaFx_465322390 a2o0 a2o1
    Zig.store (α := BitVec 32) 4 p0 a2.1
    Zig.store (α := BitVec 32) 4 p1 a2.2
```

- **Frame.** A wrapper writes only its declared locations: `Proofs/Asm/Effects.lean`'s `Zig.Asm.Frame` (every block keeps its shape, every byte outside the locations its value) composes over loads and stores, and inverts any successful run. `tests/roadmap/asm-effects` proves it for the generated `+m`, `=m` and two-`+m` wrappers.
- **Aliases.** Two written locations that overlap would make the result depend on the instructions' store order, which the pure function does not fix: `Zig.Asm.guard` throws `.unspecified` (the model picks no order). Two outputs with the same pointer value or the same local are rejected statically. A successful run therefore had disjoint operands (`swapm_disjoint`).
- **Clobbers.** `cc`, flags and named registers have no Lean-visible state and are accepted, but a clobber may not name the register of a pinned operand (`{eax}` with a `rax` clobber: the x86_64 sub-register families are one register), two outputs or two inputs may not pin one register, and an input may not pin the register of an early-clobber or read-write output. A matching input may tie only to a write-only register output.
- **`"memory"` clobber.** Rejected (the block may write any memory) unless the whole block is an entry of the reviewed `asmPureRegistry`. The only entry is the compiler barrier `asm volatile ("" ::: "memory")`: no instruction, so no effect in a model that runs accesses in program order.
- **Still rejected.** immediate inputs, `m` inputs off the allowlist, `rm`/`g` alternatives, `=&m`, `+&r`, a read-write or memory result (`-> T`), a memory operand of another width, an output through a `const` pointer.

Zig source names a variable as an output operand, so real `=m`/`+m` refs are local `alloc`s (a `Locals` field, or a stack block if the local escapes). The translator accepts any pointer ref the AIR names; `tests/roadmap/asm-effects` reaches the memory-pointer path with hand-written AIR. Zig 0.16.0's LLVM backend fails module verification for `+m` (`Elementtype attribute can only be applied for indirect constraints`); the self-hosted x86_64 backend compiles it.

Register-only support does not make arbitrary asm safe: ASM-03 is the premise that the instructions behave like the wrapper (read only the declared inputs and read-write locations, write every declared output and nothing else, including through an integer input that holds an address).

Every accepted asm op matches the reviewed allowlist `Air2Lean/AsmAllowlist.lean`: template,
constraints, clobbers and target (L13, A01). The block's function is a repeatable function of its inputs,
which is sound only for input-determined instructions. Any other asm, `volatile` or not, is
`ASM_VOLATILE_EFFECT`. This covers `rdtsc`, `rdrand`, port I/O, output-less asm and `memory`
clobbers. With `--device-contract`, a declared `asm volatile` is instead `Zig.vasm`, one event of
the device trace. See [volatile-effects.md](volatile-effects.md#inline-asm), which also explains
why non-volatile asm needs the list. `volatile` and `clobbers` do not change the translation of an
allowlisted op.

### Memory regions and environment reads (A01)

Two more effect forms are accepted, each only through a reviewed allowlist entry
(`Air2Lean/AsmAllowlist.lean`):

- **Environment reads** (`semantics := .envRead`, premise [ASM-05](premises.md#asm-05)):
  `rdtsc` combined into `rax` and `rdrand` (alone or with its `setc` flag); on aarch64 a block of
  `mrs` of reviewed system registers (`asmA64EnvRegs`, which also names the systems that let a program
  read each) and hints, whose entry is derived (`asmEnvEntry?`). No opaque is
  emitted: each output is `Zig.Asm.envWord w`, the next query of the oracle `Mem.arbitrary`
  cut to `w` bits, so two reads are two answers and never one repeatable value. A device
  contract that declares the same template keeps it a device event (`Zig.vasm`, L13).
- **Memory inputs.** An integer `m` input is its value: the compiler stores it to a private
  stack slot and passes that address (`codegen/llvm/FuncGen.zig` `airAssembly`), so the opaque
  takes the value like an `r` input.
- **Memory regions** (`regions`, premise [ASM-06](premises.md#asm-06)): `rep stosb` and
  `rep movsb` with a `"memory"` clobber. A region is a pointer operand and a byte length from an
  integer operand, read or written. Pointer operands are admitted only as region bases (a
  read-write register output or an input of a single, non-volatile pointer) and are not
  arguments of the block function. The wrapper reads each read region (`Zig.Asm.readRegion`, one
  checked access, none for length 0) and passes the bytes to the block function; the alias guard
  covers the read regions too (an overlapping copy depends on the regions' distance, so overlap
  is `.unspecified`); it writes each write region with the block function's bytes
  (`Zig.Asm.writeRegion`, exactly the declared length); a pointer output is its old value moved
  by the block function's signed offset (`Zig.Asm.movePtr`), so it keeps its provenance. The
  block function is defined (A02 phase 5, premise [ASM-07](premises.md#asm-07)): a `rep
  stos{b,w,l,q}` or `rep movs{b,w,l,q}` block is a `Zig.Isa.X86.StrBlock`
  (`ZigLean/Isa/X86String.lean`: the SDM loop in both directions of the direction flag, the
  generated instance at the entry flag, clear) whose regions the decoder requires to be exactly
  what the instruction accesses (`Air2Lean/AsmIsaBlock.lean` `asmIsaStrBlock`); the translator
  rejects any asm that leaves the direction flag set:

```lean
def airIsaFx_3078613810_block : Zig.Isa.X86.StrBlock where
  op := .movs
  w := .w8
  params := [1]
  outputs := [7, 6, 1]

theorem airIsaFx_3078613810_wf : airIsaFx_3078613810_block.check = true := by decide

def airIsaFx_3078613810 (i0 : BitVec 64) (r0 : Array Zig.Byte) : BitVec 64 × BitVec 64 × BitVec 64 × Array Zig.Byte :=
  ((airIsaFx_3078613810_block.out [i0.setWidth 64] 0).setWidth 64, …, airIsaFx_3078613810_block.written [i0.setWidth 64] r0)

    Zig.Asm.guard [(a9o0, (a9o2).toNat), (a9o1, (a9o2).toNat)]
    let a9r0 ← Zig.callM (Zig.Asm.readRegion a9o1 ((a9o2).toNat))
    let a9 := airIsaFx_3078613810 a9o2 a9r0
    Zig.callM (Zig.Asm.writeRegion a9o0 ((a9o2).toNat) a9.2.2.2)
    modify (fun s => { s with d := (Zig.Asm.movePtr a9o0 a9.1) })
```

`tests/roadmap/asm-effects/AsmEnv` (fresh 0.17.1 export of `asm_env.zig`; 0.16.0 and 0.15.2
translate identically, 0.14.1 exports no inline asm) proves `elapsed_counter` and
`elapsed_not_repeatable` (two `rdtsc`), `random_reads`, `loadm_eq`, `fill_bytes` and `copy_bytes`
(the exact bytes written, from the string model), `fill_frame`, `fill_zero` and
`copy_frame` (only the declared destination region changes; `copy_overlap`; `Frame.of_readRegion_run`,
`Frame.of_writeRegion_run` in `Proofs/Asm/Effects.lean`); `test_env_cli.py` rejects the forms
outside the entries.

### Differential-test implementation

`examples/asm/asm.zig`'s blocks are defined functions over the instruction model, so `tests/diff/Diff.lean` runs the generated wrappers (`Asm.bswap32`, `Asm.divmod`, …) as they are and compares them with the compiled inline asm on the native x86_64 CPU: the differential test checks the model's instruction semantics, fault included (a zero divisor is `trap` in the model and `SIGFPE` natively). No archive stands in for an instruction.

The wrappers themselves (operand order, result placement, lvalue-output stores) are covered by [tests/roadmap/asm-wrappers](../tests/roadmap/asm-wrappers/README.md). It runs the unchanged generated text, checks each wrapper against the Zig source semantics and cross-checks each `airIsa_<hash>` against a test-only interpretation of its template text (`Interp.lean`, which shares no code with the model or the decoder), with wrapper mutants and an audit that keeps the harness out of theorem dependencies.

Mutation (i) (`scripts/mutate.sh`) mutates the model: `bswap` in `ZigLean/Isa/X86.lean` returns its operand unchanged, which the differential test of `examples/asm/asm.zig` must detect.

## Differential test

The runner also emits [typed outcome accounting](outcome-accounting.md), separating source error returns, runtime errors, excluded cases and bounded searches while retaining legacy counters.

One example directory `examples/<ex>/` = one namespace `<Ex>` = one prefix `<ex>.`. `<ex>` must not be the name of a std namespace (`enums`, `heap`, `mem`, `math`, …): the dump filter `<ex>.` would also match those std functions (e.g. `enums.EnumArray(…).get`, which std's debug code uses on x86_64-linux). Per example:

| Path | What |
|---|---|
| `examples/<ex>/<ex>.zig` | The Zig source under test |
| `examples/<ex>/filter` | Optional: more name prefixes to translate, one per line (std code; [std-models.md](std-models.md)) |
| `examples/<ex>/closure` | Optional: roots, one per line; only the functions they reach are kept ([std-models.md](std-models.md#examplesexfilter)) |
| `tests/golden/<ex>/air/` | Golden AIR-JSON, checked by `scripts/check.sh`; per-version overrides in `tests/golden/<v>/<ex>/air/`, per-OS overrides in `tests/golden/<v>/<ex>/air-<os>/` (`uname -s` in lower case). The Linux files come from CI: the Mac cannot write them. A failed CI job uploads the AIR it dumped (artifact `air-<version>-<n>`, `AIR2LEAN_OUT_DIR`); copy the differing files to `air-linux/` |
| `Proofs/<Ex>/Gen.lean` | Committed translator output (`--namespace <Ex> --prefix <ex>.`), for Linux (the reference host). `tests/golden/<v>/<ex>/Gen.lean` replaces it for Zig `<v>`; `tests/golden/<v>/<ex>/Gen-<os>.lean` for Zig `<v>` on host OS `<os>` only (`scripts/check.sh` compares the translation with the first that exists, and builds another version's translation in a check tree, below) |
| `tests/diff/<ex>/inputs/<fn>.jsonl` | Generated inputs, one file per function (`tests/diff/gen_inputs.zig`) |
| `tests/diff/<ex>/harness.zig` | Per-function dispatch only: imports `<ex>` + `common`, forks, writes `tests/diff/out/zig/<ex>/<fn>.jsonl` |
| `tests/diff/out/lean/<ex>/<fn>.jsonl` | Lean-side output, written by `tests/diff/Diff.lean` (one exe, dispatches by example+function) |

`tests/diff/common.zig` holds everything shared across examples: the fork-per-input child, the panic override, `renderPayload` (the protocol below, generic over `@typeInfo(T)`, so one function serializes ints, `bool`, and nested `?T`/`E!T`), and the JSONL read/write loop. A harness only lists its example's functions.

`scripts/check.sh`, `scripts/diff.sh`, and `scripts/mutate.sh` loop over `AIR2LEAN_EXAMPLES` (default: every dir in `examples/`).

### Generated-module integrity

A generated module holds translator output only, so a theorem about it is a theorem about generated code. Never edit one by hand: put a hand-written definition or lemma in a separate module that imports it. `scripts/gen-integrity.py check` (CI, after the translator is built) retranslates every tracked generated module (a `Gen.lean`/`Gen-<os>.lean`, or any `.lean` file whose first line is an `-- air2lean-profile:` record) from its committed AIR with the arguments of its own check, and fails on any difference:

- an example's file, for each Zig version of `examples/<ex>/zig-versions` (else every version of `compatibility.json`) and Linux, plus each other OS with its own `air-<os>/` or `Gen-<os>.lean`: the overlays `tests/golden/<ex>/air`, `tests/golden/<v>/<ex>/air`, `tests/golden/<v>/<ex>/air-<os>`, composed as `scripts/check.sh` composes them, translated with `--namespace <Ex> --prefix <ex>.` and the example options for that OS, must equal the file that `check.sh` compares (above) after its first line. Goldens recorded by several versions/schemas carry no single profile record; `check.sh` validates that line against fresh AIR, and the gate requires it to be a valid record;
- a roadmap fixture or case study (`FIXTURES` in the script): byte-identical, or after the profile line where its committed AIR predates schema 12 or its own check compares only the body.

The comparison sees a change to a Canon rewrite (`Raw.rewrites`, `renumber`) only if some case's AIR has a function that the rewrite changes. So each translation also writes its Canon trace (`--canon-trace-json`: the translator's rewrite list and, per function, the rewrites that changed it, `Raw.canonicalizeTraced`), and an unselected `check` fails on a rewrite that changes no function of any case: a new rewrite needs a committed translation whose AIR it rewrites. This is necessary, not sufficient: a rewrite whose change the emitted Lean does not reflect still passes unseen. `sinkPastChecks` and `errTraces` change functions of no other committed translation, so `tests/roadmap/null-pointers/NullableNative/Gen.lean` and `tests/roadmap/error-tracing/ErrorTracing/Gen.lean` (their fixtures' 0.17.1 exports, which their checks compare) are retained for them.

A tracked generated module that no rule covers fails. `EXCEPTIONS` lists each reviewed exception with its reason: the hand-written stand-in `tests/roadmap/architecture-audit/claims/AuditClaims/Gen.lean`, which only its untrusted counterexample fixtures import. `scripts/gen-integrity.py attest [PATH ...]` requires each file to be a fresh translation of one of its own cases (verification never swaps another version's translation into a committed file); proof receipts (`tests/roadmap/proof-receipts/check.sh`) and `scripts/theorem-inventory.py record` refuse to run unless it passes.

### Case instances (Threadsync, Sync, Atomics)

Edit a shared instance once and run `python3 scripts/gen-integrity.py write-instances`.
Preflight runs `python3 scripts/gen-integrity.py instances` to check freshness. The
`instances` step of `scripts/regen.sh` updates the same blocks.

Edit the marked declarations in the public module. This includes the result, safety
and completion theorems for the counter, wait group and handoffs. The generator
renames complete identifiers using `INSTANCE_NAMES` (Threadsync) or `RENAMED_INSTANCES` (other
families) and checks each profile's imports. A `RENAMED_INSTANCES` module can copy the blocks of
several public modules (Sync's `MutexCases` takes the mutex contract from `IoMutex` and
`mutexCounter` from `Mutex`); their blocks then carry distinct `source NAME` keys. A module in `VERBATIM_INSTANCES` (Atomics'
`MessagePassing`, `Relaxed`, `Proofs`; Variants' `Proofs`) copies its public block unrenamed: every case's code has
the same names, and the case namespace opens its own translation.

The two Linux `tryLock` shapes in `MutexCases` and the older condition loop in
`CondCases` have their own equations. Edit the block marked
`-- BEGIN case instances source NAME` for those shapes. `CASE_SOURCES` records which
shapes the cases own. Blocks marked `-- BEGIN case instances from NAME` receive
the corresponding declarations. Build the affected modules to check the proofs
against each translation.

### Check trees

When the proof fixture package has finished a kernel replay, a check tree can copy its
Lake build logs under a shared lock. A busy workspace starts cold. The tree generates its
own replay sources, checks the lookup path and asks Lake to validate each receipt against
the local module and dependency traces. A changed dependency forces another kernel check.

Verification never writes a tracked file, so a receipt or release record binds exactly the committed tree, and CI fails if any step leaves `git status --porcelain` non-empty. The committed `Proofs/<Ex>/Gen.lean` and `tests/golden/<v>/<ex>/Gen*.lean` files are canonical *bodies*: the comparisons skip the first-line `-- air2lean-profile:` record, which is host-specific (the target triple names the kernel and libc versions) and is kept, with its receipt, in `.lake/check-reports/<v>/<ex>.Gen.lean` and `<ex>.json`.

`scripts/check.sh` builds the proofs in the checkout itself, with the committed `Proofs/<Ex>/Gen.lean`: every golden case is its own committed module (exactly retranslated by `gen-integrity.py case-check`, built with the case targets), and the version- and host-specific proofs are per-case theorems over it (`Proofs/<Ex>/*Cases.lean`, which the theorem inventory requires). `.lake/check-reports/<v>/build-tree` names the checkout; CI steps that build that version's proofs, tutorials and VC checks `cd` into it. The differential test runs on this version's translation: in the checkout when every selected `Proofs/<Ex>/Gen.lean` already holds the new translation's body (the reference Linux job), else (another Zig version's or host OS's translation, or a translator change outside CI) in `scripts/check-tree.py create .lake/check-tree/<v> --replace Proofs/<Ex>/Gen.lean=<new translation> ...`: a copy of the tracked files with the new translations in place, whose Lake build caches are cloned from the checkout's (Lake traces are content-based, so only the replaced modules and their dependents rebuild). `check.sh` builds the new translations there too, also with `AIR2LEAN_DIFF=0`. `.lake/check-reports/<v>/diff-tree` names the tree it used. To commit a new translation, copy it from `.lake/check-reports/<v>/<ex>.Gen.lean` (`check.sh` prints the command).

`scripts/diff.sh` compares a tree's translations only with native code of the Zig version they translate (`scripts/check-tree.py check-models <version of AIR2LEAN_ZIG> <examples>`, after the builds and before the Lean side runs): a module with a profile record must name that version, and a committed body must equal the translation `check.sh` compares for that version on this host (the `--host-goldens` file, else the checkout's `Proofs/<Ex>/Gen.lean`, the x86_64-linux Zig 0.16.0 translation). Otherwise it fails in phase `check_models` before any comparison. `scripts/mutate.sh` declares the module that it mutates on purpose (`AIR2LEAN_DIFF_MUTANT`, `check-models --mutant PATH=ORIGINAL`): the file before the mutation is then held to the same rule, and the module must differ from it. A run of `check.sh` with `AIR2LEAN_ZIG_VERSION=V` therefore needs `AIR2LEAN_ZIG` set to a stock Zig V (`docs/architecture-audit/soft-float-darwin.md`: a stock Zig 0.15.2 on `PATH` reported 266 false `f80`/`f128` mismatches against the Zig 0.17.1 model).

### Protocol

One JSONL line per input, `{"ok": v}` / `{"fail": "<kind>"}` / `{"diverge": true}` (`Zig.Result`'s `none` — non-termination), `v` per Zig type:

| Zig type | `v` |
|---|---|
| plain int | bare decimal, or quoted decimal for a wide (`u64`/`usize`) result |
| `bool` | `0` or `1` |
| `?T` | `null`, or `T`'s `v` |
| `E!T` | `{"err": "<Name>"}` (the bare error name, e.g. `@errorName` on the Zig side), or `T`'s `v` |
| enum | the tag value, a bare decimal |
| `union(enum)` | `{"<active field>": v}` (`null` for a field without payload) |
| struct | `{"<field>": v, …}` in field order |

A `?T`/`E!T` result nests: e.g. `?(E!T)` renders as `null`, `{"err":"Name"}`, or `T`'s `v`, all three at the same JSON depth as a plain `?T`.

A function that uses memory reads `{"bufs": [[<byte>, …], …], "args": [...]}`: the harness makes one 16-byte aligned buffer per list, and `tests/diff/Diff.lean` one block per buffer, after the globals of `mem0` (block `g + i` = buffer `i`). A buffer block has the kind `.stack`: the allocator did not make it, so a free of it throws `.illegal`. A pointer argument is `{"buf": i, "off": o}`, or `null` for a `?*T`; a slice argument also has `"len": n`. A pointer or slice result into the buffers is written the same way; a result into a global or an allocated block is `{"bytes": "<hex>"}`, the bytes of the value or of the items. The result line also has the buffers after the call: `{"ok": v, "bufs": ["<hex>", …]}`, two lowercase hex digits per byte. The Lean side writes a byte per bit, from its defined bits `d` and their values `x` (`Zig.Byte.defBits`): a hex digit where all four bits of the digit are defined, `?` where none is, so an `undef` byte is `??` (for example a padding byte of a stored struct) and a `part 4 x` byte is `?` and its low digit; a byte with a partly defined digit (a `bool` or `u1`…`u7` byte, `part 1 1` = `(01:01)`, or a packed-field `mask`) is `(<d>:<x>)`. `scripts/diff-report.py` matches a Zig byte `z` iff `z & d = x`: every defined bit is compared, no undefined one (BM-3, docs/architecture-audit/2026-11-25-build-modes-0171.md). An error-code or model-handle byte has no defined bits (`??`); a pointer byte is `pp` and matches no Zig byte.

A function that takes a `std.mem.Allocator` gets `TestAllocator`: natively the compiled one, in the model its translation as the environment of the open translation ([allocation-policy.md](allocation-policy.md#native-differential)). Its first argument in `args` is the allocation that fails: `null` or its number, or a policy object with a failure list, a request cap, a failure oracle and a live-byte budget. The result line ends with the number of live allocations after the call, `,"live": n`, and `scripts/diff.sh` compares it. A free that `TestAllocator` does not accept is its own panic, the kind `doubleFree` (the Lean side: `.panic`). A result that is an address is compared with an address of its own side (`lists.allocatorWord`).

## Error unions

A Zig error (`error.Name`) is a return value, not a panic — a distinct type from `Zig.Error` above. `error.Name` becomes the string literal `"Name"`; an `E!T` constant becomes `.ok v` or `.error "Name"`.

`try v` (sugar for "return the error if `v` holds one, otherwise use its payload") becomes a `match` on `v`: the error arm runs the AIR `try`'s error body (itself ending in an exit, e.g. `ret`), and the ok arm binds the payload under a fresh name and continues with the rest of the instruction sequence:

```lean
match {v} with
| .error _ => (do ...)   -- the `try`'s error body; ends in an exit
| .ok v16 => (do ...)    -- the rest of the sequence, payload bound as `v16`
```

`catch` does not use `try`: it lowers to `is_err`/`is_non_err` plus a `cond_br`, so it becomes a plain `if`/`else` on `Zig.isNonErr`/`Zig.isErr`, unwrapping with `Zig.unwrapPayload`/`Zig.unwrapErr` (`ZigLean/Basic.lean`) in each arm.


## The `bool` encoding

The loads, stores and struct fields of a `bool` take the dialect's dictionary
(`Dialect.intPadding`): the registered `Zig.Enc Bool` for Zig 0.17.1 (`store i8`),
`Zig.boolEncLoose` for 0.16.0 and older (`store i1`, bit 0 defined). A statement about `bool`
memory (a representation predicate over a `[]bool`, a stored sentinel) has to name the same
dictionary. The opt-in `--name-bool-enc` declares it, first in the namespace:

```lean
/-- How this translation stores a `bool`. -/
abbrev boolEnc : Zig.Enc Bool := inferInstance  -- 0.16.0 and older: Zig.boolEncLoose
```

One proof text over `boolEnc` (`@arr Bool boolEnc p flags`) then holds over every version's
translation. A name that does not match the code proves nothing false: the walk of the code
fails. The flag changes no other declaration, and a source function named `boolEnc` is renamed
by the allocator. `tests/roadmap/map-adt` and `tests/roadmap/interfaces` (`kinds`) use it. A
client that is generic over the code of several programs takes the encoding as a parameter
instead (`Zig.BoolEnc`, `ZigLean/Sep/Mem/Typed.lean`; `Proofs/Sync/Gate`, `Proofs/Shared/Handoff`).

## Stable proof interface (opt-in)

`--proof-api` adds stable, named unfolding and step lemmas for every emitted function:
pure, memory (`Zig.MemM`), concurrent, error-returning and recursive ones, with or
without loops. Their ordinary definitions emit exactly as without the flag (the flag
only adds declarations and, for a loop over memory, `import ZigLean.Mem.Lemmas`: the module of
its rule is proof-only, so `import ZigLean` does not reach it), and default generation is unchanged.

Each full source name (after generic-instance renumbering, `Air2Lean/Air/Anon.lean`)
receives an injective UTF-8 byte encoding `B = air2lean_api_<byte>_<byte>...`. For
each function the module then declares:

| Name | Declaration |
| --- | --- |
| `B_model` | `abbrev` of the emitted function |
| `B_unfold` | `B_model p0 … = (<the emitted body>)` |
| `B_loop<k>_body` | `abbrev` of loop `k`'s extracted body (`<fn>.loop<id>`) |
| `B_loop<k>_again` | `abbrev` of loop `k`'s repeat test (`<fn>.again<id>`) |
| `B_loop<k>_body_unfold` | `B_loop<k>_body caps… = (<the emitted loop body>)` |
| `B_loop<k>_step` | `Zig.loop (B_loop<k>_body caps…) B_loop<k>_again = (B_loop<k>_body caps… >>= fun e => if B_loop<k>_again e then Zig.loop … else pure e)` |
| `B_loop<k>_spec` | the loop specification rule of the function's monad with this loop's body and repeat test fixed (below) |

`k` is the loop's position among the function's loops in pre-order (an outer loop before
the loops nested in it), never an AIR instruction ID. Every equality states the actual
emitted text and is kernel checked: by `rfl`, or, in a recursive (`partial_fixpoint`)
group, by the definition's own `eq_def`; the step lemma is `Zig.loop.eq_1`. No axiom or
replacement semantics is introduced. The step lemma is the one-iteration rule that
`Zig.loop_spec`/`Zig.loop_spec_mm`/`Zig.loop_dispatch_spec` (`ZigLean/Loop.lean`,
`ZigLean/Mem/Lemmas.lean`) iterate; apply them to `B_loop<k>_body caps…` and
`B_loop<k>_again`. All names are reserved before ordinary declaration allocation, so a
colliding source function is renamed by the allocator rather than the interface.

`B_loop<k>_spec` is the library rule itself, instantiated at the loop and proved by applying
it: `Zig.loop_spec` for a pure function (`Zig.M`), `Zig.loop_spec_mm` for one that uses
memory (`Zig.MM`) and `Zig.Conc.Proto.WP.loop` for a concurrent one (`Zig.CM Tgt`). The
client supplies the invariant, the decreasing measure and the post-condition, and proves
one iteration of `B_loop<k>_body caps…` (`step`); the lemma then gives the whole loop
(`∃ r, (Zig.loop …).run s = pure r ∧ post r`, or the weakest-precondition form for a
concurrent loop). The rule is not restated or weakened: its hypotheses and conclusion are
the library theorem's, so a library change that alters the rule changes (or breaks) the
generated statement, and a semantic change to the function changes the body in `step`.

Each function's names are listed in a generated comment record,
`-- air2lean-proof-lemmas: {"format":"air2lean-proof-lemmas-v1","source":…,"definition":…,"model":…,"unfold":…,"loops":[{"body":…,"again":…,"body_unfold":…,"step":…,"spec":…}]}`
(`loops` only when the function has loops), and in the source-map sidecar's `proof_api`
field (`docs/stable-generation.md`). `scripts/normalize-generated.py report` indexes them
under `proof_lemmas` and rejects names that differ from the encoding or loop order.

Stability. Canonical AIR renumbers instruction IDs (`Air2Lean/Air/Canon.lean`), so
exporter renumbering, shifted debug lines and an added unrelated generic instance leave
the lemma names and statements textually identical. A semantic change to a function keeps
its lemma names but changes its statements, so a client proof that depended on the old
body fails to check; callers' statements mention the callee only by name, and their
invalidation is reported by the semantic fingerprints. Write clients against these names
(`rw [Ns.B_unfold]`, `rw [Ns.B_loop0_step]`) rather than against `<fn>.loop<id>`, exit
constructors or local names: the unfolded expression remains implementation detail.

### Scalar facts

Named, checked, straight-line scalar functions additionally carry the original
normalized-IR index. This slice covers integer arguments/constants,
checked/wrapping/saturating add/subtract/multiply, bit and/or/xor, not/negation, integer
casts, truncation/bitcasts and return. Their `air2lean-proof-api-v1` record (`model`,
`unfold`, normalized facts and a source map) precedes the lemma record.

The existing `scripts/normalize-generated.py report Gen.lean AIR_DIR report.json`
indexes these records under `proof_api.interfaces`. `semantic_sha256` hashes
canonical JSON of normalized scalar IR facts plus checked profile/float assumptions.
It records structured operation/mode, typed constants, structural scalar types and
layouts, parameter order and canonical instruction references. It hashes neither
emitted stdout nor pretty-print whitespace. Raw AIR and generated artifact hashes
remain separate. Source-line/debug maps also remain separate; exporter line numbers
are retained as supplied and are not claimed to be absolute source-file locations.

The report checks record outer fields, identity names and format versions, and
rejects duplicate source identities and interface name collisions. It hashes the
translator-emitted nested facts without validating their meaning; imported reports
are not semantic certificates. Semantics, checked mode, scalar layouts or profile changes affect
the fingerprint. Harmless instruction renumbering and unrelated instantiations do
not. This fingerprint is a change detector for this bounded normalized model, not
a semantic-equivalence, compiler-correspondence or shipping-binary certificate.
A changed fingerprint requires reviewing and rebuilding affected client proofs.

Portable report tests do not invoke a translator or compiler:

```sh
python3 -B tests/roadmap/proof-api/test_report.py
```

ROOT validation uses the built translator and retains its actual generated output
and a downstream arithmetic proof candidate, then kernel checks that candidate:

```sh
python3 tests/roadmap/proof-api/test_cli.py .lake/build/bin/air2lean \
  --retain /tmp/Generated.lean
lake env lean /tmp/Generated.client.lean
lake env lean /tmp/Generated.renumbered.client.lean
lake env lean /tmp/Generated.unrelated.client.lean
# This identical client contract must fail after add is changed to subtract:
if lake env lean /tmp/Generated.changed.client.lean; then exit 1; fi
```

The CLI driver checks renumbered AIR and an unrelated generic instance, then a
semantic mutation.

The lemma driver runs on committed golden AIR (memory, loops, recursion, errors,
concurrency). It checks that the default output is the committed golden, that removing the
lemma blocks gives the default output back, that renumbering and an unrelated generic
instance keep every lemma name and statement, and that a semantic change alters exactly
that function's statements. It retains each module with downstream clients that use only
generated lemma names (unfold a function, step its loop, unfold a recursive function),
then each must kernel check, including the renumbered and unrelated variants:

```sh
python3 tests/roadmap/proof-api/test_lemmas.py .lake/build/bin/air2lean --retain /tmp/lemmas
for f in /tmp/lemmas/*.lean; do lake env lean "$f"; done
# The same client after `sum`'s `<` becomes `>` must fail:
if lake env lean /tmp/lemmas/changed/Basic.lean; then exit 1; fi
``` Neither this driver nor synthetic report tests are qualification
evidence until the actual translator and kernel checks have completed.

For every emitted function, including calls, memory and recursion,
`--source-map-json` writes source maps and call-graph semantic fingerprints to a
sidecar. Generated Lean is unchanged. See `docs/stable-generation.md`.

`--split-modules <Module>` writes the same declarations as one module per call group,
plus an umbrella module and invalidation keys. See `docs/modular-output.md`.
