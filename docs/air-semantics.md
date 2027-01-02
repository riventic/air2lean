# Formal AIR semantics and translation certificates (V01, V02)

Status: research. This page has two parts: the design of the semantics and of the
preservation proofs, which stays the plan until V01 and V02 close, and the state of the
implementation. Roadmap rows V01 (formal AIR semantics) and V02 (normalization and emission
preservation) remain open; [§Next fragments](#next-fragments) orders what is missing.

## Why

Today the translator (`Air2Lean/Air/Canon.lean`, `Normalize.lean`, `Check.lean`, `Emit.lean`,
about 10,000 lines) is trusted: a theorem about `Proofs/<Ex>/Gen.lean` is a theorem about the
Zig program only if the translator emitted the right Lean. The plan replaces that trust with a
small definition and kernel-checked evidence:

```
Zig ─ exporter ─▶ AIR JSON ─ parse ─▶ RawFunc ─ Canon ─▶ RawFunc ─ Normalize ─▶ Func ─ Check/Emit ─▶ Gen.lean
                                                                                │                    │
                                                                    Sem (V01) ──┘   certificate (V02)┘
```

* **V01** defines what a decoded AIR function means: `Air2Lean.Sem`, one interpreter over the
  translator's own `Func` and ZigLean's memory model.
* **V02** proves, per translated function, that the generated definition equals that meaning.
  For a certified function, `Check.lean` and `Emit.lean` (and later `Canon.lean`) leave the
  trusted base; the meaning itself is premise [SEM-06](premises.md#sem-06).

## Design

### The semantics (V01)

`Air2Lean/Sem.lean` is a **definitional interpreter** (a function, not a relation) over the
decoded AIR:

| Piece | Definition |
|---|---|
| Values | `Value.int (signed) (w) (BitVec w)`, `.bool`, `.void`, `.ptr (Zig.Ptr)`, `.slice (Zig.Slice)`, `.cell id pt path` (the address of a register local whose `alloc` has the pointer type `pt`, or of its part `path`), `.undef` (a field of a register local that no store wrote; no instruction has this value), `.refNew`/`.ref t v` (the address of a read-only copy before and after its store, [§Locals](#locals)); `.optNone`/`.optSome v` (an optional; of a plain pointer or slice too, `ptrOpt`: the generated code's `Option Zig.Ptr`/`Option Zig.Slice`, in memory ZigLean's dictionaries of those, null the address 0), `.errOk v`/`.errErr name` (an error union), `.errName name` (an error); `.aggNil`/`.aggCons head tail` (a struct, a tuple or an array: its fields or items in order, `Value.ofList`; an array with a sentinel holds the sentinel as its last item; a `packed` struct only with a `Zig.Packed` dictionary, row *Packed structs*); `.bytes bs` (an `extern` or `packed` union: its bytes, row *Extern and packed unions*) |
| Aggregates | Constants (`constAgg`), `struct_field_val` (`Value.field`), `array_elem_val` (`Value.item`: an index past the items is illegal behaviour, as `Zig.vindex`), `aggregate_init`; an argument is checked against the field and item types (`valOkIn`) |
| Values in memory | An aggregate, an optional or a slice is loaded and stored through a memory dictionary `encOf f t : Zig.Enc Value` built from ZigLean's own dictionaries the way `Emit.lean` builds a named type's instance: a scalar through its instance (an integer with padding bits and a `bool`, alone or as a part, by the dialect's rule, `Dialect.intPadding`), a struct as `Zig.Enc.fields`/`Zig.Enc.decodeAt` over the exporter's size and field offsets, an array as `Zig.Enc.vectorWith`, an optional as `Zig.Enc.optionWith`, an error, an optional error and an error union as in row *Errors in memory*, a `std.Thread`, a `std.Io` and an `Io.Group` without tasks as the bytes of a model handle that no other type reads (`Zig.threadEnc` at the target's pointer width; `std.Io` and `Io.Group` only at 64-bit pointers). So padding, undefined bytes and every access check are ZigLean's, and no layout is restated. One definition serves every target: it takes the profile's pointer width, byte order, alignment caps, `f80` words and padding rule ([§Values in memory at every target](#values-in-memory-at-every-target)) |
| Equality of errors and optionals | `==` and `!=` of errors compare the names, whatever the two sets, and of optionals `null` or the payload: an integer, an enum's tag, a `bool`, `void`, an error, or an optional of these (`plainEq`, `plainEqTy`). An optional with a pointer goes through its address; one with a float, a packed value or a C pointer is outside |
| Errors in memory | An error is its code at the profile's error width (`Dialect.errorSetBits`, `--error-limit`), which the model keeps by name: ZigLean's width-parameterized dictionaries over the declared names (`Zig.errorEncW`, `Zig.optionalErrorEncW`, `Zig.errorUnionEncW`; `Zig.Enc.errorUnionWithW` for `anyerror` and an inferred set), the ones the generated code uses. An optional error `?E` is the code alone, 0 for `null`: it has no flag byte (`optErr?`). An error union is its code and its payload at `Zig.errUnionOffsetsW`. A code outside the declared set and any other bytes are `.unspecified`. `is_err_ptr`/`is_non_err_ptr`, the unwraps through a pointer, `errunion_payload_ptr_set` and `try_ptr` read or write only the code and form the payload's address (`Zig.errIsErrAtW` and its companions, §Error unions in memory of `Sem.lean`), so an undefined payload is no error. No dictionary (stuck, with a reason): `anyerror` or an empty set outside an error union, a layout that is not the export's, an error width without storage, and at an error width with padding bits under Zig 0.17's LLVM backend a `?E` and an error union whose payload has no bits (`errIntRepr`, `Check.lean`'s `checkErrIntStorage`) |
| Result through the return pointer | `ret_load` returns the value at its pointer operand (`retLoadVal`): a `load` of the pointee of the operand's type (`retLoadTy?`; no instruction type names it), from a register local's cell or from memory, before the frame ends. A backend returns a pointee without bits without a load (`fn f() struct {} { return .{}; }` exports `ret_ptr`, `ret_load` and no store), so an undefined local or an unreadable pointer is no error there: the result is the type's one value (`retUnit?`, `unitVal?`: `void`, a zero-bit integer or enum, and arrays, vectors, structs and tuples of these), and every value of the type is that one (`unitVal?_unique`). A pointee without a size in the export, a `packed` struct or a union without bits, and a type without a value are stuck |
| Enums | An enum value is its tag: a `Value.int` of the enum's tag type (`enumTag?`), as its bytes in memory and `@intFromEnum` are; the environment's type tells the two apart. An argument of an exhaustive enum must be a named tag (`valOk`). `==`, `!=` and `switch_br` compare tags; `is_named_enum_value` tests the name (`Value.named`). `@enumFromInt` (`intcast` to an enum) takes the source's value, a `bitcast` to an enum its bits read with the tag's signedness, and both check the result (`enumCast`, `Zig.enumOf`): a named tag of an exhaustive enum, a value that fits the tag type of a non-exhaustive one; otherwise Sema's `invalidEnumValue` panic for a checked cast (`intcast_safe`, `bit_cast_safe`) and illegal behaviour for an unchecked one. The generated code of Zig ≤0.16 translates a `bitcast` between an enum and an integer of the other signedness as a value cast (`FCtx.enumIntCast`), which is `.illegal` where the bits read differently: a conservative over-approximation of the model, not of `Sem` (no corpus function has such a cast). In memory an enum has its tag's dictionary (`enumEnc`, through `intEnc`); the bytes of a tag without a name are illegal behaviour for an exhaustive enum, as the generated `Zig.Enc` instance decodes them. `@tagName`: row *Names* |
| Names | `@tagName` and `@errorName` give a slice of the name's block (`nameSlice`): the name's length, its bytes, and a 0 after them. Each name has one read-only block after the globals' (`withGlobals`). Which names there are and their order are one table of the program (`assignNameBlocks`, `Air2Lean/Program.lean`) that the emitter's `mem0` uses too, as for globals: the field names of each enum with a `@tagName`, then the errors of `errorNames`; the bytes are the interpreter's own. `Func.nameBlocks` gives the interpreter the blocks; without it (a function that never went through `withGlobals`) a name has no meaning. `tagNameOf` finds the field with the tag; a tag without a name (a non-exhaustive enum) is illegal behaviour, which safe code checks before (`is_named_enum_value`). `errorNameOf` finds the error's name; an error that no error set of the program names (it comes from outside the program) has an unknown name: `.unspecified`. Only at a 64-bit target (`nameTy`: `Zig.Slice` is the 64-bit slice) |
| Slices with a sentinel | `[:s]T` is a plain slice; its length does not count the sentinel, but the item at the length is one (`checkSliceIndex`, `Zig.checkSentinelIndex`). A `bitcast` to `[]T` is the same slice (`optCast`) |
| Casts of errors | A `bitcast` between error sets keeps the error; one that the result's set lacks is illegal behaviour (`errCast`, `Zig.errorIn`). One from an error union into one with every error of it keeps the value ([Casts of bytes](#casts-of-bytes-and-coercions-in-memory)); one to another error union has no meaning. `@intFromError`, `@errorFromInt` and its check `cmp_lte_errors_len` use the compilation's numbering, which the exporter writes (`Func.errorTable`: code `i + 1` is error `i`; `Zig.intFromErrorIn`, `Zig.errorFromIntIn`), at the compilation's error width; without the numbering they have no meaning |
| Packed structs | A `packed struct` value is its fields in order, as the generated structure is. Its bits are ZigLean's `Zig.Packed` class at a dictionary over `Value`s (`packedOf`, built as `Emit.lean` builds the struct's instance): an integer is its bits, `bool` one bit, an enum with an integer tag its tag (the bits of an unnamed tag of an exhaustive enum are not `valid`), a nested packed struct its fields' bits, field 0 lowest (`Zig.Packed.get`, `Zig.Packed.validAt`), a float its IEEE bits (none of a NaN's determined), a packed union its bits (row *Extern and packed unions*), `void` none, a vector or an array its items' bits, item 0 lowest. A dictionary records whether every bit of every value is determined (`PackedDict.det`); where not, `@bitCast` and `==` of an undetermined bit are `.unspecified`, and a store leaves it undefined (`Zig.Packed.encodeOf`). Every operation goes through ZigLean's functions of that class: a constant is `Zig.Packed.ofBits` of its backing integer (`packedConst`); `@bitCast` to and from a packable type of the same bit size is `Zig.Packed.toBits?` then `Zig.Packed.ofBits?` (bits that are no value, an unnamed enum tag, are illegal behaviour: `packedBitCast`), and so is Zig 0.17's `@bitCast` of an array, a vector or `void`, which is defined on these logical bits (`logicalCast`; an enum result goes through `enumCast`); `==`/`!=` is `Zig.Packed.eq?`; in memory the struct is its backing integer's bytes (`packedEnc`, `Zig.Enc` of `BitVec`, decoded with `ofBits?`, at the target's byte order and alignment cap, its padding first where the target has it so (`packedStore`); a backing integer with padding bits has none where the dialect's padding rule is unknown, as such an integer has none, and elsewhere its padding bits are undefined, conservative where the backend stores it extended). An argument is checked against the dictionary (`PackedDict.ok`) at any nesting. A *bit-pointer* `*align(a:o:h) T` (`bitPtr?`: a single pointer, not `volatile` or `allowzero`, an export that says it is no vector lane pointer) is its host's address, and its type names a *place* (`place?`: a pointee whose bits end inside the host, which Sema does not check for a written type such as `*align(1:6:1) u3`): a `load` is `Zig.loadBitsOf`, a `store` `Zig.storeBitsOf` and `undefined` `Zig.storeUndefBitsOf` at the target's byte order through the pointee's dictionary, or `Zig.loadBitsExt` and its stores where the host is accessed as its padded ABI integer (`bitRule`, `Air2Lean/SemPlace.lean`); `struct_field_ptr` into a packed struct (`packedFieldOffset?`, the compiler's `packedStructFieldPtrInfo`) gives the host's address for a bit-pointer result whose type has the field's bit offset and a host that holds it, and the field's byte for a plain result when the field starts at a byte boundary and fills its ABI size; any other result type is stuck. A struct with a pointer field (Zig 0.14.1 and 0.15.2), or with a packed union whose padding comes first in memory, has no dictionary here (stuck). Atomics and futex words take only determined bits (`atomicOk`). A pointer to a whole byte of a packed struct at a big-endian target stays stuck (`packedFieldOffset?`; the translator rejects it) |
| Tagged unions | A `union(enum)`, and a bare `union` of a build with safety (its hidden safety tag, `safety_tag`), is the pair of its tag and its active field's payload, `Value.ofList [tag, payload]`: the tag is a `Value.int` of the tag enum's integer type, the tag enum's value of the field's name (`unionTagOf?`; a non-exhaustive tag enum has no value here), a `void` payload `.void`. `get_union_tag` is the tag, `union_init` and a union constant the pair, `struct_field_val` the active field's payload, another field illegal behaviour (`unionField`, the generated accessor's `.illegal`; with safety Sema checks the tag first). An argument is a named tag and a payload of the field it selects (`valOkIn`, `unionPayloadTy`). In memory the union is its tag and its payload at the compiler's offsets (`unionOffsets?`, `Type.unionLayout`: the more aligned of the tag and the largest field first, the tag when equal), each through its own dictionary, the rest undefined (`unionEnc`, the generated `Zig.Enc`): a decode reads the tag (an unnamed tag is illegal behaviour, the tag's dictionary), then that field's payload. 0.16.0 stores no tag for a union with one inhabited field: where the export gives a tagged union the size of its only inhabited field, no byte is left for a tag, so its bytes are that field's and its tag is the field's (`soleUnion?`; the tag's `set_union_tag` writes nothing). Any other layout that is not this rule's has no dictionary (stuck). A `noreturn` field is never active: it takes no part in the layout, and a decode of its tag is illegal behaviour (`inhabitedFields`). `set_union_tag` stores the tag at its offset and keeps the payload's bytes, as the generated code does for a union in memory (a register local never holds a union whose tag is set: `set_union_tag` takes its address, `regUse`); a `struct_field_ptr` points to the payload. Where the generated code keeps a local union as a Lean value, a retag makes the payload undefined (MM-13) where these bytes stay: the two differ only on a read of the new field before a write, which no corpus function does. A pointer to an `extern` or `packed` union is a pointer, every field pointer of an `extern` union, and of a `packed` one (at a big-endian target only where every field is as wide as the union), is its address; a field of a packed union behind a bit-pointer has the union's bit-pointer (`unionFieldOffset?`), and old AIR's vestigial `set_union_tag` of one does nothing (`untaggedUnion`) |
| Extern and packed unions | An `extern` or `packed` union is its bytes, `Value.bytes bs`, as the generated `structure U where bytes : Vector Zig.Byte n` is; an argument is as many bytes as its size (`valOkIn`). Every operation is ZigLean's function of the generated code (§Extern and packed unions of `Sem.lean`). `extern`: `union_init` and a union constant are `Zig.Raw.init` at the field's memory dictionary (`itemEnc?`; the bytes after the field undefined), `struct_field_val` is `Zig.Raw.get`, a decode of the first bytes: an undefined byte or a pointer's byte read as an integer is `.unspecified`, never a value made up. A field type with a slice has no dictionary (`sliceFree`; Zig admits no slice in an `extern` union). `packed`: every field is the low bits of the backing integer at the target's byte order, `Zig.PackedU.initOf` and `Zig.PackedU.getOf` through the field's `Zig.Packed` dictionary (`packable?`) at the union's bit width (`packedUnionBits?`, the widest field); the union is also a packed value (`packedUnion?`: bits `Zig.PackedU.bitsAt`, undefined ones `Zig.PackedU.maskAt`), so `@bitCast`, `==` and a constant of its backing integer go through its bits as a packed struct's do. In memory the union is its bytes as they are at every target (`rawEnc`): a store writes them, a field write through a field pointer changes only the field's bytes and keeps the others (a pointer's too), and a load reads them back without exposing a pointer's address (`SemArms` `union.extern.ptr.write.keeps`, `union.extern.ptr.write.hi`) |
| Values with undefined parts | The translator decides which instructions, parameters and results are carried as bytes (`Func.raw`, `Air2Lean/UndefFlow.lean`); `Sem.carryProgram` (`Air2Lean/SemCarry.lean`) writes that decision into the AIR, which conformance and the census run. A carried value has the type `carriedId f T`, "a `T` carried as bytes", and is the bytes themselves, as the generated `Zig.Bytes T` is: any bytes, of any number. A read of a part (`carriedPart`) gives bytes to an instruction of a carried type and otherwise decodes them, so an undefined byte is `.unspecified`, as is an undefined flag, code or tag; `carriedMade` keeps `undefined` operands as undefined bytes; a NaN constant has its exact bits where the emitter writes them (`nanConstParts`: the value itself, an array item, a field of a struct or tuple) and undefined ones elsewhere; a load copies part by part (`loadCarried`, as `Zig.loadCopy`), a store writes the bytes. An argument that no function reads (`Zig.undefArg`) is one too. A load that nothing uses decodes nothing (`Zig.loadDiscardBytes`). An `undefined` single- or many-item pointer in an operand is an arbitrary pointer instead: `Sem.undefPtrProgram` (`Air2Lean/SemUndefPtr.lean`, before `carryProgram`) puts one cast of `undefined` to the pointer type (`undefCast`, `Zig.undefPtr`) before the instruction for each such pointer, in operand order, and makes the constant around it of its parts; a stored or carried constant keeps undefined bytes and reads no word. No layout is restated: each rule goes through the type's memory dictionary with its parts held as bytes (`shell?`). The functions that share a call through a pointer take and return the same, bytes if one of them does. Certificates: [§Values with undefined parts](#values-with-undefined-parts). Outside: a carried value of a type with a slice in it (`sliceFree`), and a constant of a `packed` struct, a vector or a slice with an undefined part as an operand that is no place in memory |
| Pointers and addresses | `@intFromPtr`, `@ptrFromInt`, `@ptrCast` and `@alignCast` between plain pointers are `bitcast`s, each the composition of ZigLean primitives that the generated code makes for it (the `bitcast` arm of `Emit.lean`), not a second definition: a pointer's address is `Zig.ptrAddr`, the address assignment of the memory (a block's `addr` plus the offset; `.illegal` for a block that does not exist), as a `u64` on a 64-bit target (`addrOf`; `Zig.ptrAddrOf` on a 32-bit one, `.unspecified` past its address space); `@ptrFromInt` of a `usize` is `Zig.checkAddr` (address zero and a misaligned address are illegal behaviour that only Sema's checks catch) and then `Zig.ptrFromAddr`, the pointer into the block that covers the address, or one without provenance (ALC-08; every access through it is `.illegal`) (`ptrOfAddr`); a cast to a stricter alignment checks the address (`Zig.checkAlign`, `alignTo`). A `bitcast` of the integer constant 0 to a pointer that is not nullable is Sema's placeholder of a comptime-known local (`Raw.dropDeadAllocPlaceholders`), never `@ptrFromInt`, whose comptime result is a pointer constant: an `undefined` pointer (`Sem.placeholder`); of another integer constant it is stuck. A pointer to a lane of a vector (`Layout.isLanePtr`), formed by an item pointer or by 0.17.1's cast, is the vector's address, and the type names the lane (`Sem.lanePtrAt`: another lane than the type's is stuck, a runtime index past the lanes is `.illegal`); an access through it is one to the lane's place (row *Vectors*). A pointer loaded from the bytes of an integer is `.illegal`, also at a valid address (decision R1, the default `Enc Ptr` that `loadAs` uses, as the generated code does; a conservative over-approximation: `SemArms` `addr.int.bytes.as.ptr`). A cast of an instruction to a pointer optional (`*T → ?*U`, `?*T → ?*U`, `[]T → ?[]U`) is the operand, wrapped when it is no optional (`optCast`; the model's cast is the operand and Lean's `Option` coercion); one to a stricter alignment checks the address of a pointer that is not `null` first (`nullCast`, and `sliceCast` for slices and optional slices). A cast of a `?*T` to a plain pointer is `Zig.optPtrUnwrap` (`null` is illegal behaviour), to `usize` its address, 0 for `null` (`Zig.optPtrAddr`, `Zig.optPtrAddrOf` on a 32-bit target), and `@ptrFromInt` to a `?*T` is `Zig.checkAddr` then `Zig.optPtrFromAddr` (`optPtrOfAddr`). `is_null_ptr`/`is_non_null_ptr` load a pointer optional whole or read the flag byte after another payload (`Zig.optIsSome`), `optional_payload_ptr` is the optional's pointer and `optional_payload_ptr_set` also sets the flag (`Zig.optSetSome`), none for a pointer optional or an optional error set (§Optionals in memory of `Sem.lean`). `?noreturn` in memory has no bytes, not even a flag, and is always `null` (`optNeverEnc`), and `E!noreturn` is its error's code (`payloadOrNever`): `Zig.Enc (Option Empty)` and `Zig.Enc Empty`. A cast and `@intFromPtr` use the address only, so they take a pointer to a function, to a lane or to bits, and a `volatile` pointer (`castOperand`; an access through a `volatile` one is an event of the program's device, §*The environment of a program*). A cast to a pointer to a function, plain or optional, checks the alignment of the target's functions (`fnAlign?`), as the generated code does; where a profile does not state it, the cast is stuck. One rule gives the alignment for the operand and the result of every pointer cast (`castAlignOf`). C and `allowzero` pointers: next row |
| C and `allowzero` pointers | A pointer with address zero as a value (`Func.nullPtr`: `[*c]T`, `*allowzero T`, `[*]allowzero T`; `Func.nullSlice`: `[]allowzero T`; docs/null-pointers.md) is the same `Value.ptr` or `Value.slice`, and `Zig.Ptr.null` its address zero (the constant `ptrNull`). Every arm for a plain pointer takes it (`Func.ptrTy`, `Func.sliceTy`), and an access through address zero is `.illegal` by ZigLean's rules. `is_null`, `is_non_null` and `optional_payload` test its address (`Zig.ptrIsNull`, `Zig.ptrRequireNonNull`). A cast with such a pointer on one side is `nullCast`: from a pointer or `?*T` `null` becomes address zero (`Zig.ptrOfOptional`), to `?*T` address zero becomes `null` (`Zig.ptrToOptional`), to a plain pointer it is illegal behaviour; a stricter alignment is checked first. `@ptrFromInt` admits address zero (`nullPtrOfAddr`). An operation that keeps the address (`array_to_slice`, `optional_payload_ptr`: `sameAddr`) or projects (`projectTo`) to a type without address zero is illegal behaviour at address zero, whatever the offset. The item offset of a C pointer is signed (`itemPtr`). In memory address zero is as many zero bytes as the target's pointers have (`nullPtrEnc`, `nullSliceEnc`). An optional of such a pointer is a payload and a flag (`plainOpt`). `==` and `!=` of optional pointers compare addresses, `null` equal only to `null` (`Zig.optPtrEqAddr`). Outside, as in the translator: `volatile` and bit-packed ones, and casts of `?[*c]T` and `[]allowzero T` |
| Integer bit operations | `<<`, `>>`, `<<|`, `@shlExact` and `@shrExact` are ZigLean's functions with the count check (`shiftFn`: a count at or past the width is illegal behaviour, `Zig.shiftCountOk`, but for `<<|`, which saturates; Sema's safety check is an instruction of its own), so a count that cannot reach the width checks nothing (`shlChk_log2`, `shlChk_const`), as in the generated code. `@clz`, `@ctz`, `@popCount` (`countFn`), `@byteSwap` of whole bytes and `@bitReverse` (`permuteFn`) and `@abs` (`Zig.absInt` at the operand's signedness) take the width from the operand's type. `@addWithOverflow`, `@subWithOverflow`, `@mulWithOverflow` and `@shlWithOverflow` give the pair of the wrapped result and the `u1` flag (`overflowOf`), of two vectors on vectors; a result type that is no such pair is stuck (`overflowTy?`). All of them are lane-wise on vectors of integers. A certificate takes them on scalars, `<<` and `>>` only at a count that cannot reach the width (whether the generated code checks another count depends on its path, `FCtx.shiftCountGuarded`), and the cast of a `bool` to and from one bit (`tests/roadmap/air-semantics/test_lean.py` `BIT_FUNCTIONS`) |
| Vectors | A `@Vector(n, T)` of integer, float or `bool` lanes is the aggregate of its `n` lanes, lane 0 first; its AIR type tells it from an array. A lane-wise operation (`laneOf?`: arithmetic in each mode, division, `@min`/`@max`, bit and boolean operations, shifts, bit counts and permutations, comparisons, `not`, integer casts, `trunc`) is the scalar arm on each lane at the lane type, lane 0 first, so the first lane that fails gives the error, as the generated `Vec.mapM`/`Vec.map2M` (`evalLanes`); each operand must be a vector of the result's length. `splat` (to a vector, or to an array and its exported sentinel), `select`, `@reduce` (integer `.Add`/`.Mul` wrap, `.Min`/`.Max` by signedness; `bool` lanes `.And`/`.Or`/`.Xor` only; float lanes `.Add`, `.Mul`, `.Min` and `.Max`, each step the scalar arm's from lane 0 on, after the check of every `f80` lane on aarch64), `@shuffle` (`shuffle`, `shuffle_one`, `shuffle_two`) and `array_to_vector` with the Zig ≤0.16 array↔vector `bitcast` (`laneCast`) have arms of their own; `array_elem_val` reads a lane. In memory (`vecEncOf`) the lanes are bit-packed (`Zig.Vec.packedEnc`: LLVM's `packedLanes`, or lanes whose bits fill their size), at their ABI stride on the self-hosted x86_64 backend (`Zig.Vec.stridedEnc`, `Zig.x86VecAlign`), and `bool` lanes bit-packed (`Zig.Vec.x86BoolEnc` there, ZigLean's `Zig.Enc (Zig.Vec Bool n)` elsewhere, as `Emit.lean` and `Check.lean`'s `modelLayout`); a dictionary whose size or alignment is not the export's is none (stuck). An item pointer or item read into a vector exists only for lanes with a byte of their own (`byteLanes`): stuck after the bounds check otherwise. A pointer to a comptime-known lane (`&v[i]`, `*align(a:0:n:i) T`) is the vector's address, and its type names the lane as its place (`place?`): `Zig.loadLaneOf`/`Zig.storeLaneOf` on the bits that `normalize` computes for the target's byte order, or the lane's own cell at its stride, at the alignment that the vector's leaves there. `vector_store_elem` (`v[k] = x` at a runtime index, up to Zig 0.15) checks the index and is the store to that lane's place (`laneAt?`): `Zig.storeLaneAt`, `Zig.storeLaneAtOf` or `Zig.storeCellAt` of the generated code (`storeLaneAt_place`, `storeLaneAtOf_place`, `storeCellAt_place`). A lane is an integer, a float or a `bool` (`vecLane`, a positive list checked by every vector arm, the value check and `kindReason`), the lanes that the translator accepts. Outside, with reasons: vectors of float lanes in memory, vectors of any other lane kind (pointers; the translator rejects them too), an access through a pointer to a runtime lane, an `undefined` shuffle lane, a `@splat` to an array whose sentinel the export does not give |
| Globals | The memory at program start (`Air2Lean/SemGlobals.lean`: `withGlobals`, and `Start.mem σ ext` over `Zig.Mem.ofGlobals σ`) has one block per global, and a pointer constant of a plain pointer type is the pointer to byte `off` of its global's block (`operand`, through `Global.block`, which only `withGlobals` sets). It is the same pointer in another constant: a slice constant is one and its length, and an optional, an error union, an aggregate or a union has it as a part (`ptrInit`, `sliceInit`, `constAgg`). Which globals have a block (every named one, shared by name and first; an unnamed constant that a value, place or access operand reaches), their order and their alignment are the program's block table `assignGlobalBlocks` (`Air2Lean/Program.lean`), the one the emitter's `mem0` is built on: AIR bookkeeping, shared. The rest is the interpreter's own: a block's bytes are its initial value part by part (`constBytes`), each part through the dictionary of its type that loads and stores use too (`itemEnc?`), put together by the dictionary of the type around it. An `undefined` part is undefined bytes, or undefined bits in a packed type, at any depth. A NaN has its exact bits as the value itself, an array item or a field of a struct or tuple, and undetermined ones elsewhere, as in the generated code. A `store` of a constant with an `undefined` part or such a NaN writes the same bytes (`storeConst`); a local that takes one with an `undefined` part is a stack block (`regUse`). A `@memset` writes the exact bits of a NaN constant that is the item itself (`nanItem?`). A function is one undefined byte, so its address is `⟨some b, 0⟩` (`Program.funcOfBlock?` is the way back). Two unnamed constants share a block when they are one value of one Zig type with bytes (`Func.constKey?`, the emitter's rule too); two blocks claim nothing of their addresses (SEM-07). A `var` is `.global`, every other global `.constGlobal` (a store is illegal behaviour). An unnamed constant is placed after the unnamed constants it points into (`Func.constOrder`); a cycle of such pointers has no memory at program start (`Check` rejects it too). The value of an `extern` global is the environment's (`ExtInit`, EXT-06), and there is no start memory for an environment that does not give each a value of its type. The block of a `threadlocal` global is the main thread's instance; `runtime_nav_ptr` gives the running thread's (`Zig.tlsPtr`), no constant points into one, and each spawned thread makes its own (`Sem.dispatch`, `threadStorage`). A global whose initial value has no bytes here (a part whose type has no dictionary) keeps its place, but its address has no value, nor has the address of a global that points into it (`globalReason`); the rest of the program is not affected. `tests/roadmap/global-init/Interp.lean` compares the blocks with the generated `mem0`, and the roots with the generated functions. The blocks after the globals are the names (row *Names*). A view (§Pure-function slices) runs a function whose global blocks are `const` (`GlobalsRo`) |
| Calls through a pointer | A call of a pointer value (a parameter, a load, a field of a vtable, a constant) is a direct call of the function whose address the pointer is (`callPtr`; `Program.fnAt`, `Air2Lean/SemIndirect.lean`): byte 0 of the block of a function of the program, of the pointer's function type. Any other address (another signature, another offset, data, no block, a function that the export cut at the `std.Io` interface) is illegal behaviour, as the last arm of the generated chain (`FCtx.lowerCall`). Under a function type that a model registry opens, any other address is one of the environment's functions (EXT-05): the call is `Sem.openCall`, which the parameter `Sem.Environment` answers from the pointer and the arguments; an answer that is no value of the result type is stuck. The function can be a registry model (`Sem.modelCall`, as in a direct call); its result type is that of its first direct call, or else of the exported signature of its function type (`Program.callRet?`). Refused, with a reason (`Program.fnTypeReason`): a model without either (the export has no result type for the calling convention `auto`), one beside a function that carries a value as bytes, and one in a program of the translated `std.Io`. A pointer that an extern call converted to another function type calls the function of its address (`Program.fnRows`, whose rows for a type include those of `AbiCall.via`), through the next row's conversions |
| C-ABI conversions | A call of a function defined with other C pointer types than the declaration, or than the type of the called pointer, converts each differing argument before the call and the result after it (`callFn`, by the caller's row `Func.abiCall?`): the address stays, and a null pointer into a type without null, an address below the type's alignment and a many-pointer without the type's sentinel are illegal behaviour, also if the callee never reads the value (`Zig.abiPtr`, `Zig.abiPtrOpt`, the runtime's definitions, `docs/c-frontend.md` §C-ABI conversion). The certificate evaluates each row as a fact (`Certificate.abiFacts`, `Air2Lean/CertAbi.lean`) |
| SSA environment | `Env : InstId → Option (TyId × Value)`: each value with its AIR type, so a memory access takes its alignment and pointee from the pointer operand's type, as AIR does |
| Straight-line ops | `evalPure : Func → Env → Inst → Result Value` (arithmetic, comparisons, casts) and `evalMem : … → MemM Value` (loads, stores, field pointers, pointer casts and comparisons). Arithmetic takes signedness and width from the instruction's type (`intBin`), an integer or enum comparison from its first operand's static type (`cmpTy?`: the integer type, or the enum's tag type), never from a value |
| Control flow | `execBody`/`execInst`/`execSwitch`/`execLoop : … → Zig.MM Frame Exit`, well-founded recursion over the nested bodies; `Exit` is `br target value`, `repeat target` or `ret value`; `loop` is `execLoop`, `Zig.loop` of the body |
| Switches | `execSwitch` runs the first case that the selector selects (`caseHit`), else the `else` body, as the generated case chain does. A selector is an integer or an enum (its tag), a `bool`, an error (its name), a packed struct or union (its bits, `Zig.Packed.eq?`: an undetermined one is `.unspecified`) or a pointer (its address, `Zig.ptrEqAddr`, as `==`); only an integer has ranges. A labeled switch (`loop_switch_br`) is `execDispatch`, `Zig.loop` of its case chain: the frame holds the selector under the instruction's id, `switch_dispatch` writes the next one there and exits with `repeat` of that switch, also from a switch or loop inside it. Each round pays the step of a loop iteration |
| Memory | ZigLean's `Zig.Mem` (`Zig.MemM`); the state of a body is its `Frame`, the cells of its register locals; its stack blocks are allocated at entry and freed at `ret` ([§Locals](#locals)). An integer is loaded and stored through `Sem.intEnc`, the dictionary the generated code uses at the function's dialect: one with padding bits (`u7`, `u24`) is stored extended where the backend does so (`Zig.intEncExt`, `Dialect.intPadding`), with unspecified padding where it does not, and is stuck where the backend's rule is unknown ([architecture-audit/padded-int-interpreter.md](architecture-audit/padded-int-interpreter.md)) |
| Function | `execFunc p call f args`: arguments checked against the parameter types at any nesting (`argsOk`), with the complete original program's execution policy |
| Program | `Program` contains the original functions and validated model inputs; `run p` is the least fixpoint (`partial_fixpoint`) of `execFunc` over its actual lookup |
| Registry models | A call of a name that the model registry has and the program has no body for (`Program.isModel`) runs the oracle `Models.ext` (`modelCall`), which a certificate gives from the generated `air2lean_model_<i>`: the interpreter has no model of its own. It is in `Zig.MemM`, the type of every generated model, pure or with effects on the memory or the operating system's state; `runConc` stops before the call (`ConcM.shared`), as `Zig.callSharedC` does. Any other name without a body, a model without an answer and an answer that has not the type of the call are stuck |
| Inline assembly | A block of the reviewed allowlist (`evalAsm`, `Air2Lean/SemAsm.lean`) runs the wrapper that the generated code has, by the same definitions of `ZigLean/Asm.lean` in the same order: the old values of the read-write outputs, the aliasing guard, the read regions, the block, the written regions, the outputs in their order. An output into a register local, or a part of one, is a write of the frame's cell after the block (`Sem.asmStep`); two outputs into places of one local that overlap are stuck, since their order is not the block's contract. What the block computes is the parameter `Program.asm`; `AsmRun.isa` (`Air2Lean/SemAsmIsa.lean`) answers it with the translator's own decoded block (`asmIsaBlock`, `checkAsmIsaBackend`), the definition of the generated `airIsa_<hash>` (premise ASM-07), so a block that the decoder refuses is stuck, as is an integer operand of more than 64 bits. It is a parameter because every certificate reads the interpreter and must not rest on the instruction models; a certificate's program has no answer yet, and its functions with a block get no certificate. An environment read is a query of `Mem.arbitrary` per output (ASM-05). A spin hint is a scheduling point of the thread model (`Zig.yieldC`, the definition of the generated `Zig.spinLoopHintC`: `SemArms.spinHint_generated`), so it is stuck in a sequential body, as every sync op is. Stuck, with a reason: a block that a device contract declares (its meaning is its trace), an `opaque` entry (the allowlist has none) |
| Bottom | `stuck` (`Option.none`): non-termination and every out-of-fragment or ill-typed step |

Why a function: a decoded AIR function is deterministic given the memory, and ZigLean already
places every nondeterministic choice in `Zig.Mem` (block placement `Mem.place`, SEM-07) or in
the scheduler (`ZigLean/Conc`). The generated code runs over the same `Zig.MemM`, so the
semantics and the code share one memory model and their primitive operations (`Zig.add`,
`Zig.load`, `Zig.ptrProject`, …); the semantics fixes the meaning of the *program structure*
(SSA dataflow, operand typing, signedness, control flow, frames, calls) over them. A
concurrent function runs in `Zig.ConcM`, by the same interpreter
([§Concurrent functions](#concurrent-functions)).

Fail closed: an operation, type or shape outside the fragment is `stuck`, never a guess. An
emission certificate cannot identify that result with a defined generated computation.
A canonicalization equality alone can hold when both sides are stuck; it does not establish
native behavior outside the interpreter's fragment.

### Canonical program and step costs

The existing memory/concurrency analysis and original call-group analysis are shared in
`Program`. Their input is the complete checked translation program and its validated model
bindings, before certificate selection or extracted loop helpers. Emission, interpretation
and certificate construction consume that same value. A certificate cannot supply a separate
policy bit, effects list or call graph. The finite analysis is kernel reducible, so its
classification in a generated certificate is checked rather than admitted.

Every memory/concurrent loop-body invocation starts with `Zig.tick`, including an iteration
that exits immediately. Each original recursive memory/concurrent member also ticks at
function entry, even when it takes its base branch. An extracted loop helper is not another
original recursive member. Pure functions and their slice views remain unticked. A tick
advances the actual memory counter; exact certificates retain this field. Each original
recursive member in `Zig.MemM` (memory, not concurrent) also charges its frame to the running
thread's stack budget after the entry tick (`Zig.enterFrame`, a `.stackOverflow` past the budget)
and releases it after its stack blocks (`Zig.leaveFrame`); a panic leaves it charged. The
emitter and `Sem.execFunc` read this from the same `Program.framed` (the `frame` field of
`Program.tickPolicy`), so a certificate states it with the other policy bits (`frame_<fn>`).
The charge ties a model overflow to the recursion depth; it is no bound on the native frame
(premise STK-01). Ticks alone establish no cost bound: a bound additionally requires a proof with the relevant
resources. These rules implement the maintainer's A/1a decision recorded on
[PR #510](https://github.com/riventic/air2lean/pull/510#issuecomment-6284852746).

### Emission preservation (V02): a certificate per function

Two ways to prove emission correct: a **verified emitter** (prove `Emit.lean` once, for a fixed
fragment) or **translation validation** (check each translation). `Emit.lean` is a 4,000-line
string generator with many strategies per construct; proving it would mean re-implementing it
in a provable form. Translation validation keeps the emitter as it is and makes it untrusted:
`--air-certificate` writes, beside `Gen.lean`, a Lean file that the kernel checks.

The file first quotes every original function and validated model input with constructor
terms (`Reify`), including bodies outside the proof fragment. The complete `program` owns
lookup and derived classification. For each selected function `f`, `air_f` names that original
function; native round-trip checks compare the complete program to the decoded golden AIR.
A term that occurs more than once in the functions outside their bodies (a type, a layout, the target, the error
table) is a definition of the certificate, `shared_<k>`, that the functions name (`Reify.quote`,
`Air2Lean/ReifyShared.lean`): by unfolding, `source_<i>` is still the whole constructor term. Whole type tables are
seldom equal, as a type names its parts by their places in the table of its function.
One theorem `policies` states the step-policy table `program.tickPolicies` (every function's
loop and entry ticks, the call groups and classifications computed once); each function's
`tick_f` reads its entry (`Program.tickPolicy_of_tickPolicies`), and `policy_f`/`entry_f`/`frame_f` are
projections of that. The emitter reads the same table.

The kernel evaluates no analysis on the whole program. Its work on a string literal grows with the square of
the length, arrays are lists to it, and it keeps what it has computed until the end of a declaration. So the proof
(`Eval.tickPolicies_of`, `Air2Lean/PolicyTable.lean`) is split:

* `policies_codes` gives each name a number, and `policies_targets_i` the targets of each type of an indirect call.
* `policies_row_i` states what the analyses read of function `i` (its flags, callees, tasks and call edges, by
  number). This is the only part that reads function bodies, a declaration for each.
* `policies_table` evaluates the closures and the call groups on these rows. Sets of names are the bits of a number,
  which the kernel computes with directly.

`Air2Lean.PolicyCert.write` writes these theorems for any quoted program. The exported program (`rawPolicies`) takes
the rows of the functions that no rewrite changed from `policies`, and the table too if all rows are equal.

Other facts about the whole program are stated once and read by place, not found by name again:

* A function's lookup and step policy are its place in the program (`Eval.lookup_of_place`, `Program.tickPolicy_of_tickPolicies`).
* The oracles `gen` and `genC` are lists of the generated definitions (`Sem.answer`, `Air2Lean/CertAnswers.lean`). The
  equation `gen_at_i` of a name is its place in the list, and the certificate adds it to `air_sem`.
* `plain_i` states for 32 callees at once that they are no panic handler and have no thread or OS model
  (`Air2Lean/CertCallees.lean`). The symbols of these models are numbers that the library computes (`Eval.modelCodes`).
* `fnTable_i` is the table of a function type, for all calls through a pointer (`Air2Lean/CertIndirect.lean`).

A requested certificate that cannot be built at all (the compiler metadata of a recursive
group, an inconsistent proof clique) fails the
whole translation closed with one `--air-certificate: cannot build the AIR certificate, nothing
written: …` diagnostic, before any write: neither the Lean output nor any sidecar appears. A function outside
the certificate fragment is not such a failure; the certificate lists it with its reason.
The file then contains:

* `f_step`: `(execFunc program call air_f [args]).run m` equals the generated definition's result:
  `(fun v => (enc v, m)) <$> Gen.f args` for a function in `Zig.Result`, or
  `(fun r => (enc r.1, r.2)) <$> (Gen.f args).run m` for a function in `Zig.MemM` (same memory
  before and after). With certified callees, the generated program (`gen`) answers the calls.
* `f_fix`, `gen_fixpoint`, `run_le_gen`: the generated program satisfies every certified
  function's equation. `runOn program table` restricts lookup to the certified names while
  retaining the complete original program's policy; its semantics is below the generated
  oracle. The table contains names, not substituted bodies or another analysis input.
* `f_run` (no certified calls) or `f_sound` + `f_complete` + `f_eq` (calls, recursion):
  **equality** of that selected-domain least fixpoint and the generated definition. The
  unrestricted `run program` remains the meaning of the complete source program.
* A function in `Zig.MemM` that calls certified functions is not in `table`: its `f_run` is the equality
  with `run program` itself ([§Callers with memory](#callers-with-memory)).

**What a stuck run hides.** A stuck run is below every other run, so an inequality (`run_le_gen`,
`runConc_le_gen`, `f_sound`) holds of an interpreter without an answer; an equality (`f_run`,
`f_complete` with `f_eq`) does not. A registry model's answer comes from the certificate itself, so two
conditions apply to it:

* A certificate cannot forget the oracle. `Models` has no default instance, and `Models.empty`, which the
  generator writes, needs a proof that the program has no registry (`models_not_forgotten` in
  `tests/roadmap/air-semantics/SemArms.lean`).
* A certificate of a program with a registry must prove, for each model that a certified function
  reaches, the equation `modelCall program name args = enc <$> air2lean_model_<i> …`. An oracle that is stuck
  or decodes its arguments wrongly satisfies the inequalities, but not this equation. The generator writes it
  (`air2lean_model_<i>_call`, [§Model registries](#model-registries)).

The proofs are generic: one `simp only` with the `air_sem` simp set (`Air2Lean/SemAttr.lean`)
after one unfolding of the generated definition, and fixpoint induction over a generated
`partial_fixpoint` clique for completeness. Nothing in a certificate is chosen per function
by hand: the generator emits the same proof script for every function in the fragment, and a
function the script cannot normalize fails `lake build`, it is not silently skipped.

For an executable partial-fixpoint clique, certificate construction automatically compiles
the current renderer's exact module bytes in a private module root. The existing
`tools/Assurance` reader returns Lean's actual `EqnInfo.declNames`, fixed-parameter
permutations and induction theorem binders through Lean's existing `run_meta`. Compiler
metadata orders the proof; it grants no premise or assurance admission. The kernel still
checks the certificate. Membership must match the same renderer's executable declarations,
including loop helpers and actual call lowering. Original `Program` SCCs remain the sole
native cost/effect policy. Source, toolchain, lookup and fresh artifact identities are bound
before and after the query; an ambient or stale Gen is never substituted. If there is no
executable recursive clique, construction needs no compiler query.

This keeps a fresh one-shot `--air-certificate` invocation usable inside the air2lean Lean
workspace, including split-module outputs. The exact module plan is reused for publication.
Certificate, timing, source-map, manifest and generated module destinations must be distinct
portable names (case-insensitive, like the split-module name allocator). Existing aliases
are resolved before writes; dangling aliases and hard-linked regular output files refuse
with a diagnostic, rather than allowing a later sidecar write to alter a prepared module.

Per instruction family, the emission strategy and its proof obligation:

| Family | AIR | Emission (`Emit.lean`) | Certificate | Status |
|---|---|---|---|---|
| Integer arithmetic and safety | `add`/`sub`/`mul` (checked, wrapping, saturating), division, `rem`/`mod`, `min`/`max`, bitwise, `not`, comparisons, `bool_and`/`bool_or`, `intcast`, `trunc`; panic-handler calls | `let i ← Zig.<op> s a b` / `pure (…)`; `throw .<error>` | normalization: both sides reduce to the same ZigLean primitive | **done** |
| Blocks and branches | `block`/`br`, `cond_br`, `switch_br` on an integer, `ret`, `unreach`, `trap` | `match ← … with \| .br<n> …`, `if`, `if`-chain | normalization (the exits are literal constructors) | **done** |
| Memory through pointers | `load`/`store` of integers, `bool`, pointers; `struct_field_ptr` of a non-`packed` struct, a tuple or an opaque std handle (`Func.fieldOffset?`); pointer `bitcast`; pointer `==`/`!=`/order | `Zig.load`/`Zig.store`, `Zig.ptrProject p (·.add off)` (`pure p` at offset 0), `Zig.ptrEqAddr` | normalization over the same `Zig.MemM` (equal memory) | **done** (plain single/many pointers, bit-pointers and lane pointers; not `allowzero`, `volatile`) |
| Pointer arithmetic and slices | `ptr_add`/`ptr_sub`, `ptr_elem_ptr`/`slice_elem_ptr`, `ptr_elem_val`, `slice_elem_val`, `slice_len`, `slice_ptr`; slice parameters | `Zig.ptrProject p (·.elem size i)` (`·.elemSub`), `Zig.load … (p.elem size i)`, `Zig.checkIndex` then the item load; `Zig.Slice` | normalization; an item projection by zero bytes is `pure p` (`ptrProject_elem_zero`) | **done** for functions in `Zig.MemM` (plain slices, with or without a sentinel: not `volatile`, not `allowzero`); slicing (`slice`, `array_to_slice`), `@memset`/`@memcpy`/`@memmove`, `@fieldParentPtr` and slice field pointers in `Sem` (§Bulk memory, slicing and parent pointers of `Air2Lean/Sem.lean`; the certificates still exclude slicing, whose bounds the translator checks from the operand's definition, and `for`-length checks); `slice_elem_ptr`, and items of an array or vector pointer, check their index against the item count on both sides (`Zig.checkIndex`; `Sem.checkCount`, which a constant in-range index normalizes away, as the translator omits it) |
| Pure-function slices | a `[]const T` parameter of a function without memory | an `Array` that the caller read (`Zig.readSlice`); `Zig.index`, `Zig.len` | a view ([§Pure-function slices](#pure-function-slices)): `_view` by normalization, `_step` up to read entries | **done** for integer and `bool` items, a function that reads memory only through its slices and passes only its own slice parameters to the functions it calls (`_call`, `_run` or `_sound`), and a caller in `Zig.MemM` (`_callee`, `_run` or `_sound`; [§Callers with memory](#callers-with-memory)) |
| Optionals and error unions | `is_null`/`is_non_null`, `optional_payload`, `wrap_optional`, `is_err`/`is_non_err`, `unwrap_errunion_payload`/`_err`, `wrap_errunion_payload`/`_err`, `try`; their constants | `Option α`, `Except Zig.ErrName α`; `Zig.optPayload`, `Zig.isErr`, `Zig.unwrapPayload`, `Zig.unwrapErr`; `try` a `match` | normalization: the generated value encoded (`Value.ofOpt`, `Value.ofExcept`) and one lemma per operation (`optGet_ofOpt`, …) | **done** as values (parameters, struct and union fields, registers, returns, calls) for a payload of each value kind here; an optional loaded and stored whole; not an error union with a declared set as a parameter or in a store; through a pointer: [§Parts behind a pointer](#parts-behind-a-pointer) |
| Enums and names | enum parameters, results, constants and register locals; `==`, `!=`, `switch_br`, `@intFromEnum`, `@enumFromInt`; `is_named_enum_value`, `tag_name`, `error_name` | the generated inductive type (a structure for a non-exhaustive enum) with `toBits`, `ofInt?`, `isNamed`, `tagName`; `errorNameOf` | per enum, lemmas that relate a value to its tag (`<E>.ofBits_bits`, `<E>.inv`, `<E>.named`, `<E>.beq`, `<E>.tags`, `<E>.tagName`), and per function `enumCast` as the generated `ofInt?`; a `switch` is split into the generated code's cases; `errorName` for the error names; then normalization. The generic parts are in `Air2Lean/SemNames.lean` (`valOk_enum`, `beq_bits`, `enumCast_tree`, `enumCast_open`, `tagNameIn_tree`, `errorNameIn_idxOf`) | **done** for an integer tag; a certificate's program has the name blocks (`Sem.withNames`), not the global blocks |
| Error sets | error parameters and results; `bitcast` between error sets, `@intFromError`, `@errorFromInt`, `cmp_lte_errors_len` | `Zig.ErrName`; `Zig.errorIn`, `Zig.intFromErrorIn`, `Zig.errorFromIntIn` on `errorTable` | normalization. The Lean type `Zig.ErrName` has every name, so a parameter of a declared set adds a hypothesis `e<i>` to `f_step`, `f_run` and `f_complete`: the argument is one of the set's errors (`valOk_err_contains`). `f_fix` and `f_sound` need none | **done**; with a parameter of a declared set, a function that has a loop or a slice parameter is excluded, and one that makes certified calls has no `_complete`; a cast of an error union and a comparison of errors are excluded |
| Direct calls | `call` of a function in the program | `Zig.call`/`Zig.callM`/`Zig.callR`; a recursion clique is `mutual … partial_fixpoint` | fixpoint: `gen_fixpoint`; completeness by `fixpoint_induct` | **done**; a recursive memory clique charges its frame in both (`Program.framed`: `Zig.enterFrame`/`Zig.leaveFrame`, STK-01) |
| Loops | `loop`/`repeat` | a separate `f.loop<n>` definition under `Zig.loop` with an `f.again<n>` predicate | loop commutation ([§Loops](#loops)) | **done** (`loop_comm` in `Zig.MemM`, `loop_comm_pure` in `Zig.M`) |
| Labelled switches | `loop_switch_br`/`switch_dispatch` on an integer, an enum, a `bool`, an error or the tag of a union | the same `f.loop<n>` and `f.again<n>`, the selector in the `Locals` field `dispatchValue<n>`, an exit `.dispatch<n> v` per dispatch | loop commutation up to the writes of the exits ([§Labelled switches](#labelled-switches)) | **done**, also nested, in loops and around loops; not with a tagged union that a loop reads or a local holds |
| Escaping locals | `alloc` whose address is taken | `Zig.allocStack` at function entry, `Zig.free` at return, the pointer in a `Locals` field | both sides allocate at entry ([§Locals](#locals)) | **done** (in a function with a loop: allocated before it) |
| Register locals | `alloc` whose address is never taken | a field of the function's `Locals` structure | normalization: the semantics keeps the local in a frame cell too ([§Locals](#locals)) | **done** (at the top level, set right after the `alloc`, allocated before every loop) |
| Floats | `f16`…`f128` values and constants; `add`/`sub`/`mul`, `div_float`, `min`/`max`, `mul_add`, `neg`, `abs`, `sqrt`, `floor`/`ceil`/`trunc_float`/`round`, comparisons, `fptrunc`/`fpext`, `float_from_int`, `int_from_float(_safe)`, `@bitCast` to and from an integer of the width; loads and stores | `Zig.Float.*`, at either `--float-semantics` | normalization: `Sem.Value.float` holds the generated `Zig.Float fmt`, and the certificate evaluates the tests on the dialect that the generator evaluated ([§Floats](#floats)) | **done** as values, and in memory as the integers; float `div_trunc`/`div_floor`/`div_ceil`/`div_exact`/`rem`/`mod` stay outside |
| Words of the oracle | `ret_addr`; `sin` … `log10` of a float or of each lane of a vector | `Zig.returnAddress`, `Zig.returnAddressOf`; `Zig.Float.libmCall` | none: both sides are the same call, whose next word of `Mem.arbitrary` moves the oracle | **done** |
| Flagged floats | the operations of `@setFloatMode(.optimized)` after `FastMath.lower`: `FastBin`, `FastUn`, scalar and per lane | `Zig.Float.fast…` on `Zig.FExpr` | open: both sides are the same calls | the semantics is **done**, with the lowering a part of it ([§Flagged floats](#flagged-floats)); no certificate |
| Vectors | parameters, results, constants and registers of a vector type; the lane-wise operations, `splat`, `select`, `shuffle`, `reduce` | `Zig.Vec α n`; `Zig.Vec.mapM`, `map2M`, `map3M` of the scalar operation | a lane-wise operation is one instance of a library theorem, whose scalar arm then normalizes under the lane's binder ([§Vectors](#vectors)) | **done** for integer, float and `bool` lanes, with a vector made of its lanes and a lane by an index of the run (`Air2Lean/SemVecLane.lean`); not a reduction of floats, constant vectors as operands, overflow builtins or vectors in memory |
| Structs | parameters, results, register locals, call arguments and slice items of a struct type; `struct_field_val`, `aggregate_init`, struct constants; `load`/`store` of a struct | the generated structure, its projections and constructor; the `Zig.Enc` instance `Zig.Enc.record …` | per structure type, `<S>.enc`/`<S>.dec` and one instance each of the library's typing, storage and memory lemmas ([§Structs](#structs)); then normalization | **done** for a struct that is not `packed`, with any number of fields of the value kinds above, nested; a result written through `ret_ptr` field by field is excluded ([§Structs](#structs)) |
| Tuples | everywhere a struct is, on their own and in other types; `struct_field_val`, `aggregate_init`, tuple constants, the pair of an overflow builtin; `load`/`store` of a tuple | the right-nested product; `Zig.Enc.tupleCons`/`tupleLast` | no declaration per type: the library's typing and storage laws at the fields' ([§Tuples](#tuples)) | **done** for fields of the value kinds above, not with a tagged union in it; in memory not with a vector in it |
| Tagged unions | parameters, results, call arguments, constants, struct fields and results of a `union(enum)`, or of a bare union with a safety tag; `get_union_tag`, `struct_field_val`, `union_init` | the generated inductive type, `U.tag`, `U.get_f` | per union type, `<U>.enc`/`<U>.dec`, one instance of the library's typing law and one rule per field ([§Tagged unions](#tagged-unions)); then normalization | **done** for any number of fields of the value kinds above; in memory whole, by its tag and by its fields; not in an optional or another union, not from a call, not a register local built field by field |
| Globals | a pointer constant into a global with a block, as the operand of an access | `⟨some b, off⟩`, with `b` the block in `mem0` | normalization: `Global.block` is part of the certificate's program, whose blocks the generator compares with the emitter's table first (`Certificate.withBlocks`; tables that differ leave every global without a block) | **done** for every global that has a block (row *Globals* above), and for the calling thread's instance of a `threadlocal` one (`runtime_nav_ptr`); not a function with a slice parameter that names a global (its view is over every memory) |
| Byte locals, arrays, unions in memory, enums in memory, threads, external models | — | — | each needs its values in `Sem.Value` first | outside |
| Inline assembly | a block of the allowlist (row *Inline assembly* above) | `airIsa_<hash>` in the wrapper of `ZigLean/Asm.lean` | the certificate's program answers its blocks with those definitions ([§Certificates of assembly blocks](#certificates-of-assembly-blocks)); outside: a vector operand, a memory region, a spin hint, a block of a device contract |
| Calls through a pointer | a call of a pointer value: a parameter, a load, a field of a vtable, an optional's payload, a register | the chain of comparisons with the program's function addresses (`FCtx.lowerCall`) | the lookup of the address in the program's table is that chain (`Program.fnAt_rows`, `Air2Lean/SemTargets.lean`, instantiated once per function and called type, `Air2Lean/CertIndirect.lean`); each arm is then a direct call. The calls can run only the functions of `Program.fnTargets` (`fnAt_mem`), which must have certificates too (`Sem.callsIn`) | **done** for every pointer type that the interpreter calls (row *Calls through a pointer* above) |
| Calls of the OS | a call that a row of the OS model binds: mappings, `sched_yield`, the `errno` cell, clocks, futex, ulock, `os_unfair_lock` | `Zig.Os.<definition>`, lifted by `Zig.callM`, `Zig.callC` or `Zig.callSharedC` | none: both sides call the same definition ([§Concurrent functions](#concurrent-functions), *The rule of the OS rows*) | **done**, but `sched_getaffinity`, which has no arm |

### Loops

The semantics runs a loop as `execLoop c id body env`, which is `Zig.loop (execIteration c body env)
(Exit.again id)` over the frame and `Exit`; the generated code runs `Zig.loop (f.loop<n>
captured…) f.again<n>` over its `Locals` state and its own exit type `fExit`. `execLoop` is a
definition of its own that the certificate's simp set does not unfold, so a whole loop is
rewritten by its lemma instead of being expanded. The machinery, in `Sem.lean` (proved once) and
generated per loop (`Certificate.loopCert`). `execIteration` includes the canonical tick
prefix in memory mode, so its one-iteration equality covers the full returned memory,
including the final-exit tick:

1. an **exit encoding** `enc_f : fExit → Exit` (`.br<n> v ↦ .br n (enc v)`, `.rep<n> ↦ .rep n`,
   `.ret v ↦ .ret (enc v)`), printed from the emitter's exit table (`CertShape`);
2. the **loop commutation lemma** `loop_comm`, proved by fixpoint induction in both directions:
   if one run of `b₁` from `F s` is `b₂`'s run from `s` with its exit encoded and its state
   mapped by `F`, and `again₁ ∘ enc = again₂`, then `Zig.loop b₁ again₁` from `F s` is
   `Zig.loop b₂ again₂` from `s`, mapped. `F` writes every register's cell from its `Locals`
   field (`Frame.setCell`, in increasing id order, the normal form of `Frame.setCell_comm`);
3. per loop, four lemmas: `f_loop<n>_body` (one iteration, for every environment that binds
   the loop's captured values and register addresses, by the same normalization as `f_step`,
   with the inner loops' lemmas in the simp set), `f_loop<n>_comm` (`loop_comm` of it),
   `f_loop<n>_exits` (below) and `f_loop<n>`, the rewrite used at the loop: the generated
   state and captured values decoded from the environment and the frame (`Env.val`,
   `Frame.cell`), with its side conditions discharged by `simp` at the use;
4. after a loop the continuation reads an opaque exit. The generated exit type also has the
   constructors of the loop's inner blocks and its own `repeat`, which a loop never returns but
   on which the two continuations differ (the semantics is stuck, the generated code panics).
   `wfBody` (every `br` and `repeat` targets an enclosing block or loop, decided on the decoded
   function) and `execBody_ok` (a well-formed body exits only to those), proved once, give
   `execLoop_ok`; `ok_transfer` carries it to the generated loop through `f_loop<n>_comm`.
   The step proof then splits on the generated exit (`bind_congr_ok`, `cases e`) and
   normalizes each possible case; the impossible ones close by their exit hypothesis.

### Labelled switches

The interpreter keeps the selector of the switch `n` in the frame's cell `n`: the entry and each `switch_dispatch`
write it, and each round of `execDispatch` reads it. The generated code has it in the field
`dispatchValue<n>` of `Locals`, which the certificate treats as one more register (`Certificate.frameCells`), so the
four lemmas of [§Loops](#loops) are the same, over `execRound` (`Air2Lean/SemDispatch.lean`: `execDispatch_eq`,
`execDispatch_ok`). Two facts differ from a register, and each is one library theorem:

* **A dispatch to a switch further out.** The interpreter writes the cell at the instruction. The generated code returns
  `.dispatch<n> v`, and `f.loop<n>` writes `v` when the exit reaches it. In between the frame is ahead of the generated
  state by the write that the exit names: the generated map `pend_f_<m>` does it, for a loop `m` inside a labelled
  switch. `loop_settle` proves that such a map commutes with a loop if it changes nothing at an exit that
  repeats the loop, and `loop_comm_exit` and its variants are `loop_comm` with it.
* **A cell before its switch, or its `alloc`, runs.** The cell is absent, the field has its default. `Renumber.execFunc_selectors`
  (`Air2Lean/SemSelector.lean`) proves for every function that its run does not depend on any cell of the frame it
  starts with: only a switch's own rounds read its cell, after its entry wrote it, and only the instructions with a
  register's address read a register's cell, after its `alloc` cleared it. The step of a certificate therefore starts
  from the defaults (`Certificate.startCells`). The premise: no answer of the call oracle names a cell, which the
  certificate proves of its generated oracles (`gen_cellFree`, …).

Rejected: clearing the cell when the switch ends (a change of the semantics for the proof's sake, and an exit to an outer
switch still differs), and an optional field in the generated code (each read then needs a proof that it is set).

The completeness of a recursive clique with memory or slices is stated below every oracle that its bodies do not leave
(`CompleteEnv.least`), also one whose answers name cells: `Renumber.least_of_cellFree` reduces it to the others.

A tagged union in the state of a loop, or in what a loop gives to a block outside it, stays outside, plain or labelled:
the generated type has values with an undefined payload, which are no encodings, and a loop's lemmas are over every
state. A union that an iteration makes, loads or gets from a call, and uses there, is no part of the state.

### Locals

The semantics' `alloc` has three meanings, decided on the decoded AIR alone (`Sem.regAlloc`,
`Sem.copyAlloc`):

* a **register local**: every use of the `alloc` is the pointer of a `load`, `store` or `ret_load`, an output of an
  assembly block (which writes the cell as a `store` does, and reads it first if it is a read-write one), debug information, or a `struct_field_ptr` to a field of a struct that is not `packed`, or of a tuple,
  between plain or nullable pointer types, whose alignment is at most the base pointer's and divides the
  field's offset (`Sem.alignedAt`: an access through another could be illegal, which a cell would not show), and
  whose own uses are again only these (`regUse` has a row for every operation, `cellStep` admits the field
  pointers; an operation that names the address in any other operand takes it). An operand names the
  `alloc` if it is a reference to it or a constant with one in a part (`Sem.clearOf`; no exported constant has one, `Raw.validateRefs`, and none that has
  a value, `Sem.clearOf_of_value`). It is a cell of the frame (`Frame.cells`, `none` while
  undefined): a `load` reads it (`.unspecified` if undefined, as undefined bytes are), a `store`
  writes it. Through a field pointer they read and write that field of the cell's value
  (`Sem.cellRead`, `Sem.cellWrite`): the first store to a field of an undefined struct leaves the other
  fields undefined (`Value.undef`), and a `load` that reads one of them is `.unspecified`. A part
  without bits (`void`, `u0`, a struct of these) is never undefined: Sema emits no store to it, and a `load`
  gives the one value of its type (`Value.withUnits`; stuck for a `packed` struct or a union without bits). A `store` does not compare the type of its value with
  the field's, and the `load` compares only the shape (`valOk`): only ill-typed AIR has another one. These are
  Clight's non-addressable temporaries;
* a **read-only copy** of an instruction's value (`Sem.copyAlloc`; Sema's lowering of `&v` for a
  constant value `v`): the whole body has one `store` to the `alloc`, of an instruction's value;
  every other use is a cast to a const plain pointer to the same pointee, of at most the `alloc`'s
  alignment, or debug information; and every use of such a cast is the pointer of a `load`,
  debug information, a `struct_field_ptr` as for a register local, one to a field of a union or a `packed`
  struct too (`Sem.copyField?`: at the same alignments; a bit-pointer in both byte orders, since the value is
  read and not its bytes), a `ptr_slice_len_ptr` to the length of a slice (`Sem.lenPart?`: the target's `usize`, at an
  alignment that is at most the base pointer's and divides the length's offset), or a `ptr_slice_ptr_ptr` to its item pointer (`Sem.itemsPart?`: a pointer to the slice's items, with
  its alignment and its address zero, at an alignment that is at most the base pointer's), and the own
  uses of these pointers are again only these. (A cast to a stricter alignment is illegal at a misaligned address, which a
  value does not have: [audit](architecture-audit/2026-12-24-canon-copy-cast.md).) It
  is a value: the `alloc` binds an address without a value (`Value.refNew`), the `store` gives it
  the stored value, which must be of the pointee type (`Sem.refStore`, `Value.ref t v`), a cast
  keeps it (`Sem.castPtr`), a field pointer is the address of that field of `v` as `struct_field_val` reads it
  (`Sem.copyPart`; stuck for the inactive field of a tagged union and for undefined bytes of another union,
  which Zig may point to but not read), the pointer to the length or to the item
  pointer is the address of that part (`Value.slicePart`), and a `load` at the type `t` is `v`. A `load` at another type or
  before the `store` is stuck. Every use that the test does not list (pass, return, compare,
  `@intFromPtr`, a store of the address or through it, an atomic or volatile access, a pointer to an
  item, a block's result, an operand of inline assembly) leaves the `alloc` a block;
* otherwise an **addressable local**: a `Zig.Mem` stack block (`Zig.allocStack`), freed at
  `ret`.

The emitter keeps a non-escaping local in a `Locals` field and allocates an escaping one at
function entry. A function certifies only if the two agree: every register local and every read-only copy is a field and
every escaping local a block (`Certificate.localsReason`, from the emitter's own `CertShape`);
otherwise it is excluded with the reason.

Both classes and the blocks are walks of the whole body. A certificate states them once per function
(`Certificate.localFacts`), and the kernel evaluates them on the list of the body's instructions
(`Air2Lean/SemLocals.lean`: `walk_flat`, a walk of a body is a fold over that list). `simp` would walk the
body again at every `alloc` and at the entry.

A certificate runs a body from the left (`Air2Lean/SemRun.lean`). In `x >>= k`, `simp` would normalize `k`, the rest of
the body, before it knows the value of `x`, and again with the value: twice the time for each block on the way. So a
bind on a frame is `after x k` (`afterMem`, `afterRes` for a step of the memory and a result), whose congruence rule
takes `simp` into `x` only, and `execTo` is an instruction, the rest of its body and what follows that body, in these
terms. A panic and an unreachable point are a `throw`, which drops what follows. A `match` on a value at the head of a
run is reduced when the value is known (`reduceRun`), so no other arm is normalized. After `simp`, each loop of the
step needs its own lemma. `refine` with the lemma of another loop would unfold both to compare them, so a function
with several loops tries the lemmas `with_reducible` first (`of_loop`).

**Why not a memory extension.** The first design kept every `alloc` a block and related the
two memories by a block-id injection (`Mem.Ext`, as CompCert's `Mem.inject`). That relation is
not preserved by a later allocation. ZigLean's placement oracle proposes an address by block id
(SEM-07), and its fallback `Mem.top` lies past every block, dead or alive. An extra block for a
promoted local therefore shifts the id, and with it the address, of every later block. Values
differ, not just memories. From the same memory, with a placement that puts block 1 high and
block 2 low, `allocStack 4 4; q ← allocStack 4 4; ptrLt q g` gives `true`, and
`q ← allocStack 4 4; ptrLt q g` gives `false` (checked by `decide +kernel` in
`tests/roadmap/air-semantics/PlacementCounterexample.lean`). Only a statement
"for every `σ` there is a `σ'`", with `σ'` built from the semantics' own run (a prophecy
placement), would hold. That needs a whole-program simulation, not one normalization per
function.

**Why register cells are faithful.** A register local's address is unobservable: no operation
other than its own `load`s and `store`s and the pointers to its fields, which are used in the same way,
receives it. A block for it could only change the
addresses of other blocks, and every theorem holds for every placement `σ` (SEM-07). So any
native address assignment of the remaining blocks is the one of some `σ`. Accesses to a cell
need no race check: no other thread can name it. The choice is part of SEM-06.

**Why a read-only copy may be a value.** The same reason: only the `load`s through its own casts
receive its address. It needs no cell, because its one `store` runs before every `load` that is
not stuck, so its content is one SSA value; in a loop, the value of the same iteration, since the
`alloc` binds a new address. No call takes, returns or makes such an address
(`Renumber.execBody_flow`, with the contract `Renumber.Oracle.CellFree` for the callee). This is
the part for read-only copies of maintainer decision 3 of 2026-10-12
([research](research/V01-V02.md), "Unobservable-address locals as cells", part of SEM-06).

Escaping locals are blocks on both sides, and both sides allocate all of a function's blocks at its
entry, in the order of the `alloc`s in the body (`slotsOf`, `allocSlots`; an `alloc` in a nested
body included); an `alloc` gives the address of its block (`Ctx.slots`). The frees at the return run
in the opposite order. The generated code allocates in the same order (`Memory.escapingAllocs`), and a
certificate checks that the two lists of blocks are the same. A register local's field starts at its default, and its cell has no value
from the `alloc` until it is set: the local is *open*. `Certificate.openReason` (`Air2Lean/CertLocals.lean`) follows the
open locals through the body, nested bodies included, with one invariant for a local at any place. No instruction reads
an open local, `undefined` is stored only to an open one, and no local is open where a loop is entered, repeated or
left. It is set by one store or assembly output of the whole, or of all of its fields, and where branches join, by each
of them. A local whose `alloc` does not run before the first loop starts from its default ([§Labelled
switches](#labelled-switches)), so that every state of the frame at a loop is that of a generated state.
A read-only copy that is still in the canonical AIR (one of a slice whose item pointer is read) is a value in the semantics and a field in
the generated code. Without a loop the certificate runs both, and each `load` reads the stored value on both sides. In
a function with a loop the copy excludes the function (`Certificate.localsReason`): a loop's lemmas say nothing of the
field. The loop lemmas map every
register into the frame and read every block's address from the environment, so both kinds of local
must also be allocated before every loop. A loop's lemma does not say that the field with a block's address is as before,
and the next loop starts from that field: a loop after a loop excludes a function with an escaping local (ledger
[`cert-loop-after-loop`](engine-ledger.md#row-cert-loop-after-loop)).

**Allocation point.** Native code reserves a frame in one step, before the first use of a local, so the
function's entry is where its blocks begin ([PR1416](https://github.com/riventic/air2lean/pull/1416),
option A; part of SEM-06). An `alloc` in a loop has one block, as native code has one stack slot, and
its content stays from one iteration to the next. The alternative, a block at each `alloc`, differs from
the generated code as a function of the memory, so no general lemma relates the two:
`PlacementCounterexample.lean` checks three cases. A function that returns before its second local has a
result with a block at each `alloc` and `.stackOverflow` with blocks at entry, from a memory that a run
reaches. A call with a local of its own between the two `alloc`s takes the block id, and so the address,
that the second local has at entry. A store and an `alloc` that both fail give the error of the one that
runs first. An optimized function that returns before it uses a local may reserve nothing: for it the
semantics charges more stack than the native code does, which can only add `.stackOverflow`.

### Structs

A struct value of the interpreter is its fields in order, `Value.ofList [v₀, …]`; the generated
value is a structure with one projection per field. The certificate generates, per structure type
`S`, one pair of functions, and no proof of its own:

```lean
def S.enc (v : S) : Value := .aggCons (enc₀ v.f₀) (.aggCons (enc₁ v.f₁) … .aggNil)
def S.dec (v : Value) : S := { f₀ := dec₀ v.first, f₁ := dec₁ v.rest.first, … }
```

where `encᵢ`/`decᵢ` are the pair of the field's type: a scalar's constructor, an enum's tag, an
optional's `Value.ofOpt`, or another structure's `enc`. Everything else is an instance of a law
that `Air2Lean/SemStruct.lean` proves once, by the shape of the type:

* `Sem.Typed f n t enc dec`: the values of the AIR type `t` (`valOkIn`) are the encodings of their own
  decodings, in both directions. One lemma per value kind;
  `Typed.struct` puts the fields' facts together, for any number of fields and any nesting.
* `Sem.Stored f n t enc e`: the interpreter's memory dictionary at `t` (`encOf`) is the generated
  dictionary `e` mapped through `enc`: same size, alignment, bytes, padding and provenance, for every value of
  the type. `e` is the dictionary that the generated code names (`Certificate.namedDict?`, the emitter's own
  `emitStorageEnc`), and the registered `Zig.Enc` instance where it names none, so the rule is the same at both
  byte orders, both pointer widths and every rule for the padding of an integer.
  `Stored.struct` relates `Zig.Enc.record` on both sides, part by part, so the offsets and the
  undefined padding bytes are those of the layout table and not a guess. `Air2Lean/SemStored.lean` has the
  rules of errors and error unions (at every width of the error integer), vectors and tagged unions. `Stored.loadEnc` and
  `Stored.storeEnc` turn a load and a store of the struct into the generated code's.

The certificate states the instances as `S`'s lemmas and rewrites with them; a type that has no
instance has no certificate. The exclusions, each with the reason in the report:

* a `packed` struct: its value in memory is an integer of `Zig.Packed`, not a record;
* a field whose kind is not a value of the fragment (a function pointer);
* an item of a `@memset`, and of a viewed slice, that holds an error of a declared set (`Certificate.hasDeclaredErr`),
  and a parameter that holds a tagged union with one: the Lean type `Zig.ErrName` has every name, and no hypothesis says
  which the value has. A parameter of another type, a load, a local, an operand and a result are in the fragment, and so
  is a store whose errors the step knows ([§Stores of declared errors](#stores-of-declared-errors));
* a value in memory with a part that has no rule; the reason names the part (`Certificate.unstorable?`): a packed
  struct, an `extern` or `packed` union, a struct without fields, a tuple with a part of unknown size
  ([§Tuples](#tuples));
* a local, or a result written through `ret_ptr`, that some store or load reads through a pointer to its field
  before the function has set all its fields (`Certificate.localsReason`, [§Locals](#locals)).

### Constant operands

One rule admits the constants with parts, pointers and slices (`Certificate.constOk`, `Air2Lean/CertConst.lean`): the
constant's type has values in the fragment, and `Sem.constAgg` gives it one. So the payload of an error union or an
optional can be any value, also a pointer into a global, a comptime address (what `std.mem.Allocator` returns for an
allocation without bytes) or a slice of either, in a return, a call, a block's value, a store, a field or an item.
Outside is a constant without a value: one with an `undefined` part, and a pointer into a global without a block. A
program has no blocks when the interpreter and the generated code number its constants differently
(`Certificate.withBlocks`): then every function that uses an address of one is refused. Both take the numbers from one
table with one key (`assignGlobalBlocks`, `Func.constKey?`).

A cast of a constant has the rule of the same cast of an instruction, by the constant's type. The interpreter has no meaning
for two of them, which Sema does not leave either: a cast to an optional or a slice, and `@ptrFromInt` of an integer
constant, which is the placeholder of a comptime-known local (`Sem.placeholder`).

A store to memory of a constant with an `undefined` part or a NaN needs no value: both sides store its bytes, the
interpreter those of `Sem.constBytes` (`storeConst`), the generated code an encoding with the undefined bytes and bits
and the NaNs' bits written over it (`FCtx.constStore?`). Both are closed terms, so one rule holds for every type,
nesting and target (`Certificate.constStored`, `Sem.Cert.storeConst_bytes` in `Air2Lean/CertConstStore.lean`): the kernel
evaluates the interpreter's bytes to the array that the generated code writes. A function has no certificate if the
emitter and the semantics disagree on which of its stores these are (`constStoreReason`). A `@memset` to a NaN constant has the
same rule for its item (`memset_bytes`) at 64-bit pointers. A constant that is
`undefined` as a whole, and a store to a place that is carried as bytes, have their own rules
([§Values with undefined parts](#values-with-undefined-parts)).

### Stores of declared errors

The interpreter's store is stuck at a value that is none of its type, an error outside the declared set for one, and
the generated code writes any name. So the rule of a store (`Sem.Stored.storeEncOn`, `Air2Lean/SemErrStore.lean`) has
a side condition for a type with such a set in it: a test of the value that asks for each error whether its set has it.
`Sem.TypedOn` states, with a rule per kind of type, that a value which passes is one of the type (`Sem.valOkIn`); a part
without a declared set has the law `Sem.Typed` and no test. The step computes the test on each path. It knows
the error of a constant, that of a parameter by the hypothesis `e<i>`, and those in payloads, fields, items and values of
blocks that are made of these. An error that moves to a larger set (`try`, a coercion) is one of that set by
`contains_sub`.

**From a load.** The dictionary of a declared set decodes only the codes of its errors, for an error, an optional, an
error union, and the items and fields of a value. `encOf_errsIn` says it of the interpreter's dictionary of every type,
`Stored.readErrs` (`Air2Lean/SemErrLoad.lean`) of the generated one, and the step after a load uses it
(`<air>_loadErrs<t>`).

**From a call.** `Sem.execFunc` tests the arguments of a function and not its result, so nothing in a caller's step says
which errors a callee returns. The callee's certificate does: `<g>_errs` is an equation between two runs, as
`<g>_defined` is for the tagged unions ([§Tagged unions](#tagged-unions)) and proved by the same lines
(`Certificate.resultCert`): the test of the results, mapped over them, gives `true`. `<g>_errs_ok` states it of one
result, for a concurrent function of every result under every schedule. A function with a declared error among its
parameters has the hypotheses `e<i>` there, and the caller proves them of its arguments.

**From a parameter.** `Sem.argsOk` tests each argument at the entry of the function (`TypedOn.arg`). `e<i>` is the test of
the whole value: of an error, and of an optional, error union, struct, tuple or array with errors in it.

`Certificate.errFacts` (`Air2Lean/CertErrStore.lean`) follows each stored value to its parts and names the rule for each
(`ErrFact`), and `Certificate.errPlan` makes only the theorems that some certificate uses. A store stays outside the
fragment, with the source of the error as its reason, when the error comes

* from a call of a function that has a loop or a slice parameter that it only reads, calls itself, has no certificate,
  or is a registry model or an open interface: no `<g>_errs` is proved there;
* from outside a loop, or out of one: the lemma of a round holds for any values that the loop captures;
* from a larger set, in the prong of a `switch` whose errors are of the smaller one (the translator rejects an
  `@errorCast` with a check);
* in an item of an array by a runtime index;
* in a tagged union, which has no test. A parameter with one is outside too.

### Tuples

A tuple value of the interpreter is the aggregate of its fields, as a struct's is; the generated value is the
right-nested product `A × B × C` (the field alone for one, `Unit` for none). A tuple type has no name, so a certificate
writes its encoding out, `Value.tupCons encA (Value.tupCons encB (Value.tupLast encC))`, and needs no declaration
for it. `Air2Lean/SemTuple.lean` has the two laws of the values, `Typed.tuple` and `TypedOn.tuple`, from those of the
fields. With them a tuple is a parameter, a result, an operand, a constant, a local, an item, the value of a
block, and a part of any other type. The pair of an overflow builtin is one of them.

In memory (`Air2Lean/SemTupleStored.lean`) the generated dictionary (`Zig.Enc.tupleCons`, `Zig.Enc.tupleLast`)
writes the last field first, and the interpreter's (`structEnc`) the first one first. The bytes are the same because the
fields do not overlap, which depends on how many bytes each encoding has. `encOf_sized` proves that once for every
dictionary of `encOf`: under the check `sizedTy` of the type, every value has the size of the type. `Stored.tuple` then
takes the fields' own facts and one check of the numbers in the layout (`Zig.LayoutOk`).

A tuple stays outside the fragment, with its reason, when it holds a tagged union as a value (the generated
union also has values without a payload, and a tuple has no lemma of its own that excludes them), and in memory when
it has no fields or a part whose size has no rule: a vector, a packed value with undetermined bits.

### Handles of the model

A `std.Thread`, a `std.Io` and a `std.Io.Group` are opaque values on both sides (`Value.handle`). `Air2Lean/SemHandle.lean`
states the two laws of any scalar for them (`Typed`, `Stored`), so one can be a part of another value and be loaded and
stored. In memory their bytes are the model handle's, at every pointer width for a thread and at 64 bits for the others;
elsewhere a load or store of one has no certificate.

### Shift counts

The interpreter checks the count of every `<<` and `>>` (`Zig.shiftCountOk`). The generated code checks it too, with three
exceptions: a constant count, a width that is a power of two, and a shift after Sema's own check (`shiftCountCheck?`).
After that check, the step goes into the branch where it holds, and there the interpreter's check holds too
(`shlChk_lt`, `shrChk_lt` in `Air2Lean/SemShift.lean`). On every other path both sides check.

Sema checks a `>>` after the shift. For a count out of range, the interpreter is then at illegal behaviour and the
generated code at the panic that follows. They disagree, so such a shift has no certificate; `right` in
`tests/roadmap/air-semantics/shift_counts` is an example (`u24`, count 24).

### Tagged unions

A tagged union of the interpreter is the pair of its tag and its active field's payload,
`Value.ofList [tag, payload]`; the generated value is an inductive type with a constructor per field.
Both sides name the active field by its tag, so the certificate generates, per union type `U`, the
encoding of each constructor and the decoding of a pair by its tag. Everything else is an instance of
`Air2Lean/SemUnion.lean`, which takes the fields as a right-nested sum, as a struct's fields are a
right-nested product:

* `Sem.Typed.union`: `Typed` for the union from `Typed` of every payload (`TypedAlts.last`,
  `TypedAlts.cons`), for any number of fields;
* `Sem.unionField_pair`: `struct_field_val` of a pair is its payload if the field's tag is the pair's,
  illegal behaviour otherwise. The generated rule `<U>.field_<k>` states it as the accessor `U.get_f`.

**An undefined payload.** `U` also has a constructor `undef_f` for a field whose payload a retag left
undefined (MM-13). It is no value of the AIR type: the interpreter has no undefined values. Its encoding is
the tag alone, and `U.dec (U.enc p) = p` holds of every other `p`. A theorem about a function with a union
parameter, or a struct parameter with a union in it, has this as the hypothesis `u<i>`, as a declared error
set has `e<i>`. The arguments that `f_fix` and `f_sound` decode have it already. Without the hypothesis the
theorem is false: the generated accessor of `undef_f` throws `.unspecified` where the interpreter is
stuck.

**In memory.** `Stored.union` relates the generated `Zig.Enc.tagged` with its arms to the interpreter's
dictionary (`unionEnc`), field by field (`StoredAlts.last`, `StoredAlts.cons`): the tag's bytes, the payload at its
offset, and nothing for a `void` payload. The generated type owes one equation per constructor, each by `rfl`.
The dictionaries agree on the values of the type only: the generated store of `undef_f` writes the tag, and no
AIR value has these bytes. What a load gives has a defined payload (`load_range`, `Stored.unionRange`), which the
step after the load uses in place of a hypothesis `u<i>`.

**From a call.** A called function whose result holds a union has the theorem `<g>_defined`: mapping `U.dec ∘ U.enc`
over its results changes nothing. That is an equation between two runs, as a step is, and the same proof lines give it:
the function's own unions come from its parameters (`u<i>`), its loads, its calls or a constructor. `<g>_ok` states it of
one result (`map_ok`, `map_run_ok`), for a concurrent function of every result under every schedule (`Returns`,
`returns_of_map_eq`). The caller's step uses `<g>_ok` after the call as it uses `load_range` after a load, with a case for
each optional and error union around the union.

**From another value.** The payload of a defined value is defined: that of an optional or error union by `optPayload_ok`
and `unwrapPayload_ok_of`, that of another union by the generated `<U>.got_<k>`. An item that a function reads through a
viewed slice is defined because the caller read it from memory (`readSlice_range`); the view's theorems have this as the
hypothesis `ho<i>`. A function of slices may pass it on to one with a union parameter: `viewGen_<g>` has the hypothesis
`u<i>`. All of these rules are in `Air2Lean/SemDefined.lean`.

**Without a tag.** An old AIR sets the tag of an `extern` or `packed` union, which has none. Both sides do nothing
(`untaggedUnion`), by one fact for each such type.

A `switch` on an enum or a union's tag is a `match` on constructors in the generated code and a comparison
of tags in the interpreter. The step splits the generated `match`, and each case fixes the tag
(`Certificate.enumSwitch`).

A handler of a generic member of the panic interface (`inactiveUnionField`, `sentinelMismatch`) is called by
the name of an instance, `<member>__anon_<n>`. The interpreter (`Sem.panicOf?`) and the translator
(`panicErrorFor?`) recognise it by the same function, `panicHandler`.

Excluded, each with its reason:

* a union from a called function that has a loop or a slice parameter, that calls itself for a union, or that has no
  certificate, and one from an indirect call, a registry model or an open interface: no `<g>_defined` is proved there;
* a parameter that is an optional or an error union of a union;
* a load of a value that holds a union without being one (an optional, a struct or a union of unions), also as an item
  of a slice, and a union in the state of a loop ([§Labelled switches](#labelled-switches));
* a union built in place (`set_union_tag`, then a store through a field pointer): the translator holds it
  in a register, the interpreter in a block;
* a payload whose kind is no value of the fragment (a `packed` struct).

### Parts behind a pointer

`is_null_ptr`, `optional_payload_ptr`, `is_err_ptr`, `unwrap_errunion_err_ptr`, `errunion_payload_ptr`, their `_set`
forms and `try_ptr` are ZigLean's operations on both sides: the interpreter's at its own dictionary of the payload,
over `Value`, the generated code's at the payload's Lean type. Such an operation reads of the dictionary only the size
and the alignment, which `Stored` says are the same. `Air2Lean/SemPayloadPtr.lean` has one rule per operation, for
every payload that memory holds in the fragment, every width of the error integer and both byte orders
(`Cert.optIsSomeAt_of`, `Cert.errIsErrAt_of`, `Cert.tryPayloadAt_of`, …); `Certificate.payloadFacts` states its instance
per type and operation.

A pointer to a part of a slice, a tag written by `set_union_tag`, a pointer to a field of a union, or of a packed
struct whose field starts at a byte, a parent pointer and the address of a `threadlocal` global differ only by what the
interpreter reads from the type table: offsets, the parent's check and the key. `Certificate.pointerFacts` states each
once, by `rfl`, and the step normalizes.

A `?*T` as the operand of a cast or a comparison is its value whatever it is (`Sem.match_asOptPtr`). A cast between
an array and a vector of its items is one rule per direction (`Air2Lean/SemLaneCast.lean`).

A cast of a slice to a stricter alignment (`Sem.sliceCast`) checks the address on both sides.
A coercion of an error union into one with a larger error set, also inside an optional, an array or a tuple, keeps the
value (`Sem.coerces`): `Cert.decided_at` (`Air2Lean/CertCoerce.lean`) proves by a walk over lists that both types have a
decided representation, which the semantics asks first. It is certified where both types have one Lean type and one
encoding (`coerceOk`).

Excluded, with its reason: a payload whose type has no rule in memory.

### Arrays, bulk memory and slicings

An array value of the interpreter is its items in order, the sentinel last; the generated value is a
`Vector`. `Air2Lean/SemArray.lean` states the laws once, for every length and for every item type that has
them itself: `Value.ofArr`/`Value.toArr` are the pair of functions, `Typed.array` and `Stored.array` the laws
of a value and of its bytes. The certificate states an instance per array type, constant and
`aggregate_init` of the function (`Certificate.arrayFacts`).

`@memset` is the generated `Zig.memset` through the item's dictionary, for a value and for `undefined`
(`Stored.memset`, `Stored.memset_undef`). `@memcpy` and `@memmove` move bytes on both sides and need no item law.

A slicing and a copy are different: the generated code checks their bounds itself (`Zig.checkSliceEnd`,
`Zig.checkCopyLen`), while the AIR has the comparisons and the panics that Sema puts before them. The two
agree only where those comparisons decide the generated check. `Air2Lean/CertBounds.lean` looks for that, from
the branch conditions on the way to the operation, the unsigned sums, differences and products that did not wrap, and
the quotients by a constant, and the proof repeats it with `omega` (`bind_congr_result`, in a concurrent function
`bind_congr_pureC`, gives it the results). The search is not trusted: a wrong answer is a proof that fails. A
slicing with runtime safety off has no comparison and no certificate: where its bounds are wrong, the generated code is
`.illegal` at the slicing, the interpreter only at an access.

Excluded, each with its reason:

* an array of tagged unions, and a slice of values that hold a union without being one;
* a slicing with a sentinel (`s[a..b :0]`) in a function that calls the generic handler
  `sentinelMismatch__anon_<n>`;
* a `@memset` to a constant that is no number or `bool` (`@memset(s, .red)`).

### Pointer width

The interpreter has every `usize` index and count in 64 bits (`indexOperand`: a 32-bit target's is widened); the
generated code has them in the target's width (`Ptr.elemOf`, `Ptr.elemSigned`, `Zig.vindexOf`, `Zig.memsetOf`,
`Zig.memcpyOf` of `ZigLean/Mem/Width.lean`, and `Zig.checkIndex` at that width). `Air2Lean/SemWidth.lean` proves for
every width `w ≤ 64` that an operation on an index of `w` bits is the 64-bit one on the widened index, signed or not
(`elemOf_wide`, `elemSigned_wide`, …). At 64 bits each law is the identity, so the certificate of a 64-bit
function does not import the module; that of a 32-bit one has the instances at 32 bits in its simp set. The laws
read no byte, so they hold for both byte orders; pointers in memory still have no dictionary at a 32-bit big-endian
target (`hasDicts`).

A slice has a 64-bit length in the interpreter on every target, and `Zig.Slice32` in the generated code of a 32-bit one.
The encoding of a `Zig.Slice32` is `Value.slice` of its `wideSlice`, the decoding `Value.toSlice32` drops the upper half of the length.
They are inverse on the values of the type, whose length is a `u32` (`sliceFits`): `valOk_slice32` for a parameter,
`Typed.slice32` (`Air2Lean/SemSlice32.lean`) in a larger type, `Stored.slice32` in memory. The array that a pure function
gets for a slice is the one that `Zig.readSlice` reads from the wide slice (`readSliceOf_wide`), so the rules of a view
([§Pure-function slices](#pure-function-slices)) are those of 64 bits. The names of tags and errors are compared through
`wideSlice` too (`tagNameIn_tree32`, `errorNameIn_idxOf32`).

### Values with undefined parts

The certificate of a function with a value that is carried as bytes (`Func.raw`) is over the AIR that
`Sem.carryProgram` writes (`Certificate.carriedInput`), with `closed := false`: a function takes and returns bytes
exactly where its generated definition does. The certificate's report lists these functions, since the pass is
trusted for them ([§Trusted base](#trusted-base-of-a-certificate)). The AIR of every other function is unchanged.

`Air2Lean/SemCarried.lean` states the rules once, for every type of the fragment. The encoding of a carried value is
`Value.bytes`, so passing, returning and joining one needs no rule of its own:

* a load is the generated `Zig.loadCopy` (`loadEnc_carried`). Both sides copy with `Zig.Bytes.Copy`, and the leaves
  are the types' dictionaries (`copyOf_struct`, `copyOf_tuple`, `copyOf_array`, `copyOf_option`, `copyOf_errUnion`,
  `copyOf_leaf`);
* a load that nothing reads is one of plain bytes in that AIR, whatever its type, so also in a function without
  undefined parts, which the report then lists. The generated code checks the access and decodes nothing
  (`Zig.loadDiscardBytes`). A copy of plain bytes gives bytes from every memory, so the two agree
  (`copyAt_discard`, `Air2Lean/SemDiscard.lean`);
* a store writes the bytes (`storeEnc_carried`);
* a read of a field, an item, a payload, a flag or an error code (`carriedPart_field`, `carriedPart_item`,
  `carriedPart_option`, `carriedPart_errUnion`) is the part's bytes, or the value that the generated code decodes from
  them (`partVal_value`). An undefined byte is `.unspecified` on both sides;
* a constant that is returned, passed or given to a block as bytes (`Air2Lean/CertMade.lean`): `Sem.carryProgram` makes
  it by `aggregate_init`, `wrap_optional`, `wrap_errunion_payload`, `union_init` and `struct_field_val`, of constants and
  of each other (`Certificate.madeConsts`). Each gives closed bytes, whatever the type and the nesting, and the kernel
  evaluates them to the array that the generated code writes, an encoding with undefined bytes written over it
  (`CertShape.madeConsts`, `Cert.made_bytes`).

Excluded, each with its reason:

* one of these instructions with an operand known only at run time: the two sides agree only on operands of the type's
  size, and nothing says so of a callee's result;
* a part of a tagged or an `extern` union, and a part of a type that has no value in the fragment;
* a load of a type with one of these in it: a slice, a vector, a tagged union, a struct without fields, a declared
  error set that is no error union's;
* a local that the generated code holds as bytes in a register (`Func.raw.locals`);
* a call through a pointer of functions of which only some take or return bytes.

An `undefined` single- or many-item pointer in an operand (`page_allocator.ptr`) is an arbitrary pointer on both sides:
the generated code reads a word for it (`(← Zig.undefPtr)`), in operand order, and the certificate is over the AIR in
which `Sem.undefPtrProgram` writes that read as an instruction, the cast of the `undefined` pointer to its own type. The
constant around the pointer is made of its parts there, so the rules of `aggregate_init`, `wrap_optional`,
`wrap_errunion_payload` and `union_init` hold for a constant of any depth, and the cast needs one fact, that it is
such a read (`Func.admitsUndefPtr`, `Certificate.pointerFacts`). The certificate's report lists these functions too: the pass is
trusted for them. A call through a pointer with such a word in an argument has no certificate: the generated code reads
it in the arm of each function (`Certificate.indirectReason`).

### Arguments that no function reads

A caller passes `undefined` for a parameter that the callee never reads, or only passes on to a function that does not
read it either (`Sem.Carry.params`). The generated call has the arbitrary value `Zig.undefArg` there. In the
certificate's AIR this parameter is bytes, and the callee's theorems are over every `p<i> : Array Zig.Byte`. Their
generated side is the function at `Zig.undefArg`, and two more theorems make this every value of the parameter's type:

* `<fn>_unread`: the generated function is the same at every value of the parameter. Its body does not mention the
  parameter, or only as an argument of a function with the same theorem. For a recursive function that changes the
  parameter in its recursion this is the compiler's fixed-point induction (`Air2Lean/CertUnread.lean`);
* `<theorem>_every`: the function's final theorem for all bytes and every value `x<i>` of the parameter.

Refused: a loop that captures such a parameter, a pure function that has one and takes a slice, the spawn of a
function with one, and an `undefined` argument of a type without bytes in the semantics (`Certificate.unreadReason`,
`Certificate.madeReason`). So is a loop or a recursion in a function that has memory only by such a parameter, a
pointer: the generated function pays steps for it, and the step policy of the certificate's AIR, where the parameter
is bytes, has none (`Certificate.tickReason`).

### Floats

A float is `Sem.Value.float fmt x`, the bits `x : Zig.Float fmt` that the generated code holds
(`f16`, `f32`, `f64`, `f80`, `f128`). Each float arm calls the `Zig.Float` function that
`Emit.lean` writes for the instruction ([floats.md](floats.md)), with the same selections by the
function's dialect:

* `--float-semantics` is a field of the dialect (`Dialect.floatSemantics`, which the translator's
  command line sets, as `noLibc`), so the emitter and the interpreter read one value. At the
  default `ieee`, the semantics a proof assumes, the IEEE operations; at `compiler-rt` the
  compiler_rt routines of the reference target where they differ (`Sem.floatRt`, the emitter's
  `FCtx.rtSuffix`): `mulRt`, the rounded quotient of the division family (`Sem.floatQuot`: `divRt`
  before 0.16.0, `divRt016` from it, `divXf3` for an aarch64 `f80`), `remRtChk`/`modRtChk`,
  `convRtChk`, the `f80` `@floor`/`@ceil` before 0.16.0 (`floorRtLegacyChk`) and `@trunc` of 0.17.1
  (`truncRt017Chk`), and `fmaRt`/`fmaRt017` in `@mulAdd`;

* `@sqrt` of an `f128` before Zig 0.16.0 rounds through `f64` (`sqrtF128ViaF64`), and of an `f80`
  on aarch64 before 0.16.0 too (`sqrtF80ViaF64`);
* `@mulAdd` is the fused instruction on aarch64 (`fmaFused`) and `fmaChk` elsewhere; an `f16`
  goes by `Dialect.f16MulAdd` (fused, through `f32`, or an `f64` operation on the extended
  operands);
* where the build may compute one of these another way (`Dialect.severalRoutes`,
  `Dialect.mulAddRoutes?`), the operation has a value only if every way gives the same one
  (`Zig.Float.agree`, [floats.md](floats.md#routes));
* on aarch64 an operation that reads an `f80` operand is `Zig.Float.softF80Chk` over its `f80`
  operands (`emitScalarGuarded`): a noncanonical encoding is `.unspecified`; `neg`, `abs` and the
  bit reinterpretations read none;
* the `.unspecified` guards of the model are the arms' own: `@min`/`@max` of `±0`
  (`minChk`/`maxChk`), group C of `@floor`/…/`@round` and of `@floatCast` (`floorChk`, `convChk`).

A NaN that an operation makes is the model's canonical NaN, so its bits are not native: a
`@bitCast` of a NaN to an integer is `.unspecified` (`Float.toBits?`), and its bytes in memory are
undefined (`Enc (Float fmt)`). A float constant and a float in memory written as an integer keep
their bits, and a NaN constant's bytes are exact where the generated code writes them (`nanIn`;
[floats.md](floats.md#nan-in-memory)). A float in memory has ZigLean's dictionary when the export lays its type out as the
integer of its width (`Sem.floatEnc`); under an alignment cap (`f128` on some targets) the
generated code uses a capped encoding that the interpreter does not model, and the access is
stuck with a reason.

The division family (`Sem.floatDivFn`) is the model's too: `div_trunc`, `div_floor` and
`div_ceil` divide once, rounded, then round to an integer (`Float.divTrunc`, …); `rem` and `mod`
are exact, with group C's guard (`remChk`, `modChk`); no float division has a check of its divisor
at any supported Zig version (a zero divisor gives an infinity or a NaN). `@divExact` is illegal
behaviour unless the quotient is exact: without safety Sema emits `div_exact` (`divExactChk`:
every inexact quotient is `.illegal`, an infinite or NaN one too); with safety it emits
`r = div_trunc(a, b)` and an `exactDivisionRemainder` check of `r == @floor(r)`, which native code
fails only for a NaN quotient. An inexact quotient is illegal behaviour there too, which the `div_trunc`
alone does not say. So `Normalize.lean` reads the division under that check as an operation of its own,
`DivOp.divExactSafe` (`markExactDivs`, `Air2Lean/Air/ExactDiv.lean`), as it reads an expanded checked
`@enumFromInt`. Emitter and interpreter give it one meaning, `divExactTrunc`: `.illegal` for an inexact
quotient, and a NaN one goes on to Sema's panic. An arm still states its instruction alone.

**In a certificate** (`Air2Lean/SemFloat.lean`). Both sides call the same `Zig.Float` function, so a proof
is a normalization. What differs is when a selection is made: the emitter evaluates a test on the dialect
(`Sem.floatRt`, `floatRules`, `Dialect.severalRoutes`, …) when it writes the code, the interpreter when it
runs. `Certificate.floatFacts` states the value of each such test once per function, by `decide +kernel`, and
the proofs rewrite with it.

**The transcendental functions** (`sin` … `log10`) are the generated call itself: `Zig.Float.libmCall` at
the function's `LibmImpl` (`Sem.libmImpl?`) picks one of a family of opaque functions by the next word of the
oracle (premise MTH-02). The arm is therefore `evalMem`'s (`Sem.libmScalar`; `Sem.libmLanes`: one call for
each lane, lane 0 first). It states no value of `@sin(x)`, only that both sides are the same call. A function
without a libm key stays outside, as in the translator. A certificate covers the scalar form. The compiled
runner of [§Conformance](#conformance-on-the-differential-corpus) links the archive of `tests/diff/libm`, so there the calls have the
values of the model's run; the `air2lean` executable never runs one and links stubs that panic
(`Air2Lean/LibmLink.lean`). `@sqrt`,
`@floor`, `@ceil`, `@trunc`, `@round` and `@abs` are AIR instructions of their own and run. Float
vectors are the vector family's. An example translated with `--float-semantics compiler-rt`
(`floatops`, `examples/<ex>/translate.args`) runs at that mode: `conformance.py` hands the
example's dialect options (`--float-semantics`, `--assume-no-libc`) to the harness, which sets them
on each function as the translator does. The export is for the baseline CPU on every Linux host,
as in `scripts/check.sh` (at a CPU with `fma` an `f16`/`f32` `@mulAdd` is an instruction the
model does not state, and the AIR would not decode): `floatops.cmp64` runs (300 cases at 0.17.1
and 0.16.0, no disagreement).

### Flagged floats

**The meaning of a flagged operation (`@setFloatMode(.optimized)`) is the meaning of the program that `FastMath.lower`
(`Air2Lean/FastMath.lean`) makes, so the lowering is a part of the trusted semantics.** AIR says only that
the compiler may change the result of such an operation. What a region of them may give is premise
[MTH-09](premises.md#mth-09), stated over the expression that the region computes, and the lowering is what
turns the AIR into that expression. `Sem` has no second reading of the operations to compare it with. Trusted
are therefore, for a program with a flagged operation:

* which operations, blocks and locals form a region, and that each use outside one reads a float of its own
  (`FastUn.observe`);
* the rejections: a computed float that enters a region (`crossings`), a rounded result with several uses
  (`usesOf`), and every backend, target and format without native evidence (`uncovered`). MTH-09 says nothing
  about those, and an accepted one would have a meaning that native code need not keep;
* the assumption about callers outside the export ([F03.md](research/F03.md#translation)).

A program without a flagged operation is not changed by the pass and trusts none of this.

The interpreter runs the lowered program (`Air2Lean/SemFast.lean`; the arms are `Sem.evalFastBin` and
`Sem.evalFastUn`):

* The value of a region is `Sem.Value.expr fmt e` with ZigLean's expression `e : Zig.FExpr fmt`, at the type
  `Ty.floatExpr` that only the lowering makes. `FastUn.leaf` makes it from a float, and each operation is the
  `Zig.Float.fast…` function that the generated code calls.
* `FastUn.observe`, the comparisons, the rounded quotients and remainders, `@min`/`@max` of lanes and
  `@intFromFloat` read words of the oracle, which pick one of the permitted floats. A claim about every permitted
  result is one about every sequence of words.
* A vector has an expression per lane, and an operation goes lane by lane, lane 0 first, which fixes the order
  of the words.
* Every width that the lowering accepts has an arm (`f16`, `f32`, `f64`, and `f80` on x86_64), and so does `f128`,
  which the lowering rejects.

Outside, each with its reason (`Sem.exprReasons`): a flagged operation at types that the lowering does not give (so also
on plain floats), another operation on an expression, and a local of an expression that is no register. An
expression has no bytes, so memory cannot hold one.

Of the generated code, a flagged function reads the oracle, and `mem0` takes its words
([generated-code.md](generated-code.md), *The oracle*). No certificate covers these functions yet.

### Vectors

A vector is `Zig.Vec α n` in the generated code and the aggregate of its lanes' values in the interpreter
(`Value.ofVec enc`). The interpreter evaluates the scalar operation at each lane (`Sem.evalLanes`), the
generated code runs `Zig.Vec.mapM`, `map2M` or `map3M`. `Air2Lean/SemVec.lean` relates the two once, for every
length and lane type (`laneStep_map`, `laneStep_map2`, `laneStep_map3`): the lane-wise operation on encoded
vectors is the generated one whose function on a lane is the scalar arm. `Certificate.vecFacts` states the
instance for each lane-wise instruction, and `simp` evaluates the scalar arm under the lane's binder, so an
operation that certifies on scalars certifies on vectors. `@select` and `@reduce` have a lemma each, and
`@shuffle` and `@splat` normalize lane by lane. `Typed.vec` puts vectors beside the other kinds of value
([§Structs](#structs)).

### Pure-function slices

The translator passes a `[]const T` parameter of a function without memory as an `Array`: the
caller reads every item (`Zig.readSlice`) and the callee indexes the array (`Zig.index`). In AIR the
callee reads each item from memory itself (`slice_elem_val`, a `Zig.load` that records a footprint
entry). The relation goes at the call boundary (`Air2Lean/SemView.lean`, proved once):

* **The view.** `Ctx.view` maps the `arg` instruction of a slice parameter to its items;
  `slice_elem_val` of a viewed slice then takes `Zig.index items k` instead of reading memory.
  `execFunc` has no view, so the hook is not part of the meaning of AIR. `execFuncV` runs a function
  with a view; a certificate proves `f_view`, that this run is the generated definition, by the same
  normalization as any function without memory.
* **The simulation** `execFunc_view`: for a function that reads memory only through viewed slices
  (`roBody`: register locals only, no item or slice pointers, `slice_elem_val` only of a viewed
  parameter, no calls but to panic handlers; with calls, see **Calls** below), from a memory in
  which each viewed slice holds the view's items (`Holds`), `execFunc` has the view's values and
  errors, and its memory is the starting memory up to read entries of the running thread
  (`UpToReads`: the same blocks, threads and every other field; only more read entries in the
  footprint and a larger own clock).
* **The global blocks** (`GlobalsRo m₀ f`, a hypothesis of the simulation): the blocks of `f`'s
  globals are `const` global blocks of `m₀` (`.constGlobal`), and the pointers in their bytes
  point into such blocks again. For a raw union, `BytesIn` checks the pointer behind each
  fragment, even when a field write has overwritten the rest of that pointer. Initializing a
  union from a global pointer preserves this property, so reading its pointer field can recover
  only a pointer into the same set of blocks. A pointer constant and every pointer the body forms or loads from
  them then points into these blocks (`InGlobals`, `Value.PtrsIn`), and every memory step of the
  body reads only them and keeps the memory (`MemFree m₀`): a load of a `.constGlobal` block
  records nothing (`Zig.recordAccessIn`), a store to one is illegal behaviour before it changes
  anything (`Zig.Mem.accessW`). So a function that reads a global constant is inside the theorem.
  Both conditions are necessary: from a writable (`var`, `.global`) block, of the function's globals
  or one that a pointer in a `const` block reaches, the view's load records a read, so its memory
  is no longer `m₀` (`tests/roadmap/air-semantics/ViewGlobals.lean`); such a function stays
  outside (fail closed). A function without global blocks holds it for every memory
  (`GlobalsRo.of_noBlocks`, what the certificates use).
* **The materialization** `holds_of_readSlice`: the items that `Zig.readSlice` reads are such a
  view. Its read covers every item under the running thread before the call, so a concurrent
  writer is still caught as a race. It needs `Mem.ClockWf`: no recorded access has observed an
  access of the running thread that it has not made yet. Every memory that a run reaches has this
  property (a thread's own clock component only grows, another thread learns it only through a
  fork, join or release edge); the theorem states it as a hypothesis. The read is the caller's, so it is through the
  dictionary that the generated caller names (`ViewParam.dict`), which is not the registered instance for an integer with
  padding bits or a `bool` at some versions, nor for an array, an optional, … of one.

So `f_step` reads: if `Zig.readSlice` of each slice parameter succeeds from `m`, then
`execFunc` from `m` and the generated definition on the read items have the same values and
errors, and the semantics' memory is `m` up to read entries (`RelR`). A failing materialization
(an undefined byte in an item the function never reads, a range past the block) makes the generated
caller panic where AIR may not: the conservative direction ([CLAUDE.md](../CLAUDE.md), fail closed).

Out of range, `Zig.index` (and `Zig.vindex`) throw `.illegal`, as `Zig.checkIndex` does in memory
(`docs/illegal-behavior.md` row 2): the model of the item read checks its own illegal behaviour.

**Calls.** A function with a viewed slice has no fixpoint equation (`_fix`): it agrees with its
generated definition only up to read entries. `execFunc_viewCalls` composes such statements at a
view function's calls. Its hypothesis `hcall` says of each call of the body (`ViewCall`: the callee,
and which slice parameter of the caller each slice parameter of the callee gets) that the callee
answers, from every memory up to reads of the outermost call's memory `m₀`, as the view's oracle does
from `m₀`. The conclusion has the same form for the function itself, so it is the hypothesis at the
function's own callers. The certificate instantiates it once per function:

* `viewGen m₀`, the view's oracle, answers a call by the callee's generated definition on the items
  that `Zig.readSlice` reads from `m₀`. The generated caller passes its own items on, and those are
  the same items, because the slice is the caller's own parameter.
* `f_view` is the normalization over `viewGen`, and `f_call` composes it with the callees' answers.
* `f_answer` is the statement for the program itself (`run`). A callee without memory has it from
  its own `_run` or `_eq` (`runOn_eq_run`: the certified functions are closed under calls), a view from
  `f_call`. `f_run` restates it for a caller that read the items, in the form of `f_step`.
* Recursive views have it by two fixpoint inductions. The one over the program (`run_view_le`), whose step is
  `f_call`, gives every run of the AIR that has a behaviour (`RelLe true`). The one over the generated
  definitions gives the converse, `f_complete`: the AIR terminates when the generated definition does
  ([§Recursive cliques](#recursive-cliques)).

Outside stay a call with a slice that is not the function's own parameter, or at another item type or
alignment (`viewCallsOf`).

#### Callers with memory

A function in `Zig.MemM` that calls a function of slices reads the slices whole (`Zig.readSlice`) before
the call. Its AIR callee reads the items that it needs. From the call on, the two sides run from memories
with other read entries and another number of accesses in the running thread's clock.
`Air2Lean/SemReads.lean` and `Air2Lean/SemCallers.lean` relate the two runs:

* **Memories up to reads.** `Near m m'`: every field but the footprint and the running thread's clock is
  equal; the footprints are equal without the plain reads of the running thread, and the running thread's
  clock (also where its other accesses recorded it) agrees in every component but its own. It is an
  equivalence on the memories whose bookkeeping fits the running thread (`Mem.ReadsWf`, below).
* **The congruence.** `ReadCongr x`: from two such memories `x` has the same value or error, or no
  behaviour on both, and leaves two such memories. Every memory step of the interpreter has it, since the
  race check (`Near.raceCheck_eq`), the end of a block (`Near.freeRaces_eq`) and a recorded access
  (`Near.record`) do. `run_congr` lifts it to a run of any program, with loops and recursion. Three
  primitives of `Zig.MemM` do not have it, because they observe the reads themselves: `Zig.naEnter` and
  `Zig.naMark` (the scopes of `noalias` parameters count footprint entries) and `Zig.Thread.forkWith` (a
  child starts with its parent's clock). The interpreter runs none of them. A new arm of `Sem.evalMem`
  needs its own lemma, or `ReadCongr.evalMem` does not build. All of this is about runs in `Zig.MemM`
  (`Sem.run`): an atomic op is no arm of `evalMem` but of `evalAtomic`, which only a body in `Zig.ConcM`
  runs ([§Concurrent functions](#concurrent-functions)).
* **The hypothesis** `Mem.ReadsWf m` on the start memory: the running thread has a clock, no recorded access
  and no other thread has observed an access of it that it has not made yet, and its next access has
  observed its earlier ones. A memory at program start has it (`readsWf_ofGlobals`) and a run keeps it
  (`run_congr`: `Near.left`). None of its four conditions can go.
* **The error of a read.** A slice may have an item that the callee never reads, and that item may be
  undefined or race. The generated caller then ends in that error, where the program has a value. So the
  statement `RelN ReadErr` has this case beside agreement: the conservative direction, as for a
  function of slices itself. It needs that the decoder of an item has no other error (`DecodesUb`). Every dictionary of
  the interpreter has this (`encOf_decodesUb`, `Air2Lean/SemReadErrs.lean`, over all types and targets), and so has the
  dictionary that the generated caller names for the same type (`Stored.decodesUb`).

`tests/roadmap/air-semantics/ReadCongr.lean` has the kernel-checked counterexamples: the three primitives,
the conditions of `Mem.ReadsWf`, and the read error; `mutations.py` weakens each condition.

The certificate (`callersCert`) answers the calls of a caller by `callGen`, over the generated definitions
with the slices read first. `f_step` is the normalization over it, `f_callee` says that a function of the
program answers as `callGen` from memories up to reads (`Agrees`), and `f_run` restates it for one call. The
callee may be a function of slices, one certified by an equality, or another such caller; the slice may be any
value, not only a parameter.

A caller that reaches no function of slices has no reads to forget: its `f_callee` and `f_run` are equalities
of the whole run, memory included, by its callees' equalities (`run_eq`).

A clique of callers has the same two statements (`agrees_eq_recursive`, `run_eq_recursive`;
[§Recursive cliques](#recursive-cliques)). A caller of a function with soundness only ends in `f_sound`: it
says nothing where the program has no behaviour.

Outside stay a caller without memory, a concurrent caller (`Near` relates memories, not the trees of sync
ops, and another thread can observe the reads), a caller where it or a callee has a parameter of a declared error set
or a tagged union (the calls are answered only at arguments of the parameters' types, which the Lean type does not
say), and a callee of slices that returns a pointer.

#### Recursive cliques

The compiler makes the functions of a recursive clique, and every loop that calls one of them, one
`partial_fixpoint` clique. In a step of its `fixpoint_induct` a loop's iteration is an arbitrary approximation,
so the loop is no run of the interpreter under any call oracle, and no equation of the step compares the two.
One inequality does, for every number and nesting of loops and every size of the clique:

* **Least answers** (`f_least`). Let `o` be any oracle that no body of the clique leaves: the interpreter's run
  of each body under `o` is below `o`'s answer, and `o` answers the other callees as the generated definitions
  do. Then the generated definitions are below `o`. The motive of a function is that inequality, and the motive
  of a loop's iteration is that it is below `execIteration` under `o`
  (`loop_comm_run_le`, `loop_comm_pure_le`). A loop without a call of the clique has the same lemma without an
  induction.
* **The converse** follows by a choice of `o`. For an equality it is the program's own `run`
  (`run_eq_recursive`). Up to reads it is `agreeing`: the generated definition's answer where it agrees with the
  program, and no behaviour elsewhere (`agrees_eq_recursive`). For functions of slices `viewAgreeing` is the
  same from the outermost call's memory (`viewAgreeing_closed`, per function `f_closed`; `viewAgreeing_ge`).

A generated definition that is not the least solution of its equations would pass `f_step` and `f_sound`, and
fails here.

The induction is one declaration with a step for each function and loop of the clique, so the certificate gives
it Lean's default `maxHeartbeats` for each of them (`inductionBudget`).

### Concurrent functions

The generated definition of a function that uses atomics or threads is in `Zig.ConcM`: a run is a
tree that stops at each sync op with the memory it has, and goes on from the memory and the answer
that the scheduler gives it (`ZigLean/Conc/Basic.lean`). What the other threads do between two stops
is the scheduler's part, outside the function's meaning.

* **One interpreter.** `Sem.execFunc` is generic over the monad `M` of the body
  (`Sem.BodyMonad`): `mem` runs a step over memory, `conc` a step that can stop. At `Zig.MemM` it is
  the sequential interpreter (`evalStep_memM`: there is no atomic op, so one is stuck); at
  `Zig.ConcM` a memory step is `ConcM.liftMem`, as in the generated code. The monotonicity, loop and
  exit theorems hold for both (`execFunc_mono`, `LoopMonad`: what the loop lemmas need of `M`).
* **Atomic ops** (`evalAtomic`): `atomic_load`, `atomic_store_*`, `atomic_rmw`, `cmpxchg_weak` and
  `cmpxchg_strong` are the sync ops of ZigLean that the generated code calls, at the order, the byte
  order and the kind of the pointee (`atomicFor?`: an integer, the bits of a `bool`, an enum or a
  packed struct, a pointer or an optional pointer). It has no answer where `Check.lean` rejects
  because the native op has another meaning (padding bits that a backend compares or does not mask,
  `.Max` and `.Min` of a packed struct on a self-hosted backend); the op is then stuck. AIR has no
  fence: Zig removed `@fence` in 0.14.
* **Program.** `runConc p names conc` (`Air2Lean/SemTree.lean`) is the least fixpoint for the
  functions `conc` in `ConcM`; a call of another function is its run over memory, with no stop, as
  `Zig.callMC` calls it. Such a callee stays in `table`, with `f_sound` if it has calls of its own, since
  the oracle `genC` answers by `gen` and not by `callGen`.
* **Certificates** are equations of trees: `f_step` states `execFunc program call air_f args =
  enc <$> Gen.f args` in `Zig.ConcM`, so the two runs agree for every depth, start memory, schedule
  and answer; `f_run` (no certified call) and `f_sound` (with calls) relate `runConc` to it, as for
  the sequential functions. `Sched.soloRun` and `CTriple` are functions of the tree, so a statement
  about the generated definition holds for the AIR run. A step states the kind of each atomic op as a
  fact by `rfl` (`air_f_atomic<n>`), and its `simp` calls keep the proof of every rewrite
  (`implicitDefEqProofs := false`): without it the kernel's check is exponential in the number of
  sync ops and state steps of the body.
* **Canon.** The theorems about the Canon rewrites are stated once, for every body monad with the laws
  `Sem.LawfulBody` (`Air2Lean/SemUb.lean`), which `Zig.MemM` and `Zig.ConcM` have
  (`Air2Lean/SemTree.lean`). In `Zig.ConcM` a relation of two runs is one of two trees: they stop at
  the same sync ops with the same memories, and agree for every answer and every memory in between; in
  `≼`, up to illegal behaviour of the run before the rewrite, on every branch. No rewrite with a
  theorem moves or drops a memory access past a sync op: `sinkPastChecks` passes only instructions
  that leave the memory alone, a dropped comparison reads no memory (or has only still instructions
  between it and its duplicate), and an item read folds two neighbours into one access of the same
  bytes. So a concurrent function trusts the same rewrites as a sequential one, by the same native
  bindings; `RenumberProgram.runConc_renumber` is `run_renumber` for `runConc`.

* **Bound calls** (`callValue`, `evalBound`). A call of a `std` function that a reviewed row of
  `Air2Lean/StdModels.lean` binds to the thread model (`threadFn?`) is the third kind of callee, next to
  the panic handlers and the program's functions. The interpreter runs the operation of the row: the one
  the emitted code runs, so its meaning is ZigLean's and its premises are the row's (STD-02, STD-03,
  STD-05, STD-08, STD-09 and the thread model's). The arms cover `Thread.spawn`, `join` and `detach`, the futex waits
  and the wake of `std.Io`, `Io.Group`, `Io.checkCancel`, `Io.async`, and `await` and `cancel` of an `Io.Future`.
  An `Io.Future` is ZigLean's `Zig.Future` of a result value (`Sem.futureVal`): the runtime record of its task, and its
  result once the task has been consumed or ran in the caller. In memory it has ZigLean's dictionary
  (`Zig.Future.instEnc`), at 64-bit pointers only. `callValue_futureTask` and `futureTask_via` (`Air2Lean/CertFuture.lean`)
  state that `Io.async` is `Zig.asyncWithPolicyC`. A thread's handle, `std.Io` and `Io.Group.init` are
  opaque values (`Value.handle`); in memory their bytes are the model handle's (row *Values in memory*), which only a
  load of the same type reads. A group with tasks is no value: its bytes name the task added last, and a load of it is
  `.unspecified`, as in the generated code (`Zig.IoGroup`). `Io.Group.init` is the type's one constant (`Sem.groupInit`).
* **OS rows** (`callValue`, `evalOs`). A call that a row of the OS model binds (`osFn?`: `posix.mmap`,
  `munmap`, `mremap`, `sched_yield`, the `errno` cell, `clock_gettime`, the futex and ulock calls,
  `os_unfair_lock`) runs the definition of `ZigLean/Os/` that the emitted code calls, on the same operands. Its premises
  are the row's (OSM-01, OSY-01, OSK-01, OSK-02, OSF-01, OSF-02, OSL-01). A mapping and the `errno` cell have a
  meaning over memory; in a concurrent function a mapping stops first (`ConcM.shared`). A row of the scheduler or a
  clock is stuck in a sequential one. The clocks read the environment that the program's run is given
  (`SpawnTargets.osEnv`); without one they are stuck. `mmap`, `munmap` and `mremap` are stuck on a target other than
  Linux and macOS. `sched_getaffinity` reads the CPU mask of an OS environment also in a sequential function, which has
  no run: the program itself carries one (`ProgramEnv.os`, next item).
* **The environment of a program** (`ProgramEnv`, `Air2Lean/ProgramEnv.lean`). The generated code is a term over what
  the program is given besides its functions: its assembly blocks (`airIsa_<hash>`), its declared device
  (`air2lean_device`, `--device-contract`, premise DEV-01) and the operating system's answers (`[Zig.Os.HasEnv]`). A
  `Program` carries the same three (`asm`, `device`, `os`), and the interpreter runs the same operations of ZigLean on
  them, whatever they are. A step on the device (`envStep?`) is a load or a store of an 8-, 16-, 32- or 64-bit integer
  through a `volatile` pointer (`Zig.vload`, `Zig.vstore`), the address of a field or an item behind one
  (`Zig.ptrProjectDevice`), or a declared `asm volatile` (`Zig.vasm`, `Zig.vasmEffect`); in a concurrent function an
  event stops first (`EnvStep.event`). What is not given has no meaning, and the coverage says so: a `volatile` access
  without a contract, an assembly block outside the allowlist that the contract does not declare exactly
  (`Op.isAsmEvent`), and `sched_getaffinity` without `os`. An address, a width or a direction that the contract does not
  declare is `.unspecified`, as in the generated code. No certificate is made for a function with a device's step or
  with `sched_getaffinity` yet.
* **The rule of the OS rows** (`Air2Lean/CertOs.lean`). A certificate has one rule for the whole family,
  `Cert.osRun_pure`: on operands with the values `x`, the call is the row's definition at `x`, and the result's
  encoding. The generated code calls the same definition, so the step ends there and nothing of `ZigLean/Os/` is
  unfolded; a new row needs its arm in `evalOs`, and its flags operands in `Certificate.osFlags`. What the two sides
  read in different ways are facts of the function (`Certificate.osFacts`): the target's OS, the futex ABI (byte order,
  error numbers, where the kernel half starts) and the 32 bits of a flags operand, from the law of its type
  (`Cert.flagBits_via` for a computed one, `Cert.bits32_of` for a constant, over the `PackedVia` of atomic ops and
  packed structs). In a program with a clock the concurrent section is for every OS environment
  (`variable [Zig.Os.HasEnv]`): the interpreter's run has the one that the generated definitions take (`os_env`), so a
  spawned function can read it too. A row asks no call oracle, so the names closed under calls (`callsIn`, `Closed`)
  need no entry for it. Outside: `sched_getaffinity`, flags of a type without such a law, and constant
  flags with an undefined part.
* **The law of the rows** (`Air2Lean/SemSync.lean`). `RowCall` lists the operations of the rows on the values of
  the generated code; `RowCall.run` is the call that the translator emits, in `Zig.CM Tgt σ` with any locals
  `σ`. One theorem, `RowCall.run_eq`, says for every row, argument and `σ` that the call is a lifted tree
  (`RowCall.tree`): it neither reads nor writes the locals. So the interpreter's step (`σ` its frame) and the
  generated one (`σ` its locals) are the same tree, and a certificate step rewrites both to it
  (`Cert.futexWaitC_tree` and one such instance per operation) without unfolding the operation: a recursion over the
  tasks of a group needs no invariant. A new row adds a constructor, its call and an instance. A futex wait has one more fact: the word's bits are those of the
  interpreter's value, an integer or an enum of 32 bits (`Cert.futexWait_int`, `Cert.futexWait_enum`).
* **Spawned functions** (`SpawnTargets`). A spawn holds its child as data: a target `t : Tgt` of the
  generated program. The structure ties each target to a function of the program and its captured
  arguments (`task`) and to the `Io.Group` that it is a task of (`group`, none for a thread of its own), says
  which target a spawn of `(name, args)` in that group makes (`target?`, with the law that `task` and `group`
  give the three back), and has the spawn policy. So the child is the interpreted function, not
  an opaque one: `Sem.dispatch` runs `task t` by the semantics, for a task of a group between its two steps on
  the group (`Zig.ConcM.groupTask`: it leaves the group at its end). A worker without a target makes the spawn
  stuck. A task of `Io.async` has the runtime record of its result in its target too (`slot`; `future?` makes the
  target), and its last step writes the result there (`Zig.Future.complete`), through the dictionary of the worker's
  result type. The spawner and the task both need that dictionary, and the oracle gives them values, not types, so the
  targets give the worker's result type (`worker`, a `ResultTy`: the type with its tables). `Sem.dispatch` compares it
  with the program (`checkedTask`): a task with another result type is stuck.
* **Whole programs** (`Air2Lean/SemSched.lean`). A tree says which target it spawns, not what the child
  does. `program_le` states the rest once, for every program: if the semantics is below the generated
  oracle and the generated dispatcher runs the generated function of each target, then each run of the
  AIR semantics under `Sched.run`, children included, that has a result has the same result in the
  generated program, for every environment, schedule, fuel and start memory. `program_eq` is the equation,
  for the targets whose worker is certified. The dispatch equation names a target's function and does
  not run it, so a function that spawns itself is no circle.

Four decisions fixed this design (2026-12-24, the last 2026-12-26):

1. *How the interpreter names a child.* Taken: it is generic over the target type `Tgt` with the lawful
   structure `SpawnTargets`, and has its own dispatcher, which the certificate proves equal to the
   generated one. Rejected: a map from names to targets without a law. A wrong map (`writeFlag` to
   `Tgt.swapFlag`) then certifies a generated `race` that spawns `swapFlag`. Also rejected: a target type of
   the interpreter's own and a relabelling of trees between the two types. It is sound, an instance of the
   first, and needs every tree lemma twice.
2. *The congruence of reads* (`ReadCongr`, `run_congr`) stays about `Zig.MemM`. It is false for a body that
   spawns: a child starts with its parent's clock, so two memories that a reader cannot tell apart give
   children that a race check can (`forkWith_not`).
3. *A task of `Io.Group.async` that the caller runs itself* is an ordinary call of `SpawnTargets.task` of the
   same target, at the place where the generated code has its fallback (`Cert.callValue_groupAsync`). So the function
   that a thread would run and the one that the caller runs come from one pair of name and arguments.
   Rejected: a stuck run, which leaves out every program at a CPU limit.
4. *The group of a task is part of its target.* Before, `Sem.dispatch` ran a task of a group like a thread of its
   own. No certificate covered a group then, but the two dispatchers differ: main starts a task with
   `Io.Group.concurrent` and copies the group's first word with a plain read before the await. The task's
   last step writes that word, so the generated program is `.illegal`; the old dispatcher had no race
   (`bound.groupConcurrent.leave` in `SemArms.lean`). Rejected: a dispatcher that is told the group by the
   certificate, which the interpreter's own program would not check.

The certificate of a program with spawns has the instance `targets` (its target type, its tasks, the
policy of `--spawn-policy`, also in the report line `Spawn policy`), `target_<fn>` (a spawn's name and
arguments give the generated target), the step equations, `dispatch_<fn>` (an equation: the generated
dispatcher runs the generated worker), `dispatch_le` and `whole_sound` (`program_le` at this program). A
step is an equation of trees, so a structure whose `target?` never answers fails it: the interpreter's
tree is then stuck and the generated one is not.

The bound calls of `tests/roadmap/sync-arms` certify, one function per shape: waits on an integer, a constant and
an enum, with and without a cancelation, wakes, tasks of a group (two, one per turn of a loop, by
`Io.Group.concurrent`, one function both as a thread and as a task), await and cancel and `Io.checkCancel`.

`Io.async` and the `await` and `cancel` of an `Io.Future` certify too (`Air2Lean/CertFuture.lean`), at both spawn
policies. The interpreter runs the three rows on values and the generated code on typed results, so each row has one
theorem: the two runs are the same tree if the two dictionaries of the result type agree on every encoding
(`StoredAll`; `await` stores what it read from the task's record). The certificate gives the law per result type
(`result_<fn>` for a task), and `dispatch_<fn>_future` says that the generated child is the interpreter's, with
its last step, the store of the result in the record.

Outside, with the reason in the certificate: an `Io.async` whose result has a tagged union, or an error of a
declared set without a theorem `<fn>_errs_ok` (below), a futex wait on a word that is no 32-bit
integer or enum (a packed struct), and a worker outside the fragment.

A task that the caller runs itself has its result stored in the future, and the interpreter's store is stuck at an error
outside the declared set. The theorem about the results of the task's function, `<fn>_errs_ok`
([§Stores of declared errors](#stores-of-declared-errors)), says that it is none; `Io.checkCancel` gives one of its own
set (`returns_checkCancel`). `returns_async` takes the fact through `Io.async` to the store. Outside is a task with a
declared error among its parameters, as its theorem would need the hypothesis at the spawn, and a spawner with a loop.

A spawn may capture a value with parts: a struct at any nesting, with pointers and slices, an optional, an error
union, an array or a tagged union. The program can pass it as a whole or make it at the spawn, so `target_<fn>` is over any
value `w` that is the encoding of its decoding (`Encodes`), and the generated target has the decoding of `w`: one rule
for every type and every way to make the value (`Sem.captured_cons`, `Air2Lean/CertSpawn.lean`). The generated type of
a tagged union also has values whose payload is undefined, which no value of the semantics encodes. A target with such a
capture has no task (`Sem.definedTask`): no spawn of the semantics makes it, and its child is stuck. So
`dispatch_<fn>` is `⊑` for a worker with a captured tagged union, as for a task of `Io.async`; `whole_sound` is the same.

In a program with `threadlocal` globals the two children make the same instances first: `tls_init` states that the
interpreter's initial bytes (`tlsOf program`) are the generated `tlsInit`, and `dispatch_<fn>` is about the children
inside `Sem.threadStorage`. In a program with open interfaces the generated dispatcher takes the environment, and so does each
theorem about it: they hold for every environment.

The certified spawners are `threads.race` and `threads.disjoint`, and those of `tests/roadmap/spawn-arms` (no captured value, several, two workers at
once, a worker with a sync op, one that spawns itself, a detached thread), at each Zig version and both
spawn policies. `WholeProgram.lean` has `program_eq` at two of them: `both` (two threads that run at the same
time) and `relay` (a chain of threads of any length).

A certificate takes an atomic op on a value kind that the fragment has in memory: an integer, a
`bool` (`atomicLoadBits_bool` and its siblings relate the dictionary at `Value` to the one at `Bool`)
a plain pointer, an exhaustive enum, a packed struct and an optional pointer. An op on an enum or a packed struct
goes through its bits on both sides: `Cert.PackedVia` (`Air2Lean/SemPackedAtomic.lean`) says that the interpreter's `PackedDict` and the
registered `Zig.Packed` instance give the same bits and read the same value, and one rule per op
(`Cert.atomicLoadBits_via` and its siblings, at both byte orders) carries the encoding through it. An
open enum is outside (the interpreter has the arms).

A load and a store through a pointer whose type names bits, a bit-pointer or a pointer to a comptime-known
lane of a vector (`Sem.place?`), go through the same relation (`Air2Lean/CertPlace.lean`): one rule for the load
(`Cert.loadPlace_via`) and one for the store (`Cert.putPlace_via`), for every host, first bit, byte order,
pointer width and kind of place (`BitRule`: a field, a field in a padded host, a lane), over one `PackedVia` rule
per kind of value: an integer, a `bool`, a float, an exhaustive and an open enum. `Certificate.bitPlaceFacts` states them
at each pointer type of the function, and the place and each field and lane offset as facts that the kernel
evaluates. `PackedVia` relates the determined bits too: a NaN has none, so its store leaves the bits undefined on
both sides. A lane at its own stride is a load and a store of its cell. Such a pointer is itself a value, also in
memory (`Stored.placePtr`). Outside: the bits of a vector, and a
pointer to a lane known only at run time. `tests/roadmap/air-semantics/places/places.zig` has a function per rule
and kind of value, exported at every Zig version for x86_64, s390x and wasm32.

A packed struct of integers, `bool`s, floats, enums and such packed structs is a value of a certificate, at any
nesting (`Air2Lean/CertPacked.lean`). `Cert.PackedLaw` is `PackedVia` with the inverse of the encoding: a rule per
kind of field, and `PackedLaw.struct` for the struct, from the laws of its fields (`PackedFields.last` and `.cons`, one
per field). As a parameter, result and field (`Typed.packed`), in memory as its backing integer (`Stored.packed`, a
NaN's bytes undefined), behind a bit-pointer, in an atomic op and as a constant that is written as its backing
integer (`PackedLaw.const`) it follows from that one law. A packed union is such a field too (`PackedLaw.union`).
Outside: a packed struct with an array or a vector, and one without fields.

An `extern` or `packed` union is its bytes on both sides, `Value.bytes` and the generated `U.bytes`
(`Air2Lean/CertUntagged.lean`): the encoding `encRaw` is a bijection with every byte string of the union's size, a
partly or wholly undefined one included, so no theorem needs a hypothesis about such a value. From this one
representation follow, at every size, byte order and pointer width:

* parameters, results, call arguments, and fields, items and payloads of other values (`Typed.rawUnion`);
* memory: `Stored.rawUnion` for the bytes as they are, `Stored.paddedUnion` for a packed union with padding bits, whose
  store and load the semantics gives as those of its backing integer;
* a field read and `union_init`: through the field's dictionary in memory for `extern` (`rawFieldVal_ext`,
  `rawInit_ext`), through the low bits of the backing integer for `packed` (`rawFieldVal_pkd`, `rawInit_pkd`), for each
  kind of field that has a law;
* constants (`constAgg_rawUnion`), also in an array, a struct, an optional or another union, whose value follows from
  its parts (`constAgg_ofItems` and its siblings);
* for a packed union everything that a packed value has: its place in a packed struct, a bit-pointer to it, `==`,
  a `switch` and `@bitCast` with its backing integer, a float or a packed struct (`PackedLaw.union`).

The bytes of such a union can be those of a pointer, whatever its fields are. So these stay outside: the items of a
viewed slice, because the theorem of a view says that its items hold no pointer, and a function that takes a viewed
slice and such a union. `tests/roadmap/air-semantics/untagged/untagged.zig` has a function per rule.

A `@bitCast` from or to such a packed struct is one rule, `Cert.packedBitCast_via` (`Air2Lean/CertPackedCast.lean`):
from the laws of the two types, the interpreter's cast through its two dictionaries is the generated one, whatever
text the translator writes for it (`Zig.Packed.bitCast`, `Zig.Packed.toBits` or `toBits?`, `Zig.Packed.ofBits?`, and
with an enum on the other side, Zig 0.17's composition of the two). The other side is an integer, a `bool`, a float, an
enum or another such packed struct. Bits that a NaN leaves undetermined are `.unspecified` on both sides, and bits
that are no value of a packed struct illegal behaviour; for an enum result the check of the tag decides, as for
`@enumFromInt`. `Certificate.packedCastFacts` states it per pair of types of the function.

From Zig 0.17 on a `@bitCast` of an array or a vector goes through the bits of its items, item 0 lowest. It is the same
rule: the interpreter's dictionary is the one of `n` equal fields, and `Cert.PackedLaw.arr` and `.vec`
(`Air2Lean/CertLogicalCast.lean`) give its law from the item's, for every count and at any nesting. Up to Zig 0.16 a
`@bitCast` with an array, a vector or an `extern` struct on a side reads the value's bytes in memory:
`Cert.reprCast_via` (`Air2Lean/CertReprCast.lean`) gives the interpreter's cast as `Zig.reprCast` from the memory rules
(`Stored`) of the two types, a sentinel included, at every byte order. Outside: a part that is an optional or an error,
whose dictionaries in such a cast are others, a tagged union, a type without a rule in memory, and from Zig 0.17 on an array
with a sentinel.

`==`, `!=` and a `switch` on such a packed struct compare its bits in the semantics (`Air2Lean/CertPackedEq.lean`).
With a float in it the generated code does the same (`Cert.packedEq_via`, `Zig.Packed.eq?`: a NaN makes the comparison
`.unspecified`). Without one it compares the structures, which is equal because the bits give the value back
(`PackedDict.Reads`, one rule per kind of field; `Cert.packedEq_det`).

Two errors are compared by name on both sides, two `bool`s by value (`Air2Lean/SemCompare.lean`). `==` of two optionals
that are no optional pointers compares the flags and then the payloads (`Sem.plainEq`), the generated code the two
`Option`s: `Air2Lean/CertOptEq.lean` has a law per kind of payload (`PayloadEq`: an integer, an enum, `bool`, `void`, an
error, another optional), which the certificate puts together along the nesting.

### Model registries

A translation with a [model registry](external-models.md) or [open interfaces](interfaces.md) gets
certificates like any other:

* The certificate's `program` quotes the registry's bindings (`Program.models`) beside the functions. Their
  names decide which functions are steps on memory (`Program.memFuncs`) and which pay a tick, on both sides.
* A call of a bound function without a body is `Sem.modelCall`, whose answers are the oracle `Sem.Models.ext`
  of the program. The certificate defines it as `models`, from the definitions `air2lean_model_<i>` that the
  generated code calls, for each model that a certified function calls. For any other name it is stuck. The
  `instance : Models program` of the file is what `run program` and `runConc` in its theorems use.
* A stuck run is below every other run, so an inequality would hold of an oracle without an answer. For each
  of these models the certificate therefore proves the equation `air2lean_model_<i>_call`, for all arguments:
  `modelCall` of the encoded arguments is the encoded run of `air2lean_model_<i>`. A model without this equation
  has no certificate for its callers.
* Such a model has parameters and a result of plain types. One with an aggregate, an optional or an error union, and
  one that does not return, is the reason of its callers.
* A caller of a function with a viewed slice needs that every model does the same from memories up to reads
  (`Sem.ModelsCongr`), which no certificate proves yet. It has a reason in a program whose functions call a model.
* In a program with an open interface the generated concurrent definitions take the environment `[Ext]`. The
  theorems about concurrent functions are for every environment. The certificate defines `Sem.Environment` from
  `Ext` and proves for each open type that a certified function calls the equation `air2lean_open_<i>_call`:
  `Sem.openCall` of the encoded pointer and arguments is the encoded run of `Ext.call<i>`. Parameters and result
  have every type that a program function can have in a certificate, but a parameter that is carried as bytes; a
  result with a tagged union is still a reason of its callers, as for any call.
* An environment can return an `Ext` result that no value of the Zig type has: `Zig.ErrName` has every error name, a
  declared error set does not. `openCall` is stuck there. For such a type (and one whose result reads as a value only
  under a test) the equation has that test, `valOkIn` of the encoded result, on its right side. The step theorem of
  a caller needs the inequality only (`air2lean_open_<i>_le`: `openCall ⊑` the generated call).

A certificate uses a model's definition and not its evidence, so it adds no premise: that the bound function
does what the model says is the registry's claim ([external models](external-models.md)).

### Canonicalization (V02)

`Canon.lean`'s rewrites run before decoding, so the semantics today starts at canonical AIR
(Canon is trusted). The statement to prove, per rewrite `R` of the raw function `r`:

```
decode (R r) = c  →  decode r = d  →  (execFunc o d args).run m  ≈  (execFunc o c args).run m
```

where `decode` is `normalizeCanonical`, which reads every function through `Raw.decodeRaw`:
parameter ranking (`argRanks`), the tag vocabulary (`versionTags`' renames of a Zig 0.17.1
function, `Raw.renameTags017`) and the operations of error return tracing (`errTraces`) are
decoding, not rewriting. Every canonical function decodes as
itself (`Raw.decodesAsItself`; `Raw.canonicalizeTraced` rejects one that does not), so decoding
the final function changes nothing. `≈` is:

| Rewrite | Relation | Proof |
|---|---|---|
| 0 `versionTags` | part of `decode`: the function before the renames decodes as the function after them | the identity renaming, natively checked (`CanonCertificate.renumberBound`); a fired `versionTags` leaves the `trusted-Canon` line where the two decode alike |
| 0 `boolOps` | equality, for a `bool` or `bool` vector result type, every oracle, argument list and full memory: `Sem`'s `bit` on `bool` computes `&&`/`\|\|` as `boolAnd`/`boolOr` do, and a vector operation runs lane by lane at the lane type (`Sem.evalLanes`) | one generic kernel theorem (`BoolOps.execFunc_boolOps`, over `Walk.execFunc_walk` in `=`, `Air2Lean/CanonBoolOps.lean`) plus the native binding `CanonCertificate.boolOpsBound` |
| 0 `laneElemPtrs` | `execFunc p o f' args = execFunc p o f args` for all functions, arguments, oracles and memories: `Sem` gives a pointer to a lane the vector's address, whichever of the two instructions makes it (`Sem.lanePtrAt`) | one generic kernel theorem (`Lanes.execFunc_lanes`) plus a per-function native binding (`CanonCertificate.lanesBound`); leaves `trusted-Canon` |
| 4 `argRanks` | part of `decode`: the function before the ranks decodes as the function after them (an `arg`'s source index counts `comptime` parameters, `Sem`'s `.arg` reads runtime slots, and decoding ranks) | the identity renaming, natively checked (`CanonCertificate.renumberBound`); a fired `argRanks` leaves the `trusted-Canon` line where the two decode alike. A ranked function ranks to itself (its sorted distinct indices are the slots), which `Raw.decodesAsItself` checks natively of every canonical function; `argViolations` rejects an `arg` that ranks to no slot or to a slot of another type ([CanonTags](../tests/roadmap/air-semantics/CanonTags.lean)) |
| 9 `errTraces` | part of `decode`: the function before the pass decodes as the function after it. The four operations of error return tracing and the hidden trace parameter have the meaning of a [table](air-json.md#error-return-trace) of ordinary AIR ([below](#error-return-tracing)) | the identity renaming, natively checked (`CanonCertificate.renumberBound`). The table is trusted (SEM-06). The data flow is not: the pass writes the trace as a read-only copy, and rewrite 1 forwards it under its own theorem |
| 6 `renumber`, live IDs and operands | equality, for every injective renaming, argument list and full memory, under every call oracle that keeps `Oracle.CellFree` (the program's own `run` and `runOn` do) | one generic kernel theorem (`Renumber.execFunc_rename`) plus native per-function binding evidence (`CanonCertificate.renumberBound`, [below](#generic-renaming-theorem-and-native-binding)); an arbitrary oracle can manufacture a caller's register-cell ID, so the contract is needed ([audit regression](../tests/roadmap/air-semantics/RenumberOracle.lean)) |
| final debug-definition IDs within 6 `renumber` | equality, for every oracle, argument list and full memory | one generic kernel theorem plus native per-item binding evidence; live IDs, operands and targets remain unchanged |
| 3 `dropTrueChecks` | `0 <= x`: refinement (`⊑`), no equality. A duplicate comparison with only still instructions between, or with an operand that is no pointer (an integer constant, or an instruction whose static type is no plain pointer) past any instruction: equality. `x <= x + y` after its `add`, with `x`'s static type unsigned at the `add`'s type: equality. `x <= x + y` with `x` signed and a duplicate of two pointers past an instruction that may change the memory: no theorem; the first is in none of the three relations for every value, and a pointer duplicate is dropped only where both comparisons read one memory ([below](#dropping-a-check-that-is-true)) | for `0 <= x`, one generic kernel theorem for comparisons that are true in every environment (`TrueCheck.execFunc_trueCheck`) plus the native binding `CanonCertificate.zeroLeBound`, which takes the rewrite off a function's `trusted-Canon` line where it holds (the function before is stuck only for an `x` that is no integer of the constant's width, which Sema's typing excludes); for a duplicate and `x <= x + y`, `DupCheck.execFunc_dupTyped` (the walk with the environment typing `Drop.EnvT`, `Walk.execFunc_walk_inv`) plus `CanonCertificate.dupBound`; for a function that loses checks of both kinds, their composition in `⊑` (`DupCheck.execFunc_trueChecks`, `CanonCertificate.trueChecksBound`); every other drop stays trusted ([audit](architecture-audit/canon-true-checks.md)) |
| 2 `itemReads` | no equality: the rewrite folds an item pointer only with a `load` directly after it (a fold further away moved the pointer's index check), and even then the function before forms the item pointer (`Zig.ptrProject`: `.illegal` for a base outside its block) where the folded `ptr_elem_val` does not ([kernel-checked counterexamples](../tests/roadmap/air-semantics/CanonDrop.lean), [audit](architecture-audit/canon-drop-rewrites.md)). What holds is the refinement that admits illegal behaviour before (`≼`, [below](#the-refinement-that-admits-illegal-behaviour-before)) | one generic kernel theorem (`Drop.execFunc_drop_ub`, over the steps `Sem.itemRead_ptr_ub` and `Sem.itemRead_slice_ub`) plus the native obligation `Drop.dropOk .ub` ([below](#generic-drop-theorems-and-native-binding)), for the two pointer patterns, the item pointer plain or nullable (`Func.ptrTy`); debug information between the pointer and its `load` goes first, on both sides (`Drop.execFunc_noDebug`); where it binds, the rewrite leaves `trusted-Canon` for `ub-refined-Canon` ([below](#the-refinement-that-admits-illegal-behaviour-before)). A whole-array `load` then `array_elem_val` is not folded: one item read has another race record and decodes less, so no relation holds ([audit](architecture-audit/2026-12-24-narrowed-reads.md)) |
| the debug instructions that a dropping rewrite removes | equality, for every oracle, argument list and full memory | one generic kernel theorem (`Drop.execFunc_dropDebug`) plus the native obligation `Drop.dropOk .eq` ([below](#generic-drop-theorems-and-native-binding)) |
| 5 `dropDeadAllocPlaceholders` | `≼` ([below](#the-refinement-that-admits-illegal-behaviour-before)): `Sem` gives the address-0 placeholder an `undefined` pointer (`Sem.placeholder`), and a pointer derived from it that nothing reads is a formation like any other. A field pointer of an `undefined` pointer is `undefined` whether or not the field has an offset (`Sem.undefField`): Sema leaves such pointers of its placeholder whose type names a field of an optional's or error union's payload, or of a packed struct at a big-endian target. No equality: an index of such a formation is still checked where it runs | one generic kernel theorem (`Drop.execFunc_drop_ub`) plus the native obligation `Drop.dropOk .ub`; moves from `trusted-Canon` to `ub-refined-Canon` ([below](#generic-drop-theorems-and-native-binding)) |
| `dropDeadRuntimeLanePtrs` | `≼` ([below](#the-refinement-that-admits-illegal-behaviour-before)). Neither `=` nor `⊑`: `Sem` checks an item pointer's index where the pointer is formed, so the function before is `.illegal` for an index past the vector's count and the function after is not ([kernel-checked](../tests/roadmap/air-semantics/CanonDrop.lean)) | the theorem and the obligation of the row above; moves from `trusted-Canon` to `ub-refined-Canon` ([audit](architecture-audit/canon-drop-rewrites.md)) |
| 7 `sinkPastChecks` | neither: a run that is `.illegal` at the pointer formation before the rewrite panics at a check after it ([kernel-checked](../tests/roadmap/air-semantics/CanonSink.lean)). What holds is `≼`, and only past instructions that leave the frame and the memory alone: past a call it fails for some oracle ([below](#moving-a-pointer-formation-later)) | one generic kernel theorem without an obligation (`Sink.execFunc_sink`, over the walk `Walk.execFunc_walk` of a list rewrite) plus the native comparison `CanonCertificate.sinkBound`; where it binds, the rewrite leaves `trusted-Canon` for `ub-refined-Canon` ([audit](architecture-audit/canon-sink-rewrite.md)) |
| 1 `forwardReadOnlyCopies` | a copy read whole, by its fields (of a struct, a tuple or a union, `packed` ones too) or by the length of a slice: refinement (`⊑`), for every oracle, argument list and full memory. No equality: the function before is stuck where the copied value is not of the copy's type ([kernel-checked](../tests/roadmap/air-semantics/CanonCopies.lean)). A slice's item is not in the copy: the rewrite leaves its pointers and loads alone (`s[i].f`). A copy with another use is a block, which moves every later block ([§Locals](#locals)), and the rewrite leaves it alone | one generic kernel theorem (`Copies.execFunc_forward_le`, [below](#forwarding-read-only-copies)) plus the native binding `CanonCertificate.copyBound`, which takes the rewrite off a function's `trusted-Canon` line where it holds |

Where every rewrite that fired on a function is bound, its certificate states its theorem about the decoded
**raw** AIR as well ([below](#the-theorem-about-the-exported-function)). Every rewrite has a generic theorem: `=` for `laneElemPtrs`, `versionTags`, `argRanks`,
`errTraces`, `boolOps`, `renumber` and the duplicates of `dropTrueChecks`; `⊑` for its `0 <= x` checks and for
`forwardReadOnlyCopies`; `≼`, on a report line of its own, for `itemReads`, `dropDeadRuntimeLanePtrs`,
`dropDeadAllocPlaceholders` and `sinkPastChecks`. `CanonLines.stepTheorems` lists the steps of the pipeline
(`Raw.rewrites` and `renumber`) with their theorems, by resolved name, and its check fails for a step without
a row. The theorem holds for every function; that a fired rewrite is an instance of it is checked natively for
the function at hand (`CanonCertificate.boundRel`).

No rewrite of the tracked AIR is trusted: the `trusted-canon` section of
[`census.json`](../tests/roadmap/air-semantics/census.json) is empty, and `census.py` rejects an entry in it, an
accepted rise included. The gate for a function is the same: one with a rewrite that no binding holds for is
outside the certificate fragment (`Certificate.fragment`: *a canonicalizer step without a theorem*).

Each certificate's report names, for every function of the program, the rewrites that fired on
it, as a line ``* `<fn>` trusted-Canon: <passes>`` (or `none`), in pipeline order. `Raw.canonicalizeTraced`
compares each rewrite's whole `RawFunc` output with its input, so any change counts, and
`renumber` fires whenever it moves an ID; it keeps each fired rewrite's actual input and output
(`CanonTrace.steps`, and `input` for `renumber`). Where the decoded input and output are bound,
the relation of the binding (`CanonCertificate.boundRel`), whichever rewrite made them, decides
the line (`CanonCertificate.reportLines`): an equality (`renumberBound`, `boolOpsBound`,
`dupBound`) or a refinement `⊑` whose function before is stuck only on values Sema's typing
excludes (`trueChecksBound`, `copyBound`) takes the rewrite off; a binding only up to `≼` (`ubDropBound`,
`sinkBound`) moves it to a second line ``* `<fn>` ub-refined-Canon: <passes>`` (a report has
these lines only where some function has such a rewrite;
[below](#the-refinement-that-admits-illegal-behaviour-before)). The rewrite stays on
`trusted-Canon` where no binding holds or where its input or output does not decode, and the function then has no certificate; a function the translator gives no trace fails
the certificate closed. The line covers `Canon.lean` only: the cross-file renaming of anonymous
declarations (`Anon.lean`, on the JSON text before parsing) and the error-table merge stay in the
trusted base for every function ([§Trusted base](#trusted-base-of-a-certificate)).

#### The theorem about the exported function

A certificate proves its theorems about the canonical functions (`source_<i>`), then, for each certified
function, the final one again about the function as exported (`<f>_raw`, section "The exported functions" of the
certificate; `RawCertificate.extend`, `Air2Lean/CanonChain.lean`). *Exported* means decoded
(`normalizeCanonical`) and not yet rewritten: `raw_<i>`. The decoder gives the raw tags their meaning, so there
is no earlier function that `Sem` could run; it is `partial` as well, so that the kernel cannot evaluate it.
`RoundTrip.lean` compares `rawProgram` with the decoded golden AIR.

* **Per function**, the rewrites that fired become a list of `Sem.Step`: one constructor per generic theorem,
  with the IDs, the renaming or the types that it needs. `Step.chain` applies the steps and checks each
  theorem's obligation. The kernel evaluates it on the two quoted functions (`raw_steps_<k>`, by `cbv`), and
  `Step.bound_of_chain` composes the generic theorems to `raw_bound_<i>`: the function before is bound to the one
  after under every call oracle that keeps `Oracle.CellFree`. The steps are hints: wrong ones do not check.
  The equation lemmas that `cbv` needs are proved once, in `Air2Lean/CertEquations.lean`, which these certificates
  import; without it each certificate would prove them again (minutes).
* **Per program**, `run_linked` and `runConc_linked` lift that to the two programs' own runs, on names closed
  under calls (`closed_of_calls`, calls through a pointer included) whose step policies agree (`rawPolicies`; the
  loops and calls of a function decide where a run costs a step). The two programs also need the same functions
  behind their pointers and the same answers of the registry's models (`rawAlike`, `Sem.Alike.of_shells`): their
  functions differ in the bodies only, and with a registry both have the same models, the same oracle and the same
  direct calls of them with the same types. Concurrent functions need the same environment behind the open types too,
  and the same calls of these types (`rawOpen`, `Sem.openCall_of_shells`).
* **The statement** is the canonical theorem's with `rawProgram` for `program`, in the weakest relation of the
  function and its callees: the same statement for `=`; `⊑` where a check or a copy was dropped; and for `≼`
  "the exported function's run is illegal, or `⊑`". The section lists the relation of each function.

A function has no `_raw` theorem, and the section says why, where a rewrite of it or of a callee has no
binding (its `trusted-Canon` line), or where the rewrites changed a step policy. Neither has one whose values with
undefined parts are carried as bytes, or which reads a word for an `undefined` pointer: `Sem.carryProgram` and
`Sem.undefPtrProgram` have no theorem, so `rawProgram` holds that function after the
pass. Nor has a function outside `Zig.ConcM` that can call the environment through a pointer. A program where
`rawAlike` does not hold has that reason for each function. The section never costs a certificate its other theorems
(`tests/roadmap/air-semantics/RawReasons.lean`, `lake env lean --run`). The theorems over all schedules
(`whole_sound`) are about the canonical program.

#### Live-ID and memory boundaries

The earlier proposed live-renumbering statement used the same arbitrary oracle:

```text
execFunc o before args = execFunc o after args
```

That equality is false in the current interpreter. An unrestricted `Sem.Oracle` can
return `Sem.Value.cell 11`, naming a caller's register-local slot. A seven-instruction
caller binds its pointer parameter at 10, allocates slot 11, stores `false` then `true`,
calls a pointer identity function, and loads and returns through its result. Renumbering
moves the local to slot 1; the same oracle still returns cell 11. The
[kernel regression](../tests/roadmap/air-semantics/RenumberOracle.lean) proves non-equality
for every initial memory, pointer argument and identity-record array. Separate checks
parse the actual JSON, validate references and both programs with the identity callee,
and bind the complete normalized functions. This witnesses the per-function arbitrary-oracle
obstruction; it makes no claim of native Zig or whole-program identity-callee misexecution.

The [approved direction for live IDs](https://github.com/riventic/air2lean/pull/394#issuecomment-6197911477)
is a general oracle contract: results do not leak the caller's register-cell names, with a
once-for-all proof for the program's least-fixpoint oracle. It is implemented as
`Renumber.Oracle.CellFree` (on arguments that hold no address of a register local or of a
read-only copy, `Value.noCell`, a call's value holds none either) and proved for `run p` and `runOn p names` (`run_cellFree`, `runOn_cellFree`,
by fixpoint induction). The statement ([below](#generic-renaming-theorem-and-native-binding)) is:

```text
Inj ρ → Oracle.CellFree o → execFunc p o (renFunc ρ f) args = execFunc p o f args
```

The contract is not a premise. A certificate's final statements (`_run`, `_eq`, `_sound`) are
about the program's own oracles (`run`, `runOn`), which keep it. A `_step` theorem stated for
an arbitrary oracle transfers to the function before `renumber` only for an oracle that keeps
the contract. A `_view` theorem is about `execFuncV`, which `execFunc_rename` does not cover;
only its `_step`, through `SemView.execFunc_view` (memories equal up to read entries), transfers.
An external call model would have to prove the contract before `execFunc_rename` applies to it. The
debug-definition step (`CanonSem`) keeps its stronger equality for every arbitrary oracle,
since it changes no live register cell, operand or branch target.

Copy elimination has a full-memory boundary of its own. A copy that is read by whole `load`s only
is no block (`Sem.copyAlloc`, [§Locals](#locals)), so forwarding it leaves the memory alone. A copy
whose field pointer is read is a stack block; its allocation history remains after the frame is
freed, and deleting a `load` changes the recorded read footprints and clocks. For it the
[placement obstruction](#locals) remains even without calls. A later part that forwards such a copy
needs a relation of the two memories; the debug-only step below avoids changing effects.

#### Generic debug-definition-ID theorem and native binding

`Raw.renumberTraced` factors the existing numbering pass into its live-ID/operand rewrite
and a final `Raw.numberDebugDefs` rewrite. The ordinary translator and the certificate path
use that same pipeline. The final step changes only definition IDs of `.line` and `.dbg`,
including nested bodies. `dbg_inline_block` becomes an ordinary block and keeps its live ID.

`Air2Lean/CanonSem.lean` proves once that erasing those debug definition IDs preserves
`Sem.execFunc`, including register-allocation classification and the complete memory result.
This is a compiler-correctness equality about the existing definitional semantics, not a
program judgment, client proof walk or second proof framework. It adds no tactic, axiom,
oracle restriction or per-module semantic rule.

One structural debug-ID map covers arbitrary renaming functions; erasure is its
constant-zero instance. The general composition theorem proves that mapping debug IDs
preserves erasure. `DebugIds.execFunc_mapDebugArray` states the complete execution equality
once for every function and map. Re-proving this theorem for data defined by the same map
adds no assurance about the actual Raw pipeline, so there are no generated per-case Lean
modules, proof instances, metadata pools or a second Func printer.

`--canon-certificate` checks the actual normalized snapshots and prints only compact JSON
native evidence to stdout. `CanonCertificate.checkBindings` applies the debug-ID map with
the actual `Raw.renumberTraced` offset to each complete before-function and structurally
compares the result with the actual after-function. Locally scoped derived `BEq` instances
include every operation and Func field; no lossy `Repr` comparison is used. This per-item
obligation remains native evidence under TRU-02, not a kernel proof of decoding,
normalization or the snapshot connection. The emitter/checker is excluded from the
kernel-checked stage's source components.

`scripts/gen-integrity.py certify` checks every existing translation case, including cases
that share a generated-module path. With `--canon-certificate-with-source`, the translator
prints the same compact evidence line followed by the Lean source from that translation.
The checker splits stdout at the first newline and compares the remaining bytes to the
retained module using the case's comparison policy. Both certificate modes return before
any program, template or sidecar write. Only Main parses the configuration.
Every native result must have the exact evidence schema and is retained
with its actual case. The existing Assurance checker freshly replays the generic
`CanonSem` module once, binding its actual artifact and explicit generic theorem roots.
Native JSON is never an Assurance theorem. No success cache, new audit pipeline or duplicate
tracked AIR snapshots are introduced; ordinary identity attestation keeps its existing scope.

The official full build runs this phase unconditionally. CI runs it once in the inputs
row. Causal controls reject a changed live ID, nested body, layout, global initializer,
function metadata or offset, including one wrong item after valid items. The checked
cases must exercise a real debug-ID change. No case supplies a hand-written proof or rule.
Existing historical/handwritten generated-module exceptions retain their explicit status
in gen-integrity.

The equality can be **vacuous when both executions are stuck**, including operations
outside Sem's fragment and unresolved references. It proves neither defined execution
nor that a function is inside the semantic fragment. The historical 2,421-function native
cohort is not such a coverage count; the narrower emission-certificate fragment is not a
classifier for all of Sem, and no unsupported count is inferred.

The debug-ID mapping, renaming and other rewrite theorems below are kernel-checked. The
certificate report relies on TRU-02 for normalization and binding the actual Raw snapshots to
these theorems. Rewrites without a binding remain trusted. The interpreter retains SEM-06 and
the existing memory-model premises. V01/V02 remain open.

#### Generic renaming theorem and native binding

`Air2Lean/Renumber.lean` proves once, for every function `f`, every injective renaming `ρ` of
instruction IDs, every argument list, the full memory and every oracle that keeps
`Oracle.CellFree`, that `renFunc ρ f` (every instruction ID, operand reference, branch target and
nested body renamed) has the same `Sem.execFunc` result as `f` (`execFunc_rename`). The proof is
a simulation over the definitional semantics: the renamed run's frame and SSA environment are
the original ones with every register-cell name mapped by `ρ`. A register local's address only
reaches `load` and `store` (`regAlloc`), and a read-only copy's only its `store`, casts and the
`load`s through them (`copyAlloc`), so every other operand holds a value without such an address
(`InvEnv`, `execBody_flow`), and both runs compute the same values (`execBody_sim`).
`execFunc_rename_run` and `execFunc_rename_runOn` instantiate it with the program's own oracles.
Like `CanonSem`, this is a compiler-correctness equality about `Sem`, not a program judgment,
tactic, axiom or premise.

The per-function obligation is native evidence under TRU-02, computed on the certificate path
(`--air-certificate`) in `Main`: `Raw.CanonTrace.input` keeps `renumber`'s input, and
`normalizeTraced` decodes it with the same `normalizeCanonical` as the canonical function.
`CanonCertificate.renumberBound pre canonical` pairs the instruction IDs of both (in
`Func.allInsts` order), builds `ρ = Renumber.zipRen pairs`, and checks that no two pairs share a
target (so `ρ` is injective, `zipRen_inj`) and that `renFunc ρ pre` is structurally equal to the
canonical function (`sameFunction`, every field). The pairing is only a guess for `ρ`: a wrong
guess fails `sameFunction`, so soundness rests on the final comparison alone. Where the check
holds, the report drops `renumber` from the function's `trusted-Canon` line; where it fails or
`pre` does not decode, `renumber` stays listed (fail closed). In the 13 committed examples it
holds for all 124 functions. `tests/roadmap/air-semantics/CanonBinding.lean` has the causal
controls: a collapsed ID, a changed operand or changed metadata does not bind.

The binding is **per function, inside the certificate's program**. `execFunc_rename` relates the
function's body before and after `renumber` within one program: the canonical one. Its other
functions (reached through the oracle) are canonical, and so are its tick policies
(`Program.ticked`, `entryTicked`, computed from every body by `memoryFunctions`,
`concFunctions` and `callGroups`). Each callee's own `renumber` is bound on its own line.

The whole-program statement is `RenumberProgram.run_renumber` (and `runOn_renumber`): if every
function of `q` is the function of `p` at the same place renamed by an injective map, then
`run q = run p`. It rests on three generic facts in `Air2Lean/SemRewrite.lean`, stated for any
body rewrite: a body reads its program only through the tick policy (`execBody_prog`,
`execFunc_prog`); the policy analyses read each function only through its name, globals, types
and local memory, sync and callee facts (`tickPolicy_map`); and a rewrite that keeps the
policies and each function's execution keeps `run` (`run_map`, by the least-fixpoint
characterization in both directions). For renaming, the sync and callee facts are proved
(`syncLocally_ren`, `callees_ren`, `calleesOf_ren`), on top of one effects lemma for every
operation (`effectsIn_renOp`) and the instruction list of a renamed function
(`allInsts_renFunc`). `renFlat` renames shuffle-mask values too: with an instruction reference
in a mask (which `Raw.validateRefs` rejects), an unrenamed mask would let the escaping-alloc
analysis see a different local.

The local memory fact is proved too (`usesMemoryLocally_ren`): renaming keeps each analysis of
`Memory.lean` up to the renaming (`placeRoots_ren`, `usesEscapingAllocs_ren`,
`deadUndefStores_ren`, `undefAllocs_ren`, `byteLocalOk_ren`, `escapingAllocs_ren`), from one
lemma per named instruction test (`Inst.usesPlaceOf`, `Inst.leavesBody`,
`Inst.overwritesLocal`, `byteLocalUseOk`, `Func.usesMemoryAt`, ...). So `run_renumber` has no
hypothesis beyond the injective renaming, and only the native binding of `renumber` stays under
TRU-02.

#### Generic drop theorems and native binding

Five rewrites drop instructions: the two dead-code passes, `forwardReadOnlyCopies` (its own
theorem, [below](#forwarding-read-only-copies)), `itemReads` and `dropTrueChecks`, each with the debug instructions that name a dropped one.
`Air2Lean/SemDrop.lean` states once what dropping does to `Sem.execFunc`, for every function `f`,
every set `D` of instruction IDs, every argument list, the full memory and every oracle.
`Drop.dropFunc D F f` is `f` without the instructions whose ID is in `D`, and without those that
`F` names, which go with a value (`Drop.Fold`): an item pointer folded with the instruction
after it into one item read at that instruction's ID (`.pair`: `slice_elem_val` or
`ptr_elem_val`, as `F` says), or a pointer formation that goes alone (`.alone`), nested bodies
included. The relation is a parameter (`Sem.Rel`: `.eq`, `.le`, `.ub`), and each theorem is the
simulation at one value of it.

* `Drop.execFunc_dropDebug`: if `D` names only debug instructions (`line`, `dbg`) and `F`
  nothing, then `execFunc p o (dropFunc D F f) args = execFunc p o f args`.
* `Drop.execFunc_drop_ub`: if, besides those, `F` names item pointers that are folded with the
  `load` directly after them under the fold's side conditions, and pointer formations
  (`Sem.makesPtr`: an item pointer, a pointer to a lane, a field pointer, pointer arithmetic, a
  pointer cast, Sema's placeholder) that nothing after them names, then `execFunc p o f args ≼ execFunc p o (dropFunc D F f) args`
  ([below](#the-refinement-that-admits-illegal-behaviour-before)): where the function before
  returns or panics otherwise than by illegal behaviour, the function after has the same outcome
  (`Drop.execFunc_drop_ub_eq`).

Both are one simulation (`Drop.execBody_drop`): the two runs have the same frame, a dropped
debug instruction continues, a folded pair is the step
of `SemItem`, and a formation that goes alone is a silent step (`Sem.Silent`,
`Sem.evalMem_silent`: stuck, illegal, or a value with the memory unchanged, whatever its result
type is). After either the run before binds the pointer and the run after does not, so both
require that nothing after names the pointer, and `Air2Lean/SemFree.lean` proves once that a
body runs the same in two environments that differ only at an ID it does not name
(`Sem.execBody_off`).

The per-function obligation is the decidable `Drop.dropOk r D F T f`:

* every instruction with an ID in `D` is a debug instruction;
* every kept `alloc` is a register local ([§Locals](#locals)) after the rewrite exactly when it
  was one before. `Sem.regAlloc` reads the whole body, so a dropped item pointer that takes a
  kept `alloc` as its index would turn that `alloc` from a block into a register local;
* a fold is admitted only for `.ub`. The pair is an item pointer and a `load` of it; the base's
  static type is a slice exactly when the fold reads a slice item; the item pointer's type is a
  plain or nullable pointer (`Func.ptrTy`; the item pointer of a C pointer is `allowzero`) whose
  pointee has the size of the loaded type, with the alignment the item read loads with (`Drop.foldOk`, the hypotheses of the steps); and the rewritten rest of the body
  does not name the pointer (`Sem.freeBody`);
* an instruction that goes alone is admitted only for `.ub`. It makes a pointer (`Sem.makesPtr`), it has
  its type in `T`, and the rewritten rest of the body does not name it (`Drop.aloneOk`). Its
  result type is not constrained;
* for `.ub`, every kept instruction has its type in the table `T`. This is the environment-typing
  invariant: the simulation keeps "every bound ID is bound at its type in `T`", which gives the
  step the base's type. `T` is a parameter that the obligation checks, not a trusted input.

`Raw.itemReads` does not check the fold's types, so the obligation is what makes the binding fail
closed: a pair whose `load` has another size than the pointee is folded by the rewrite and
rejected by `dropOk` (a control in `CanonDrop.lean`).

`Sem` gives Sema's placeholder a value, an `undefined` pointer, and nothing is assumed about it: a
field or item pointer of it is `undefined` again, a comparison of it is `.unspecified`, and an access
through it is illegal behaviour. So the function before `dropDeadAllocPlaceholders` runs through its
placeholders, and `≼` says something about each of its paths (`CanonDrop.placeholder_before`).

`CanonCertificate.dropBound r pre post` is the native binding (evidence under TRU-02, like
`renumberBound`). It guesses the rewrite: the IDs that `pre` has and `post` lacks are folded
(for `.ub`, where the `load` of one is an item read in `post`), go alone (for `.ub`, any other
pointer formation whose base stays) or are dropped, and `T` is each
instruction's own type in `pre`. Then `Drop.dropOk r D F T pre` holds, and `dropFunc D F pre` is
structurally equal to `post` (`sameFunction`, every field); a wrong guess fails one of the two.
`tests/roadmap/air-semantics/CanonDrop.lean` runs it on the actual output of
`Raw.dropDeadAllocPlaceholders`, of `Raw.dropDeadRuntimeLanePtrs` and of
`Raw.itemReads` on a pointer pair and a slice pair (all bound to `≼`, not to the refinement), and
has the causal controls (a changed operand, changed metadata, a dropped live instruction, a changed
register classification; for the fold a changed index, the wrong kind of item read, a `load` of
another size and a later reader of the pointer; for a formation that goes alone a later reader, a
reader in a nested body, and an unread `load`, which is no formation).

A rewrite skips debug information (`Raw.isDbgTag`): `Raw.itemReads` folds a pair also where a
source line stands between, and `dropFunc` folds only neighbours. `Drop.execFunc_noDebug`
(`Air2Lean/CanonDebug.lean`) says once, for each of the three relations and every two functions,
that what holds between the functions without their debug information holds between the
functions. `CanonCertificate.boundRel` therefore compares the two functions as they are, and
where no binding holds, both without their debug information. The obligation (`Drop.noDebugOk`,
`dropOk .eq`) is evaluated on each function: an ID that names debug information and a live
instruction, or an `alloc` that changes its class with a debug use, leaves the rewrite trusted.

The certificate path checks the snapshots around each rewrite in `Raw.canonicalizeTraced` with
`CanonCertificate.boundRel`. For example, on the 0.15.2 goldens `lists.allocatorWord` has an adjacent
pointer and load and its `itemReads` appears on `ub-refined-Canon`. The whole-array loads in
`slices.localArr` and `layout.wordByte` stay, each with its `array_elem_val`: for a fold no relation
holds, not even `≼`. The function before reads every item and the function after one, so the race
record differs: another thread's write of another item races only with the function before
([kernel-checked](../tests/roadmap/air-semantics/CanonConc.lean), for a concurrent function too).
`layout.lowByte` on 0.16.0 and 0.17.1 has no `itemReads` line: its item pointer has
alignment 4 where the item read loads with 1, and the rewrite and `Drop.foldOk` share that condition
(`itemPtrAligned`).

`dropDeadRuntimeLanePtrs` is covered by `Drop.execFunc_drop_ub` and by nothing stronger. The
dropped `ptr_elem_ptr` reads a live vector
pointer, and `Sem` checks its index against the vector's count where the pointer is formed
(`Sem.checkCount`): for an index past the count the function before the drop is `.illegal` and
the function after returns (`CanonDrop.lanePtr_not_refined`). For an index inside the count both
return (`CanonDrop.lanePtr_in_range`). The
theorem is general: any pointer formation that nothing reads may go, and the rewrite's output is
one instance (`CanonDrop.lanePtr_ub`). The same eager check made
`itemReads` change `Sem.execFunc` when the `load` was not directly after its item pointer
(`CanonDrop.itemReads_not_preserved`); the rewrite now folds only such an adjacent pair. On an
adjacent pair it is still no equality: the function before forms the item pointer from its base
(`Zig.ptrProject`, illegal behaviour for a base outside its block), and the folded
`ptr_elem_val` does not (`CanonDrop.itemReads_adjacent_not_preserved`). All are in
[the audit report](architecture-audit/canon-drop-rewrites.md).

#### The refinement that admits illegal behaviour before

Three rewrites are neither an equality nor a refinement in `⊑`, because the function before the
rewrite reaches illegal behaviour that the function after it does not reach, or reaches later:
`dropDeadRuntimeLanePtrs` (the dropped pointer's index check), `itemReads` (the dropped pointer's
formation) and `sinkPastChecks` (a formation moved past safety checks: illegal at the formation
before, a panic at a check after). `Air2Lean/SemUb.lean` states the relation that holds for them
once:

```
x ≼ y   iff   on every frame and memory, x is stuck, x is .illegal, or x and y have the same
              outcome (value, error and memory)
```

at the three levels of `Sem` (`Sem.UbR` for `Zig.Result`, `Sem.UbM` for `Zig.MemM`, `Sem.Ub` for
bodies). A run before the rewrite that is free of illegal behaviour and not stuck is the run
after it; `=` and `⊑` both imply `≼` (`Ub.of_eq`, `Ub.of_le`). The module has the rules a body
simulation needs: reflexivity, transitivity, `bind`, `if`, the lifts, a step that is stuck or
illegal on every memory and so is below every computation whatever follows it (`UbM.absorb`,
`Ub.absorb`), a silent step before and none after (`UbM.silent`, `Ub.silent`: a step that is
stuck, illegal, or a value with the memory unchanged, which a rewrite may drop when nothing
reads the value), and the loop rule `Ub.loop`. The
loop rule is proved by fixpoint induction with the relation's admissibility in its left argument
(`Ub.admissible_left`); it is not an instance of the monotonicity of `Zig.loop`, because
`.illegal` is not the bottom of the order.

`≼` is weaker than `⊑` in one respect that matters for a claim: a theorem about the function
after the rewrite says nothing about illegal behaviour of the function before it. So a rewrite
bound only up to `≼` leaves the `trusted-Canon` line for a line of its own, `ub-refined-Canon`
(decision of 2026-12-17, option C, taken under the maintainer's standing instruction to proceed
on a recorded recommendation and reported for veto; PR record in `assurance/register/V02.md`).
The line is derived from the relation of each binding (`CanonCertificate.boundRel`), one
mechanism for every `≼` rewrite, not from a list of rewrites. A claim that needs `⊑` (no illegal
behaviour, carried from the canonical function to the native one) treats both lines as trusted;
a claim that only needs the outcome of a run free of illegal behaviour (correct if returned)
treats only `trusted-Canon` as trusted. The options not taken: keeping every `≼` rewrite on
`trusted-Canon` (A: the proofs then remove nothing from the trusted base of any claim), and
taking it off silently (B: a claim of no illegal behaviour about the function after the rewrite
would then appear to cover the function before it, which may be `.illegal` where the one after
is not). A `≼` binding whose function before is stuck at the step (a lane pointer that is not
formed from its vector) says nothing about that run and stays trusted
(`CanonCertificate.ubDropBound`).

`Air2Lean/SemItem.lean` has the step of `itemReads` in this relation, for every function,
environment and memory:

* `Sem.itemRead_ptr_ub`: `%x = ptr_elem_ptr(p, i)` then `load(%x)`, against `ptr_elem_val(p, i)`,
  for a pointer base;
* `Sem.itemRead_slice_ub`: `%x = slice_elem_ptr(s, i)` then `load(%x)`, against
  `slice_elem_val(s, i)`;
* `Sem.projectTo_ub`: forming a pointer and continuing is below continuing with the projected
  pointer (the formation only adds illegal behaviour), which both use.

Their hypotheses are the step's side conditions, all static facts of the function's types: the
environment binds the base at a type `t` that is a pointer (or a slice) with a known alignment
`a`; the item pointer's type is a plain or nullable pointer whose pointee has the size of the
loaded type; and the item pointer's alignment is `min a (the loaded type's ABI alignment)`, which is the
alignment `ptr_elem_val` loads with (`Sem.itemLayout`). `Raw.itemReads` checks only the alignment
(`itemPtrAligned`), so the binding of the rewrite checks all of them and fails closed
(`Drop.foldOk`). They are satisfiable:
`CanonDrop.adj_step_ub` is the instance of `Sem.itemRead_ptr_ub` on the function of the fourth
boundary. The third pattern of the rewrite (`load` then `array_elem_val`) is outside `Sem`
(array values).

The simulation of `SemDrop` carries the steps through a function
(`Drop.execFunc_drop_ub`, [above](#generic-drop-theorems-and-native-binding)), with `≼` as its
third relation. `CanonDrop.adj_ub` and `CanonDrop.slice_ub` are its kernel-checked instances on a
pointer pair and a slice pair: the obligation `Drop.dropOk .ub` holds for both, and the function
before the fold is below the function after it for every program, oracle, argument list and
memory. `CanonDrop.lanePtr_ub` is the instance on the output of `dropDeadRuntimeLanePtrs`.

#### Moving a pointer formation later

`sinkPastChecks` moves a pointer formation past the safety checks directly after it, towards its
first use. Its
theorem is in `Air2Lean/SemSink.lean`, in two parts.

*The walk.* `Walk.func g f` applies a rewrite `g` of one instruction list at every suffix of
every body of `f`, nested bodies first. `Walk.execFunc_walk` proves once, for each of the three
relations `r` (`Sem.Rel`: `=`, `⊑`, `≼`), that if `g` is in `r` on every list, in every
environment and every context that runs `f` with some body (so `g` may read `f`'s types), and
keeps the register classification of `f`'s `alloc`s (`Walk.keeps`), then `execFunc f` is in `r`
to `execFunc (Walk.func g f)`. It is the congruence of the relation for the whole body structure
(`execBody.induct`, loops by `Rl.loop`); a rewrite of this shape supplies only its step on one
list. `Walk.keeps g f` is a check of `f`: each `alloc` in a body that runs is a register local
after the rewrite exactly when it was one before. A rewrite that only moves instructions keeps
every list's classification (`Walk.keeps_of_count`), so it has no obligation; one that drops
instructions can drop the use that kept an `alloc` in the memory, and its binding runs the
check.

*The step.* `Sink.sinkHead f S` moves the head of a list, if it makes a pointer
(`Sink.makesPtr`: a pointer formation, `Sem.formation`, or a pointer cast, `Sem.ptrCast`: a
`bitcast` to a plain or nullable pointer type, `Func.ptrTy`) and its ID is in `S`, past the
longest prefix of the rest that it may pass (`Sink.passable`): instructions that do not name it, do
not bind one of its operands, and are debug information, a safety check (`Sem.checkBody`: one
`cond_br` whose `then` body is one `br` and whose `else` body starts with `unreach`, `trap` or a call of a panic handler) or a quiet
operation (`Sem.quiet`: a comparison, an integer, boolean, optional or error-union operation, a
pointer formation).
Each of these leaves the frame and the memory alone (`Sem.Still`), and the formation is silent
(`Sem.evalMem_silent`; a cast by `Sem.evalMem_ptrCast_silent`: it checks the address and the
alignment, and writes nothing): where it has a value before those instructions it has the same
value after them, and where it is illegal the list before is (`Sink.execBody_sinkHead`). The cast
is needed because Sema forms a C slice's pointer in two steps, a `ptr_add` on the `[*c]T` and a
`bitcast` of the result to `*[n]T`, both before the null check (`slicelen.readCPrefix`,
`slicelen.cPrefixPtr`), and the pass moves both.

`Sink.execFunc_sink` is the result, for every function, every set `S`, argument list, memory and
oracle: `execFunc f ≼ execFunc (Sink.sinkFunc S f)`. It has no obligation, because an instruction
that may not move stays where it is. The native binding `CanonCertificate.sinkBound pre post`
guesses `S` (the instructions that come later in `post`) and compares `Sink.sinkFunc S pre` with
`post`, every field; a move that the theorem does not cover fails the comparison.
`tests/roadmap/air-semantics/CanonSink.lean` binds the actual output of `Raw.sinkPastChecks` on a
C pointer's `ptr_add`, alone and with the `bitcast` of its result, and has the controls (a cast to
an integer, a cast to another type after the move, a cast moved past a store, a call or its
reader, or moved earlier; a store, a load, an `alloc`, a loop, a call, a reader,
a block that is no check, a moved `load`, an operand bound between: all rejected; the rewrite
itself keeps a formation before a call, a `load` and a store, and its table of passed tags is
the decoded tags of the theorem's class).

Two kernel-checked boundaries, for every program (`CanonSink.lean`):

* `CanonSink.sink_not_refined`: no refinement in `⊑`. With a base outside its block and a
  failing check the function before is `.illegal` and the function after panics.
  `CanonSink.cast_not_refined` is the same for a moved cast (of a null C pointer).
* `CanonSink.call_not_ub`: past a call the move is not `≼` for every oracle. `Zig.ptrProject`
  reads the base's block in the memory, an oracle is any memory step, and after one that takes
  the block away the formation is illegal where it had a value before. So `Raw.sinkPastChecks`
  moves a formation only past instructions that leave the memory alone (`Raw.sinkPassable`:
  debug information, safety checks and the raw tags of `Sem.quiet`) and stops before anything
  else, and the binding rejects such a move
  ([audit](architecture-audit/canon-sink-rewrite.md)).

Not covered, and rejected by the binding: a moved `bitcast` to a slice (no `Func.ptrTy`; no tracked
function has one), a debug instruction of the moved pointer between it and its use (the pass puts
it after the pointer, `Sink.sinkHead` before), and a safety check that `Raw.checkCond?` accepts
and `Sem.checkBody` does not (its `else` body ends in `unreach` but starts with something other
than a panic, or calls a panic handler outside `Sem.panicOf?`). The formation of a C pointer is `Zig.ptrProject`
(row *C and `allowzero` pointers*): out of its block it is illegal behaviour in the function
before, where the function after can panic first; the theorem holds for a plain base too
(`CanonSink.sinkAt_ub`).

#### Forwarding read-only copies

`forwardReadOnlyCopies` drops a copy `a = alloc; store(a, y); b = bitcast(a)` and every `load` of
`b`, and reads `y` instead. `Air2Lean/SemCopies.lean` states it on the decoded function:
`Copies.fwdFunc D f` is `f` without the read-only copies (`Sem.copyAlloc`) whose `alloc` is in `D`,
their stores, casts, loads and debug instructions, every other operand renamed from a dropped
`load` to the instruction whose value the copy holds. `Copies.execFunc_forward_le` proves once, for
every function `f`, set `D` that meets the obligation, program, argument list and oracle and the
full memory:

```text
fwdOk D f = true → execFunc p o f args ⊑ execFunc p o (fwdFunc D f) args
```

The memory and the placement of every other block are equal, since neither side has a block for the
copy. The obligation `Copies.fwdOk` is a check of `f`: no dropped ID or copied instruction is bound
again where the copy is in scope, a copy is used only after its `store` and in the scope of its
`alloc`, no branch target is a dropped instruction, and each kept `alloc` that runs has the same
class (register local, read-only copy, block) before and after. The proof is a simulation over
`Sem.execFunc`'s own recursion with one role per dropped instruction (`Copies.Role`, `Copies.Inv`):
the environment after the rewrite holds, at the copied instruction, the value that the copy holds
before it. In a loop the roles hold for the iteration that binds them.

`CanonCertificate.copyBound` compares `fwdFunc` of the actual decoded input with the actual decoded
output natively (TRU-02), as for the other rewrites. It binds a copy that is read whole or through
pointers to its parts, a field or a slice's length (`Copies.proj`, `Copies.PartOf`), which are all that the
rewrite folds. `Copies.evalMem_proj` is the one step for both: before the rewrite the pointer is the address of
that part of the copy's value (`Value.ref`), after it the instruction is the part, and the two are the same
value. A field is `Sem.fieldVal` on both sides, of a struct, a tuple or a union, `packed` ones too. The length is the target's `usize` on both sides (`Value.lenAs`, `slice_len`), at 32 bits too.

One copy stays in the function: one that holds the address of another local (`const p = &x; p[0]`, where the
address of `p` is taken too), if that local would be a read-only copy itself without it. Before the rewrite the
local is a memory block, since its address is stored, and after it none. The two functions have other memories, no
relation holds between them, and `Raw.forwardReadOnlyCopies` stops there.

`tests/roadmap/air-semantics/CanonCopies.lean` has the kernel-checked boundaries: `copy_not_eq` (no
equality: an oracle returns a value of another type, and the `store` is stuck), and
`location_not_ub`, `freed_not_ub`, `escaped_not_ub` and `early_not_ub` for four rewrites that would
do more: read the source place again after a write or after a call that frees it, forward a copy that
is written through an escaped address, and move a read *through* the copied pointer up to the copy.

#### Error return tracing

The first form of `errTraces` was a data-flow pass: it followed the current trace through the body,
substituted values for resolved instructions, wrote `undefined` for a return address, and had no
theorem, since its input had no meaning in `Sem`. Two designs give that input a meaning:

* **A trace register in `Sem`**: a frame component with an arm for each operation, a trace argument
  of `execFunc` and of a traced call, and a theorem that the data-flow pass keeps the execution
  (a substitution simulation, fresh instruction IDs, and a relation of programs, since every traced
  callee gets a parameter). The arms are trusted.
* **Decoding to a local** (chosen): the table of `Raw.errTraces` states each operation in AIR that
  `Sem` interprets already. The table is trusted, and it is as large as the arms would be. There is
  no data-flow pass left that needs a theorem: the constant local is a read-only copy (`Sem.copyAlloc`),
  so `Copies.execFunc_forward_le` proves the forwarding that the old pass did by itself, and the
  generated code is the same. `Sem`, its simulation theorems and the program theorems do not change.
  The hidden parameter is a parameter on both sides of every theorem, as in the native calling
  convention, so no statement relates programs with different signatures.

The register of a backend is set while it generates code, in body order, not while the program runs.
The two agree for a `set_err_return_trace` in the top-level body before every use, the only one that
Sema writes; `errTraces` rejects every other. The evidence for the table is the native comparison of
`tests/roadmap/error-tracing` (all four Zig versions), which reads the recorded index.

#### Dropping a check that is true

`dropTrueChecks` drops a safety check and its comparison where the comparison is always true:
`0 <= x` with a constant of an unsigned type, `x <= x + y` after an `add` of an unsigned type,
and a comparison with the tag and operands of an earlier check's comparison in the same body. Its
theorems are in `Air2Lean/SemCheck.lean`.

*Which duplicates it drops.* A duplicate of integers anywhere later in the body: `Sem` compares
integers without reading the state, and the operands are instruction IDs and constants. A
duplicate of pointers only if both comparisons are in that body and every instruction between
the two comparisons is `Raw.sinkPassable`. This is why that is sound for every oracle: `Sem`
compares two pointers by their addresses (`Zig.ptrAddr`), which it reads from the memory (each
block's `addr`); the block and offset are the pointer value, bound once in the environment; the
call oracle is asked only at a call. A `sinkPassable` instruction is debug information (no
effect), a safety check (its `then` body leaves the block; its `else` body ends the run), or an
operation of `Raw.sinkPassTags`, which decode to `Sem.quiet` (`CanonSink.lean` checks the tag
list) and leave the memory unchanged where the run goes on (`Sem.evalMem_still`). So the two
comparisons read one memory and have one value. The count of instructions that are not
`sinkPassable` is taken at the comparisons, not at the checks: in `cmp; call; check; cmp; check`
the first comparison ran before the call (`CanonCheck.order_not_ub`). `CanonCheck.lean` has one
instance of each kind of `sinkPassable` instruction that its types allow between two pointer
comparisons (`pass_holds`, `pass_fails`: before and after agree for the oracle `swap`) and the
controls that the rewrite keeps a pointer duplicate past a call, load, store, `alloc`, pointer
`bitcast`, block, inline block or `slice_len`, compared before one of them and checked after it,
in another body than the first, and across or within a loop iteration past a call.

*The shared step.* `TrueCheck.execBody_dropCheck`: in an environment that binds `x` to `true`,
the list `Q ++ check :: R` runs, on every frame and memory, as `Q ++ R` runs in the environment
without that binding. `check` is a block with one `cond_br` on `x` whose `then` body is
`br(check, void)` (`TrueCheck.checkOf`; the `else` body does not run, so nothing is asked of
it), the instructions `Q` leave the frame and the memory alone and do not read `x`
(`TrueCheck.between`), and `R` names neither `x` nor the check. Each case of the rewrite then
has to supply only that its comparison is `true`.

*A comparison that is true in every environment.* `TrueCheck.AlwaysTrue f op`: the operation is
quiet and, in every environment and on every memory of `f`, stuck or `true` with the memory
unchanged. `TrueCheck.trueHead T S` is the list rewrite for the walk, for a test `T` of
operations: the head, if it is in `S` with an operation in `T` and is followed by its check in
`S`, goes with the check. `TrueCheck.execFunc_trueCheck` is the result, for every function `f`,
every `T` whose operations are `AlwaysTrue` in `f`, every set `S` with `Walk.keeps`, argument
list, memory and oracle: `execFunc f ⊑ execFunc (TrueCheck.trueFunc T S f)`.

*`0 <= x`* is the instance that `dropTrueChecks` has: a comparison `0 <= x` whose constant has an
unsigned integer type (`TrueCheck.zeroLe`) is stuck or `true` and leaves the memory alone
(`TrueCheck.evalMem_zeroLe`), so `TrueCheck.execFunc_zeroLe` follows. The native binding `CanonCertificate.zeroLeBound pre post` (`trueCheckBound` at `zeroLe`) guesses `S`
(the instructions that `post` lacks), runs `Walk.keeps` and compares
`TrueCheck.zeroLeFunc S pre` with `post`, every field.
`tests/roadmap/air-semantics/CanonCheck.lean` binds the actual output of `Raw.dropTrueChecks` for
`0 <= x` and has the controls (a signed constant, another constant, another comparison, a load or
a call before the check, a check of another condition, a later reader of the comparison or of
the check, a block that is no check, a drop that changes an `alloc`'s classification: all
rejected).

Three kernel-checked boundaries, for every program (`CanonCheck.lean`; the functions, the reasons
and the options are in the [audit note](architecture-audit/canon-true-checks.md)):

* `CanonCheck.zero_not_eq`: `0 <= x` is no equality (an `x` of another type than the constant's:
  stuck before, a return after).
* `CanonCheck.add_not_ub`: `x <= x + y` is not `≼` (an `x` of a signed type under an unsigned
  `add`: a failed check before, a return after). The comparison's sign is `x`'s type's
  (`Sem.cmpTy?`), so only an `x` of an unsigned type with the `add` at that type admits the drop.
* `CanonCheck.dup_not_ub`, `order_not_ub`: a duplicate comparison of two pointers after a call
  (the call between the checks, or between the first comparison and its check) is not `≼` for
  every oracle (one that moves a block: a failed check before, a return after). The rewrite made
  these drops before and keeps both now.

*A duplicate with only still instructions between* (`Air2Lean/CanonDupCheck.lean`, an
equality). `DupCheck.stillOp` is the class of operations that `execInst` runs by its last arm and
whose `evalMem` reads and writes no memory: every operation but control flow, `alloc`, `load`,
`store`, calls, debug information, `try`, item loads, a pointer `bitcast`, and the operations
that read or write through a pointer. It includes `slice_len`, `slice_ptr`, `array_elem_val`,
`struct_field_val`, shifts, casts and the float operations, besides `Sem.quiet`
(`DupCheck.evalMem_stillOp`). `DupCheck.dupHead S` is the list rewrite: a head comparison `x`
that its operands do not name, then instructions that may stand between (`DupCheck.pass`: debug
information, a safety check, a still operation, none binding `x` or an operand) among which a
check of `x`, then the first comparison in `S` with the same operation and operands at the same
type (`y`; a comparison at a vector type is lane-wise), the
instructions `Q` between `y` and its check (`TrueCheck.between`), the check in `S`, and a rest
that names neither: `y` and its check go. The proof carries what the run knows past the
instructions between: `x` is bound to the comparison's value `v` (or `v` is `true`, for
`x <= x + y` after its `add`, which binds no comparison), and the comparison has the value `v` on
the memory (`DupCheck.Known`; a still step keeps both); once the check of `x` has passed,
`v` is `true` (`DupCheck.checkOf_cases`: the `else` body panics). At `y`, the comparison has the
value `true`, and `TrueCheck.execBody_dropCheck` drops the check. `DupCheck.execFunc_dup` is the
result in `=`, for every function, every `S` with `Walk.keeps`, argument list, memory and oracle.
The native binding `CanonCertificate.dupBound` guesses `S` as `zeroLeBound` does and compares
the rewritten `pre` with `post`, every field: through `DupCheck.execFunc_dupTyped` below, or,
where its type table's check fails, `DupCheck.dupFunc S pre`. It binds the integer duplicates of 0.15.2's
`s[a..b]` (a `slice_len` and arithmetic between the two checks of `a <= b`), the two checks of
`i <= 3` of 0.15.2's `slices.sentinelArr` (an `array_elem_val` between, and a later item of a
constant array: the rest after the check must not name it, and only an instruction reference
names one, `Sem.freeVal`, since `Sem.operand` evaluates every constant without the environment)
and the pointer duplicates that `Raw.dropTrueChecks` drops; `CanonCheck.lean` binds one duplicate past each kind
of still instruction and rejects a repetition before the first check.

*A duplicate comparison with an operand that is no pointer, past any instruction*
(`DupCheck.execFunc_dupTyped`). A comparison reads no memory where an operand is no pointer
operand (`DupCheck.evalMem_cmp_lifted_of`: its step is a lifted result, `Sem.Lifted`): `Sem`'s
pointer arm of the comparison reads both operands with `ptrVal` before it reads memory, and
`ptrVal` is stuck on an integer constant (`Drop.ptrVal_int`, a packed struct constant
included; `DupCheck.evalMem_cmp_lifted`, every environment) and on an instruction that the
environment binds at a type that is no plain pointer: `ptrVal` reads the type that the
environment records with the value (`Sem.operandTy`), and every binding is at its instruction's
own type. So where the first comparison has the value `v`, it has `v` on every memory
(`Sem.Lifted.run_ok`), and `DupCheck.Known` carries that past any instruction (`dupTail`'s
`wide`). An instruction runs the rest of its list only in its own binding or, debug information,
in the environment it found (`Sem.execInst_congr`, by cases on every operation), so it may stand
between where it binds neither `x` nor an operand.

For an instruction operand, the walk carries the typing of the environment:
`Walk.execFunc_walk_inv` is the walk for an invariant `I` of the environment that holds of the
empty one and that each binding of an instruction of the function keeps (a test `P` of every
instruction that the body runs, `Walk.everyBody`), and needs the list rewrite only in the
environments of `I`; `Walk.execFunc_walk` is its instance for the trivial invariant.
`DupCheck.execFunc_dupTyped` takes `I = Drop.EnvT T` (every binding at its static type in a
table `T`), with the obligation that every instruction of the function has its type in `T`, and
drops a duplicate past any instruction where an operand is `DupCheck.noPtr` (an integer
constant, or an instruction whose type in `T` is no plain pointer). The native binding
`CanonCertificate.dupBound` builds `T` from the first type of each ID (`typeTable`, as
`dropBound` does) and checks the obligation; a function that binds an ID at two types fails it,
so only its duplicates with an integer constant are bound (`DupCheck.execFunc_dup`, no typing
obligation) and the others stay trusted. This binds `layout.writeTable`'s second check of `i < 3` in every
version (a store between), `slices.sentinelArr`'s second `i <= 3` at 0.16 and 0.17 (a load
between), and integer duplicates of two instructions' values past a call, a store or a load.
`CanonCheck.lean` binds a duplicate with a constant and one of two integer arguments past each of
its instructions that are not still (a call, a load, a store, an alloc, a pointer bitcast, an
empty block, an inline block with a call, a `slice_len`), compared before it and checked after
it too, and rejects one whose instruction between binds the operand or the comparison again, a
pointer duplicate past a call, and one whose operand's ID is bound at a pointer type as well.

`x <= x + y` is true only after what ran before it, and only for operands of one signedness:
`Sem`'s `add` takes its operands at the width of its type whatever their signedness, and the
comparison takes its sign and width from the static type of its first operand (`Sem.cmpTy?`,
decision 2026-12-17; before it the value's sign, audit finding 2). So it holds for an `x` whose
static type compares unsigned at the width of an unsigned `add` with an overflow check
(`DupCheck.addLe`), after that `add` returned: the recorded types (`Drop.EnvT`, which
`Walk.execFunc_walk_inv` carries) suffice, and no value typing of `Sem` is needed
(`DupCheck.evalMem_addLe`). The `add` takes the place of the first comparison: `dupTail` drops
the comparison and its check past any instruction that binds neither `x` nor the sum
(`DupCheck.execBody_addHead`), and `execFunc_dupTyped` covers both drops in one walk
(`DupCheck.typedHead`), an equality that `dupBound` binds (0.15.2 `slices.copyWithin`).

*Both kinds in one function.* `heap.PageAllocator.map` (0.14.1, 0.15.2) loses two `0 <= x` checks
and a duplicate of two integers. `DupCheck.execFunc_trueChecks` composes the two results: if the
`0 <= x` checks in `S` go first (`TrueCheck.zeroLeFunc S`, with `Walk.keeps`) and the rest is an
equality, the function before refines to the function after (`⊑`).
`CanonCertificate.trueChecksBound pre post` computes the function between, `zeroLeFunc S pre`, and
asks `zeroLeBound` of the first step and `dupBound` of the second (which is the identity where
only `0 <= x` checks go). `CanonCheck.both_le` is the kernel-checked instance, and
`CanonCheck.both_not_eq` shows that the pair is in no equality.

Not covered, and rejected by the binding: `x <= x + y` with `x` signed (`CanonCheck.add_not_ub`'s
function, which the rewrite drops: it reads only the `add`'s type), a duplicate whose operands
are both pointers, or constants other than integers (an enum tag, a float), past an instruction
that may change the memory (a call, a store, or a load, which records its access in the memory),
and a `0 <= x` whose comparison and check are separated by an instruction that is not
`TrueCheck.between`. A pointer duplicate past a call is not even `≼` (`CanonCheck.lean`,
`dup_not_ub`).

### How SEM-06 shrinks

[SEM-06](premises.md#sem-06) states that `Air2Lean.Sem` is the meaning of a decoded AIR
function. It is a premise because the meaning of AIR is Zig's compiler, not a document. It
shrinks in three steps:

1. **Now**: for a certified function, the trusted part is `Sem`'s definitions (about 750 of its
   lines, most of them a table of AIR operations to ZigLean primitives; the rest are proofs), `Canon`, `Normalize` and `printFunc` (checked
   by the round trip) — not `Check.lean`/`Emit.lean`.
2. **Raw-AIR certificates** ([§The theorem about the exported function](#the-theorem-about-the-exported-function))
   remove `Canon.lean` for each function with a `_raw` theorem: SEM-06 then speaks of the decoded raw AIR.
3. **Conformance of `Sem` itself**: `execFunc` with a concrete oracle is executable. Running it
   on the differential corpus (`tests/diff`) against native results gives the semantics the same
   evidence the generated code has today (V03), so SEM-06 rests on a small executable definition
   that is tested directly, instead of on the translator.

For a program with flagged float operations SEM-06 speaks of the lowered AIR, and none of the steps removes
`FastMath.lower` ([§Flagged floats](#flagged-floats)).

Each step is per function: a function outside the certificate fragment keeps the old trust
(the whole translator, TRU-02).

## Implementation state

### Certified functions

`--air-certificate` runs on every example whose committed `Proofs/<Ex>/Gen.lean` is the
translation of its golden AIR (`tests/golden/<ex>/air`); the certificate is committed as
`Proofs/<Ex>/AirCert.lean` and CI checks that it is current and kernel-checks it. `EXCLUDED` in
`tests/roadmap/air-semantics/test_cli.py` gives the reason for each other example (`floatops`,
`layout`, `lists`, `sync`, `threadsync`); the [census](#census) counts their functions.

Run `scripts/regen.sh --pr --only aircert --no-commit` after refreshing the goldens.
The certificate checks read the profile embedded in each schema-12 golden.
Only the separate schema-11 fixtures need the explicit legacy profile.

| Example | Certified | Theorem |
|---|---|---|
| `basic` | `scale`, `clampAdd`, `absDiff`, `tardiness`, `classify`, `weightedTardiness` (a struct parameter); `sum` (a slice parameter, a loop in `Zig.M`), `totalWeightedTardiness` (a slice of structs, a loop that passes each on) | `_run`; `sum`: `_view`, `_step` up to reads; `totalWeightedTardiness`: `_view`, `_run` up to reads |
| `errors` | `parseDigit` (an error-union return), `digitOrZero` (a call, `is_non_err`, both unwraps); `sumDigits` (a slice parameter, a loop, a `try` of `parseDigit`) | `_eq`; `sumDigits`: `_view`, `_run` up to reads |
| `options` | `find` (a slice parameter, an optional return); `findOr`, `firstIndexPlusOne` (they pass the slice on to `find`) | `_view`; `find`: `_step`, the others `_run`, up to reads |
| `recursion` | `gcd`, `fact` (self-recursive), `isEven`, `isOdd` (mutually recursive) | `_eq` |
| `pointers` | `addTo`, `swap`, `delay`, `dueOf`, `same`, `copyJob` (memory; a load and a store of a struct); `maxPtr` (an optional pointer parameter), `setOpt` (an optional stored to memory); `sumTo` (memory, register and escaping locals, a loop, a call); `addDown` (memory, self-recursive: an entry tick and a charged stack frame) | `_run` |
| `slices` | `at`, `bumpAt`, `prevItem`, `second`, `sumSlice`, `sumZ` (pointer arithmetic, item loads, loops); `colorName` (`@tagName`), `failName` (`@errorName`); `lenOr` (an optional slice parameter); `total` (passes an array's items on to `sumSlice`); `factorial`, `localArr`, `sentinelArr` (arrays: a constant, items, a sentinel); `clear`, `fill` (`@memset`), `copy`, `copyWithin` (copies); `sumMid` (a slicing), `subZ` (a slicing with a sentinel check); `bump` (a `var` global), `indexOfScalar` (a constant array read in a loop) | `_run`; `sumSlice`: `_view`, `_step` up to reads; `total`, `sumMid`: `_run` up to reads |
| `threads` | `writeFlag` (memory); `swapFlag`, `bump` (concurrent: an atomic RMW); `race`, `disjoint` (they spawn and join two threads, which get the addresses of their locals), `xchgRace` (it also stores the result of `atomic.Value(u32).init`); `claim` (a `cmpxchg` on an enum), `claimOnce` (it calls `claim`); `atomic.Value(T).init` for its two types (a result set field by field) | `_run`; `xchgRace`, `claimOnce`: `_sound`; as spawned functions: `dispatch_`; the program: `whole_sound` |
| `atomics` | `mpWriter`, `mpWriterRelaxed`, `sb`, `ww` (atomic loads and stores), `push` (a weak `cmpxchg` loop); `mpRelAcq`, `mpRelaxed`, `sbRelaxed`, `stackPush`, `twoPlusTwoW` (they set up atomic values, then spawn and join threads), all concurrent; `atomic.Value(u32).init` | `_run`; the five that spawn: `_sound` |
| `floats` | `celsius` (an optional result), `clamp`, `hypot2` (`@sqrt`), `isNan`, `lerp`; `dot`, `fitness` (slices of floats) | `_run`; `dot`, `fitness`: `_view`, `_step` up to reads |
| `floatconv` | all 10: `bits32`, `ofBits64`, `f16ToF128`, `f64ToF16`, `f80ToF64`, `fromI64`, `fromU128`, `toByte`, `toI32`, `toU64` | `_run` |
| `vectors` | lane-wise: `checkedAdd`, `satAdd`, `splatAdd`, `sMod`, `sRem`, `uDotWrap`, `vAbs`, `vBits`, `vLess`, `vMinMax`, `vNarrow`, `vShift`; `@reduce`: `andLanes`, `orLanes`, `xorLanes`, `maxLane`, `minLane`, `uMinLane`; `pick` (`@select`), `reverse`, `interleave` (`@shuffle`); `addTo`, `twiceInMem` (vectors in memory) | `_run` |
| `iogroup` | `debug.assert`; `Io.Mutex.tryLock`, `lock`, `lockUncancelable`, `unlock` (atomic ops and futex waits on an enum) | `_run` |
| `variants` | tagged unions: `area` (a `switch` with a capture per field), `isRound`, `radius` (a checked field access); enums: `next`, `severity`, `advance` (a loop with an enum local), `lightOf`, `codeOf` (`@enumFromInt`), `prioValue` (`@intFromEnum`), `isUrgent`; `totalArea` (a slice of tagged unions, a loop) | `_run`; `totalArea`: `_view`, `_step` up to reads |
| `asm` | `bswap32`, `divmod` (an output into a local, and a fault), `lzcnt64`, `popcnt64` (an assembly block each) | `_run` |

132 of the 146 functions of these 14 examples certify. Every other function is listed in its
certificate with the first reason found:

| Reason | Functions |
|---|---|
| a store of a type outside the fragment (`std.Io.Group`); a parameter that is not an integer, float, `bool`, vector, enum, error, pointer or slice, or a struct, tagged union, optional or error union of these; an operand of a vector operation outside the fragment (a constant) | 3 each |
| a load of a type outside the fragment (`std.Io.Group`); a return type outside the fragment; an overflow builtin on vectors; a local that the translator and the semantics place differently | 1 each |

The certificate of `slices` is that of its Zig 0.17.1 AIR (`tests/golden/0.17.1/slices`; the files in
`tests/golden/slices` mix versions). Its Zig 0.15.2 files (all but
`sentinelArr`) certify the same functions in `test_lean.py`, and so do 26 functions of `tests/roadmap/null-pointers` (C and `allowzero`
pointers, Zig 0.17.1).

### Conformance on the differential corpus

A certificate proves that the emitted model refines the interpreter; nothing in it says that the
interpreter is the semantics of the AIR. `tests/roadmap/air-semantics/conformance.py` (V01 stage 7)
tests that on the differential corpus (`tests/diff/<ex>/inputs/<fn>.jsonl`,
[differential test](generated-code.md#differential-test)). For every corpus function, the compiled
`Conformance.lean` runs `Sem.run` on the function's freshly exported AIR (the patched compiler's
export for the Zig version, never a golden of another version) with every corpus input, from the
interpreter's memory at program start under the harness's placement (`withGlobals`, as the model
runs from `mem0 .fresh`; empty for a program without one) plus the input's buffers after the
global blocks. An input has no value for a `std.Io` parameter: it is the model's one `Io`, as in the generated model's run. Each outcome is compared three ways:

* with the generated model's outcome (`scripts/diff.sh`'s Lean side): the two must be the same
  value, buffer bytes (undefined bytes included) and returned error, or the same `Zig.Error`;
* with the native outcome, by `scripts/diff-report.py`'s classifier: the interpreter must match
  it as the model does (a value, returned-error, panic or trap match, or the model's own pinned
  `.illegal`/`.unspecified` input of `unspecified.txt`, where the interpreter must give that
  error too).

Anything else is a disagreement and fails the run with the function, the input line and the three
outcomes. Each one is a potential soundness finding: an interpreter bug (`Sem.lean`), an emitter or
model bug, or an upstream difference.

A function runs only when every instruction that it and its callees reach has an arm for the value
kinds it uses. The interpreter owns that decision: `Sem.unsupported` (`Air2Lean/Sem.lean`
§Coverage, next to the arms and over their own predicates) gives the reasons of one instruction
from the AIR alone, and `Conformance.lean` only collects them over the function and its callees,
with `Sem.kindReason` of the parameter and result types. The reasons are `Sem.outside?` for
the instruction kind, the types of the instruction and its operands for the value kind (a struct,
an enum, a float, a vector, …), and the shapes that an arm takes only in part (a load or store of
a value with a part that has no memory dictionary outside a register local,
a `@bitCast` of an aggregate up to Zig 0.16, a call out of the
program). The decision does not follow paths: a function is outside for an instruction that no
corpus input reaches. Every function outside is counted under each of its reasons, and the table is printed; a
function that passes the classifier and is stuck on an input fails the run (a reason is missing).
The functions that run are pinned in `tests/roadmap/air-semantics/conformance/<V>.txt`, so the
coverage changes only with a reviewed `--update`.

State before floats (aarch64-macos; the corpus had 184 functions in 17 examples at both
versions; `asm` runs only on x86_64, `threadsync` is not built with these versions):

| Zig | Functions run | Cases | Value | Returned error | Panic | Pinned `.illegal` | Disagree | Stuck |
|---|---|---|---|---|---|---|---|---|
| 0.17.1 | 52 of 184 | 14577 | 11784 | 446 | 2345 | 2 | 0 | 0 |
| 0.16.0 | 53 of 184 | 14877 | 12084 | 446 | 2345 | 2 | 0 | 0 |
| 0.17.1, `layout` after packed structs | 17 of 46 | 5648 | 5070 | 0 | 450 | 128 | 0 | 0 |
| 0.16.0, `layout` after packed structs | 18 of 46 | 5948 | 5370 | 0 | 450 | 128 | 0 | 0 |

Packed structs and bit-pointers (row *Packed structs*) raise the pinned coverage to 61 of 191
functions at 0.17.1 and 62 of 191 at 0.16.0 (the corpus now has 191 functions). They add nine
functions of `layout`: `flagsToByte`, `byteToFlags`, `setMode`, `ctlSum` (`@bitCast` to and from
a packed struct, an enum field), `incCount`, `isOk`, `ctlMode` (bit-pointer loads and stores),
`bumpPair` (a 6-bit packed struct whose padding bits are undefined) and `bumpInner` (a field
pointer through a bit-pointer base into a nested packed struct). Their counts come from the
bounded run (`--examples layout`): 17 functions and 5648 cases at 0.17.1, 18 functions and 5948
cases at 0.16.0, with no disagreement and nothing stuck; the full-corpus row above predates them.
`flagsToByte` takes a packed struct argument, which both harnesses pass as its backing integer;
`Conformance.lean` decodes it field by field, independently of `Sem`'s `Zig.Packed.ofBits`.
The other packed functions of the corpus keep a union reason (stage 4).

Floats (§Floats) add 18 functions at each version: `floats` (7: `celsius`, `clamp`, `dot`,
`fitness`, `hypot2`, `isNan`, `lerp`), `floatconv` (10) and `layout.bitsToFloat`, 5400 cases. The
corpus has 191 functions now, and 70 of them run at Zig 0.17.1, 71 at Zig 0.16.0. The bounded run
on x86_64-linux (`--examples "floats floatconv layout"`) compares 26 functions at 0.17.1 (7800
cases: 7033 values, 758 panics, 7 pinned `.illegal`, 2 `.unspecified` outcomes excluded) and 27
at 0.16.0 (8100 cases: 7333 values, the same others), with no disagreement and nothing stuck.
`floatops` (7 functions) stays outside: its model is translated with `--float-semantics
compiler-rt`, and the interpreter states `ieee`.

Globals (row *Globals*) add three functions at each version: `layout.writeTable` (a store into a
`var` table of `[3]u32`), `slices.bump` (a load and a store of a `var u32`) and
`slices.indexOfScalar` (a constant array literal, read through a slice of its block). With the
merged families the pins are 95 of 191 functions at Zig 0.17.1 and 96 of 191 at Zig 0.16.0.
The bounded run on x86_64-linux (`--examples "layout slices"`) compares 40 functions at 0.17.1
(11956 cases: 10666 values, 1019 panics, 271 pinned `.illegal`) and 41 at 0.16.0 (12256 cases:
10966 values, the same others), with no disagreement and nothing stuck. No corpus function keeps a globals reason: the other three with a pointer to a global
(`layout.applyOp` and `layout.twice`, which call through a function value, and `lists.evens`) are
outside for another reason, and no corpus program has an `extern` or
`threadlocal` global.

With tagged and raw unions, optionals in memory and the later families the pins are 135 of 191
functions at Zig 0.17.1 and 136 of 191 at Zig 0.16.0. Errors in memory (row *Errors in memory*)
give an arm to the last seven tags of that family (`is_err_ptr`, `is_non_err_ptr`, the two unwraps through
a pointer, `errunion_payload_ptr_set`, `try_ptr`, `try_ptr_cold`) and results without bits a value
to `ret_load`; neither changes the pins, as no corpus function was outside for these reasons alone.
Their evidence is `SemArms` (`mem.err.*`, `err.ptr.*`, `mem.opterr.*`, `ret.load.bitless.*`), not the
three-way comparison.

Names, casts of errors and C and `allowzero` pointers add `slices.colorName`, `slices.failName`,
`slices.sumMid` and `layout.waiterInit`: 139 of 191 functions at Zig 0.17.1, 140 of 191 at Zig 0.16.0.
The corpus has no C or `allowzero` pointer: their evidence
is `SemArms` (`null.*`) and the certificates of `tests/roadmap/null-pointers`.

The bound concurrent calls add `atomics.mpRelAcq`, `mpRelaxed`, `stackPush`, `twoPlusTwoW` and
`threads.claimOnce`, `disjoint`, `race`, `xchgRace`: 147 of 191 functions at Zig 0.17.1, 148 of 191 at
Zig 0.16.0. Each runs as a whole program, its threads by the interpreter too, at the schedule that the
model's search recorded for the input. The bounded run of `threads` and `atomics` at 0.17.1: 1000 cases,
700 equal values, 300 pinned races (`threads.race`), no disagreement and no stuck run.

Integer bit operations, the casts of `bool`, optional pointers and slices, and the logical bits of every
packable type add `atomics.sbRelaxed` and `vectors.vAbs`, `vOverflow` and `vShift`, and at Zig 0.16.0
`layout.maskStore`: 151 of 191 functions at Zig 0.17.1, 153 of 191 at Zig 0.16.0.
The bounded run on aarch64-macos (`--examples "vectors atomics"`, at 0.16.0 with
`layout`) compares 31 functions and 7900 cases at 0.17.1 (7262 equal values, 632 panics, 6 excluded as
illegal) and 71 functions and 19825 cases at 0.16.0 (18295 equal values, 1084 panics, 446 excluded as
illegal or unspecified), with no disagreement and no stuck run.

With the memory at program start (row *Globals*) and the families merged before it, nine more
functions run: `layout.bumpDigit`, `numInt`, `numRoundTrip`, `slices.subZ`, `variants.radius`,
`vectors.fDot`, `fMax`, `fMin` and `vToFloat`: 160 of 191 functions at Zig 0.17.1, 162 of 191 at
Zig 0.16.0. At 0.16.0 on aarch64-macos the four examples agree with the native runs: 30121 cases
of 106 functions, no disagreement.

With the transcendental functions (row *Words of the oracle*) `floatops.op16`, `op32`, `op64`, `op80` and `op128` run too: 165 of 191
functions at Zig 0.17.1, 167 of 191 at Zig 0.16.0. On aarch64-macos `--examples floatops` compares 6 functions
and 39331 cases at each version (37915 equal values, 1416 excluded as unspecified), no disagreement.

Calls through a function value add `layout.applyOp` at both versions. Pointers to a lane that are made
by a `ptr_cast`, as Zig 0.17.1 does (0.16.0: `ptr_elem_ptr`, which ran before), add `layout.laneSet` and
`layout.maskStore` there: 300 cases each, no disagreement. The corpus now has 195 functions, and 183 of them run at each version.

The corpus is small, so the order of the next arms comes from the same classifier over every committed
AIR export ([§Census](#census)). On the exports that these three families found unchanged, 4962
functions were outside before them and 4060 are after, and none is newly outside.

The 52 functions before floats: `basic` (8), `errors` (3), `layout` (8), `options` (3), `pointers` (8),
`recursion` (4), `slices` (9), `variants` (7), `vectors` (2); Zig 0.16.0 also runs
`layout.laneSet`. Pointer and address casts added four of `layout`: `addrEq` (two
`@intFromPtr`), `align4` (`@alignCast`, whose safety check takes the address), `ptrFromAddr`
(`@ptrFromInt` after its checks; every corpus input fails one) and `ptrRoundTrip`
(`@ptrFromInt(@intFromPtr(p))`), 1200 cases at each version (750 values, 450 panics), added
from the bounded run (`--examples layout`: 8 functions at 0.17.1, 9 at 0.16.0, no
disagreement). The other 26 functions with such a cast keep another reason (atomics, std handles,
calls out of the program, slicing, packed structs). Enum values added the seven of `variants` (`advance`, `codeOf`, `isUrgent`,
`lightOf`, `next`, `prioValue`, `severity`: enum arguments, results, constants, switches,
`@enumFromInt`, `@intFromEnum`, and an enum in a local), 1077 cases at each version (824 values,
253 panics); their counts were added from the bounded run (`--examples variants`) to the full run
before them. The other 22 functions with an enum keep another reason (a union, a packed struct, a
cast, an atomic, a std handle). Aggregates as
values added seven of them: `basic.weightedTardiness` and `basic.totalWeightedTardiness` (a struct
argument, and a slice of structs), `pointers.copyJob` and `pointers.setOpt` (a struct and an
optional in memory), `slices.factorial`, `slices.localArr` and `slices.sentinelArr` (array
locals and constants). `layout.useRec` calls `layout.mkRec`, which returns a `struct { a: u32, b: u8 }`
through the return pointer (`ret_ptr`, two field stores, `ret_load` at every supported Zig version), so
the `ret_load` arm is compared three ways on 300 inputs per version; each of the 11 other corpus
functions with a `ret_load` is kept outside by another reason (a union, an enum or a std handle). No
disagreement was found. Vectors of integer and `bool` lanes (PR #1094, after the table above) added
22 functions at each version, `layout.maskCount` and 21 of `vectors` (`andLanes`, `checkedAdd`,
`interleave`, `maxLane`, `minLane`, `orLanes`, `pick`, `reverse`, `satAdd`, `splatAdd`,
`twiceInMem`, `uDotWrap`, `uMinLane`, `vBits`, `vDiv`, `vLess`, `vMinMax`, `vMod`, `vNarrow`,
`vNeg`, `xorLanes`), with no disagreement on `vectors` and `layout` (at that PR: Zig 0.17.1: 74 of
191 functions; Zig 0.16.0: 75 of 191); vectors of float lanes came later. As an
end-to-end control, an interpreter with
`is_non_null` negated gives 600 disagreements on `options.findOr` and
`options.firstIndexPlusOne`. The 132 functions outside (0.17.1), by the stage of
[research/V01-V02.md](research/V01-V02.md) that removes a reason (a function counts under each of
its reasons):

| Stage | Functions | Largest reasons (functions) |
|---|---|---|
| 4 (unions, packed structs, casts, globals) | 75 | casts other than integer to integer, between pointers and between a pointer and its address 26, fields of packed structs and unions 24, union values 13, packed struct values 13, slicing 7, bulk memory 6, pointers to globals 5 (none since §Globals) |
| 5 (floats, vectors) | 55 | vector values 30, float values 28, vector instructions 19, float rounding, square root and `@abs` 6 each |
| 6 (atomics, threads, externals) | 31 | a call out of the program 28, std handles 25, atomics 14, indirect calls 2 |
| not staged | 21 | volatile, allowzero, bit-packed or sentinel-terminated pointers 18, integer shifts 4 |

The run prints the full table (142 rows of `<instruction kind>: <reason>` with the functions that
only this reason keeps out, and the instruction count).

Commands. The whole corpus is the heavy run (the differential run of `scripts/check.sh` first;
CI: the step "AIR interpreter conformance on the differential corpus" of the full golden rows of
0.17.1 and 0.16.0):

```sh
AIR2LEAN_ZIG_VERSION=0.17.1 AIR2LEAN_OUT_DIR=$OUT scripts/check.sh
python3 -B tests/roadmap/air-semantics/conformance.py --zig-version 0.17.1 --air-dir $OUT \
    --diff-out "$(cat .lake/check-reports/0.17.1/diff-tree)/tests/diff/out" \
    --diff-report tests/diff/out/report.json
```

The bounded run takes some examples (`AIR2LEAN_EXAMPLES="basic recursion" scripts/diff.sh`, then
`conformance.py --examples "basic recursion"`), `conformance.py --coverage-only` checks the
classification and the pin without a native side. `conformance.py --targets` runs the committed exports of s390x, mips64 and wasm32
(and their x86_64 and aarch64 controls) on the cases whose native result is committed beside them
(`tests/roadmap/big-endian/observed`, `tests/roadmap/pointer-width/observed`): every result must be the
native one, and `conformance/targets.txt` pins the functions. It also runs the fixtures of undefined operands
(`tests/roadmap/undef-operands`, `tests/roadmap/undef-values`) at every Zig version on the rows that their
`check.sh` compares with the generated code; `unspecified` is a row of its own, and a row of `words.zig` holds which
oracle word each `undefined` pointer is and how many words were read. The C-ABI conversions
(`tests/roadmap/extern-abi`) run on the inputs of the `#guard` checks of the generated code, `illegal` where
those are. The fixtures of assembly blocks (`asm-effects`, `asm-a64`, `asm-crc32`; x86_64 and aarch64) run on the
rows of their `rows.txt`, a memory and the environment's words included, which their `check.sh` compares with the
generated code (`tests/roadmap/asm-semantics/Rows.lean`). `test_conformance.py` holds the comparisons'
causal controls on fabricated outcomes.

### Values in memory at every target

`Sem.encOf` is one definition over the function's profile. Every scalar dictionary in it is the ZigLean
function that the generated code uses at that profile, and every other kind is built from the
dictionaries of its parts:

| Kind | Dictionary | What the profile selects |
|---|---|---|
| Integer, enum tag | `intEnc` | byte order, alignment cap (`intCap`), padding rule (`Dialect.intPadding`) |
| Float | `floatEncAt` | byte order, alignment cap and the words of an `f80` (`Layout.alignCap`, `floatWords`) |
| Plain, nullable, optional pointer | `ptrValEnc`, `nullPtrEnc`, `optPtrEnc` | pointer width |
| Plain, nullable, optional slice | `sliceValEnc`, `nullSliceEnc`, `optSliceEnc` | pointer width; the byte order of the length |
| Packed struct, packed union | `packedEnc`, `paddedUnionEnc` | byte order, alignment cap, padding first or last (`packedStore`) |
| Vector | `vecLaneEnc` | byte order, alignment cap, packed or strided lanes (`vecStride?`) |
| Struct, tuple, array, tagged union, optional, error union | `structEnc`, `arrayEnc`, `unionEnc`, `optEnc`, `errUnionEnc` | only the export's layout |

A pointer's bytes are symbolic, so they have no byte order. A slice value keeps a 64-bit length on every
target; one that is no `usize` of the target is no value of the type (`sliceFits`). An index at a 32-bit
target is a `u32`, and a C pointer's is signed at that width (`signedIndex`).

`Air2Lean/SemRoundTrip.lean` proves, kind by kind, that a decode gives back what an encode stored
(`RoundTrips`), with the values that have no such fact named in the statement: a NaN (its bits are
undefined), and undetermined bits of a packed value. No dictionary, so stuck with a reason: 32-bit pointers
at big endian and other pointer widths (`hasDicts`), an integer with padding bits where the backend's rule
is unknown, an error width other than 16 bits at big endian, and a layout that is not the export's.
`SemArms`' `targetChecks` compare the bytes of each kind with literals.

### Casts of bytes, and coercions in memory

A `bitcast` is, in this order (`evalPure`):

* a *coercion in memory* (`coerces`): from an error union, an array, a tuple, an optional or a bit-pointer into a type
  of the same representation, with a larger error set or a pointer of fewer rights at some depth. The value is the
  operand's. The generated code decides it with the same tests (`inMemoryCoercion?`);
* up to Zig 0.16, with an array, a vector, an `extern` struct or an `extern` union on a side, a
  *representation cast* (`reprCast`): the operand's bytes in memory, decoded as the result. It is
  `Zig.reprCast` at the dictionaries of `reprEncOf`, as in the generated code
  ([aggregate-casts.md](aggregate-casts.md)): the memory dictionaries of `encOf`, but an optional's flag byte
  other than 0 or 1 is `.unspecified`, and an error is its code in the compilation's numbering, at the
  target's byte order. Padding that the result needs is `.unspecified`. A type with a pointer has no such
  dictionary, nor has an error without the numbering: stuck. The checker, not this arm, requires the two types
  to have the same number of bits;
* otherwise one of the casts of the table above.

`SemArms`' `reprChecks` state each kind with literals. A certificate covers neither of the first two.

### Census

`tests/roadmap/air-semantics/census.py` counts, over every committed AIR export (fixtures, goldens,
examples; every Zig version and target) with each option set that a check of the repository gives it:

* `semantics`: the accepted functions that `Sem` does not cover, by reason (`Sem.unsupported`,
  `Sem.outside?`, `Sem.kindReason`); a function counts under each of its reasons, a callee's reasons
  count at the callee;
* `certificates`: the accepted functions for which `--air-certificate` makes no certificate, by the
  one reason that it prints;
* `trusted-canon`: the Canon rewrites on the functions' `trusted-Canon` lines. It is empty, and `check` and
  `update` fail on any entry;
* `rejected`: the functions that the checker rejects in their own call closure, by the code of the
  first diagnostic.

The reasons come from the translator (`--semantics-census-json FILE`, `Air2Lean/Census.lean`), not
from Lean text. `census.json` has the counts by reason and export group (the fixture or example).
They are upper bounds, a reviewed expectation: `census.py check` (CI step "AIR semantics census", also a
unit of `scripts/fixture-checks.sh` on Linux) fails when a count rises, and prints the functions of that
reason and group; an unchanged count hides one function for another. A function has only its first reason
in `certificates` and `rejected`, and a better rule moves it to the next one: there the total of the
group may not rise. The file is not a whole-tree
generated file (`assurance/generated.json`): CI would make those from the tree under test, and
such a file cannot show that the tree covers less than the last one. A lower count passes, and
`scripts/regen.sh --pr --only semantics-census --no-commit` writes it; a rise (also that of a new
fixture) needs `census.py update --accept-rise` and a review. An AIR file in no translation fails the run: a new
fixture gets its options from its retained translation (`scripts/gen-integrity.py list`), else from
a row of `OPTIONS`.

```sh
python3 -B tests/roadmap/air-semantics/census.py show                          # the tables
python3 -B tests/roadmap/air-semantics/census.py show --functions --only slices  # each function and reason
python3 -B tests/roadmap/air-semantics/census.py exports                       # each export and its options
```

On 2026-12-31: 23931 functions in 1622 translations, 734 of them rejected and 23197 accepted. `Sem` covers
23147 of the accepted ones. The generator writes a certificate for 16094. That is an upper bound, not the number that
Lean accepts: 943 of them are pinned as rejected (`certificate-failures.json`), and no complete run has followed #1618,
since which the rules have grown. The count of the certificates that are not pinned is the generator's, not Lean's
verdict. Parts were elaborated: four whole fixtures, and a selection of units ([below](#checked-certificates)). 662 of the
16094 are in modules with a recursive declaration group, whose proofs need Lean's metadata of the module: the census
takes the generator's choice there, and the check makes their certificates ([below](#checked-certificates)).

All 199 AIR tags that decode to an operation have an arm in `Sem`; a tag without one would have a reason
(`sem_outside_reason` in `coverage/op-table/op-table.json`, `air2lean --print-op-table`). An arm
does not cover every type, so the tags do not give the share of covered functions.

### Certificates of assembly blocks

What a block computes is a parameter of the interpreter (`Program.asm`). A certificate of a function with a block
gives it a table (`AsmRun.table`, `Air2Lean/CertAsm.lean`). A row is the site as the AIR has it (dialect, template,
constraints, operand names, widths, clobbers, regions) and the generated definition `airIsa_<hash>`, with its
`_fault`, that answers there. The step of the function is then an equality with the generated step:

* the file shows which definition answers which site, and the theorem's `program` depends on it;
* a site without a row is stuck, which equals no generated step, so a missing row fails the proof;
* no `airIsa_<hash>` is unfolded, so a row with another definition than the generated call fails the proof.

The theorem does not say that `airIsa_<hash>` is what the CPU does with the template: that is premise ASM-07 of the
architecture, as for the generated code itself. Only a certificate with a row rests on it, and only on the half of its
own architecture, since `CertAsm.lean` and the interpreter name no instruction model. An environment read has no row; its
value is the environment's word (premise ASM-05).

`Air2Lean/AsmCert.lean` writes the rows, one equation per row (`asm_<k>`) and the allowlist entry of each block. The
kernel evaluates the entry, on aarch64 with the decoder, which therefore reads the template by structural recursion on
its characters (`Air2Lean/AsmFeatures.lean`).

### Checked certificates

`tests/roadmap/air-semantics/certificate_check.py` elaborates the certificate of every translation of the
census (`census.py translations`, its option sets, and for a rejected program its accepted call closures),
with the generated module, and reads the axioms of every theorem. A function is checked when all theorems
named for it are there and rest on Lean's three standard axioms only: a proof that fails rests on `sorryAx`,
and so does every theorem that uses it. `certificate-failures.json` names the functions whose certificate
Lean rejects, by cause. It may only shrink: a failing function that it does not name fails the run, and so
does a named one that checks or is gone. The census counts the named ones apart, not in `census.json`.

```sh
python3 -B tests/roadmap/air-semantics/certificate_check.py run --only slices   # one fixture (before a hand-in)
python3 -B tests/roadmap/air-semantics/certificate_check.py run --shard 1/4     # a part of the full run
python3 -B tests/roadmap/air-semantics/certificate_check.py update              # take the checked ones out of the list
```

A large certificate is elaborated in parts, one Lean process after the other, so that neither its memory nor its time
adds up over all functions. The parts are ranges of its commands. They are cut by the weight of the text, in which a
character of a theorem counts ten times one of a quoted function (`PART_WEIGHT`), before the first theorem of another
function where the middle half of a piece has such a place. A part imports the one before it and repeats what ends
with a file: options, `open`, `section`, `variable` and local attributes. Lean writes no module of a file with an
error, so each part writes its own, without the theorems whose statement failed and with `sorryAx` below those whose
proof failed. The last part imports all others and reads the axioms of their theorems and its own from that one
environment; a part that did not run or did not write its module has no report there, and then every function fails.

A part above 12000 MiB or 1800 s is stopped and cut at the command that it had reached: what is before it, in two
halves, the command alone, and the rest. A theorem that alone is above the limits is left out: its function fails with that reason, and so
does each function with a theorem that uses it. A definition that is above them fails the whole certificate. The first
pass over the certificates gives each process less, so that more run at once; what needs more goes on from its finished
parts in a pass with twice that, and then with 12000 MiB.

Equal certificates are elaborated once, and a result is kept in `.lake/certificate-check` under the hash of
the certificate, its module and the library sources that they import: a change of `Certificate.lean` alone
repeats only the certificates that it changes, one of `Sem.lean` repeats all. The key does not depend on the host: each
host runs shards of its own (`--shard`) into its state directory, and `update` reads a directory with the files of all.
A stopped run starts again at the certificates without a result.

On 2026-12-27 (macOS and Linux hosts together): 1273 different certificates for 6714 functions; 5744 functions
check and 970 are named. That took 11.1 hours of Lean, at most 450 s for one certificate; one process may take
12000 MiB. So the full run is one of main health or a nightly job, not of a pull request, and no job runs it yet.
Twenty of the 970 check since then (`opaque_ptrs.optErase` at each version, and 16 functions of `asm-crc32`
with a long name) and are no longer named, and since 2026-12-31 `wide_align.arrayAt` and `structAt` (0.17.1, s390x).

| Cause in `certificate-failures.json` | Functions | Translations |
|---|---|---|
| elaboration above 12000 MiB (the kernel evaluation `policies`, or the proofs of loops and concurrent functions) | 934 | 67 |
| recursion depth of a quoted function | 12 | 4 |
| step of a loop body: heartbeat timeout | 2 | 1 |

On 2026-12-28, with the rules of batches 40 and 41 and `PolicyEval`, these fixtures were checked whole:

| Fixture | Functions with a certificate | Lean accepts | Lean rejects |
|---|---|---|---|
| `undef-values/air` | 127 | 127 | 0 |
| `interfaces/air` | 473 | 473 (on 2026-12-30) | 0 |
| `std-sha2` | 12 | 12 (on 2026-12-31) | 0 |
| `emit-large` | 48 | 48 (on 2026-12-31) | 0 |

On 2026-12-28 Lean rejected 198 of the 473 (ledger `certificates-not-elaborated`). All 166 functions of `kinds` needed
more than 12000 MiB for one certificate; now the largest takes 8862 MiB and 969 s, since facts about the whole program
are stated once and read by place. For 32 functions of `lists`, `pair`, `scalars` and `wide`, the theorem
`runConc_le_gen` compared names by evaluating the definitions; now it has a proof for each name (`Sem.Arms`).

`update` decides the functions of the certificates that have a result. The others stay named, or unnamed, as they
were. So the complete run, over all functions that the generator certifies, is still owed.

On 2026-12-28 Lean accepted no certificate of `std-sha2` and `emit-large`: its compiler recurses once per constructor
application, so it reached its recursion depth on the definition of a long quoted function (`source_<i>`), on which
`program` and every theorem depend. A certificate reduces its quoted functions and never runs them, so they are
`noncomputable` now and nothing compiles them; `RoundTrip.lean`, which runs the committed ones, compiles copies of its
own. The largest certificate of the two takes 9063 MiB and 442 s.

On 2026-12-31 the equal parts of the quoted functions became definitions (`shared_<k>`), `callGen` a list, and the
heartbeats of a step grow with every 4 instructions. The same ten certificates before and after, on one Linux host:

| Certificate | Functions | Lean accepts | MiB | Seconds |
|---|---|---|---|---|
| `io-threaded/air-linux/0.17.1` | 21 | 21, 21 | 9008, 6497 | 418, 327 |
| `global-init/air-threaded/0.17.1` | 17 | 17, 17 | 6918, 6201 | 270, 254 |
| `std-sha2/air/linux/0.17.1` | 3 | 3, 3 | 7567, 7484 | 298, 286 |
| `emit-large/air/fuzz_e108` | 16 | 16, 16 | 6308, 6125 | 117, 117 |
| `undef-values/air/0.17.1` | 41 | 41, 41 | 4102, 3628 | 238, 197 |
| `thread-rwlock/air/0.15.2` | 29 | 29, 29 | 3652, 3344 | 219, 199 |
| `event-timed/air/0.15.2` | 25 | 25, 25 | 3065, 2911 | 148, 138 |
| `alloc-translated/air/0.17.1/page-linux` | 12 | 12, 12 | 2812, 2618 | 110, 96 |
| `struct-values/air/0.17.1` | 29 | 29, 29 | 2698, 2649 | 88, 82 |
| `vector-layouts/air-strided-lanes/0.17.1` | 84 | 81, 84 | 6826, 8369 | 1152, 1067 |

The strided lanes failed on heartbeats and recursion depth, not on memory; the proof that now finishes is their peak.
What is left of `io-threaded` is the kernel evaluation of `policies` (ledger `kernel-long-type-names`).

On 2026-12-31, at 9ab6ecce8e (PR #1699, before #1702 and the merge of main 313e3c522d), a selection of 257 different
certificates, from the fixtures whose certificates the pull request changes: 214 check, 1 fails (`wide_align.u192Lanes`,
ledger `certificate-literal-lane-cast`), 1 is undecided (`vector-layouts/air-strided-lanes/0.15.2`, stopped after 1800 s
on a loaded host) and 41 were not run. This is no complete run, and it says nothing about certificates outside it.

The proofs of a module with a recursive declaration group need Lean's metadata of that module, which the translator gets
by compiling it (`scripts/certificate-query.py`, 40 to 90 s each). Until 2027-01-01 the check left these functions out:
the census counted them as certified, and no certificate of them was elaborated. Now the check makes these certificates
as well and keeps them in the state directory. A function that the census counts and that is in no collected certificate
is an error of the run.

### Checks (CI step "AIR semantics certificates")

* `tests/roadmap/air-semantics/test_cli.py`: the certificate flag leaves `Gen.lean`
  byte-identical; each committed certificate equals a fresh one; the certified set is the
  expected one and every other function is listed; every function has exactly one
  `trusted-Canon` line of known rewrites in pipeline order, and none lists `renumber` (its native
  binding holds for every committed example); flag misuse is rejected; no `sorry`, `admit` or
  `native_decide`; a certified memory function with calls has `_run`; the census of each example has
  the certificate's reasons.
* `tests/roadmap/air-semantics/test_certificate_check.py` (no Lean): a failed proof, a missing theorem, an error
  outside a proof, a stopped process and a part without a module each fail their functions; the parts are the whole
  certificate and repeat its local commands; the list may only shrink. `test_lean.py` runs the runner on a good
  certificate, on a broken one and on one with a `sorry`, whole and in parts.
* `tests/roadmap/air-semantics/test_census.py` (no translator): every export has its options, an
  export without them fails, and so does each kind of rise.
* `tests/roadmap/air-semantics/CanonBinding.lean` (run by `test_lean.py`): the native bindings'
  causal controls, for the debug-ID map and for `renumberBound` (an injective renaming binds; a
  collapsed ID, a changed operand or changed metadata does not).
* `tests/roadmap/air-semantics/CanonDrop.lean` (`lake env lean --run`): the kernel-checked
  boundaries of the drop theorems (a run of the function before the dead placeholder goes, no refinement for the
  dead runtime lane pointer, `itemReads` with a `load` in a branch, which the rewrite now leaves
  alone, and on an adjacent pair with a base outside its block), the instances of the `itemReads`
  step and of the function theorem in `≼` (`adj_step_ub`, `adj_ub`, `slice_ub`, `lanePtr_ub`,
  `placeholder_ub`, `cptr_ub` for a C pointer, `spaced_ub` past debug information) and the causal
  controls of `dropBound` and of the comparison without debug information.
* `tests/roadmap/air-semantics/CanonSink.lean`: the two boundaries of `sinkPastChecks` (no
  refinement in `⊑`; past a call not `≼` for every oracle), the instance of the function theorem
  and of its cast (`sinkAt_ub`, `cast_ub`) and the causal controls of `sinkBound`.
* `tests/roadmap/air-semantics/CanonCopyCast.lean` (`lake env lean --run`): a copy read through a
  cast to a stricter alignment is not its value (`cast_not_refined`), and `forwardReadOnlyCopies`
  leaves it alone ([audit](architecture-audit/2026-12-24-canon-copy-cast.md)).
* `tests/roadmap/air-semantics/LocalReasons.lean` (`lake env lean --run`): which instructions set a register local
  for a certificate (`Certificate.openReason`): a store, an output of an assembly block, `undefined` before but not after them;
  in a nested body, in branches that join, and in, before and after a loop. Its mutants: `local_mutations.py`.
* `tests/roadmap/air-semantics/RunSteps.lean` (`lake env lean --run`): the steps that `simp` takes for a body grow with its
  blocks by a fixed amount (`Air2Lean/SemRun.lean`), and a wrong result has no proof. Its mutants: `run_mutations.py`.
* `tests/roadmap/air-semantics/PackedLocalCounterexample.lean`: a `packed` local whose fields are stored one by one is no
  cell with a place per field where its host has padding (big endian from 0.17): both fields stay undefined in memory.
* `tests/roadmap/air-semantics/CanonItemReads.lean` (`lake env lean --run`): a whole-array load races
  with a write of another item and the read of one item does not (`whole_race`), and `itemReads`
  leaves such a load alone, also of a local, where a fold would hide an undefined item
  (`local_undef`); an item pointer that is more aligned than the item read checks more
  (`aligned_item`), and `itemReads` leaves it alone
  ([audit](architecture-audit/2026-12-24-narrowed-reads.md)).
* `tests/roadmap/air-semantics/CanonCheck.lean` (`lake env lean --run`): the three boundaries of
  `dropTrueChecks` (`0 <= x` no equality; `x <= x + y` and a duplicate pointer comparison after a
  call not `≼`), the instance of the function theorem (`zero_le`), the causal controls of
  `zeroLeBound` and of `dupBound` (a duplicate past each kind of still instruction bound, and
  one with an integer constant or of two integer arguments past every other kind; a pointer
  one past a call, one whose operand's ID is also bound at a pointer type, one past an
  instruction that binds its operand again, or one before the first check not) and of
  `trueChecksBound` (both kinds of check in one function), and the duplicates the rewrite still
  drops and keeps.
* `tests/roadmap/air-semantics/CanonCopies.lean` (`lake env lean --run`): the boundaries of
  `forwardReadOnlyCopies` (no equality; none of the three relations for a field read through the
  copy, for the source place read again after a write or a call that frees it, for a copy written
  through an escaped address, and for a read moved up to the copy), instances of the function
  theorem (`copy_le`, `loop_le`), the causal controls of `copyBound`, and the uses for which the
  rewrite keeps the copy.
* `tests/roadmap/air-semantics/CanonTags.lean` (`lake env lean --run`): the Zig 0.17.1 tag
  rewrites through the certificate path: a `versionTags` rename decodes alike and binds, a 0.17.1
  tag in a 0.16.0 file (and the reverse) is rejected before any rewrite, a `boolOps` rename of a
  `bool` or of a `bool` vector binds to `BoolOps.execFunc_boolOps`; the causal
  controls of `boolOpsBound` (an integer or integer vector `bit_and` renamed, another operation,
  the other direction).
* `scripts/canon_certification.py` (gen-integrity, full build): a fresh Assurance audit and
  kernel replay of the generic modules `CanonSem`, `Renumber`, `SemRewrite`, `RenumberProgram`,
  `SemDrop`, `SemUb`, `SemItem`, `SemFree`, `SemSink`, `SemCheck`, `SemCopies`, `CanonBoolOps`, `CanonLanes`,
  `CanonDupCheck`, `CanonDebug` and `CanonChain` with their theorem roots.
* `lake build Proofs/<Ex>/AirCert` for every committed certificate.
* `tests/roadmap/air-semantics/test_lean.py`: the round trip (`RoundTrip.lean`: every
  embedded `Func` is the decoded golden AIR); one-operator mutations (arithmetic, a
  comparison, a returned constant, a field offset, a store's value, a pointer comparison, a
  loop's increment, a name's block, the kind of a C pointer, a null test) each break exactly their function's `_step` (the loop's: its iteration
  lemma); a hand-written caller fixture gets `_eq`; the Zig 0.15.2 slices goldens certify their
  expected functions and the fresh certificate checks; so do the functions of
  `tests/roadmap/view-calls` (Zig 0.17.1) that pass their slices on: recursive, mutually
  recursive, recursive in nested loops, with two slices in both orders, with a `try` and no loop. A
  generated module with another operator in a recursive loop breaks the loop's lemma and `_least`.
  The functions of `runtime-tags`, `bitops` and `pointer-width` with an integer bit operation, an
  overflow builtin or a cast of `bool` certify, and eleven other operations in their generated code
  each break their function's `_step`.
  The chain from the exported function has a mutant per link: the exported body, the data of a step, the
  relation, the step policy, and the names closed under calls.
* `tests/roadmap/air-semantics/mutations.py` (Q02, [mutation-map.md](mutation-map.md)): the
  interpreter and the trusted rewrites themselves are mutated, in a check tree. `SemArms.lean`
  states the meaning of every instruction kind of the fragment on concrete inputs (a literal
  outcome per check: a value, an error kind or stuck); each mutant of an arm of `Sem.lean` must
  fail its checks, and the mutants of arms that a committed certificate exercises must also break
  that certificate's theorems. `CanonRewrites.lean` holds, for each rewrite on a `trusted-Canon`
  line, a raw function on which the rewrite's condition decides the result (a read before the
  copy's store, a write between a load and its item read, a signed `0 <= x`, a read placeholder
  or lane pointer, a load that is no pointer formation, an integer `bit_and`, an `arg` behind a
  `void` parameter, a call that takes the error return trace); the mutant that drops that
  condition must fail it. These are negative tests of the rewrites, not preservation theorems.
  The `drop` mutants change the rewrite that the drop theorems are about (`Drop.dropFunc` folds at
  another index, or past an instruction) or drop a side condition of its obligation (`Drop.foldOk`,
  `Drop.dropOk`), and the proof must fail; two mutants of `boundRel` skip the comparison without
  debug information, or its obligation, and `CanonLines.lean` must fail; so it must for the three
  that take the composition, or either step, out of `trueChecksBound`. The `cast` and `bool`
  mutants widen a theorem's class (a moved `bitcast` of any type, a renamed `bit_and` of any
  vector), and the class's own proof fails.
* `tests/roadmap/air-semantics/chain_mutations.py`: a link of the chain without its condition (in
  `Air2Lean/CanonStep.lean` the obligation of a step and the relation of a rewrite, in `Air2Lean/CanonChain.lean` a
  called name); a proof of `CanonChain.lean` must fail.
* `tests/roadmap/air-semantics/start_mutations.py`: the same for the memory at program start
  (`Air2Lean/SemGlobals.lean`, row *Globals*) and the bytes of a constant (`constBytes`,
  `Air2Lean/Sem.lean`); every mutant must fail its checks in `SemArms.lean`. `future_mutations.py`: the same for
  `Io.async`, `Io.Future` and a future's task in the dispatcher. `exact_mutations.py`: the same for
  `Air2Lean/Air/ExactDiv.lean`. `weak_cas_mutations.py`: the weak
  compare-exchange as a strong one, with `Air2Lean/Renumber.lean` built again.
* `tests/roadmap/air-semantics/fast_mutations.py`: the same for flagged floats (`Air2Lean/SemFast.lean` and their arms
  in `Sem.lean`), with checks of their own in `SemFastArms.lean`: literals for given words of the oracle, the refusals,
  and the coverage of each. `tests/roadmap/fast-math/check.sh` compares the interpreter with the generated code on
  the exports of the compiler (`interp/`): the result, the memory and the number of words read.
* `tests/roadmap/air-semantics/env_mutations.py`: the same for the environment of a program
  (`Air2Lean/ProgramEnv.lean` and its steps in `Sem.lean`), with checks of their own in `SemEnvArms.lean`: the value and
  the device events of each run, the refusals, and the coverage of each.
  `tests/roadmap/volatile-effects/check-device.sh` compares the interpreter with the generated code on the exports of
  the compiler (`Interp.lean`).
* `tests/roadmap/air-semantics/asm_mutations.py`: the same for assembly blocks (`Air2Lean/SemAsm.lean`,
  `Air2Lean/SemAsmIsa.lean`): the operands' order, an output, a memory operand, a region, a clobber, a fault, a local that a block writes.
* `tests/roadmap/air-semantics/copy_mutations.py`: the same for the read-only copies that a certificate has a rule for
  (`Certificate.localsReason`, §Locals), with `CopyReasons.lean`.
* `tests/roadmap/air-semantics/carry_mutations.py`: the same for the values carried as bytes (row *Values with
  undefined parts*), in the arms and in the passes `Air2Lean/SemCarry.lean` and `Air2Lean/SemUndefPtr.lean` (the
  words of `undefined` pointers: their number, order and value). `indirect_mutations.py`: the same for
  the calls through a pointer (`Air2Lean/SemIndirect.lean`) and the C-ABI conversions (`Sem.callFn`).
* `tests/roadmap/air-semantics/loop_certificates.py`: the certificates of loops over arrays, of loops that check a
  bound around a `try` (an item offer, `fs.File.readAll` and `writeAll` of 0.15.2 beside models), of a call
  through a pointer that no function fits, and of labelled switches (`switches/switches.zig`,
  `switches/recursive.zig`, `loop-tactics/switch`); each mutant of a generated module fails its certificate.
* `tests/roadmap/air-semantics/asm_certificates.py`: the certificates of assembly blocks at every exported version: two
  blocks that differ in their operands' names only, a fault (`blocks/blocks.zig`), memory operands and environment
  reads. Each mutant of a generated module fails its certificate, and so does a table of answers without a site's row or
  with another definition in it.
* `tests/roadmap/air-semantics/copy_certificates.py`: the certificates of `sliceContainsSlice` of
  `FixedBufferAllocator`, which reads its slices through copies (§Locals), and two mutants of its generated code.
* `tests/roadmap/air-semantics/width_certificates.py`: the certificates of pointer arithmetic, item loads, bounds
  checks, names, slices, `@memset` and `@memcpy` at 32-bit pointers (§Pointer width; `narrow/`), at every version; each
  mutant of a generated index, length, copy or slice fails the step theorem of its function.
* `tests/roadmap/air-semantics/const_certificates.py`: the certificates of `undefined` pointers in operands, of the
  stores of constants by their bytes (§Constant operands) and of the constants carried as bytes at every exported version, with mutants of the generated code.
* `tests/roadmap/air-semantics/cast_certificates.py`: the certificates of `@bitCast`s of arrays, vectors and `extern`
  structs at every version, 64-bit little- and big-endian, of a slice's cast to a stricter alignment and of a
  coercion of an error union into a larger error set; each mutant of a generated cast fails the step theorem of its
  function.
* `tests/roadmap/air-semantics/operand_certificates.py`: the certificates of casts of constants, of slicings whose
  bounds come from a product or a quotient, and of `==` of optionals (`optionals/`), with mutants of the generated code;
  and the reasons of the slicings and constants that are refused.
* `tests/roadmap/air-semantics/os_certificates.py`: the certificates of calls of the OS rows, a function per row, on
  Linux, macOS and with libc (`osrows/`); each mutant of a generated call (its operands, its flags, its row, its result,
  its target) fails the step theorem of its function.
* `tests/roadmap/air-semantics/open_certificates.py`: the certificates of calls that the environment answers, with a
  struct, a packed struct, an array, a slice, an enum, an optional, an error union and a tagged union
  (`opencalls/`), 64-bit little and big-endian and 32-bit; each mutant of a generated call or of its result fails
  the step theorem of its function, and each of the certificate's environment the theorem that states its answer.
* `tests/roadmap/air-semantics/taken_certificates.py`: the certificates of registry models that a program calls
  through their address alone (`Air2Lean/CertTaken.lean`: the types come from the exported signature, `fn_types`), at
  every exported version (`takencalls/`: 64-bit and 32-bit little-endian; `callbacks/`, also on spawned
  threads); a signature without a type is refused. Mutants of the certificate and of the generated calls fail.
* `tests/roadmap/air-semantics/future_certificates.py`: the certificates of `Io.async` and `Io.Future` (the futures of
  `tests/roadmap/futures` at both spawn policies and of `tests/roadmap/opaque-pointers`, 0.16.0 and 0.17.1), and the
  errors of a declared set that a task gives (`futureerrors/`), with the refusal of those that nothing names and of the
  results without a rule in memory (`futureresults/`). Mutants of the certificate, of the generated calls and of the
  generated dispatcher fail.
* `tests/roadmap/air-semantics/discard_certificates.py`: the certificates of loads that nothing reads, of every kind of
  value, at each Zig version and target of the fixture, with mutants of a generated module.
* `tests/roadmap/air-semantics/spawn_certificates.py`: the certificates of spawns that capture values with parts
  (`spawnargs/`: a function per shape, by `Thread.spawn`, `Io.Group` and `Io.async`), at every exported version and both
  spawn policies. Mutants of the certificate, of the generated spawns and of the generated dispatcher fail.
* `tests/roadmap/air-semantics/union_certificates.py`: the certificates of functions that take a tagged union from a
  call, a payload or a slice, at each Zig version and target of the fixture, the reasons of those that are refused, and
  mutants of a generated module.
* `tests/roadmap/air-semantics/untagged_certificates.py`: the certificates of `extern` and `packed` unions in memory,
  as parameters, results, arguments, constants and parts of other values, of their fields, `==` and `@bitCast`, at each
  Zig version and target of the fixture, the reasons of those that are refused, and mutants of a generated module.
* `tests/roadmap/air-semantics/shift_certificates.py`: the certificates of shifts whose width is not a power of two,
  with and without Sema's check of the count, and of the tag that an old AIR sets in a union without one, at each Zig
  version and target of the fixture, the refusal of a shift before its check, and mutants of a generated module.
* `tests/roadmap/air-semantics/slice_certificates.py`: the certificates of functions of slices whose items have a
  dictionary of their own (integers with padding bits, `bool`, and arrays, optionals, error unions, tuples, structs, enums
  and unions of them), and of their callers, at each Zig version and target of the fixture, and mutants of a generated
  module; and the certificate of a cast to a pointer to a function, alone.
* `tests/roadmap/global-init/check.sh`: `Interp.lean` compares the interpreter's blocks at program
  start, and the results of the root functions, with the generated `mem0` and functions of the
  same export.
* `tests/roadmap/air-semantics/conformance.py` (CI step "AIR interpreter conformance on the
  differential corpus"; §Conformance above) and its controls `test_conformance.py`.
* The coverage lint: `Sem.outside?` classifies every `Op` constructor (no wildcard arm), and
  `tests/roadmap/op-effects/test_op_table.py` checks it against the interpreter (see its
  docstring).

### Cost

Measured by `lake build` (elaboration of the certificate only; Apple M-series):

| Certificate | Functions | Lines | Bytes | Theorems | Check time |
|---|---|---|---|---|---|
| `Proofs/Basic/AirCert.lean` | 5 | 310 | 19,851 | 22 | 1.7 s |
| `Proofs/Pointers/AirCert.lean` | 6 (one with a loop) | 517 | 39,440 | 34 | 7.1 s |
| `Proofs/Recursion/AirCert.lean` | 4 | 486 | 30,541 | 27 | 6.0 s |
| `Proofs/Vectors/AirCert.lean` | 2 | 174 | 11,613 | 11 | 1.8 s |
| `Proofs/Threads/AirCert.lean` | 1 | 95 | 6,639 | 6 | 1.4 s |

A function without calls costs one normalization; a function with calls adds an oracle-abstracted
normalization and its callees' argument inversions (completeness), so recursion costs more per
instruction. Each theorem unfolds only its own function.

The theorems about the exported functions cost about as much again. Over 247 certificates of 233 translations (2764
functions, `certificate_check.py`'s elaboration on a shared Linux host, 2026-12-29) Lean needs 36208 s with them and
19236 s without, and none of the 2492 functions accepted without them is rejected with them. The largest
certificates need about 1 GB more (`io-threaded/air-linux/0.17.1`: 9.5 GiB to 10.5 GiB, near the limit of 11000 MiB for one
process), those of `global-init` up to 2.8 GB more: the kernel evaluates the second program too. What makes `cbv` affordable: small functions share a proof (`raw_steps_<k>`; each
costs seconds for its preparation), the tests with an `&&` over the uses of a local decide its first side first
(`Cert.notUse_inst`, `Cert.castUsed_inst`; it evaluates both sides otherwise, once per depth), and a panic handler's
row comes from the certificate's own fact (`callee_<k>`), not from the table of names.

### Trusted base of a certificate

* the exporter and the compiler (V03); the renaming of anonymous declarations (`Anon.lean`),
  JSON parsing and `Normalize.lean` (with the error-table merge);
* of `Canon.lean` no rewrite, but the native run of each one's binding (`CanonCertificate.boundRel`; for
  `renumber`, `renumberBound`) on the decoded functions before and after it (TRU-02);
* `printFunc`, checked by the round trip (it prints every field, so equal prints are equal
  values);
* neither `Canon.lean` nor those native bindings for a function's `_raw` theorem: the kernel checks its rewrites
  ([§The theorem about the exported function](#the-theorem-about-the-exported-function));
* `Sem` itself and ZigLean's primitives and memory model, shared with the generated code
  (SEM-06, and the premises of `docs/premises.md` for the primitives);
* `Sem.panicOf?`, the literal panic-handler table (the translator's `panicErrorFor?` for the
  same names);
* `Sem.carryProgram`, for the functions that the report lists as carrying a value with undefined parts, and
  `Sem.undefPtrProgram`, for those it lists as reading a word for an `undefined` pointer
  ([§Values with undefined parts](#values-with-undefined-parts));
* `FastMath.lower`, for a program with flagged float operations ([§Flagged floats](#flagged-floats)).

`Check.lean` and `Emit.lean` are not trusted for a certified function.

## Next fragments

Missing arms, by the functions they keep outside in the [census](#census) of 2026-12-31 (a function counts
under each of its reasons; in parentheses: by this reason only): a cast that involves an optional pointer to a
function without a stated alignment 48 (48, all in `illegal-behavior/fnalign.zig`), a union without a stored tag 1 (1) and a
spin hint 1 (1).

Missing certificates, by the first reason of each function: a direct call of a function outside the fragment 1823, an operand outside it 701,
a certificate that Lean rejects 943 (`certificate-failures.json`), an access through a pointer outside it 1006, a local that
the translator and the semantics place differently 186, a store of a type outside it 483. A block of inline assembly
keeps 9 outside: 6 by a memory region, 2 by a device contract and 1 by a spin hint.

Certificates and proofs, by the functions they unlock in the committed examples:

1. **Certificates over memory values** (the arms exist, no committed example certifies one):
   error unions, unions, enums and vectors in memory, and pointers into the payload of an optional or
   a union (`pointers.bumpOpt`, `variants.scale`).
2. **Remaining value kinds**: a union from a callee with a loop, a slice or recursion ([§Tagged unions](#tagged-unions)), `==` and `!=` of optionals with a float, a packed value or a C pointer; pointers in memory at a 32-bit big-endian target.
3. **Wider locals and loops**: registers and escaping locals
   allocated inside or after a loop, nested loops and a loop after a loop in a function with escaping locals.
4. **Raw-AIR certificates** ([§Canonicalization](#canonicalization-v02)): what is left are
   functions with values with undefined parts, functions whose step policy the rewrites change, and the theorems over
   all schedules ([raw-theorem-gaps](engine-ledger.md#row-raw-theorem-gaps)).
5. **Completeness of a function with a declared error set** and of its callers in `Zig.MemM`, which end in
   `f_sound`: the Lean type of an error does not say which errors the parameter allows.
6. **Concurrency** ([§Concurrent functions](#concurrent-functions)): atomic ops on a packed struct, `Io.Group`
   values, which the interpreter has and the certificates do not, and an `Io.async` whose task has a declared
   error among its parameters.

Proposed classification: V01 and V02 stay **research**; this page is partial evidence for both.
