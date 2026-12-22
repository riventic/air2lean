# Discarding cannot implement the unrestricted drain contract

The 64-bit ReleaseSafe translations of `std.Io.Writer.Discarding.drain` for Zig 0.17.1 and
0.16.0 check the arithmetic of both the offered length and the cumulative counter.
See [EnvDiscard17](../../tests/roadmap/env-boundaries/expected/EnvDiscard17.lean) and
[EnvDiscard16](../../tests/roadmap/env-boundaries/expected/EnvDiscard16.lean).

Consider a writer with an empty buffer of capacity zero, a live header and one disjoint
input slice. Both calls below have nonempty data and offer more than the free space, as
required by [writerDrainPre](../../ZigLean/Sep/Iface/WriterIface.lean).

* With a two-byte pattern and `splat = 2^63`, the checked multiplication at i29 overflows.
  The input is two bytes in memory. The mathematical offer has length 2^64. This is a
  direct call to the vtable contract. A client passing only `splat = 1` avoids this case.
* With a one-byte pattern and `splat = 1`, a prior count of 2^64 − 1 makes the checked
  addition at i59 overflow. This case matters even for single-byte writes. Starting from
  zero, a one-byte pattern repeated 2^64 − 1 times fits at i29 and advances the count to
  that value in one call.

The [arithmetic checks](../../tests/roadmap/env-boundaries/Writer/EnvWriter17.lean) cover
the two failing operations. They do not execute the complete function or establish
reachability of a particular sink invariant. No implementation theorem for Discarding
is claimed. Neither panic is a `WriteFailed` result, and progress on successful calls
does not address either panic.

The generic client can still assume the original contract of its vtable entries. Using
Discarding as an instance would require a separately approved bounded contract covering
both the offered length and cumulative count, or a change to the implementation. A
caller-side bound on a single write alone cannot control an arbitrary previous count.

## Empty slices in the generic write client

The proposed `write_spec` has a separate problem before any drain call. Take an empty
input, an empty pending list and a buffer with space. The fast path forms both end
pointers and calls `ptrLe` to check for overlap. Even at length zero the comparison
resolves the input pointer's address.

[The region test](../../tests/roadmap/sep-auto/SepAuto/Region.lean) proves
`empty_bytes_missing_block`. For any block ID missing from the memory, a pointer to
that block at offset zero satisfies `bytesAt` for the empty array on the empty heap.
Comparing it to any other pointer with `ptrLe` returns `.illegal`. The length and
capacity bounds do not exclude this case. This checks the failing operation in
isolation. It does not construct an entire writer run.

A proof needs evidence for address resolution on the empty path, or a program that
skips the comparison on that path. The current statement and memory model are unchanged.
