import AllocFba.Wasm32.V0_17_1.Gen

/-!
# The wasm32 translation evaluates to the native results (`expected.txt`, `native.zig`)

`client.zig` exported for wasm32-wasi by Zig 0.17.1 (`air/0.17.1/client-wasm32`) and translated
with `--allocator-model translated` at the 32-bit pointer width: the `std.mem.Allocator` wrappers
(`alloc`, `realloc`, `dupe`, `allocSentinel`, `create`, `alignedAlloc`, `free`, `destroy`) and the
`FixedBufferAllocator` are translated code over `Zig.Slice32` and 32-bit `usize`s. `native.zig`
built for wasm32-wasi prints `expected.txt` under Node's WASI. This file is written for 0.17.1;
the 0.16.0 one is it with that version's name (`check.sh`, `scripts/fixtures.py instance`).
-/

namespace AllocFba.Wasm32.V0_17_1.Eval

open AllocFba.Wasm32.V0_17_1.Gen

def word {n : Nat} (r : Zig.MemM (BitVec n)) (m : Zig.Mem) : String :=
  match (r.run m).run with
  | some (.ok (v, _)) => s!"{v.toNat}"
  | some (.error e) => s!"fail {repr e}"
  | none => "diverge"

#guard [word (fba_client 0) (mem0 .fresh #[]), word (fba_client 5) (mem0 .fresh #[]), word (fba_client 255) (mem0 .fresh #[])] =
  ["1", "16", "510"]
#guard [word (fba_create 7) (mem0 .fresh #[]), word (fba_aligned 3) (mem0 .fresh #[]), word (fba_aligned 64) (mem0 .fresh #[]),
  word (fba_dupe 9) (mem0 .fresh #[]), word (fba_sentinel 4) (mem0 .fresh #[]), word (fba_sentinel 20) (mem0 .fresh #[]),
  word (fba_realloc_move 42) (mem0 .fresh #[])] = ["7", "3", "1", "11", "7", "0", "42"]
#guard word (fba_client 5) (mem0 .fresh #[3, 1, 4, 1, 5]) = "16"

end AllocFba.Wasm32.V0_17_1.Eval
