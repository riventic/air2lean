import AllocPolicy.LpLinux

/-!
# M03: the lists clients under generated OS-level policies

`lp.zig` runs the allocating functions of `examples/lists` (`sumRange`, `listSum`, `evens`,
`dupe`, `dupeZLen`) over `std.heap.page_allocator`, from inputs made from `n` and a seed, and
frees every result. Its translation (`AllocPolicy/LpLinux.lean`: Zig 0.17.1, x86_64-linux,
`--allocator-model translated`) reaches `Zig.Os.mmap`/`munmap`/`mremap` (premise OSM-01); no
allocator model takes part. `ListsCases.lean` (written by `gen_cases.py`, as `lists_cases.zig` for
the native side) holds 200 generated policies, forty per function; `ListsLines.lean` prints the
model's line of each, which `check.sh` compares with `expected-linux.txt`.
-/

namespace AllocPolicy.Lists
open AllocPolicy.LpLinux

inductive Fn where
  | lp_sum_range | lp_list_sum | lp_evens | lp_dupe | lp_dupe_z_len

/-- One generated case: the function, its arguments (`n`, and the seed but for `lp_sum_range`)
and the policy with the legacy failure index. -/
structure Case where
  name : String
  fn : Fn
  args : List Nat
  failAt : Option Nat := none
  policy : Zig.AllocPolicy

/-- The call of the case's function. -/
def Case.call (c : Case) : Zig.ConcM Tgt (BitVec 64) :=
  let a := fun i => BitVec.ofNat 64 (c.args.getD i 0)
  match c.fn with
  | .lp_sum_range => lp_sum_range (a 0)
  | .lp_list_sum => lp_list_sum (a 0) (a 1)
  | .lp_evens => lp_evens (a 0) (a 1)
  | .lp_dupe => lp_dupe (a 0) (a 1)
  | .lp_dupe_z_len => lp_dupe_z_len (a 0) (a 1)

/-- The case's line: the function's result (`maxInt(u64)` for `OutOfMemory`), the allocation
attempts (`Mem.allocs`) and the live mapped bytes at the end (`Mem.liveAllocBytes`). -/
def line (c : Case) : String :=
  let m0 := { (mem0 .fresh #[]) with failAt := c.failAt, allocPolicy := c.policy }
  match (Zig.Sched.run ⟨.any, .available⟩ dispatch 10000 (fun _ => 0) c.call m0).run with
  | some (.ok (v, m)) => s!"lists {c.name} {v.toNat} attempts {m.allocs} live {m.liveAllocBytes}"
  | some (.error e) => s!"lists {c.name} fail {repr e}"
  | none => s!"lists {c.name} diverge"

end AllocPolicy.Lists
