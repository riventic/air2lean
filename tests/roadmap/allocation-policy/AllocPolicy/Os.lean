import AllocPolicy.PolicyLinux

/-!
# M03: allocation failure decided by the OS, over the translated `PageAllocator`

`policy.zig`'s `policy_run` makes up to six requests of `std.heap.page_allocator`, translated from
its AIR (Zig 0.17.1, x86_64-linux, `--allocator-model translated`) down to `Zig.Os.mmap`/`munmap`
(premise OSM-01). No `std` allocator model takes part: each nonzero request is one `mmap` of its
page-rounded length, and its failure decision is the OS's, `Mem.mapDenied` under the case's
policy (`Mem.failAt`, `failures`, `maxBytes`, the oracle `fails`, `budget`). The budget bounds the
live mapped bytes (`Mem.liveAllocBytes`).

`lines` prints one line per case in the format of `native.zig`, whose cases are the same with
each oracle written as a Zig function; `check.sh` compares the two with `expected-linux.txt`,
recorded natively on x86_64-linux, where a seccomp supervisor makes the kernel deny exactly the
calls the same policy denies (README.md).
-/

namespace AllocPolicy.Os
open AllocPolicy.PolicyLinux

/-- One case: the policy (with the legacy failure index), whether every success is held until
the last request, and the request sizes (at most six). -/
structure Case where
  name : String
  failAt : Option Nat := none
  policy : Zig.AllocPolicy := {}
  hold : Bool := false
  sizes : List Nat

/-- The case's line: the outcome of each request (`1` success), the allocation attempts
(`Mem.allocs`: every `mmap` and growing `mremap`, denied ones included) and the live mapped bytes
at the end. -/
def line (c : Case) : String :=
  let s := fun i => BitVec.ofNat 64 (c.sizes.getD i 0)
  let main := policy_run c.hold (BitVec.ofNat 64 c.sizes.length) (s 0) (s 1) (s 2) (s 3) (s 4) (s 5)
  let m0 := { (mem0 .fresh #[]) with failAt := c.failAt, allocPolicy := c.policy }
  match (Zig.Sched.run ⟨.any, .available⟩ dispatch 10000 (fun _ => 0) main m0).run with
  | some (.ok (bits, m)) =>
    let outs := String.join ((List.range c.sizes.length).map fun i => toString ((bits.toNat >>> i) % 2))
    s!"policy {c.name} {outs} attempts {m.allocs} live {m.liveAllocBytes}"
  | some (.error e) => s!"policy {c.name} fail {repr e}"
  | none => s!"policy {c.name} diverge"

def page : Nat := 4096
def mib : Nat := 1048576

/-- The cases, in `native.zig`'s order. -/
def cases : List Case := [
  { name := "legacy-success", sizes := [10, 10] },
  { name := "legacy-failure", failAt := some 0, sizes := [10, 10] },
  { name := "several-failures", policy := { failures := [0, 2] }, sizes := [10, 10, 10, 10] },
  { name := "combined", failAt := some 0, policy := { failures := [2] }, sizes := [10, 10, 10] },
  { name := "duplicate-indices", policy := { failures := [0, 0, 2] }, sizes := [10, 10, 10] },
  { name := "all-fail", policy := { failures := [0, 1, 2] }, sizes := [10, 10, 10] },
  { name := "cap-boundary", policy := { maxBytes := 2 * page }, sizes := [2 * page, 2 * page + 1, page] },
  { name := "raised-cap", policy := { maxBytes := 2 * mib }, sizes := [mib + 1] },
  { name := "harness-cap", policy := { maxBytes := mib }, sizes := [mib + 1] },
  { name := "zero", policy := { maxBytes := 0, failures := [0] }, sizes := [0] },
  { name := "oracle-even-attempts", policy := { fails := fun i _ => i % 2 == 0 },
    sizes := [10, 10, 10, 10, 10, 10] },
  { name := "oracle-by-size", policy := { fails := fun _ n => 8192 < n },
    sizes := [10, 10000, 2 * page, 2 * page + 1] },
  { name := "oracle-attempt-and-size", policy := { fails := fun i n => 2 ≤ i && n ≤ page },
    sizes := [10, 10, 10, 5000, 1] },
  { name := "oracle-two-rules", policy := { fails := fun i n => i == 1 || 16384 ≤ n },
    sizes := [10, 10, 4 * page, 10] },
  { name := "oracle-all", policy := { fails := fun _ _ => true }, sizes := [10, 10, 10] },
  { name := "oracle-with-list-and-cap",
    policy := { maxBytes := 2 * page, failures := [1], fails := fun i _ => i % 3 == 2 },
    sizes := [10, 10, 10, 2 * page + 1, 2 * page, 10] },
  { name := "budget-held", policy := { budget := some (5 * page) }, hold := true,
    sizes := [2 * page, 2 * page, 2 * page, page, 1] },
  { name := "budget-released", policy := { budget := some (2 * page) },
    sizes := [2 * page, 2 * page, 2 * page + 1, page] },
  { name := "budget-zero", policy := { budget := some 0 }, sizes := [1, 10] },
  { name := "budget-and-oracle", policy := { budget := some (2 * page), fails := fun i _ => i == 0 },
    hold := true, sizes := [page, page, page, page] }]

/-- The model's lines (`check.sh`: equal to `expected-linux.txt`). -/
def lines : IO Unit := do
  for c in cases do IO.println (line c)

/-- The case named `name`'s line. -/
def lineOf (name : String) : String :=
  match cases.find? (·.name == name) with
  | some c => line c
  | none => s!"no case {name}"

-- The budget bounds the live mappings: of three held two-page requests under a five-page budget
-- the third is denied (6 pages), and so is the last one-page request after a page more. A budget
-- that sees no mapping would allow all five (each request alone fits): the designated mutant
-- `budget-ignores-mappings` (`mutant.sh`).
#guard lineOf "budget-held" = "policy budget-held 11010 attempts 5 live 0"
#guard lineOf "budget-and-oracle" = "policy budget-and-oracle 0110 attempts 4 live 0"
-- Several failures in one run, each one `mmap` attempt, and every success unmapped at the end.
#guard lineOf "oracle-even-attempts" = "policy oracle-even-attempts 010101 attempts 6 live 0"
-- A zero-byte request maps nothing and takes no decision.
#guard lineOf "zero" = "policy zero 1 attempts 0 live 0"

end AllocPolicy.Os
