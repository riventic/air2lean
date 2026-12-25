import ExternAbi.Order

/-! Libc functions that call the program back (X01), on `order.c` through `zig translate-c` and
Zig 0.17.1's libc: `qsort`, `qsort_r` and `bsearch` with the program's comparators, whose type
agrees with the definitions' only at the C ABI. The defined cases have the native results
(`expected-order.txt`, from `order_native.zig` on x86_64-linux); a null comparator is `.illegal`. -/
namespace ExternAbi.Order.Eval

private def run (m : Zig.MemM (BitVec 64)) : Option (Except Zig.Error (BitVec 64)) :=
  (m.run' (mem0 .fresh)).run

/-- The results of `f` at `0`, …, `n - 1` (`none` for any failure). -/
private def row (n : Nat) (f : BitVec 32 → Zig.MemM (BitVec 64)) : List (Option Int) :=
  (List.range n).map fun k => match run (f (.ofNat 32 k)) with
    | some (.ok r) => some r.toInt
    | _ => none

private def illegal (m : Zig.MemM (BitVec 64)) : Bool :=
  match run m with
  | some (.error .illegal) => true
  | _ => false

-- sort_case: the first 0, …, 6 of 3 1 2 3 1 2, up and down (equal items included)
#guard row 7 (sort_case 0#32) = [312312, 312312, 132312, 123312, 123312, 112332, 112233]
#guard row 7 (sort_case 1#32) = [312312, 312312, 312312, 321312, 332112, 332112, 332211]
-- A null comparator, also for no item.
#guard illegal (sort_case 2#32 0#32)
#guard illegal (sort_case 2#32 3#32)
-- count_case: the comparisons of 0, …, 4 equal items, through qsort_r's context
#guard row 5 count_case = [0, 0, 1, 2, 3]
-- find_case: the keys 0, …, 10 in 1 3 5 7 9, and the key 1 in the first 0, …, 5 items
#guard row 11 (find_case · 5#32) = [-1, 0, -1, 1, -1, 2, -1, 3, -1, 4, -1]
#guard row 6 (find_case 1#32) = [-1, 0, 0, 0, 0, 0]

end ExternAbi.Order.Eval
