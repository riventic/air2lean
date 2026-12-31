import Air2Lean.SemReads

/-!
# Flagged float operations from memories up to reads

A flagged operation reads words of the oracle and nothing else of the memory, so it does the same from memories that
differ by reads (`ReadCongr`, `Air2Lean/SemReads.lean`). `Air2Lean/SemCallers.lean` has the interpreter's arms.
-/

namespace Air2Lean.Sem.ReadCongr

open Zig

variable {fmt : FloatFmt}

theorem fastObserve (e : FExpr fmt) : ReadCongr (Zig.Float.fastObserve e) :=
  arbitraryWord.bind fun _ => arbitraryWord.bind fun _ => .pure _

theorem fastDivRound (r : Zig.Float fmt → Zig.Float fmt) (a b : FExpr fmt) : ReadCongr (Zig.Float.fastDivRound r a b) :=
  (lift _).bind fun _ => (fastObserve _).bind fun _ => .pure _

theorem fastDivExact (a b : FExpr fmt) : ReadCongr (Zig.Float.fastDivExact a b) :=
  (lift _).bind fun _ => (fastObserve _).bind fun _ => (fastObserve _).bind fun _ => .ite (.pure _) (.throw _)

theorem fastRemBy (a : FExpr fmt) (y : Zig.Float fmt) : ReadCongr (Zig.Float.fastRemBy a y) :=
  .ite (.throw _) (arbitraryWord.bind fun _ => .ite
    ((lift _).bind fun _ => (fastObserve _).bind fun _ => lift _) ((fastObserve _).bind fun _ => .pure _))

theorem fastRem (a b : FExpr fmt) : ReadCongr (Zig.Float.fastRem a b) :=
  (lift _).bind fun _ => (lift _).bind fun _ => (fastObserve _).bind fun _ => fastRemBy ..

theorem fastMod (a b : FExpr fmt) : ReadCongr (Zig.Float.fastMod a b) :=
  (fastRem ..).bind fun _ => (fastObserve _).bind fun _ => .ite ((lift _).bind fun _ => fastRem ..) (.pure _)

theorem fastObserveAll : ∀ es : List (FExpr fmt), ReadCongr (Zig.Float.fastObserveAll es)
  | [] => .pure _
  | _ :: es => (lift _).bind fun _ => (fastObserve _).bind fun _ => (fastObserveAll es).bind fun _ => .pure _

theorem fastReducePick (op : Zig.Float fmt → Zig.Float fmt → Zig.Float fmt) (e : FExpr fmt) (es : List (FExpr fmt)) :
    ReadCongr (Zig.Float.fastReducePick op e es) :=
  (lift _).bind fun _ => (fastObserve _).bind fun _ => (fastObserveAll _).bind fun _ => .pure _

theorem fastToInt (s : Bool) (n : Nat) (e : FExpr fmt) : ReadCongr (Zig.Float.fastToInt s n e) :=
  (lift _).bind fun _ => (fastObserve _).bind fun _ => lift _

theorem fastToIntSafe (s : Bool) (n : Nat) (e : FExpr fmt) : ReadCongr (Zig.Float.fastToIntSafe s n e) :=
  (lift _).bind fun _ => .ite (.throw _) ((fastObserve _).bind fun _ => (fastObserve _).bind fun _ =>
    .ite (.throw _) (fastToInt ..))

theorem fastCmp (op : Zig.Float fmt → Zig.Float fmt → Bool) (a b : FExpr fmt) : ReadCongr (Zig.Float.fastCmp op a b) :=
  (lift _).bind fun _ => (lift _).bind fun _ => .ite (.throw _)
    ((fastObserve _).bind fun _ => (fastObserve _).bind fun _ => .pure _)

theorem fastBin (cmp : CmpOp → Zig.Float fmt → Zig.Float fmt → Bool) (op : FastBin) (a b : FExpr fmt) :
    ReadCongr (Sem.fastBin cmp op a b) := by
  unfold Sem.fastBin
  split
  · exact (lift _).bind fun _ => .pure _
  · exact (lift _).bind fun _ => .pure _
  · exact (lift _).bind fun _ => .pure _
  · exact (lift _).bind fun _ => .pure _
  · exact (fastDivRound ..).bind fun _ => .pure _
  · exact (fastDivRound ..).bind fun _ => .pure _
  · exact (fastDivRound ..).bind fun _ => .pure _
  · exact (fastDivExact ..).bind fun _ => .pure _
  · exact (fastRem ..).bind fun _ => .pure _
  · exact (fastMod ..).bind fun _ => .pure _
  · exact lift _
  · exact (fastCmp ..).bind fun _ => .pure _

theorem fastReduce? {op : ReduceOp} {e : FExpr fmt} {es : List (FExpr fmt)} {x : MemM (FExpr fmt)}
    (h : Sem.fastReduce? op e es = some x) : ReadCongr x := by
  cases op <;> cases h
  · exact fastReducePick ..
  · exact fastReducePick ..
  · exact lift _
  · exact lift _

end Air2Lean.Sem.ReadCongr
