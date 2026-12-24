import Air2Lean.SemReads

namespace Air2Lean.Sem

open Zig

/-! ## The interpreter's memory steps -/

namespace ReadCongr

theorem stuck {α : Type} : ReadCongr (StateT.lift Sem.stuck : MemM α) := .lift _

theorem withBoolEnc {α : Type} (f : Func) {k : Enc Bool → MemM α} (h : ∀ e, ReadCongr (k e)) :
    ReadCongr (Sem.withBoolEnc f k) := by
  unfold Sem.withBoolEnc
  split <;> exact h _

theorem loadInt (f : Func) (s : Bool) (w : Nat) (p : Ptr) (al : Nat) : ReadCongr (Sem.loadInt f s w p al) := by
  unfold Sem.loadInt
  split
  · exact (load ..).bind fun _ => .pure _
  · exact .stuck

theorem storeUndefInt (f : Func) (s : Bool) (w : Nat) (p : Ptr) (al : Nat) :
    ReadCongr (Sem.storeUndefInt f s w p al) := by
  unfold Sem.storeUndefInt
  split
  · exact storeUndef ..
  · exact .stuck

theorem storeInt (f : Func) (s : Bool) {w : Nat} (x : BitVec w) (p : Ptr) (al : Nat) :
    ReadCongr (Sem.storeInt f s x p al) := by
  unfold Sem.storeInt
  split
  · exact store ..
  · exact .stuck

theorem loadEnc (f : Func) (t : TyId) (p : Ptr) (al : Nat) : ReadCongr (Sem.loadEnc f t p al) := by
  unfold Sem.loadEnc
  split
  · exact load ..
  · exact .stuck

theorem storeUndefEnc (f : Func) (t : TyId) (p : Ptr) (al : Nat) : ReadCongr (Sem.storeUndefEnc f t p al) := by
  unfold Sem.storeUndefEnc
  split
  · exact storeUndef ..
  · exact .stuck

theorem storeEnc (f : Func) (t : Option TyId) (p : Ptr) (al : Nat) (w : Value) :
    ReadCongr (Sem.storeEnc f t p al w) := by
  unfold Sem.storeEnc
  split
  · split
    · exact .ite (store ..) .stuck
    · exact .stuck
  · exact .stuck

theorem loadAs (f : Func) (t : TyId) (p : Ptr) (al : Nat) : ReadCongr (Sem.loadAs f t p al) := by
  unfold Sem.loadAs
  split
  · exact loadInt ..
  · exact withBoolEnc f fun e => (load ..).bind fun _ => .pure _
  · exact .ite ((load ..).bind fun _ => .pure _) (loadEnc ..)
  · exact loadEnc ..

theorem storeAs (f : Func) (env : Env) (p : Ptr) (al : Nat) (v : Val) : ReadCongr (Sem.storeAs f env p al v) := by
  unfold Sem.storeAs
  split
  · split
    · exact storeUndefInt ..
    · exact withBoolEnc f fun e => storeUndef ..
    · exact .ite (storeUndef ..) (storeUndefEnc ..)
    · exact storeUndefEnc ..
  · refine (lift _).bind fun w => ?_
    split
    · exact storeInt ..
    · exact withBoolEnc f fun e => store ..
    · exact .ite (storeEnc ..) (store ..)
    · exact storeEnc ..

theorem storeBitsAs (f : Func) (env : Env) (d : PackedDict) (host al off : Nat) (q : Ptr) (v : Val) :
    ReadCongr (Sem.storeBitsAs f env d host al off q v) := by
  unfold Sem.storeBitsAs
  split
  · exact storeUndefBits ..
  · exact (lift _).bind fun _ => .ite (@storeBits _ _ d.inst ..) .stuck

theorem optIsSomeAt (f : Func) (o : TyId) (q : Ptr) (a : Nat) : ReadCongr (Sem.optIsSomeAt f o q a) := by
  unfold Sem.optIsSomeAt
  split
  · exact optionalErrorIsSomeW ..
  · split
    · split
      · exact optIsSome ..
      · exact .stuck
    · refine .ite ((loadEnc ..).bind fun w => ?_) .stuck
      split
      · exact .pure _
      · exact .pure _
      · exact .stuck

theorem optSetSomeAt (f : Func) (o : TyId) (q : Ptr) {same : MemM Ptr} (h : ReadCongr same) :
    ReadCongr (Sem.optSetSomeAt f o q same) := by
  unfold Sem.optSetSomeAt
  split
  · exact h
  · split
    · split
      · exact optSetSome ..
      · exact .stuck
    · exact .ite h .stuck

theorem projectTo (f : Func) (t rt : TyId) (q : Ptr) (project : Ptr → Ptr) :
    ReadCongr (Sem.projectTo f t rt q project) := .ite (ptrProjectNonnull ..) (ptrProject ..)

theorem sameAddr (f : Func) (t rt : TyId) (q : Ptr) : ReadCongr (Sem.sameAddr f t rt q) :=
  .ite (ptrRequireNonNull ..) (.pure _)

theorem errIsErrAt (f : Func) (u : TyId) (q : Ptr) (a : Nat) : ReadCongr (Sem.errIsErrAt f u q a) := by
  unfold Sem.errIsErrAt
  split
  · exact finiteErrIsErrAtW ..
  · exact errIsErrAtW ..
  · exact .stuck

theorem errCodeAt (f : Func) (u : TyId) (q : Ptr) (a : Nat) : ReadCongr (Sem.errCodeAt f u q a) := by
  unfold Sem.errCodeAt
  split
  · exact (finiteErrCodeAtW ..).bind fun _ => .pure _
  · exact (errCodeAtW ..).bind fun _ => .pure _
  · exact .stuck

theorem errPayloadAt (f : Func) (t rt u : TyId) (set : Bool) (q : Ptr) (a : Nat) :
    ReadCongr (Sem.errPayloadAt f t rt u set q a) := by
  unfold Sem.errPayloadAt
  split
  · exact .ite (errSetOkW ..) (projectTo ..)
  · exact .stuck

theorem tryPayloadAt (f : Func) (u : TyId) (q : Ptr) (a : Nat) : ReadCongr (Sem.tryPayloadAt f u q a) := by
  unfold Sem.tryPayloadAt
  split
  · refine (finiteTryPayloadPtrW ..).bind fun r => ?_
    split <;> exact .pure _
  · refine (tryPayloadPtrW ..).bind fun r => ?_
    split <;> exact .pure _
  · exact .stuck

theorem addrOf (p : Ptr) (w : PtrWidth) : ReadCongr (Sem.addrOf p w) := by
  cases w
  · exact (ptrAddr p).bind fun _ => .pure _
  · exact (ptrAddrOf .w32 p).bind fun _ => .pure _

theorem ptrOfAddr (al n : Nat) : ReadCongr (Sem.ptrOfAddr al n) :=
  (checkAddr ..).bind fun _ => (ptrFromAddr n).bind fun _ => .pure _

theorem nullPtrOfAddr (al n : Nat) : ReadCongr (Sem.nullPtrOfAddr al n) :=
  (checkAddr ..).bind fun _ => (ptrFromAddrNullable n).bind fun _ => .pure _

theorem alignTo (a b : Nat) (q : Ptr) : ReadCongr (Sem.alignTo a b q) :=
  .ite ((checkAlign ..).bind fun _ => .pure _) (.pure _)

theorem nullConv (c : NullCast) (q : Option Ptr) : ReadCongr (Sem.nullConv c q) := by
  unfold Sem.nullConv
  split
  · exact .pure _
  · exact (ptrRequireNonNull ..).bind fun _ => .pure _
  · exact (ptrToOptional ..).bind fun _ => .pure _
  · exact .stuck

theorem nullCast (c : NullCast) (a b : Nat) (q : Option Ptr) : ReadCongr (Sem.nullCast c a b q) := by
  refine .ite ((?_ : ReadCongr (q.forM (Zig.checkAlign b))).bind fun _ => nullConv ..) (nullConv ..)
  cases q
  · exact .pure _
  · exact checkAlign ..

theorem checkBound (f : Func) (t : TyId) (k : BitVec 64) : ReadCongr (Sem.checkBound f t k) := by
  unfold Sem.checkBound
  split
  · exact .ite (checkSentinelIndex ..) (checkIndex ..)
  · exact .pure _

theorem checkCount (f : Func) (t : TyId) (k : BitVec 64) : ReadCongr (Sem.checkCount f t k) :=
  .ite (checkBound ..) ((checkBound ..).bind fun _ => .stuck)

theorem checkSliceIndex (f : Func) (t : TyId) (n k : BitVec 64) : ReadCongr (Sem.checkSliceIndex f t n k) :=
  .ite (checkSentinelIndex ..) (checkIndex ..)

theorem itemBase (f : Func) (env : Env) (v : Val) (k : BitVec 64) : ReadCongr (Sem.itemBase f env v k) := by
  unfold Sem.itemBase
  split
  · exact .ite ((lift _).bind fun _ => (checkSliceIndex ..).bind fun _ => .pure _)
      ((lift _).bind fun _ => (checkCount ..).bind fun _ => .pure _)
  · exact .stuck

theorem memsetAs (f : Func) (env : Env) (t : TyId) (p : Ptr) (n : BitVec 64) (a : Nat) (v : Val) :
    ReadCongr (Sem.memsetAs f env t p n a v) := by
  unfold Sem.memsetAs
  split
  · exact (lift _).bind fun _ => .ite (memset ..) .stuck
  · exact .stuck

theorem checkParentOf (f : Func) (c : TyId) (r : Ptr) : ReadCongr (Sem.checkParentOf f c r) := by
  unfold Sem.checkParentOf
  split
  · exact .pure _
  · exact checkParent ..
  · exact .stuck

/-- **The memory step of every instruction** does the same from memories up to reads. -/
theorem evalMem (f : Func) (env : Env) (i : Inst) : ReadCongr (Sem.evalMem f env i) := by
  unfold Sem.evalMem
  split
  all_goals
    repeat' first
      | with_reducible exact .pure _
      | with_reducible exact .lift _
      | with_reducible exact .throw _
      | with_reducible exact @loadBits _ _ (PackedDict.inst _) ..
      | with_reducible exact loadAs ..
      | with_reducible exact storeBitsAs ..
      | with_reducible exact storeAs ..
      | with_reducible exact optIsSomeAt ..
      | with_reducible exact optSetSomeAt f _ _ (sameAddr ..)
      | with_reducible exact sameAddr ..
      | with_reducible exact errIsErrAt ..
      | with_reducible exact errCodeAt ..
      | with_reducible exact errPayloadAt ..
      | with_reducible exact tryPayloadAt ..
      | with_reducible exact projectTo ..
      | with_reducible exact nullCast ..
      | with_reducible exact nullPtrOfAddr ..
      | with_reducible exact ptrOfAddr ..
      | with_reducible exact alignTo ..
      | with_reducible exact addrOf ..
      | with_reducible exact itemBase ..
      | with_reducible exact checkCount ..
      | with_reducible exact checkSliceIndex ..
      | with_reducible exact memsetAs ..
      | with_reducible exact checkCopyLen ..
      | with_reducible exact memmove ..
      | with_reducible exact memcpy ..
      | with_reducible exact checkParentOf ..
      | with_reducible exact ptrNonnull ..
      | with_reducible exact ptrIsNull ..
      | with_reducible exact ptrRequireNonNull ..
      | with_reducible exact optPtrEqAddr ..
      | with_reducible exact ptrEqAddr ..
      | with_reducible exact ptrLt ..
      | with_reducible exact ptrLe ..
      | with_reducible refine ReadCongr.bind ?_ fun _ => ?_
      | split
      | dsimp only

end ReadCongr

end Air2Lean.Sem
