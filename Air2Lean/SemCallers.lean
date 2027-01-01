import Air2Lean.SemFastReads

/-!
# Callers in `Zig.MemM` of functions of slices (V02)

A function of slices without memory agrees with its generated definition at the call boundary, up to
read entries (`Air2Lean/SemView.lean`). A generated function in `Zig.MemM` that calls it reads the
slices whole before the call and passes the items on; its AIR callee reads the items that it needs.
From the call on the two runs are at different memories.

* **The congruence of the interpreter.** Every memory step of `Sem.evalMem` has `ReadCongr`
  (`ReadCongr.evalMem`), so a body does (`execBody_agrees`), and so does a run of the program
  (`run_congr`), by one fixpoint induction.
* **The relation of the two sides**, `RelN`: equal values and errors and memories up to reads
  (`Near`), unless the generated side ends in the error of a read (`ReadErr`). `Agrees`: from any two
  memories up to reads.
* **The calls.** `Agrees` holds of a callee of slices by `RelN.readSlice` and `RelN.answer`, of a
  function certified without a slice by `Agrees.of_run_eq`, of a caller by `agrees_run`, and of a clique
  of callers by `agrees_recursive`. `Air2Lean/Certificate.lean` (`callersCert`) instantiates them.
* **Exactness.** A caller of functions without slices is equal to its generated definition (`run_eq`),
  and a clique is so by both directions (`run_eq_recursive`; up to reads `agrees_eq_recursive`).
-/

namespace Air2Lean.Sem

open Zig

/-! ## The interpreter's memory steps -/

namespace ReadCongr

theorem stuck {α : Type} : ReadCongr (StateT.lift Sem.stuck : MemM α) := .lift _

theorem withBoolEnc {α : Type} (f : Func) {k : Enc Bool → MemM α} (h : ∀ e, ReadCongr (k e)) :
    ReadCongr (Sem.withBoolEnc f k) := by
  unfold Sem.withBoolEnc
  split <;> exact h _

theorem withPtrEnc {α : Type} (f : Func) {k : Enc Ptr → MemM α} (h : ∀ e, ReadCongr (k e)) :
    ReadCongr (Sem.withPtrEnc f (StateT.lift Sem.stuck) k) :=
  withPtrEnc_ind (motive := ReadCongr) .stuck fun _ => h _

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
  · unfold Sem.loadCarried
    split
    · rename_i u _
      exact ((loadBytes ..).bind fun bs =>
        get_read (fun m => copyOf f.noBody (f.types.size + 1) u m.blocks bs) fun _ _ _ => rfl).bind fun _ => .pure _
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
    · unfold storeCarried
      split
      · exact storeBytes ..
      · exact .stuck
  · exact .stuck

theorem loadAs (f : Func) (t : TyId) (p : Ptr) (al : Nat) : ReadCongr (Sem.loadAs f t p al) := by
  unfold Sem.loadAs
  split
  · exact loadInt ..
  · exact withBoolEnc f fun e => (load ..).bind fun _ => .pure _
  · exact .ite (withPtrEnc f fun e => (load ..).bind fun _ => .pure _) (loadEnc ..)
  · exact loadEnc ..

theorem storeAs (f : Func) (env : Env) (p : Ptr) (al : Nat) (v : Val) (exact : Bool) :
    ReadCongr (Sem.storeAs f env p al v exact) := by
  unfold Sem.storeAs
  split
  · split
    · exact storeUndefInt ..
    · exact withBoolEnc f fun e => storeUndef ..
    · exact .ite (withPtrEnc f fun e => storeUndef ..) (storeUndefEnc ..)
    · exact storeUndefEnc ..
  · refine .ite ?_ ((lift _).bind fun w => ?_)
    · unfold storeConst; split
      · exact storeBytes ..
      · exact .stuck
    split
    · exact storeInt ..
    · exact withBoolEnc f fun e => store ..
    · exact .ite (storeEnc ..) (withPtrEnc f fun e => store ..)
    · exact storeEnc ..

theorem loadPlace (f : Func) (pl : Place) (al : Nat) (q : Ptr) : ReadCongr (Sem.loadPlace f pl al q) := by
  cases pl with
  | bits r host off d => exact @bitLoad _ _ d.inst ..
  | cell t off => exact loadAs ..

theorem storePlace (f : Func) (env : Env) (pl : Place) (al : Nat) (q : Ptr) (v : Val) (exact : Bool) :
    ReadCongr (Sem.storePlace f env pl al q v exact) := by
  unfold Sem.storePlace
  cases pl with
  | bits r host off d =>
    letI := d.inst
    dsimp only
    split
    · exact bitStoreUndef ..
    · exact (lift _).bind fun _ => .ite (bitStore ..) .stuck
  | cell t off => exact storeAs ..

theorem optIsSomeAt (f : Func) (o : TyId) (q : Ptr) (a : Nat) : ReadCongr (Sem.optIsSomeAt f o q a) := by
  unfold Sem.optIsSomeAt
  split
  · exact optionalErrorIsSomeW ..
  · split
    · split
      · exact optIsSome ..
      · exact .ite ((loadEnc ..).bind fun _ => .lift _) .stuck
    · exact .ite ((loadEnc ..).bind fun _ => .lift _) .stuck

theorem optSetSomeAt (f : Func) (o : TyId) (q : Ptr) {same : MemM Ptr} (h : ReadCongr same) :
    ReadCongr (Sem.optSetSomeAt f o q same) := by
  unfold Sem.optSetSomeAt
  split
  · exact h
  · split
    · split
      · exact optSetSome ..
      · exact .ite h .stuck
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
  · exact (ptrAddrOf .w32 p).bind fun _ => .pure _
  · exact (ptrAddr p).bind fun _ => .pure _

theorem ptrOfAddr (al n : Nat) : ReadCongr (Sem.ptrOfAddr al n) :=
  (checkAddr ..).bind fun _ => (ptrFromAddr n).bind fun _ => .pure _

theorem nullPtrOfAddr (al n : Nat) : ReadCongr (Sem.nullPtrOfAddr al n) :=
  (checkAddr ..).bind fun _ => (ptrFromAddrNullable n).bind fun _ => .pure _

theorem alignTo (a b : Nat) (q : Ptr) : ReadCongr (Sem.alignTo a b q) :=
  .ite ((checkAlign ..).bind fun _ => .pure _) (.pure _)

theorem castPtr (f : Func) (env : Env) (a : Val) (b : Nat) : ReadCongr (Sem.castPtr f env a b) := by
  unfold Sem.castPtr
  refine .ite ((arbitraryWord.bind fun _ => .pure _ : ReadCongr Zig.undefPtr).bind fun _ => .pure _)
    ((lift _).bind fun _ => ?_)
  split
  · exact .pure _
  · exact (lift _).bind fun _ => alignTo ..

theorem optPtrAddr : ∀ q : Option Ptr, ReadCongr (Zig.optPtrAddr q)
  | none => .pure _
  | some p => ptrAddr p

theorem optPtrAddrOf (w : PtrWidth) : ∀ q : Option Ptr, ReadCongr (Zig.optPtrAddrOf w q)
  | none => .pure _
  | some p => ptrAddrOf w p

theorem optPtrOfAddr (al n : Nat) : ReadCongr (Sem.optPtrOfAddr al n) :=
  (checkAddr ..).bind fun _ => ReadCongr.bind
    (.ite (.pure _) ((ptrFromAddr n).bind fun _ => .pure _) : ReadCongr (Zig.optPtrFromAddr n)) fun _ => .pure _

theorem sliceCast (f : Func) (t : TyId) (b : Nat) (v : Value) : ReadCongr (Sem.sliceCast f t b v) := by
  unfold Sem.sliceCast
  split
  · exact (checkAlign ..).bind fun _ => .pure _
  · exact (checkAlign ..).bind fun _ => .pure _
  · exact .pure _
  · exact .stuck

theorem nullConv (c : NullCast) (q : Option Ptr) : ReadCongr (Sem.nullConv c q) := by
  unfold Sem.nullConv
  split
  · exact .pure _
  · exact (ptrRequireNonNull ..).bind fun _ => .pure _
  · exact (ptrToOptional ..).bind fun _ => .pure _
  · exact .stuck
  · exact .stuck
  · exact (lift _).bind fun _ => .pure _
  · exact .pure _
  · exact (optPtrAddr _).bind fun _ => .pure _
  · exact (optPtrAddrOf ..).bind fun _ => .pure _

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

theorem memsetOp (f : Func) (env : Env) (t : TyId) (p : Ptr) (n : BitVec 64) (a : Nat) (v : Val) :
    ReadCongr (Sem.memsetOp f env t p n a v) := by
  unfold Sem.memsetOp
  split
  · exact memset ..
  · exact memsetAs ..

theorem checkParentOf (f : Func) (c : TyId) (r : Ptr) : ReadCongr (Sem.checkParentOf f c r) := by
  unfold Sem.checkParentOf
  split
  · exact .pure _
  · exact checkParent ..
  · exact .stuck

theorem mapM {α β : Type} {g : α → MemM β} (h : ∀ a, ReadCongr (g a)) : ∀ l : List α, ReadCongr (l.mapM g)
  | [] => by rw [List.mapM_nil]; exact .pure _
  | a :: l => by rw [List.mapM_cons]; exact (h a).bind fun _ => (mapM h l).bind fun _ => .pure _

theorem caseHit (f : Func) (env : Env) (x : Value) (sc : SwitchCase) : ReadCongr (Sem.caseHit f env x sc) := by
  unfold Sem.caseHit
  split
  · exact .lift _
  · exact .ite ((mapM (fun _ => (lift _).bind fun _ => ptrEqAddr ..) _).bind fun _ => .pure _) .stuck
  · exact .ite (.lift _) .stuck

theorem libmScalar (f : Func) (op : Air2Lean.LibmOp) (t : TyId) (v : Value) : ReadCongr (Sem.libmScalar f op t v) := by
  unfold Sem.libmScalar
  split
  · exact (lift _).bind fun _ => (lift _).bind fun _ => (libmCall ..).bind fun _ => .pure _
  · exact .stuck

theorem libmLanes (f : Func) (op : Air2Lean.LibmOp) (c : TyId) (vs : List Value) :
    ReadCongr (Sem.libmLanes f op c vs) := by
  unfold Sem.libmLanes
  split
  · exact (lift _).bind fun _ => (lift _).bind fun _ => (mapM (fun _ => libmCall ..) _).bind fun _ => .pure _
  · exact .stuck

theorem onLanes (n : Option Nat) (v : Value) {k : Value → MemM Value} (hk : ∀ v, ReadCongr (k v)) :
    ReadCongr (Sem.onLanes n v k) := by
  unfold Sem.onLanes
  split
  · exact hk _
  · exact (lift _).bind fun _ => (mapM hk _).bind fun _ => .pure _

theorem onLanes₂ (n : Option Nat) (v w : Value) {k : Value → Value → MemM Value} (hk : ∀ v w, ReadCongr (k v w)) :
    ReadCongr (Sem.onLanes₂ n v w k) := by
  unfold Sem.onLanes₂
  split
  · exact hk _ _
  · exact (lift _).bind fun _ => (lift _).bind fun _ => (mapM (fun _ => hk _ _) _).bind fun _ => .pure _

theorem fastBinLane (fmt : FloatFmt) (op : FastBin) (v w : Value) : ReadCongr (Sem.fastBinLane fmt op v w) := by
  refine (lift _).bind fun _ => (lift _).bind fun _ => (fastBin ..).bind fun r => ?_
  cases r <;> exact .pure _

theorem fastUnLane (f : Func) (fmt : FloatFmt) (op : FastUn) (d : TyId) (v : Value) :
    ReadCongr (Sem.fastUnLane f fmt op d v) := by
  unfold Sem.fastUnLane
  split
  · exact (lift _).bind fun _ => (lift _).bind fun _ => .pure _
  · exact (lift _).bind fun _ => .pure _
  · exact (lift _).bind fun _ => (fastObserve _).bind fun _ => .pure _
  · split
    · refine (lift _).bind fun _ => ?_
      dsimp only
      split
      · exact (fastToIntSafe ..).bind fun _ => .pure _
      · exact (fastToInt ..).bind fun _ => .pure _
    · exact .stuck
  · exact .stuck

theorem fastReduce (fmt : FloatFmt) (op : ReduceOp) (n : Nat) (v : Value) : ReadCongr (Sem.fastReduce fmt op n v) := by
  refine (lift _).bind fun es => ?_
  split
  · exact .stuck
  · split
    · exact (fastReduce? ‹_›).bind fun _ => .pure _
    · exact .stuck

theorem evalFastBin (f : Func) (env : Env) (t : TyId) (op : FastBin) (a b : Val) :
    ReadCongr (Sem.evalFastBin f env t op a b) := by
  unfold Sem.evalFastBin
  split
  · exact (lift _).bind fun _ => (lift _).bind fun _ => onLanes₂ _ _ _ (fastBinLane _ _)
  · exact .stuck

theorem evalFastUn (f : Func) (env : Env) (t : TyId) (op : FastUn) (a : Val) :
    ReadCongr (Sem.evalFastUn f env t op a) := by
  unfold Sem.evalFastUn
  split
  · refine (lift _).bind fun _ => ?_
    split
    · exact fastReduce ..
    · exact onLanes _ _ (fastUnLane _ _ _ _)
  · exact .stuck

theorem lanePtrAt (f : Func) (env : Env) (p : Val) (rt : TyId) (idx : Val) :
    ReadCongr (Sem.lanePtrAt f env p rt idx) := by
  unfold Sem.lanePtrAt
  split
  · exact .ite ((lift _).bind fun _ => .pure _) .stuck
  · exact (lift _).bind fun _ => (lift _).bind fun _ => (checkBound ..).bind fun _ => .pure _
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
      | with_reducible exact loadPlace ..
      | with_reducible exact loadAs ..
      | with_reducible exact storePlace ..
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
      | with_reducible exact lanePtrAt ..
      | with_reducible exact sliceCast ..
      | with_reducible exact optPtrOfAddr ..
      | with_reducible exact nullPtrOfAddr ..
      | with_reducible exact ptrOfAddr ..
      | with_reducible exact alignTo ..
      | with_reducible exact castPtr ..
      | with_reducible exact addrOf ..
      | with_reducible exact itemBase ..
      | with_reducible exact checkBound ..
      | with_reducible exact checkCount ..
      | with_reducible exact checkSliceIndex ..
      | with_reducible exact memsetOp ..
      | with_reducible exact checkCopyLen ..
      | with_reducible exact memmove ..
      | with_reducible exact memcpy ..
      | with_reducible exact checkParentOf ..
      | with_reducible exact ptrNonnull ..
      | with_reducible exact tlsPtr ..
      | with_reducible exact returnAddress
      | with_reducible exact returnAddressOf ..
      | with_reducible exact libmScalar ..
      | with_reducible exact libmLanes ..
      | with_reducible exact evalFastBin ..
      | with_reducible exact evalFastUn ..
      | with_reducible exact ptrIsNull ..
      | with_reducible exact ptrRequireNonNull ..
      | with_reducible exact optPtrEqAddr ..
      | with_reducible exact ptrEqAddr ..
      | with_reducible exact ptrLt ..
      | with_reducible exact ptrLe ..
      | with_reducible refine ReadCongr.bind ?_ fun _ => ?_
      | split
      | dsimp only

theorem asmStuck {α : Type} : ReadCongr (Air2Lean.asmStuck : MemM α) := .lift _

theorem asmGuard (on : Bool) (locs : List (Ptr × Nat)) : ReadCongr (Air2Lean.asmGuard on locs) :=
  .ite (.ite (.pure _) (.throw _)) (.pure _)

theorem asmOps_store (f : Func) (t : TyId) (p : Ptr) (al : Nat) (v : Value) :
    ReadCongr ((asmOps f).store t p al v) := by
  cases v
  case int s w x => exact storeInt f s x p al
  case ptr q => exact withPtrEnc f fun e => @store _ e al p q
  all_goals exact (storeEnc f (some t) p al _ : ReadCongr (Sem.storeEnc f (some t) p al _))

theorem asmOld (f : Func) (o : AsmSlot Value) : ReadCongr (Air2Lean.asmOld (asmOps f) o) := by
  unfold Air2Lean.asmOld
  refine .ite ?_ (.pure _)
  split
  · exact (loadAs f ..).map _
  · exact (lift _).map _
  · exact asmStuck

theorem asmEnv : ∀ ws, ReadCongr (Air2Lean.asmEnv ws)
  | [] => .pure _
  | _ :: ws => (arbitraryWord.bind fun _ => .pure _ : ReadCongr (Zig.Asm.envWord _)).bind fun _ =>
      (asmEnv ws).bind fun _ => .pure _

theorem asmStore (f : Func) : ∀ vs, ReadCongr (Air2Lean.asmStore (asmOps f) vs)
  | [] => .pure _
  | (o, v) :: rest => by
    unfold Air2Lean.asmStore
    refine ReadCongr.bind ?_ fun _ => asmStore f rest
    split
    · exact asmOps_store ..
    · exact .pure _

theorem writeRegion (p : Ptr) (n : Nat) (bs : Array Byte) : ReadCongr (Zig.Asm.writeRegion p n bs) :=
  .ite (.pure _) (storeBytes ..)

theorem asmWriteRegions : ∀ ws, ReadCongr (Air2Lean.asmWriteRegions ws)
  | [] => .pure _
  | _ :: ws => (writeRegion ..).bind fun _ => asmWriteRegions ws

theorem asmBlock (run : AsmRun) (f : Func) (types : Array Ty) (d : Dialect) (entry : AsmAllowEntry) (source : String)
    (clobbers : Array String) (outs ins : List (AsmSlot Value)) (olds : List (Option Value))
    (bytes : List (Array Byte)) :
    ReadCongr (Air2Lean.asmBlock (asmOps f) run types d entry source clobbers outs ins olds bytes) := by
  unfold Air2Lean.asmBlock
  dsimp only
  split
  · exact .ite ((asmEnv _).map _) asmStuck
  · exact .lift _
  all_goals exact asmStuck

theorem asmFinish (f : Func) (outs : List (AsmSlot Value)) (olds : List (Option Value)) (writes : List (Ptr × Nat))
    (x : AsmResult) : ReadCongr (Air2Lean.asmFinish (asmOps f) outs olds writes x) :=
  .ite ((asmWriteRegions _).bind fun _ => (lift _).bind fun _ => (asmStore ..).bind fun _ => .pure _) asmStuck

theorem deviceLoad (d : Device) (f : Func) (rt : TyId) (a : Nat) (q : Ptr) : ReadCongr (Sem.deviceLoad d f rt a q) := by
  unfold Sem.deviceLoad
  split
  · exact (vload ..).map _
  · exact .stuck

/-- So does a step on the program's device. -/
theorem envStep? {w : ProgramEnv} {f : Func} {env : Env} {i : Inst} {s : EnvStep} (h : Sem.envStep? w f env i = some s) :
    ReadCongr s.mem := by
  have hproj : ∀ d q k, ReadCongr (Sem.deviceProject d q k) := fun d q k => (ptrProjectDevice d q k).map _
  have hstep : ∀ {p : Val} {mk : MemM Value → EnvStep} {step}, deviceStep? w f env p mk step = some s →
      (∀ x, (mk x).mem = x) → (∀ d g t q a, ReadCongr (step d g t q a)) → ReadCongr s.mem := by
    intro p mk step h hmk hs
    obtain ⟨_, _, _, _, rfl⟩ := deviceStep?_some h
    rw [hmk]
    exact (lift _).bind fun q => hs _ _ _ _ _
  obtain ⟨id, ty, op⟩ := i
  cases op <;> simp only [Sem.envStep?, reduceCtorEq] at h
  case load => exact hstep h (fun _ => rfl) fun _ _ _ _ _ => deviceLoad ..
  case store =>
    refine hstep h (fun _ => rfl) fun _ _ _ _ _ => ?_
    split
    · exact (lift _).bind fun _ => (vstore ..).bind fun _ => .pure _
    · exact .stuck
  case ptrElemVal =>
    refine hstep h (fun _ => rfl) fun _ _ _ _ _ => (lift _).bind fun _ => ?_
    split
    · exact (checkCount ..).bind fun _ => deviceLoad ..
    · exact .stuck
  case fieldPtr =>
    refine hstep h (fun _ => rfl) fun _ _ _ _ _ => ?_
    split
    · exact hproj _ _ _
    · exact .stuck
  case ptrAdd =>
    refine hstep h (fun _ => rfl) fun _ _ _ _ _ => (lift _).bind fun _ => ?_
    split
    · exact hproj _ _ _
    · exact .stuck
  case elemPtr =>
    split at h
    · cases h
    refine hstep h (fun _ => rfl) fun _ _ _ _ _ => (lift _).bind fun _ => (checkCount ..).bind fun _ => ?_
    split
    · exact hproj _ _ _
    · exact .stuck
  case asm =>
    split at h
    · split at h
      · cases h
        show ReadCongr (deviceAsm _ _ _ _ _ _ _)
        unfold deviceAsm
        refine (lift _).bind fun _ => ?_
        split
        · exact (vasmEffect ..).bind fun _ => .pure _
        · split
          · exact (vasm ..).map _
          · exact .stuck
      · cases h
    · cases h

/-- So does the step of an assembly block. -/
theorem evalAsm (run : AsmRun) (f : Func) (env : Env) (cells : InstId → Option Value) (i : Inst) :
    ReadCongr (Sem.evalAsm run f env cells i) := by
  unfold Sem.evalAsm
  split
  · refine (lift _).bind fun _ => (lift _).bind fun _ => ?_
    split
    · exact (asmGuard ..).bind fun _ => (mapM (asmOld f) _).bind fun _ => (lift _).bind fun _ => (lift _).bind fun _ =>
        (asmGuard ..).bind fun _ => (mapM (fun _ => .ite (.pure _) (loadBytes ..)) _).bind fun _ =>
          (asmBlock ..).bind fun _ => asmFinish ..
    · exact .lift _
  · exact .lift _

end ReadCongr

/-! ## Two runs up to reads

`RelN E l r x y` relates a run `x` of the interpreter with a run `y` of the generated side: `y` ends in
an error of `E` (a slice that it read has an item outside its type, or the read races: the callee need
not read that item), or they agree up to reads. With `l` (`r`) the first (the second) may have no
behaviour: a step of a fixpoint induction on that side. -/

/-- Two results agree, up to the errors `E` of the second and a missing behaviour of either side. -/
def RelN {α : Type} (E : Error → Prop) (l r : Bool) (x y : Result (α × Mem)) : Prop :=
  (l = true ∧ x.run = none) ∨ (r = true ∧ y.run = none) ∨ (∃ e, E e ∧ y.run = some (.error e)) ∨
    RelR SameUpTo x y

/-- From memories up to reads, `x` and `y` agree (`RelN`). -/
def Agrees {α : Type} (E : Error → Prop) (l r : Bool) (x y : MemM α) : Prop :=
  ∀ m m', Near m m' → RelN E l r (x.run m) (y.run m')

section Agrees

variable {α β : Type} {E : Error → Prop} {l r : Bool}

theorem relN_pure {a : α} {m m' : Mem} (h : Near m m') :
    RelN E l r (pure (a, m)) (pure (a, m')) := .inr (.inr (.inr ⟨rfl, h⟩))

theorem RelN.bind {x y : Result (α × Mem)} {f g : α × Mem → Result (β × Mem)} (h : RelN E l r x y)
    (hf : ∀ a m m', Near m m' → RelN E l r (f (a, m)) (g (a, m'))) :
    RelN E l r (x >>= f) (y >>= g) := by
  rcases h with ⟨hl, h⟩ | ⟨hr, h⟩ | ⟨e, he, h⟩ | h
  · exact .inl ⟨hl, by rw [Result.run_bind', h]⟩
  · exact .inr (.inl ⟨hr, by rw [Result.run_bind', h]⟩)
  · exact .inr (.inr (.inl ⟨e, he, by rw [Result.run_bind', h]⟩))
  · unfold RelR at h
    rcases hx : x.run with _ | (e | ⟨a, m⟩) <;> rcases hy : y.run with _ | (e' | ⟨b, m'⟩) <;>
      simp only [hx, hy] at h
    · refine .inr (.inr (.inr ?_))
      unfold RelR; rw [Result.run_bind', Result.run_bind', hx, hy]; trivial
    · refine .inr (.inr (.inr ?_))
      unfold RelR; rw [Result.run_bind', Result.run_bind', hx, hy]; exact h
    · obtain ⟨h1, h2⟩ := h
      dsimp only at h1 h2
      subst h1
      have := hf a m m' h2
      have ex : (x >>= f).run = (f (a, m)).run := by rw [Result.run_bind', hx]
      have ey : (y >>= g).run = (g (a, m')).run := by rw [Result.run_bind', hy]
      unfold RelN RelR at this ⊢
      rw [ex, ey]
      exact this

/-- The two one-sided statements give the exact one. -/
theorem RelN.both {x y : Result (α × Mem)} (h₁ : RelN E true r x y) (h₂ : RelN E l true x y) :
    RelN E l r x y := by
  unfold RelN RelR at *
  rcases hx : x.run with _ | (e | a) <;> rcases hy : y.run with _ | (e' | b) <;>
    simp only [hx, hy, reduceCtorEq, and_false, and_true, false_or, or_false, true_or, or_true,
      Option.some.injEq, Except.error.injEq, exists_eq_right'] at h₁ h₂ ⊢ <;>
    first | trivial | exact h₁ | exact h₂

theorem RelN.weaken {x y : Result (α × Mem)} (h : RelN E l r x y) : RelN E true r x y :=
  h.imp (fun h => ⟨rfl, h.2⟩) id

theorem RelN.weaken_right {x y : Result (α × Mem)} (h : RelN E l r x y) : RelN E l true x y :=
  h.imp id fun h => h.imp (fun h => ⟨rfl, h.2⟩) id

theorem Agrees.weaken {x y : MemM α} (h : Agrees E l r x y) : Agrees E true r x y :=
  fun m m' hn => (h m m' hn).weaken

theorem _root_.Air2Lean.Sem.ReadCongr.agrees {x : MemM α} (h : ReadCongr x) : Agrees E l r x x :=
  fun m m' hn => .inr (.inr (.inr (h.run m m' hn)))

theorem Agrees.bind {x y : MemM α} {f g : α → MemM β} (h : Agrees E l r x y)
    (hf : ∀ a, Agrees E l r (f a) (g a)) : Agrees E l r (x >>= f) (y >>= g) := by
  intro m m' hn
  simp only [StateT.run_bind]
  exact (h m m' hn).bind fun a m m' hn => hf a m m' hn

theorem Agrees.ite {c : Prop} [Decidable c] {x x' y y' : MemM α} (h : Agrees E l r x y)
    (h' : Agrees E l r x' y') : Agrees E l r (if c then x else x') (if c then y else y') := by
  split <;> assumption

/-- A computation that agrees with itself where the first run has a behaviour has the congruence: the
relation is symmetric. -/
theorem _root_.Air2Lean.Sem.ReadCongr.of_agrees {x : MemM α}
    (h : Agrees (fun _ => False) true false x x) : ReadCongr x := by
  refine ⟨fun m m' hn => ?_⟩
  have h₁ := h m m' hn
  have h₂ := h m' m hn.symm
  unfold RelN RelR at h₁ h₂
  unfold RelR
  rcases hx : (x.run m).run with _ | (e | a) <;> rcases hy : (x.run m').run with _ | (e' | b) <;>
    simp only [hx, hy, reduceCtorEq, and_false, false_and, and_true, false_or, or_false,
      or_true, exists_false, Bool.false_eq_true] at h₁ h₂ ⊢ <;>
    first | trivial | exact h₁

/-! ### Steps of the interpreter -/

/-- `Agrees` for steps over a frame: from the same frame, the same values and frames. -/
def AgreesS (E : Error → Prop) (l r : Bool) (x y : SM α) : Prop := ∀ fr, Agrees E l r (x.run fr) (y.run fr)

theorem agreesS_pure (a : α) : AgreesS E l r (pure a : SM α) (pure a) := fun fr => (ReadCongr.pure (a, fr)).agrees

theorem agreesS_bind {x y : SM α} {f g : α → SM β} (h : AgreesS E l r x y)
    (hf : ∀ a, AgreesS E l r (f a) (g a)) : AgreesS E l r (x >>= f) (y >>= g) := by
  intro fr
  simp only [StateT.run_bind]
  exact (h fr).bind fun p => hf p.1 p.2

theorem agreesS_map {x y : SM α} (g : α → β) (h : AgreesS E l r x y) : AgreesS E l r (g <$> x) (g <$> y) := by
  simp only [map_eq_pure_bind]
  exact agreesS_bind h fun _ => agreesS_pure _

theorem agreesS_liftMem {x y : MemM α} (h : Agrees E l r x y) : AgreesS E l r (liftMem x) (liftMem y) := by
  intro fr
  simp only [liftMem, StateT.run_lift]
  exact h.bind fun a => (ReadCongr.pure (a, fr)).agrees

/-- The answer of a call. -/
theorem agreesS_lift {x y : MemM α} (h : Agrees E l r x y) :
    AgreesS E l r (StateT.lift x : SM α) (StateT.lift y) := agreesS_liftMem h

theorem agreesS_liftR (x : Result α) : AgreesS E l r (liftR x) (liftR x) :=
  agreesS_liftMem (ReadCongr.lift x).agrees

theorem agreesS_get : AgreesS E l r (get : SM Frame) get := fun fr => (ReadCongr.pure (fr, fr)).agrees

theorem agreesS_modify (g : Frame → Frame) : AgreesS E l r (modify g : SM Unit) (modify g) :=
  fun fr => (ReadCongr.pure ((), g fr)).agrees

/-- A step of the OS model on its operands. -/
theorem agreesS_osRun {X α : Type} (enc : α → Value) (x : Result X) {step : X → MemM α} (h : ∀ x, ReadCongr (step x)) :
    AgreesS E l r (osRun enc x step) (osRun enc x step) :=
  agreesS_bind (agreesS_liftR x) fun x => agreesS_lift ((h x).map enc).agrees

/-- A call of the OS model: a mapping and the `errno` cell read no footprint and no clock
(`ReadCongr.mmap`, …), and a row of the scheduler is stuck here. -/
theorem agreesS_evalOs (w : ProgramEnv) (f : Func) (env : Env) (fn : OsFn) (args : List Val) :
    AgreesS E l r (evalOs w f env fn args) (evalOs w f env fn args) := by
  unfold evalOs
  dsimp only
  repeat' first
    | exact agreesS_liftR _
    | exact agreesS_osRun _ _ fun _ => ReadCongr.mmap ..
    | exact agreesS_osRun _ _ fun _ => ReadCongr.munmap ..
    | exact agreesS_osRun _ _ fun _ => ReadCongr.mremap ..
    | exact agreesS_osRun _ _ fun _ => ReadCongr.errnoPtr
    | exact agreesS_osRun _ _ fun _ => ReadCongr.sched_getaffinity ..
    | exact agreesS_osRun _ _ fun _ => ReadCongr.stuck
    | split

section Loop
open Lean.Order

theorem relN_adm_left (y : Result (α × Mem)) : admissible (fun x : Result (α × Mem) => RelN E true r x y) := by
  apply admissible_flatOrder
  exact .inl ⟨rfl, rfl⟩

theorem relN_adm_right (x : Result (α × Mem)) : admissible (fun y : Result (α × Mem) => RelN E l true x y) := by
  apply admissible_flatOrder
  exact .inr (.inl ⟨rfl, rfl⟩)

/-- Two loops agree when their iterations do. -/
theorem agreesS_loop {b₁ b₂ : SM α} (again : α → Bool) (h : AgreesS E l r b₁ b₂) :
    AgreesS E l r (Zig.loop b₁ again) (Zig.loop b₂ again) := by
  have hA : ∀ fr m m', Near m m' →
      RelN E true r (((Zig.loop b₁ again).run fr).run m) (((Zig.loop b₂ again).run fr).run m') := by
    apply Zig.loop.fixpoint_induct b₁ again (motive := fun w => ∀ fr m m', Near m m' →
      RelN E true r ((w.run fr).run m) (((Zig.loop b₂ again).run fr).run m'))
    · apply admissible_pi; intro fr; apply admissible_pi; intro m; apply admissible_pi; intro m'
      apply admissible_imp
      exact admissible_apply (fun _ (v : MemM (α × Frame)) => RelN E true r (v m) _) fr
        (admissible_apply (fun _ (x : Result ((α × Frame) × Mem)) => RelN E true r x _) m (relN_adm_left _))
    · intro w hw fr m m' hn
      rw [Zig.loop.eq_1 b₂ again]
      show RelN E true r (((b₁ >>= fun e => if again e then w else pure e).run fr).run m) _
      simp only [StateT.run_bind]
      refine (h fr m m' hn).weaken.bind ?_
      rintro ⟨e, fr'⟩ m m' hn
      dsimp only
      split
      · exact hw fr' m m' hn
      · exact relN_pure hn
  have hB : ∀ fr m m', Near m m' →
      RelN E l true (((Zig.loop b₁ again).run fr).run m) (((Zig.loop b₂ again).run fr).run m') := by
    apply Zig.loop.fixpoint_induct b₂ again (motive := fun w => ∀ fr m m', Near m m' →
      RelN E l true (((Zig.loop b₁ again).run fr).run m) ((w.run fr).run m'))
    · apply admissible_pi; intro fr; apply admissible_pi; intro m; apply admissible_pi; intro m'
      apply admissible_imp
      exact admissible_apply (fun _ (v : MemM (α × Frame)) => RelN E l true _ (v m')) fr
        (admissible_apply (fun _ (x : Result ((α × Frame) × Mem)) => RelN E l true _ x) m' (relN_adm_right _))
    · intro w hw fr m m' hn
      rw [Zig.loop.eq_1 b₁ again]
      show RelN E l true _ (((b₂ >>= fun e => if again e then w else pure e).run fr).run m')
      simp only [StateT.run_bind]
      refine (h fr m m' hn).weaken_right.bind ?_
      rintro ⟨e, fr'⟩ m m' hn
      dsimp only
      split
      · exact hw fr' m m' hn
      · exact relN_pure hn
  exact fun fr m m' hn => (hA fr m m' hn).both (hB fr m m' hn)

end Loop

/-- The value of a `ret_load`. -/
theorem agreesS_retLoadVal (f : Func) (env : Env) (id : InstId) (p : Val) :
    AgreesS E l r (retLoadVal f env id p) (retLoadVal f env id p) := by
  unfold retLoadVal
  split
  · refine agreesS_bind (agreesS_liftR _) fun v => ?_
    split
    · exact agreesS_bind agreesS_get fun _ => agreesS_liftR _
    · exact agreesS_liftMem (ReadCongr.evalMem ..).agrees
  · split
    · exact agreesS_pure _
    · exact agreesS_liftR _

/-- An assembly block, with its writes of locals. -/
theorem agreesS_asmStep (run : AsmRun) (f : Func) (env : Env) (i : Inst) :
    AgreesS E l r (asmStep run f env i) (asmStep run f env i) := by
  have hwrites : ∀ vs, AgreesS E l r (asmWrites f vs) (asmWrites f vs) := by
    intro vs
    induction vs with
    | nil => exact agreesS_pure _
    | cons p vs ih =>
      obtain ⟨_ | ⟨k, pt, path⟩, v⟩ := p
      · exact ih
      · exact agreesS_bind (agreesS_bind agreesS_get fun _ => agreesS_liftR _) fun _ =>
          agreesS_bind (agreesS_modify _) fun _ => ih
  unfold asmStep
  split
  -- A stop has no meaning in a body over memory only.
  · exact agreesS_liftR (stuck : Result Value)
  split
  · exact agreesS_bind agreesS_get fun _ => agreesS_bind (agreesS_liftMem (ReadCongr.evalAsm ..).agrees) fun _ =>
      agreesS_bind (hwrites _) fun _ => agreesS_pure _
  · exact agreesS_liftR _

/-- A step on the program's device, or the one in its place. -/
theorem agreesS_onEnv (w : ProgramEnv) (f : Func) (env : Env) (i : Inst) {x y : SM Value} (h : AgreesS E l r x y) :
    AgreesS E l r (onEnv w f env i x) (onEnv w f env i y) := by
  unfold onEnv
  split
  · rename_i s hs
    have := (ReadCongr.envStep? hs).agrees (E := E) (l := l) (r := r)
    cases s <;> exact agreesS_liftMem this
  · exact h

/-- Two rounds of a loop agree when their bodies do: the tick does not read the oracle. -/
theorem agreesS_iteration (prog : Prog) (f : Func) (args : List Value) {o₁ o₂ : Oracle}
    (slots : List (InstId × Zig.Ptr)) {b₁ b₂ : SM α} (h : AgreesS E l r b₁ b₂) :
    AgreesS E l r (iteration ⟨prog, f, args, o₁, fun _ => none, slots⟩ b₁)
      (iteration ⟨prog, f, args, o₂, fun _ => none, slots⟩ b₂) := by
  simp only [iteration]
  split
  · exact agreesS_bind (agreesS_liftMem ReadCongr.tick.agrees) fun _ => h
  · exact h

theorem ReadCongr.abiConv? (c : Option AbiPtrConv) (v : Value) : ReadCongr (abiConv? c v) := by
  cases c with
  | none => exact .pure _
  | some c =>
    show ReadCongr (abiConv c v)
    unfold abiConv
    refine .ite (.pure _) ((ReadCongr.lift _).bind fun p => .ite ?_ ?_)
    · exact (ReadCongr.abiPtrOpt ..).bind fun _ => .pure _
    · exact (ReadCongr.abiPtr ..).bind fun _ => .pure _

theorem ReadCongr.abiArgs (a : AbiCall) : ∀ (vs : List Value) (k : Nat), ReadCongr (abiArgs a k vs)
  | [], _ => .pure _
  | _ :: vs, k => (ReadCongr.abiConv? ..).bind fun _ => (ReadCongr.abiArgs a vs (k + 1)).bind fun _ => .pure _

/-- A call of a function, with its conversions. -/
theorem agreesS_callFn (prog : Prog) (f : Func) (args : List Value) {o₁ o₂ : Oracle}
    (slots : List (InstId × Zig.Ptr)) (h : ∀ n vs, Agrees E l r (o₁ n vs) (o₂ n vs)) (via : Option String)
    (name : String) (vs : List Value) :
    AgreesS E l r (callFn ⟨prog, f, args, o₁, fun _ => none, slots⟩ via name vs)
      (callFn ⟨prog, f, args, o₂, fun _ => none, slots⟩ via name vs) := by
  unfold callFn
  dsimp only
  split
  · exact agreesS_lift (h _ _)
  · exact agreesS_bind (agreesS_liftMem (ReadCongr.abiArgs ..).agrees) fun _ =>
      agreesS_bind (agreesS_lift (h _ _)) fun _ => agreesS_liftMem (ReadCongr.abiConv? ..).agrees

/-- **One body under two oracles.** When two oracles answer every call alike up to reads, the runs of a
body do. -/
theorem execBody_agrees (prog : Prog) (f : Func) (args : List Value) {o₁ o₂ : Oracle}
    (slots : List (InstId × Zig.Ptr)) (h : ∀ n vs, Agrees E l r (o₁ n vs) (o₂ n vs)) :
    ∀ body env, AgreesS E l r (execBody ⟨prog, f, args, o₁, fun _ => none, slots⟩ body env)
      (execBody ⟨prog, f, args, o₂, fun _ => none, slots⟩ body env) := by
  apply execBody.induct ⟨prog, f, args, o₁, fun _ => none, slots⟩
    (motive2 := fun i rest env => AgreesS E l r (execInst ⟨prog, f, args, o₁, fun _ => none, slots⟩ i rest env)
      (execInst ⟨prog, f, args, o₂, fun _ => none, slots⟩ i rest env))
    (motive4 := fun x cs el env => AgreesS E l r
      (execSwitch ⟨prog, f, args, o₁, fun _ => none, slots⟩ x cs el env)
      (execSwitch ⟨prog, f, args, o₂, fun _ => none, slots⟩ x cs el env))
    (motive5 := fun id body env => AgreesS E l r (execLoop ⟨prog, f, args, o₁, fun _ => none, slots⟩ id body env)
      (execLoop ⟨prog, f, args, o₂, fun _ => none, slots⟩ id body env))
    (motive3 := fun id cs el env => AgreesS E l r
      (execDispatch ⟨prog, f, args, o₁, fun _ => none, slots⟩ id cs el env)
      (execDispatch ⟨prog, f, args, o₂, fun _ => none, slots⟩ id cs el env))
  case case1 => intros; simp only [execBody]; exact agreesS_liftR _
  case case2 => intro i rest env ih; simp only [execBody]; exact ih
  case case33 => intro x el env ih; simp only [execSwitch]; exact ih
  case case34 =>
    intro x sc more el env ihb ihm
    unfold execSwitch
    refine agreesS_bind (agreesS_liftMem (ReadCongr.caseHit ..).agrees) fun b => ?_
    split
    · exact ihb
    · exact ihm
  case case35 =>
    intro id body env ih
    simp only [execLoop]
    exact agreesS_loop _ (agreesS_iteration prog f args slots ih)
  case case32 =>
    intro id cs el env ih
    simp only [execDispatch]
    refine agreesS_loop _ (agreesS_iteration prog f args slots (agreesS_bind agreesS_get fun fr => ?_))
    split
    · exact ih _
    · exact agreesS_liftR _
  all_goals
    intro i; obtain ⟨id, ty, op⟩ := i; intro rest env; intros
    simp only at *
    subst_vars
    simp only [execInst, evalStep_memM, callValue_memM, callPtr]
    try simp only [*, ↓reduceIte, Bool.false_eq_true]
    repeat' (first
      | assumption
      | contradiction
      | with_reducible exact agreesS_pure _
      | with_reducible exact agreesS_liftR _
      | with_reducible exact agreesS_get
      | with_reducible exact agreesS_modify _
      | with_reducible exact agreesS_retLoadVal ..
      | with_reducible exact agreesS_evalOs ..
      | with_reducible exact agreesS_liftMem (ReadCongr.evalMem ..).agrees
      | with_reducible exact agreesS_asmStep ..
      | with_reducible refine agreesS_onEnv _ _ _ _ ?_
      | with_reducible exact agreesS_map _ (agreesS_liftR _)
      | with_reducible exact agreesS_callFn prog f args slots h _ _ _
      | with_reducible exact agreesS_lift (h _ _)
      | with_reducible refine agreesS_bind ?_ fun _ => ?_
      | (apply_assumption <;> first | rfl | assumption; done)
      | split)

theorem ReadCongr.frees : ∀ ps : List (InstId × Ptr), ReadCongr (ps.forM fun s => Zig.free s.2)
  | [] => .pure _
  | p :: ps => (ReadCongr.free p.2).bind fun _ => frees ps

theorem ReadCongr.allocSlots : ∀ ss, ReadCongr (Sem.allocSlots ss : MemM _)
  | [] => .pure _
  | _ :: ss => (ReadCongr.alloc ..).bind fun _ => (allocSlots ss).bind fun _ => .pure _

theorem ReadCongr.ownerCheck (name : String) (args : List Value) : ReadCongr (Sem.ownerCheck name args : MemM _) := by
  obtain h | h := ownerCheck_memM name args <;> rw [h]
  · exact .pure _
  · exact .stuck

/-- **One function under two oracles** (`execBody_agrees`). -/
theorem execFunc_agrees (prog : Prog) (f : Func) (args : List Value) {o₁ o₂ : Oracle}
    (h : ∀ n vs, Agrees E l r (o₁ n vs) (o₂ n vs)) :
    Agrees E l r (execFunc prog o₁ f args) (execFunc prog o₂ f args) := by
  unfold execFunc
  repeat' first
    | exact (ReadCongr.pure _).agrees
    | exact ReadCongr.stuck.agrees
    | exact (ReadCongr.ownerCheck _ _).agrees
    | exact ReadCongr.tick.agrees
    | exact ReadCongr.enterFrame.agrees
    | exact ReadCongr.leaveFrame.agrees
    | exact (ReadCongr.frees _).agrees
    | exact (ReadCongr.allocSlots _).agrees
    | exact execBody_agrees prog f args _ h _ _ {}
    | with_reducible refine Agrees.bind ?_ fun _ => ?_
    | split

end Agrees

/-! ## The congruence of the program -/

section Run
open Lean.Order

theorem agrees_adm {α : Type} {E : Error → Prop} {r : Bool} (y : MemM α) :
    admissible (fun x : MemM α => Agrees E true r x y) := by
  apply admissible_pi; intro m; apply admissible_pi; intro m'; apply admissible_imp
  exact admissible_apply (fun _ (x : Result (α × Mem)) => RelN E true r x _) m (relN_adm_left _)

/-- The registry models of `p` do the same from memories up to the reads of the running thread. The
interpreter cannot know it of a model, so a certificate that uses the congruence of the program proves it
for its models (`of_empty`: there are none). -/
class ModelsCongr (p : Prog) [Models p] : Prop where
  congr : ∀ name args, p.isModel name = true → ReadCongr (modelCall p name args)

theorem ModelsCongr.of_empty {p : Prog} [Models p] (h : p.models = #[]) : ModelsCongr p :=
  ⟨fun name _ hm => by rw [isModel_of_empty h name] at hm; cases hm⟩

/-- No function of a certificate calls a model: every model's call is stuck. -/
theorem ModelsCongr.of_stuck {p : Prog} [Models p] (h : ∀ name args, Models.ext p name args = StateT.lift Sem.stuck) :
    ModelsCongr p :=
  ⟨fun name args hm => by
    have : modelCall p name args = StateT.lift Sem.stuck := by
      simp only [modelCall, hm, ite_true, h]; rfl
    rw [this]; exact .stuck⟩

theorem modelCall_congr (p : Prog) [Models p] [ModelsCongr p] (name : String) (args : List Value) :
    ReadCongr (modelCall p name args) := by
  cases h : p.isModel name with
  | true => exact ModelsCongr.congr name args h
  | false => rw [modelCall_stuck h]; exact .stuck

/-- **The congruence of a whole run**: every function of a program does the same from memories up to
the reads of the running thread, and leaves two such memories. -/
theorem run_congr (p : Prog) [Models p] [ModelsCongr p] (n : String) (args : List Value) : ReadCongr (run p n args) := by
  refine .of_agrees ?_
  revert n args
  apply run.fixpoint_induct p (motive := fun o => ∀ n args, Agrees (fun _ => False) true false (o n args) (run p n args))
  · apply admissible_pi; intro n; apply admissible_pi; intro args
    exact admissible_apply (fun _ (o : List Value → MemM Value) => Agrees _ true false (o args) _) n
      (admissible_apply (fun _ (x : MemM Value) => Agrees _ true false x _) args (agrees_adm _))
  · intro o ih n args
    show Agrees _ true false (match p.lookup n with | some f => execFunc p o f args | none => modelCall p n args) _
    rw [run]
    rcases p.lookup n with _ | f
    · exact (modelCall_congr p n args).agrees
    · exact execFunc_agrees p f args ih

end Run

/-! ## The calls of a generated caller

A certificate answers the calls of a function in `Zig.MemM` by an oracle `G` over the generated
definitions: a callee of slices reads them first (`Zig.readSlice`), as the generated caller does. The
theorems below give that `G`'s answers agree with the program's (`Agrees`), for each kind of callee, and
then for the caller, whose body under `G` is its generated definition. -/

section Calls

variable {α : Type} {E : Error → Prop} {l r : Bool}

theorem Agrees.of_eq {x y : MemM α} (hx : ReadCongr x) (h : ∀ m, x.run m = y.run m) : Agrees E l r x y := by
  intro m m' hn
  rw [← h]
  exact hx.agrees m m' hn

theorem Agrees.of_below {x x' y : MemM α} (hx : Lean.Order.PartialOrder.rel x' x) (h : Agrees E l r x y) :
    Agrees E true r x' y := by
  intro m m' hn
  have hb : Lean.Order.PartialOrder.rel (x'.run m) (x.run m) := hx m
  have h := h m m' hn
  generalize x'.run m = z, x.run m = w at hb h
  cases hb with
  | bot => exact .inl ⟨rfl, rfl⟩
  | refl => exact h.weaken

/-- **A callee of a slice.** The generated caller reads the slice `s` and goes on with its items `a`;
the interpreter's callee has read nothing yet. -/
theorem RelN.readSlice {β : Type} [Enc α] [DecodesUb α] {al : Nat} {s : Slice} {x : Result (β × Mem)}
    {k : Array α → MemM β} {m m' : Mem} (hn : Near m m')
    (h : ∀ a m', Near m m' → readAt m (Zig.readSlice α al s) = pure a →
      RelN ReadErr l r x ((k a).run m')) :
    RelN ReadErr l r x ((Zig.readSlice α al s >>= k).run m') := by
  rw [StateT.run_bind]
  have hc := (ReadCongr.readSlice (α := α) al s).run m m' hn
  unfold RelR at hc
  rcases hy : ((Zig.readSlice α al s).run m').run with _ | (e | ⟨a, m₁⟩)
  · exact (readSlice_defined al s m' hy).elim
  · exact .inr (.inr (.inl ⟨e, readSlice_errs hy, by rw [Result.run_bind', hy]⟩))
  · rcases hx : ((Zig.readSlice α al s).run m).run with _ | (e | ⟨a', m₀⟩) <;> simp only [hx, hy] at hc
    obtain ⟨rfl, -⟩ := hc
    have hk := h a' m₁ (hn.trans (.readSlice hn.right hy)) (readAt_of_run hx)
    rw [show (Zig.readSlice α al s).run m' = pure (a', m₁) from Result.eq_pure_of_run hy, pure_bind]
    exact hk

/-- The end of `RelN.readSlice`: the callee answers from the items as its view does (`<d>_answer` of a
certificate). -/
theorem RelN.answer {le : Bool} {x : MemM Value} {y : Result α} {enc : α → Value} {m m' : Mem} (hx : ReadCongr x)
    (hn : Near m m')
    (h : RelLe le (fun (p q : Value × Mem) => p.1 = q.1 ∧ p.1.noPtr = true ∧ UpToReads m p.2 ∧ q.2 = m)
      (x.run m) ((fun v => (enc v, m)) <$> y)) :
    RelN E le r (x.run m) ((fun v => (enc v, m')) <$> y) := by
  rcases h with h | h
  · exact .inl h
  refine .inr (.inr (.inr ?_))
  have hw := hx.run m m (.refl hn.left)
  unfold RelR at h hw ⊢
  rw [ExceptT.run_map] at h ⊢
  rcases hxr : (x.run m).run with _ | (e | ⟨v, m₁⟩) <;> rcases hyr : y.run with _ | (e' | w) <;>
    simp only [hxr, hyr] at h hw ⊢ <;>
    first
      | exact h
      | exact ⟨h.1, (Near.of_upToReads h.2.2.1 hn.left hw.2.left).symm.trans hn⟩

/-- A function that is `G`'s answer agrees with it. -/
theorem Agrees.of_run_eq {p : Prog} [Models p] [ModelsCongr p] {n : String} {G : Oracle} (h : ∀ args, run p n args = G n args)
    (args : List Value) : Agrees E l r (run p n args) (G n args) :=
  .of_eq (run_congr p n args) fun m => by rw [h]

/-- A function whose behaviours are `G`'s agrees with it where it has one. -/
theorem Agrees.of_run_le {p : Prog} [Models p] [ModelsCongr p] {n : String} {G : Oracle}
    (h : ∀ args, Lean.Order.PartialOrder.rel (run p n args) (G n args)) (args : List Value) :
    Agrees E true r (run p n args) (G n args) := by
  intro m m' hn'
  have hc' := (run_congr p n args).run m m' hn'
  have hb : Lean.Order.PartialOrder.rel ((run p n args).run m') ((G n args).run m') := h args m'
  generalize (G n args).run m' = y at hb
  generalize (run p n args).run m' = z at hb hc'
  cases hb with
  | bot =>
    refine .inl ⟨rfl, ?_⟩
    unfold RelR at hc'
    rcases hx : ((run p n args).run m).run with _ | (e | a)
    · rfl
    · rw [hx] at hc'; exact hc'.elim
    · rw [hx] at hc'; exact hc'.elim
  | refl => exact .inr (.inr (.inr hc'))

theorem agrees_illTyped {p : Prog} [Models p] {n : String} {f : Func} {args : List Value} (hf : p.lookup n = some f)
    (h : ¬argsOk f f.params.toList args = true) : Agrees E l r (run p n args) (StateT.lift stuck) := by
  rw [run_illTyped hf h]; exact ReadCongr.stuck.agrees

/-- A function whose body calls only `names` depends on the oracle only there. -/
theorem execFunc_calls {p : Prog} {f : Func} {names : List String} {o₁ o₂ : Oracle}
    (hc : Walk.everyBody (callsIn (p.fnTargets f) names) f.body.toList = true) (h : ∀ n ∈ names, o₁ n = o₂ n)
    (args : List Value) : execFunc p o₁ f args = execFunc p o₂ f args := by
  unfold execFunc
  simp only [execBody_calls p f args (fun _ => none) _ h _ _ hc]

/-- The oracle `o` on `names`, and no answer elsewhere. -/
def Oracle.only (names : List String) (o : Oracle) : Oracle :=
  fun c args => if c ∈ names then o c args else StateT.lift stuck

theorem Oracle.only_eq {names : List String} {o : Oracle} : ∀ c ∈ names, o c = o.only names c := fun c hc => by
  funext args; simp only [Oracle.only, hc, ite_true]

/-- Oracles that agree on the callees of `f` give runs of `f` that agree. -/
theorem execFunc_agrees_calls {p : Prog} {f : Func} {names : List String} {o A : Oracle}
    (hc : Walk.everyBody (callsIn (p.fnTargets f) names) f.body.toList = true)
    (hcall : ∀ c ∈ names, ∀ args, Agrees E l r (o c args) (A c args)) (args : List Value) :
    Agrees E l r (execFunc p o f args) (execFunc p A f args) := by
  rw [execFunc_calls hc Oracle.only_eq, execFunc_calls (o₁ := A) hc Oracle.only_eq]
  refine execFunc_agrees p f args fun c args => ?_
  by_cases h : c ∈ names
  · simp only [Oracle.only, h, ite_true]; exact hcall c h args
  · simp only [Oracle.only, h, ite_false]; exact ReadCongr.stuck.agrees

/-- **One caller.** A function whose callees answer as `G` does, and whose run under `G` is `G`'s own
answer, answers as `G`. -/
theorem agrees_execFunc {p : Prog} {n : String} {f : Func} {names : List String} {o G : Oracle}
    (hc : Walk.everyBody (callsIn (p.fnTargets f) names) f.body.toList = true)
    (hfix : ∀ args, execFunc p G f args = G n args)
    (hcall : ∀ c ∈ names, ∀ args, Agrees E l r (o c args) (G c args)) (args : List Value) :
    Agrees E l r (execFunc p o f args) (G n args) :=
  hfix args ▸ execFunc_agrees_calls hc hcall args

theorem agrees_run {p : Prog} [Models p] {n : String} {f : Func} {names : List String} {G : Oracle}
    (hf : p.lookup n = some f) (hc : Walk.everyBody (callsIn (p.fnTargets f) names) f.body.toList = true)
    (hfix : ∀ args, execFunc p G f args = G n args)
    (hcall : ∀ c ∈ names, ∀ args, Agrees E l r (run p c args) (G c args)) (args : List Value) :
    Agrees E l r (run p n args) (G n args) := by
  rw [run_of_lookup hf]
  exact agrees_execFunc hc hfix hcall args

open Lean.Order in
/-- **Recursive callers.** The functions `ns` call each other and `names`, which answer as `G` does:
where they have a behaviour, so do the functions `ns`. -/
theorem agrees_recursive {p : Prog} [Models p] {ns names : List String} {G : Oracle}
    (hfix : ∀ n ∈ ns, ∀ f, p.lookup n = some f →
      Walk.everyBody (callsIn (p.fnTargets f) (ns ++ names)) f.body.toList = true ∧ ∀ args, execFunc p G f args = G n args)
    (hcall : ∀ c ∈ names, ∀ args, Agrees E true r (run p c args) (G c args))
    (hb : NoModel p ns := by first | exact NoModel.of_empty rfl | decide) :
    ∀ n ∈ ns, ∀ args, Agrees E true r (run p n args) (G n args) := by
  refine (run.fixpoint_induct p (motive := fun o => o ⊑ run p ∧
    ∀ n ∈ ns, ∀ args, Agrees E true r (o n args) (G n args)) ?_ ?_).2
  · apply admissible_and
    · exact fun c hc h => csup_le hc h
    · apply admissible_pi; intro n; apply admissible_imp; apply admissible_pi; intro args
      exact admissible_apply (fun _ (o : List Value → MemM Value) => Agrees E true r (o args) _) n
        (admissible_apply (fun _ (x : MemM Value) => Agrees E true r x _) args (agrees_adm _))
  · rintro o ⟨hle, ih⟩
    refine ⟨fun n args => ?_, fun n hn args => ?_⟩
    · show (match p.lookup n with | some f => execFunc p o f args | none => modelCall p n args) ⊑ run p n args
      rw [run]
      rcases p.lookup n with _ | f
      · exact PartialOrder.rel_refl
      · exact execFunc_le hle p f args
    · show Agrees E true r (match p.lookup n with
        | some f => execFunc p o f args | none => modelCall p n args : MemM Value) _
      rcases hf : p.lookup n with _ | f
      · rw [modelCall_of_noModel hb hn]; exact fun m _ _ => .inl ⟨rfl, rfl⟩
      · obtain ⟨hc, hx⟩ := hfix n hn f hf
        refine agrees_execFunc hc hx (fun c hc args => ?_) args
        by_cases h : c ∈ ns
        · exact ih c h args
        · exact (hcall c ((List.mem_append.1 hc).resolve_left h) args).of_below (hle c args)

end Calls

/-! ## Exactness

The functions `ns` of a program call each other and `names`. `agrees_recursive` and `run_le_recursive`
bound the program's runs by the generated definitions `G`. The converse needs one fact of `G`: it is below
every oracle `o` that is `G` on `names` and that no body of `ns` leaves (`execFunc p o f args ⊑ o n args`).
A certificate proves it by the fixpoint induction of the generated definitions, over their loops too, for
an arbitrary `o`. It is the same proof for both statements: `run_eq_recursive` takes the program for `o`,
and `agrees_eq_recursive` takes `agreeing`. -/

section Exact
open Lean.Order

variable {E : Error → Prop} {l r : Bool}

/-- An oracle below another one on the callees of `f` gives a run of `f` below. -/
theorem execFunc_le_calls {p : Prog} {f : Func} {names : List String} {o A : Oracle}
    (hc : Walk.everyBody (callsIn (p.fnTargets f) names) f.body.toList = true)
    (hcall : ∀ c ∈ names, ∀ args, A c args ⊑ o c args) (args : List Value) :
    execFunc p A f args ⊑ execFunc p o f args := by
  rw [execFunc_calls hc Oracle.only_eq, execFunc_calls (o₁ := o) hc Oracle.only_eq]
  refine execFunc_le (fun c args => ?_) p f args
  by_cases h : c ∈ names
  · simp only [Oracle.only, h, ite_true]; exact hcall c h args
  · simp only [Oracle.only, h, ite_false]; exact PartialOrder.rel_refl

/-- **One caller, exactly.** -/
theorem run_eq {p : Prog} [Models p] {n : String} {f : Func} {names : List String} {G : Oracle}
    (hf : p.lookup n = some f) (hc : Walk.everyBody (callsIn (p.fnTargets f) names) f.body.toList = true)
    (hfix : ∀ args, execFunc p G f args = G n args)
    (hcall : ∀ c ∈ names, ∀ args, run p c args = G c args) (args : List Value) :
    run p n args = G n args := by
  rw [run_of_lookup hf, execFunc_calls hc fun c hc => funext (hcall c hc), hfix]

/-- **Recursive callers: soundness.** -/
theorem run_le_recursive {p : Prog} [Models p] {ns names : List String} {G : Oracle}
    (hfix : ∀ n ∈ ns, ∀ f, p.lookup n = some f →
      Walk.everyBody (callsIn (p.fnTargets f) (ns ++ names)) f.body.toList = true ∧ ∀ args, execFunc p G f args = G n args)
    (hcall : ∀ c ∈ names, ∀ args, run p c args ⊑ G c args)
    (hb : NoModel p ns := by first | exact NoModel.of_empty rfl | decide) :
    ∀ n ∈ ns, ∀ args, run p n args ⊑ G n args := by
  refine (run.fixpoint_induct p (motive := fun o => o ⊑ run p ∧ ∀ n ∈ ns, ∀ args, o n args ⊑ G n args) ?_ ?_).2
  · apply admissible_and
    · exact fun c hc h => csup_le hc h
    · apply admissible_pi; intro n; apply admissible_imp; apply admissible_pi; intro args
      exact admissible_apply (fun _ (o : List Value → MemM Value) => o args ⊑ _) n
        (admissible_apply (fun _ (x : MemM Value) => x ⊑ _) args (adm_le _))
  · rintro o ⟨hle, ih⟩
    refine ⟨fun n args => ?_, fun n hn args => ?_⟩
    · show (match p.lookup n with | some f => execFunc p o f args | none => modelCall p n args) ⊑ run p n args
      rw [run]
      rcases p.lookup n with _ | f
      · exact PartialOrder.rel_refl
      · exact execFunc_le hle p f args
    · show (match p.lookup n with
        | some f => execFunc p o f args | none => modelCall p n args : MemM Value) ⊑ _
      rcases hf : p.lookup n with _ | f
      · rw [modelCall_of_noModel hb hn]; exact fun m => FlatOrder.rel.bot
      · obtain ⟨hc, hx⟩ := hfix n hn f hf
        show execFunc p o f args ⊑ _
        rw [← hx]
        refine execFunc_le_calls hc (fun c h args => ?_) args
        by_cases hn : c ∈ ns
        · exact ih c hn args
        · exact PartialOrder.rel_trans (hle c args) (hcall c ((List.mem_append.1 h).resolve_left hn) args)

/-- A certified function of the closed table `t` that has soundness only. -/
theorem run_le_table {p : Prog} [Models p] {t cs : Table} {G : Oracle} (hG : runOn p t ⊑ G)
    (hc : (t.all fun n => (p.lookup n).all fun f => Walk.everyBody (callsIn (p.fnTargets f) cs) f.body.toList) = true)
    {n : String} (hn : n ∈ t) (args : List Value)
    (hcs : ∀ c ∈ cs, c ∈ t ∨ p.isModel c = true := by exact fun _ h => .inl h) : run p n args ⊑ G n args := by
  rw [← runOn_eq_run hc hn args hcs]; exact hG n args

/-- No behaviour is below every run. -/
theorem stuck_le_run {x : MemM Value} : (StateT.lift stuck : MemM Value) ⊑ x := fun _ => FlatOrder.rel.bot

/-- An encoded run is below another one when it is so from every memory. -/
theorem map_le_run {α : Type} {enc : α → Value} {x : MemM α} {y : MemM Value}
    (h : ∀ m, (fun r => (enc r.1, r.2)) <$> x.run m ⊑ y.run m) : enc <$> x ⊑ y := fun m => by
  show (enc <$> x).run m ⊑ y.run m
  rw [StateT.run_map]; exact h m

/-- **Recursive callers, exactly.** `G` is the least oracle on the functions `ns` that their bodies do not
leave (`hleast`), so it is their run. -/
theorem run_eq_recursive {p : Prog} [Models p] {ns names : List String} {G : Oracle}
    (hfix : ∀ n ∈ ns, ∀ f, p.lookup n = some f →
      Walk.everyBody (callsIn (p.fnTargets f) (ns ++ names)) f.body.toList = true ∧ ∀ args, execFunc p G f args = G n args)
    (hcall : ∀ c ∈ names, ∀ args, run p c args = G c args)
    (hleast : ∀ o : Oracle,
      (∀ n ∈ ns, ∀ f, p.lookup n = some f → ∀ args, execFunc p o f args ⊑ o n args) →
      (∀ c ∈ names, ∀ args, o c args = G c args) → ∀ n ∈ ns, ∀ args, G n args ⊑ o n args)
    (hb : NoModel p ns := by first | exact NoModel.of_empty rfl | decide) :
    ∀ n ∈ ns, ∀ args, run p n args = G n args := fun n hn args =>
  PartialOrder.rel_antisymm (run_le_recursive hfix (fun c hc args => rel_of_eq (hcall c hc args)) hb n hn args)
    (hleast (run p) (fun _ _ _ hf args => rel_of_eq (run_of_lookup hf args).symm) hcall n hn args)

open Classical in
/-- `G`, where an answer for a function of `ns` agrees with the program from every memory up to reads.
Elsewhere it has no behaviour. -/
noncomputable def agreeing (E : Error → Prop) (p : Prog) [Models p] (ns : List String) (G : Oracle) : Oracle :=
  fun n args m' => if n ∈ ns → ∀ m, Near m m' → RelN E false false ((run p n args).run m) ((G n args).run m')
    then (G n args).run m' else stuck

/-- **Recursive callers up to reads, exactly.** `G` is below every oracle on `ns` that their bodies do not
leave (`hleast`), and `agreeing` is one. -/
theorem agrees_eq_recursive {p : Prog} [Models p] {ns names : List String} {G : Oracle}
    (hfix : ∀ n ∈ ns, ∀ f, p.lookup n = some f →
      Walk.everyBody (callsIn (p.fnTargets f) (ns ++ names)) f.body.toList = true ∧ ∀ args, execFunc p G f args = G n args)
    (hcall : ∀ c ∈ names, ∀ args, Agrees E false false (run p c args) (G c args))
    (hns : ∀ c ∈ names, c ∉ ns)
    (hleast : ∀ o : Oracle,
      (∀ n ∈ ns, ∀ f, p.lookup n = some f → ∀ args, execFunc p o f args ⊑ o n args) →
      (∀ c ∈ names, ∀ args, o c args = G c args) → ∀ n ∈ ns, ∀ args, G n args ⊑ o n args)
    (hb : NoModel p ns := by first | exact NoModel.of_empty rfl | decide) :
    ∀ n ∈ ns, ∀ args, Agrees E false false (run p n args) (G n args) := by
  have hout : ∀ c ∈ names, ∀ args, agreeing E p ns G c args = G c args := fun c hc args => by
    funext m'
    simp only [agreeing, hns c hc, false_implies, ite_true]; rfl
  have hin : ∀ n ∈ ns, ∀ args, Agrees E false true (run p n args) (agreeing E p ns G n args) := by
    intro n hn args m m' hm
    show RelN E false true _ (agreeing E p ns G n args m')
    unfold agreeing
    split
    · rename_i h; exact (h hn m hm).weaken_right
    · exact .inr (.inl ⟨rfl, rfl⟩)
  have hG : agreeing E p ns G ⊑ G := fun n args m' => by
    show agreeing E p ns G n args m' ⊑ _
    unfold agreeing
    split
    · exact PartialOrder.rel_refl
    · exact FlatOrder.rel.bot
  have hle := hleast (agreeing E p ns G) (fun n hn f hf args m' => ?_) hout
  · intro n hn args
    refine fun m m' hm => (agrees_recursive hfix (fun c hc args => (hcall c hc args).weaken) hb n hn args m m' hm).both ?_
    rcases Result.stuck_or_eq (hle n hn args m') with h | h
    · exact .inr (.inl ⟨rfl, congrArg ExceptT.run h⟩)
    · have := hin n hn args m m' hm
      rwa [show (agreeing E p ns G n args).run m' = (G n args).run m' from h.symm] at this
  · obtain ⟨hc, hx⟩ := hfix n hn f hf
    rcases Result.stuck_or_eq ((hx args ▸ execFunc_le hG p f args : execFunc p _ f args ⊑ G n args) m') with h | h
    · rw [h]; exact FlatOrder.rel.bot
    · by_cases hs : ((G n args).run m').run = none
      · rw [h, show G n args m' = stuck from hs]; exact FlatOrder.rel.bot
      · refine rel_of_eq (h.trans (ite_eq_left fun _ m hm => ?_).symm)
        have := execFunc_agrees_calls (p := p) (o := run p) (E := E) (l := false) (r := true)
          (A := agreeing E p ns G) hc (fun c hc args => ?_) args m m' hm
        · rw [← run_of_lookup hf, show (execFunc p (agreeing E p ns G) f args).run m' = (G n args).run m' from h] at this
          exact this.imp id fun h => h.imp (fun h => absurd h.2 hs) id
        · by_cases hcn : c ∈ ns
          · exact hin c hcn args
          · have hc := (List.mem_append.1 hc).resolve_left hcn
            rw [hout c hc]; exact fun m m' hn => (hcall c hc args m m' hn).weaken_right

end Exact

end Air2Lean.Sem
