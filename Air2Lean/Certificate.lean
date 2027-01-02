import Air2Lean.Air.Op
import Air2Lean.Emit
import Air2Lean.SemCallers
import Air2Lean.SemLocals
import Air2Lean.SemGlobals
import Air2Lean.SemUnion
import Air2Lean.SemArray
import Air2Lean.SemWidth
import Air2Lean.CertBounds
import Air2Lean.CertConst
import Air2Lean.CertCoerce
import Air2Lean.CertErrStore
import Air2Lean.CertLocals
import Air2Lean.CertMade
import Air2Lean.CertUnread
import Air2Lean.SemTuple
import Air2Lean.AsmCert
import Air2Lean.CertAbi
import Air2Lean.CertTaken
import Air2Lean.SemCarry
import Air2Lean.SemCarried
import Air2Lean.SemDefined
import Air2Lean.SemDiscard
import Air2Lean.SemUndefPtr
import Air2Lean.SemShift
import Air2Lean.SemHeld
import Air2Lean.ReifyShared
import Air2Lean.PolicyCert

/-!
# AIR semantics certificates (`--air-certificate`)

For each function in the certificate fragment (`fragmentReason?`), writes a Lean file with

* the complete original canonical program as constructor terms (`Reify.func`), before
  selecting the certificate fragment;
* a theorem that `Air2Lean.Sem.execFunc` of that `Func` equals the generated definition
  (`docs/air-semantics.md`), proved by the kernel when the file is compiled;
* a report of the certified functions, those outside the fragment with their reasons, and the
  Canon rewrites that fired on each function (`trusted-Canon`: the theorems are over canonical
  AIR, so these rewrites stay in the trusted base). A rewrite whose actual input and output are
  natively bound to a generic theorem (`CanonCertificate.bound`) is left out; its binding (TRU-02)
  and the program-level renaming stay trusted (docs/air-semantics.md §Canonicalization). One
  bound only up to `≼` (illegal behaviour admitted before, `CanonCertificate.boundRel`) is
  named on a line of its own (`ub-refined-Canon`), which every claim of no illegal behaviour
  must treat as trusted.

The certificate is a separate file: the ordinary translation output does not change. Nothing
here is trusted for soundness except source quotation (the printed term must be the decoded `Func`;
`tests/roadmap/air-semantics` checks the round trip) and the choice of statement.
-/

namespace Air2Lean.Certificate

def bool (b : Bool) : String := if b then "true" else "false"

def int (v : Int) : String := s!"({v} : Int)"

def opt {α : Type} (f : α → String) : Option α → String
  | some a => s!"(some {f a})"
  | none => "none"

def list {α : Type} (f : α → String) (xs : Array α) : String :=
  "[" ++ ", ".intercalate (xs.toList.map f) ++ "]"

def arr {α : Type} (f : α → String) (xs : Array α) : String := "#" ++ list f xs

def str (s : String) : String := s.quote

def printTy : Ty → String
  | .int s b => s!"(.int {bool s} {b})"
  | .float b => s!"(.float {b})"
  | .floatExpr b => s!"(.floatExpr {b})"
  | .bool => ".bool"
  | .void => ".void"
  | .noreturn => ".noreturn"
  | .ptr size c child => s!"(.ptr {str size} {bool c} {child})"
  | .array len c s => s!"(.array {len} {c} {bool s})"
  | .vector len c => s!"(.vector {len} {c})"
  | .optional c => s!"(.optional {c})"
  | .errorUnion s p => s!"(.errorUnion {s} {p})"
  | .errorSet names => s!"(.errorSet {opt (arr str) names})"
  | .struct n l fs => s!"(.struct {str n} {str l} {arr (fun (a, b) => s!"({str a}, {b})") fs})"
  | .enum n t e fs => s!"(.enum {str n} {t} {bool e} {arr (fun (a, b) => s!"({str a}, {int b})") fs})"
  | .union n l t fs =>
    s!"(.union {str n} {str l} {opt toString t} {arr (fun (a, b) => s!"({str a}, {b})") fs})"
  | .tuple fs => s!"(.tuple {arr toString fs})"
  | .thread => ".thread"
  | .io => ".io"
  | .ioGroup => ".ioGroup"
  | .future r => s!"(.future {r})"
  | .opaque n => s!"(.opaque {str n})"
  | .other n => s!"(.other {str n})"

partial def printVal : Val → String
  | .inst id => s!"(.inst {id})"
  | .int t v => s!"(.int {t} {int v})"
  | .float t b => s!"(.float {t} {b})"
  | .bool b => s!"(.bool {bool b})"
  | .void => ".void"
  | .undef t => s!"(.undef {t})"
  | .func n nr sp => s!"(.func {str n} {bool nr} {opt str sp})"
  | .optNull t => s!"(.optNull {t})"
  | .optSome t v => s!"(.optSome {t} {printVal v})"
  | .err t n => s!"(.err {t} {str n})"
  | .errUnionErr t n => s!"(.errUnionErr {t} {str n})"
  | .errUnionOk t v => s!"(.errUnionOk {t} {printVal v})"
  | .enumTag t v => s!"(.enumTag {t} {int v})"
  | .unionVal t i v => s!"(.unionVal {t} {i} {printVal v})"
  | .agg t es => s!"(.agg {t} {arr printVal es})"
  | .ptrConst t g o => s!"(.ptrConst {t} {g} {o})"
  | .ptrNull t => s!"(.ptrNull {t})"
  | .ptrOther t k => s!"(.ptrOther {t} {str k})"
  | .ptrInt t a => s!"(.ptrInt {t} {a})"
  | .sliceConst t p l => s!"(.sliceConst {t} {printVal p} {printVal l})"

def arithOp : ArithOp → String | .add => ".add" | .sub => ".sub" | .mul => ".mul"
def mode : Mode → String
  | .checked => ".checked" | .unchecked => ".unchecked" | .wrap => ".wrap" | .sat => ".sat"
def divOp : DivOp → String
  | .divTrunc => ".divTrunc" | .divFloor => ".divFloor" | .divExact => ".divExact"
  | .rem => ".rem" | .mod => ".mod" | .divCeil => ".divCeil"
  | .divExactSafe => ".divExactSafe"
def bitOp : BitOp → String | .and => ".and" | .or => ".or" | .xor => ".xor"
def shiftOp : ShiftOp → String
  | .shl => ".shl" | .shr => ".shr" | .shlSat => ".shlSat" | .shlExact => ".shlExact" | .shrExact => ".shrExact"
def countOp : BitCountOp → String | .clz => ".clz" | .ctz => ".ctz" | .popcount => ".popcount"
def mulAddRoute : MulAddRoute → String
  | .direct rt => s!"(.direct {bool rt})" | .viaF64 rt => s!"(.viaF64 {bool rt})" | .viaF64MulAdd => ".viaF64MulAdd"
def reduceOp : ReduceOp → String
  | .and => ".and" | .or => ".or" | .xor => ".xor" | .min => ".min" | .max => ".max" | .add => ".add"
  | .mul => ".mul"
def permuteOp : BitPermuteOp → String | .byteSwap => ".byteSwap" | .bitReverse => ".bitReverse"
def roundOp : FloatRoundOp → String
  | .floor => ".floor" | .ceil => ".ceil" | .trunc => ".trunc" | .round => ".round"
def libmOp : LibmOp → String
  | .sin => ".sin" | .cos => ".cos" | .tan => ".tan" | .exp => ".exp"
  | .exp2 => ".exp2" | .log => ".log" | .log2 => ".log2" | .log10 => ".log10"
def cmpOp : CmpOp → String
  | .lt => ".lt" | .le => ".le" | .eq => ".eq" | .ne => ".ne" | .ge => ".ge" | .gt => ".gt"

def atomicOrder : AtomicOrder → String
  | .unordered => ".unordered" | .monotonic => ".monotonic" | .acquire => ".acquire"
  | .release => ".release" | .acqRel => ".acqRel" | .seqCst => ".seqCst"
def rmwOp : RmwOp → String
  | .xchg => ".xchg" | .add => ".add" | .sub => ".sub" | .and => ".and" | .nand => ".nand"
  | .or => ".or" | .xor => ".xor" | .max => ".max" | .min => ".min"

mutual

/-- The fragment's instructions as Lean terms; `none` for any other instruction. -/
partial def printOp : Op → Option String
  | .arg i => some s!"(.arg {i})"
  | .arith o m a b => some s!"(.arith {arithOp o} {mode m} {printVal a} {printVal b})"
  | .div o a b => some s!"(.div {divOp o} {printVal a} {printVal b})"
  | .minMax mx a b => some s!"(.minMax {bool mx} {printVal a} {printVal b})"
  | .bit o a b => some s!"(.bit {bitOp o} {printVal a} {printVal b})"
  | .shift o a b => some s!"(.shift {shiftOp o} {printVal a} {printVal b})"
  | .countBits o a => some s!"(.countBits {countOp o} {printVal a})"
  | .permuteBits o a => some s!"(.permuteBits {permuteOp o} {printVal a})"
  | .abs a => some s!"(.abs {printVal a})"
  | .neg a => some s!"(.neg {printVal a})"
  | .splat a => some s!"(.splat {printVal a})"
  | .select p a b => some s!"(.select {printVal p} {printVal a} {printVal b})"
  | .reduce op a => some s!"(.reduce {reduceOp op} {printVal a})"
  | .shuffle a b mask =>
    let lane : ShuffleLane → String
      | .a k => s!".a {k}" | .b k => s!".b {k}" | .undef => ".undef" | .value v => s!".value {printVal v}"
    some s!"(.shuffle {printVal a} {opt printVal b} {arr lane mask})"
  | .sqrt a => some s!"(.sqrt {printVal a})"
  | .floatRound op a => some s!"(.floatRound {roundOp op} {printVal a})"
  | .divFloat a b => some s!"(.divFloat {printVal a} {printVal b})"
  | .mulAdd a b c => some s!"(.mulAdd {printVal a} {printVal b} {printVal c})"
  | .floatConv a => some s!"(.floatConv {printVal a})"
  | .floatFromInt a => some s!"(.floatFromInt {printVal a})"
  | .intFromFloat s a => some s!"(.intFromFloat {bool s} {printVal a})"
  | .withOverflow o a b => some s!"(.withOverflow {arithOp o} {printVal a} {printVal b})"
  | .shlWithOverflow a b => some s!"(.shlWithOverflow {printVal a} {printVal b})"
  | .not a => some s!"(.not {printVal a})"
  | .cmp o a b => some s!"(.cmp {cmpOp o} {printVal a} {printVal b})"
  | .boolAnd a b => some s!"(.boolAnd {printVal a} {printVal b})"
  | .boolOr a b => some s!"(.boolOr {printVal a} {printVal b})"
  | .intCast s a => some s!"(.intCast {bool s} {printVal a})"
  | .trunc a => some s!"(.trunc {printVal a})"
  | .alloc => some ".alloc"
  | .load p => some s!"(.load {printVal p})"
  | .fieldPtr b idx => some s!"(.fieldPtr {printVal b} {idx})"
  | .isNullPtr n p => some s!"(.isNullPtr {bool n} {printVal p})"
  | .optPayloadPtr set p => some s!"(.optPayloadPtr {bool set} {printVal p})"
  | .isErrPtr e p => some s!"(.isErrPtr {bool e} {printVal p})"
  | .errCodePtr p => some s!"(.errCodePtr {printVal p})"
  | .errPayloadPtr set p => some s!"(.errPayloadPtr {bool set} {printVal p})"
  | .sliceFieldPtr len p => some s!"(.sliceFieldPtr {bool len} {printVal p})"
  | .arrayToVector a => some s!"(.arrayToVector {printVal a})"
  | .setUnionTag p tag => some s!"(.setUnionTag {printVal p} {printVal tag})"
  | .fieldParentPtr p idx => some s!"(.fieldParentPtr {printVal p} {idx})"
  | .runtimeNavPtr g => some s!"(.runtimeNavPtr {g})"
  | .bitcast s a => some s!"(.bitcast {bool s} {printVal a})"
  | .store p v => some s!"(.store {printVal p} {printVal v})"
  | .ptrAdd sub p n => some s!"(.ptrAdd {bool sub} {printVal p} {printVal n})"
  | .elemPtr p i => some s!"(.elemPtr {printVal p} {printVal i})"
  | .ptrElemVal p i => some s!"(.ptrElemVal {printVal p} {printVal i})"
  | .sliceElemVal sl i => some s!"(.sliceElemVal {printVal sl} {printVal i})"
  | .sliceLen sl => some s!"(.sliceLen {printVal sl})"
  | .slicePtr sl => some s!"(.slicePtr {printVal sl})"
  | .call c args => some s!"(.call {printVal c} {arr printVal args})"
  | .isNonNull a => some s!"(.isNonNull {printVal a})"
  | .isNull a => some s!"(.isNull {printVal a})"
  | .optPayload a => some s!"(.optPayload {printVal a})"
  | .wrapOptional a => some s!"(.wrapOptional {printVal a})"
  | .isErr a => some s!"(.isErr {printVal a})"
  | .isNonErr a => some s!"(.isNonErr {printVal a})"
  | .errPayload a => some s!"(.errPayload {printVal a})"
  | .errCode a => some s!"(.errCode {printVal a})"
  | .wrapErrPayload a => some s!"(.wrapErrPayload {printVal a})"
  | .wrapErr a => some s!"(.wrapErr {printVal a})"
  | .arrayToSlice p => some s!"(.arrayToSlice {printVal p})"
  | .slice p n => some s!"(.slice {printVal p} {printVal n})"
  | .arrayElemVal a i => some s!"(.arrayElemVal {printVal a} {printVal i})"
  | .memset p v => some s!"(.memset {printVal p} {printVal v})"
  | .memcpy move d s => some s!"(.memcpy {bool move} {printVal d} {printVal s})"
  | .isNamedEnum a => some s!"(.isNamedEnum {printVal a})"
  | .tagName a => some s!"(.tagName {printVal a})"
  | .errorName a => some s!"(.errorName {printVal a})"
  | .errorsLenLe a => some s!"(.errorsLenLe {printVal a})"
  | .retAddr => some ".retAddr"
  | op@(.asm ..) => AsmCert.printOp printVal op
  | .libm op a => some s!"(.libm {libmOp op} {printVal a})"
  | .structFieldVal a idx => some s!"(.structFieldVal {printVal a} {idx})"
  | .aggregateInit elems => some s!"(.aggregateInit {arr printVal elems})"
  | .unionTag a => some s!"(.unionTag {printVal a})"
  | .unionInit idx a => some s!"(.unionInit {idx} {printVal a})"
  | .atomicLoad p o => some s!"(.atomicLoad {printVal p} {atomicOrder o})"
  | .atomicStore p v o => some s!"(.atomicStore {printVal p} {printVal v} {atomicOrder o})"
  | .atomicRmw op o p v => some s!"(.atomicRmw {rmwOp op} {atomicOrder o} {printVal p} {printVal v})"
  | .cmpxchg w p a b s l =>
    some s!"(.cmpxchg {bool w} {printVal p} {printVal a} {printVal b} {atomicOrder s} {atomicOrder l})"
  | .«try» v b => return s!"(.try {printVal v} {← printBody b})"
  | .tryPtr p b => return s!"(.tryPtr {printVal p} {← printBody b})"
  | .block b => return s!"(.block {← printBody b})"
  | .loop b => return s!"(.loop {← printBody b})"
  | .br t v => some s!"(.br {t} {printVal v})"
  | .«repeat» t => some s!"(.repeat {t})"
  | .condBr c t e => return s!"(.condBr {printVal c} {← printBody t} {← printBody e})"
  | .switchBr v cs e => return s!"(.switchBr {printVal v} {← printCases cs} {← printBody e})"
  | .loopSwitchBr v cs e => return s!"(.loopSwitchBr {printVal v} {← printCases cs} {← printBody e})"
  | .switchDispatch t v => some s!"(.switchDispatch {t} {printVal v})"
  | .ret v => some s!"(.ret {printVal v})"
  | .retLoad p => some s!"(.retLoad {printVal p})"
  | .unreach => some ".unreach"
  | .trap => some ".trap"
  | .line n => some s!"(.line {n})"
  | .dbg n v => some s!"(.dbg {opt str n} {opt printVal v})"
  | _ => none

partial def printCases (cs : Array SwitchCase) : Option String := do
  let cases ← cs.mapM fun c => do
    let ranges := arr (fun (lo, hi) => s!"({printVal lo}, {printVal hi})") c.ranges
    pure s!"\{ items := {arr printVal c.items}, ranges := {ranges}, body := {← printBody c.body} }"
  pure (arr id cases)

partial def printBody (body : Array Inst) : Option String := do
  let insts ← body.mapM fun i => do pure s!"⟨{i.id}, {i.ty}, {← printOp i.op}⟩"
  pure ("#[" ++ ",\n    ".intercalate insts.toList ++ "]")

end

/-- The printed body, or the error that fails the certificate closed: a body the printer does
not print is never replaced by another (empty) body. -/
def printBodyOrThrow (what : String) (body : Array Inst) : Except String String :=
  match printBody body with
  | some s => pure s
  | none => throw s!"{what}: an instruction the certificate printer does not print"

def printSentinel : SentinelItem → String
  | .int v => s!"(.int {int v})"
  | .float b => s!"(.float {b})"
  | .bool b => s!"(.bool {bool b})"
  | .enumTag v => s!"(.enumTag {int v})"
  | .err n => s!"(.err {str n})"
  | .null => ".null"

def printLayout (l : Layout) : String :=
  s!"\{ size := {opt toString l.size}, align := {opt toString l.align}, " ++
  s!"offsets := {arr toString l.offsets}, ptrAlign := {opt toString l.ptrAlign}, " ++
  s!"sentinel := {bool l.sentinel}, sentinelByte := {opt toString l.sentinelByte}, " ++
  -- Printed only when present: `none` is the field's default.
  (match l.sentinelValue with
   | some s => s!"sentinelValue := some {printSentinel s}, "
   | none => "") ++
  (if l.comptimeFields then "comptimeFields := true, " else "") ++
  s!"isVolatile := {bool l.isVolatile}, allowzero := {bool l.allowzero}, " ++
  s!"hostSize := {l.hostSize}, bitOffset := {l.bitOffset}, packedLanes := {bool l.packedLanes}, " ++
  s!"vectorIndex := {opt toString l.vectorIndex}, runtimeLane := {bool l.runtimeLane}, " ++
  s!"vectorIndexExported := {bool l.vectorIndexExported}" ++
  -- The fields that `normalize` sets from the profile, each printed only where it is set.
  String.join ([("stridedLanes", l.stridedLanes), ("arrayLanes", l.arrayLanes), ("unprobedLanes", l.unprobedLanes),
      ("x86Avx", l.x86Avx), ("x86BoolAvx", l.x86BoolAvx), ("x86Avx512f", l.x86Avx512f)].filterMap fun (n, b) =>
    if b then some s!", {n} := true" else none) ++
  (if l.ptrBytes == 8 then "" else s!", ptrBytes := {l.ptrBytes}") ++
  (if l.alignCap.isNone then "" else s!", alignCap := {opt toString l.alignCap}") ++
  (if l.floatWords.isEmpty then "" else s!", floatWords := {l.floatWords}") ++
  (if l.unmodeled.isEmpty then "" else s!", unmodeled := {arr str l.unmodeled}") ++ " }"

def printGlobal (g : Global) : String :=
  s!"\{ name := {opt str g.name}, ty := {g.ty}, isConst := {bool g.isConst}, " ++
  s!"threadlocal := {bool g.threadlocal}, isExtern := {bool g.isExtern}, init := {opt printVal g.init} }"

/-- Every field of the dialect, its enumerations by their full constructor names. -/
def printDialect (d : Dialect) : String :=
  s!"\{ version := {repr d.version}, arch := {str d.arch}, os := {str d.os}, ptrBytes := {d.ptrBytes}, " ++
  s!"endian := {repr d.endian}, errorSetBits := {d.errorSetBits}, backend := {str d.backend}, " ++
  s!"buildMode := {str d.buildMode}, noLibc := {bool d.noLibc}, " ++
  s!"features := {arr str d.features}, linkLibc := {opt bool d.linkLibc}, floatSemantics := {repr d.floatSemantics} }"

/-- Constructor quotation of the whole decoded `Func`, including every source field and
operations outside the proof fragment (the round trip compares it with the decoded golden AIR).
`none` denotes an unexpected quotation expression, never an unsupported body replaced by
`default`. -/
def printFunc (f : Func) : Option String := (Reify.func f).toOption

/-! ## The certificate fragment -/

/-- A parameter or return type of the fragment: its Lean type, its value encoding, and how
the oracle decodes argument `i`. -/
structure Scalar where
  lean : String
  /-- The `Sem.Value` of a Lean term of this type. -/
  enc : String → String
  dec : Nat → String
  /-- What `argsOk` checks of the argument `v` of the function `air`, and the inversion lemma of `air`
  applied to a proof `h` of it: `v` is the encoding of `decVar`. -/
  ok : String → String → String := fun _ _ => ""
  inv : String → String → String := fun _ _ => ""
  decVar : Nat → String
  /-- `enc` ignores its argument (`void`): a lambda over the value binds `_`. -/
  ignoresValue : Bool := false
  /-- The decoding of a `Sem.Value` term (`Value.toBV`, …). -/
  decT : String → String := fun _ => "()"
  /-- `enc` and `decT` as function terms, of a type that a vector's lane can have or that has a law of its
  own (`lawTys`). -/
  encF : String := ""
  decF : String := ""

/-- The binder of a lambda over a value of this type. -/
def Scalar.binder (sc : Scalar) : String := if sc.ignoresValue then "_" else "v"

/-- Has the target of `f` 32-bit pointers? Its slices are `Zig.Slice32` in the generated code, and a slice of the
interpreter has a 64-bit length on every target: `Sem.wideSlice` (`Air2Lean/SemWidth.lean`). -/
def narrowPtr (f : Func) : Bool := Sem.ptrWidth? f == some .w32

/-- A slice of a target whose pointer width the model has. -/
def plainSliceTy (f : Func) (t : TyId) : Bool := f.sliceTy t && (Sem.ptrWidth? f).isSome

/-- A slice of a target with 32-bit pointers. -/
def slice32 (f : Func) (t : TyId) : Bool := f.sliceTy t && narrowPtr f

/-- The interpreter's value of a `Zig.Slice32`, as a function. -/
def encSlice32 : String := "(fun s => Value.slice (wideSlice s))"

/-- A Lean identifier for the Zig name `n`, distinct for each name (a `'` for a dot, any other character of
no identifier by its code between two `!`). -/
def nameText (n : String) : String := String.join (n.toList.map fun c =>
  if c.isAlphanum || c == '_' then c.toString else if c == '.' then "'" else s!"!{c.toNat}!")

/-- The certificate's name of the enum `n`. Its members (`enumDecls`): `bits` (its tag), `ofBits`, and
the lemmas about them. -/
def enumName (n : String) : String := "enum_" ++ nameText n

/-- The certificate's name of the struct `n`. Its members (`structDecls`): `enc`, `dec` and the lemmas
about them. -/
def structName (n : String) : String := "struct_" ++ nameText n

/-- The certificate's name of the tagged union `n`. Its members (`unionDecls`): `enc`, `dec` and the lemmas
about them. -/
def unionName (n : String) : String := "union_" ++ nameText n

/-- The test of a value of the type `t`, in the generated code's type, that each error in it is one of its declared set
(`Sem.TypedOn`), for a type with one (`hasDeclaredErr`). That of a struct or a union is a
definition (`structDecls`, `unionDecls`). -/
partial def errTest (f : Func) (t : TyId) : String :=
  if !hasDeclaredErr f t then "(fun _ => true)" else match f.types[t]? with
  | some (.errorSet (some names)) => s!"(fun e => List.contains {list str names} e)"
  | some (.errorSet none) => "(fun _ => true)"
  | some (.optional c) => s!"(okOpt {errTest f c})"
  | some (.errorUnion e c) => s!"(okExcept {errTest f e} {errTest f c})"
  | some (.future c) => s!"(okFuture {errTest f c})"
  | some (.array _ c _) => s!"(arrAll {errTest f c})"
  | some (.struct n ..) => s!"{structName n}.errs"
  | some (.union n ..) => s!"{unionName n}.errs"
  | some (.tuple fields) =>
    let tests := fields.toList.map (errTest f)
    tests.dropLast.foldr (fun ok oks => s!"(fun p => {ok} p.1 && {oks} p.2)") (tests.getLast?.getD "?")
  | _ => "?"

/-- The format `fmt` as a term, by its full name: in a certificate it is an argument of `Value.float`. -/
def floatFmt : Zig.FloatFmt → String
  | .f16 => "Zig.FloatFmt.f16" | .f32 => "Zig.FloatFmt.f32" | .f64 => "Zig.FloatFmt.f64"
  | .f80 => "Zig.FloatFmt.f80" | .f128 => "Zig.FloatFmt.f128"

/-- The nesting of the type `t`: the fuel that `Sem.valOkIn` spends on its values. -/
partial def typeDepth (f : Func) (t : TyId) : Nat :=
  match f.types[t]? with
  | some (.struct _ _ fields) => 1 + fields.foldl (fun n (_, c) => max n (typeDepth f c)) 0
  | some (.union _ _ _ fields) => 1 + fields.foldl (fun n (_, c) => max n (typeDepth f c)) 1
  | some (.tuple fields) => 1 + fields.foldl (fun n c => max n (typeDepth f c)) 0
  | some (.optional c) | some (.errorUnion _ c) | some (.vector _ c) | some (.array _ c _) | some (.future c) => 1 + typeDepth f c
  | _ => 1

/-- Does a value of the type `t` hold a tagged union? The generated type of a union also has values with an
undefined payload, which no AIR value of the type is (`Air2Lean/SemUnion.lean`). -/
partial def hasUnion (f : Func) (t : TyId) : Bool :=
  match f.types[t]? with
  | some (.union ..) => true
  | some (.struct _ _ fields) => fields.any fun (_, c) => hasUnion f c
  | some (.tuple fields) => fields.any (hasUnion f)
  | some (.optional c) | some (.errorUnion _ c) | some (.array _ c _) | some (.future c) => hasUnion f c
  | _ => false

/-- `Sem.argsOk`'s test of the argument `v` of the type `t` of the function `air`. -/
def argTest (air : String) (t : TyId) (v : String) : String :=
  s!"valOkIn {air} ({air}.types.size + 1) {t} {v} = true"

/-- The law of the type `t` (`structFacts`): `Typed`, or `TypedOn` for one with an error of a declared set. -/
def lawName (f : Func) (t : TyId) : String := if hasDeclaredErr f t then "typedOn" else "typed"

/-- The fuel that `Sem.argsOk` has left below a value of the type `t`: the argument of the law
`<air>_typed<t>`. -/
def argFuel (f : Func) (t : TyId) : Nat := f.types.size + 1 - typeDepth f t

/-- The Lean type of a tuple with fields of the types `scs`, its encoding and its decoding (`Air2Lean/SemTuple.lean`), as
terms. -/
def tupleTerms : List Scalar → String × String × String
  | [] => ("Unit", "Value.tupNil", "(fun _ => ())")
  | [sc] => (sc.lean, s!"(Value.tupLast {sc.encF})", s!"(Value.unLast {sc.decF})")
  | sc :: scs =>
    let (lean, enc, dec) := tupleTerms scs
    (s!"(({sc.lean}) × ({lean}))", s!"(Value.tupCons {sc.encF} {enc})", s!"(Value.unCons {sc.decF} {dec})")

/-- The proof term about the fields of a tuple from those of each, by the rule `last` of the last field and `cons` of one
before others. -/
def tupleProof (last cons : String) : List String → String
  | [] => "TypedTuple.nil"
  | [p] => s!"({last} {p})"
  | p :: ps => s!"({cons} {p} {tupleProof last cons ps})"

mutual

/-- The type of a field of a struct, or the payload of an optional or error union in one: a `scalar?`
type, `void`, an optional or an error union. The Lean type `Zig.ErrName` has every name, so one with an error
of a declared set (`hasDeclaredErr`) can encode a value that is none of the type: a parameter of such a type has a
hypothesis, and memory gets only values that pass its test (`errTest`). -/
partial def fieldScalar? (f : Func) (t : TyId) : Option Scalar :=
  let isErr (e : TyId) : Bool := f.types[e]? matches some (.errorSet _)
  let wrap (ty enc dec : String) (c : TyId) : Option Scalar := (fieldScalar? f c).map fun sc =>
    let decT := fun v => s!"({dec} (fun x => {sc.decT "x"}) {v})"
    { lean := s!"{ty} ({sc.lean})", enc := fun v => s!"({enc} (fun x => {sc.enc "x"}) {v})", decT,
      encF := s!"({enc} (fun x => {sc.enc "x"}))", decF := s!"({dec} (fun x => {sc.decT "x"}))",
      dec := fun i => decT s!"(args.getD {i} .void)", decVar := fun i => decT s!"v{i}" }
  match f.types[t]? with
  | some .void => some {
      lean := "Unit", enc := fun _ => "Value.void", dec := fun _ => "()", decVar := fun _ => "()",
      ignoresValue := true, encF := "(fun _ => Value.void)", decF := "(fun _ => ())" }
  | some (.optional c) => if Sem.optTy f t then wrap "Option" "Value.ofOpt" "Value.toOpt" c else none
  | some (.errorUnion e c) => if isErr e then wrap "Except Zig.ErrName" "Value.ofExcept" "Value.toExcept" c else none
  | _ => scalar? f t

partial def scalar? (f : Func) (t : TyId) : Option Scalar :=
  let valOk (inv : String) (sc : Scalar) : Scalar := { sc with
    ok := fun _ v => s!"valOk {printTy (f.types[t]?.getD .void)} {v} = true", inv := fun _ h => s!"{inv} {h}" }
  match f.types[t]? with
  | some (.int s w) => some <| valOk "valOk_int" {
      lean := s!"BitVec {w}", enc := fun v => s!"(Value.int {bool s} {w} {v})",
      dec := fun i => s!"((args.getD {i} .void).toBV {w})",
      decVar := fun i => s!"(v{i}.toBV {w})",
      decT := fun t => s!"(Value.toBV {w} {t})",
      encF := s!"(Value.int {bool s} {w})", decF := s!"(Value.toBV {w})" }
  | some (.float n) => (Sem.floatFmt? n).map fun fmt => valOk "valOk_float (hf := rfl)" {
      lean := floatFmtName n, enc := fun v => s!"(Value.float {floatFmt fmt} {v})",
      dec := fun i => s!"((args.getD {i} .void).toFloat {floatFmt fmt})",
      decVar := fun i => s!"(v{i}.toFloat {floatFmt fmt})",
      decT := fun t => s!"(Value.toFloat {floatFmt fmt} {t})",
      encF := s!"(Value.float {floatFmt fmt})", decF := s!"(Value.toFloat {floatFmt fmt})" }
  | some .bool => some <| valOk "valOk_bool" {
      lean := "Bool", enc := fun v => s!"(Value.bool {v})",
      dec := fun i => s!"((args.getD {i} .void).toBool)",
      decVar := fun i => s!"v{i}.toBool",
      decT := fun t => s!"(Value.toBool {t})", encF := "Value.bool", decF := "Value.toBool" }
  | some (.ptr ..) =>
    -- A pointer to bits or to a lane is the address of its host: a pointer too.
    if f.ptrTy t || f.placeTy t then some <| valOk "valOk_ptr (hs := by decide)" {
      lean := "Zig.Ptr", enc := fun v => s!"(Value.ptr {v})",
      dec := fun i => s!"((args.getD {i} .void).toPtr)",
      decVar := fun i => s!"v{i}.toPtr",
      decT := fun t => s!"(Value.toPtr {t})", encF := "Value.ptr", decF := "Value.toPtr" }
    -- A slice of a function in `Zig.MemM` (a pure function's `[]const T` is an `Array`;
    -- `localReason` excludes it).
    else if slice32 f t then some {
      lean := "Zig.Slice32", enc := fun v => s!"(Value.slice (wideSlice {v}))",
      dec := fun i => s!"((args.getD {i} .void).toSlice32)",
      decVar := fun i => s!"v{i}.toSlice32",
      decT := fun t => s!"(Value.toSlice32 {t})", encF := encSlice32, decF := "Value.toSlice32",
      -- The length is a `usize` of the target (`Sem.sliceFits`), which `valOk` does not say.
      ok := fun air v => argTest air t v, inv := fun _ h => s!"valOk_slice32 {h} rfl rfl" }
    else if plainSliceTy f t then some <| valOk "valOk_slice" {
      lean := "Zig.Slice", enc := fun v => s!"(Value.slice {v})",
      dec := fun i => s!"((args.getD {i} .void).toSlice)",
      decVar := fun i => s!"v{i}.toSlice",
      decT := fun t => s!"(Value.toSlice {t})", encF := "Value.slice", decF := "Value.toSlice" }
    else none
  -- A vector is the aggregate of its lanes (`Air2Lean/SemVec.lean`).
  | some (.vector n c) => do
    unless Sem.vecLane f c do none
    let sc ← scalar? f c
    let dec (v : String) := s!"(Value.toVec {n} {sc.decF} {v})"
    some {
      lean := s!"Zig.Vec ({sc.lean}) {n}", enc := fun v => s!"(Value.ofVec {sc.encF} {v})", decT := dec,
      encF := s!"(Value.ofVec (n := {n}) {sc.encF})", decF := s!"(Value.toVec {n} {sc.decF})",
      dec := fun i => dec s!"(args.getD {i} .void)", decVar := fun i => dec s!"v{i}",
      ok := fun air v => argTest air t v,
      inv := fun air h => s!"({air}_{lawName f t}{t} {argFuel f t}).inv _ {h}" }
  -- An array is the aggregate of its items, the sentinel last (`Air2Lean/SemArray.lean`).
  | some (.array n c s) => do
    let sc ← fieldScalar? f c
    let k := n + if s then 1 else 0
    let dec (v : String) := s!"(Value.toArr {k} {sc.decF} {v})"
    some {
      lean := s!"Vector ({sc.lean}) {k}", enc := fun v => s!"(Value.ofArr {sc.encF} {v})", decT := dec,
      encF := s!"(Value.ofArr (n := {k}) {sc.encF})", decF := s!"(Value.toArr {k} {sc.decF})",
      dec := fun i => dec s!"(args.getD {i} .void)", decVar := fun i => dec s!"v{i}",
      ok := fun air v => argTest air t v,
      inv := fun air h => s!"({air}_{lawName f t}{t} {argFuel f t}).inv _ {h}" }
  -- An enum is its tag in the semantics, a type of its own in the generated code (`enumDecls`).
  | some (.enum n tag _ _) => do
    let .int s w ← f.types[tag]? | none
    let e := enumName n
    let dec (v : String) := s!"({e}.ofBits ({v}.toBV {w}))"
    some {
      lean := e, enc := fun v => s!"(Value.int {bool s} {w} ({e}.bits {v}))",
      dec := fun i => dec s!"(args.getD {i} .void)", decVar := fun i => dec s!"v{i}", decT := dec,
      encF := s!"(fun e => Value.int {bool s} {w} ({e}.bits e))", decF := s!"(fun x => {dec "x"})",
      ok := fun _ v => s!"(valOk {printTy (.int s w)} {v} && valOk {printTy (f.types[t]?.getD .void)} {v}) = true",
      inv := fun _ h => s!"{e}.inv {h}" }
  -- The handles of the model (`Value.handle`, `Air2Lean/SemHandle.lean`): a thread's, `std.Io` and `std.Io.Group`.
  | some .thread => some <| valOk "valOk_thread" {
      lean := "Zig.ThreadId", enc := fun v => s!"(Value.handle (.thread {v}))",
      dec := fun i => s!"((args.getD {i} .void).toThread)", decVar := fun i => s!"v{i}.toThread",
      decT := fun t => s!"(Value.toThread {t})",
      encF := "(fun tid => Value.handle (.thread tid))", decF := "Value.toThread" }
  | some .io => some <| valOk "valOk_io" {
      lean := "Zig.Io", enc := fun _ => "(Value.handle .io)", dec := fun _ => "⟨⟩",
      decVar := fun _ => "⟨⟩", decT := fun _ => "⟨⟩", ignoresValue := true,
      encF := "(fun _ : Zig.Io => Value.handle .io)", decF := "(fun _ => (⟨⟩ : Zig.Io))" }
  | some .ioGroup => some {
      lean := "Zig.IoGroup", enc := fun _ => "(Value.handle .ioGroup)", dec := fun _ => "⟨⟩",
      decVar := fun _ => "⟨⟩", decT := fun _ => "⟨⟩", ignoresValue := true,
      encF := "(fun _ : Zig.IoGroup => Value.handle .ioGroup)", decF := "(fun _ => (⟨⟩ : Zig.IoGroup))",
      ok := fun _ v => s!"valOk .ioGroup {v} = true", inv := fun _ h => s!"valOk_ioGroup {h}" }
  -- An `Io.Future`: its task's handle and its result (`Air2Lean/CertFuture.lean`). Not one of unions: its
  -- operations have no rule for a result with an undefined payload.
  | some (.future c) => do
    guard !(hasUnion f c)
    let sc ← fieldScalar? f c
    let dec (v : String) := s!"(Value.toFuture {sc.decF} {v})"
    some {
      lean := s!"Zig.Future ({sc.lean})", enc := fun v => s!"(Value.ofFuture {sc.encF} {v})", decT := dec,
      encF := s!"(Value.ofFuture {sc.encF})", decF := s!"(Value.toFuture {sc.decF})",
      dec := fun i => dec s!"(args.getD {i} .void)", decVar := fun i => dec s!"v{i}",
      ok := fun air v => argTest air t v,
      inv := fun air h => s!"({air}_{lawName f t}{t} {argFuel f t}).inv _ {h}" }
  | some (.errorSet _) => some {
      lean := "Zig.ErrName", enc := fun v => s!"(Value.errName {v})",
      dec := fun i => s!"((args.getD {i} .void).toErr)", decVar := fun i => s!"v{i}.toErr",
      decT := fun t => s!"(Value.toErr {t})", encF := "Value.errName", decF := "Value.toErr",
      ok := fun air v => argTest air t v, inv := fun _ h => s!"valOk_err {h} rfl" }
  -- A struct is the aggregate of its fields in the semantics, a structure in the generated code
  -- (`structDecls`). A `packed` one is its bits in memory, in an atomic op and in a `@bitCast`: its fields' bits
  -- have rules (`packedLaw`).
  | some (.struct n layout fields) => do
    if fields.any fun (_, c) => (fieldScalar? f c).isNone then none
    if layout == "packed" && (fields.isEmpty || (Sem.packable? f t).isNone || fields.any fun (_, c) =>
        !(f.types[c]? matches some (.int ..) | some .bool | some (.float _) | some (.enum ..) | some (.struct ..))) then
      none
    let x := structName n
    some {
      lean := x, enc := fun v => s!"({x}.enc {v})", decT := fun v => s!"({x}.dec {v})",
      encF := s!"{x}.enc", decF := s!"{x}.dec",
      dec := fun i => s!"({x}.dec (args.getD {i} .void))", decVar := fun i => s!"({x}.dec v{i})",
      ok := fun air v => argTest air t v,
      inv := fun air h => s!"({air}_{lawName f t}{t} {argFuel f t}).inv _ {h}" }
  -- A tagged union is the pair of its tag and its payload, an inductive type in the generated code
  -- (`unionDecls`).
  | some (.union n _ (some _) fields) => do
    if (Sem.unionAlts? f t).isNone || fields.isEmpty || fields.any fun (_, c) => (fieldScalar? f c).isNone then none
    let x := unionName n
    some {
      lean := x, enc := fun v => s!"({x}.enc {v})", decT := fun v => s!"({x}.dec {v})",
      encF := s!"{x}.enc", decF := s!"{x}.dec",
      dec := fun i => s!"({x}.dec (args.getD {i} .void))", decVar := fun i => s!"({x}.dec v{i})",
      ok := fun air v => argTest air t v,
      inv := fun air h => s!"({air}_{lawName f t}{t} {argFuel f t}).inv _ {h}" }
  -- A tuple is the aggregate of its fields, their right-nested product in the generated code (`Air2Lean/SemTuple.lean`).
  | some (.tuple fields) => do
    let scs ← fields.toList.mapM (fieldScalar? f)
    let (lean, enc, dec) := tupleTerms scs
    some {
      lean, enc := fun v => s!"({enc} {v})", decT := fun v => s!"({dec} {v})", encF := enc, decF := dec,
      dec := fun i => s!"({dec} (args.getD {i} .void))", decVar := fun i => s!"({dec} v{i})",
      ok := fun air v => argTest air t v,
      inv := fun air h => s!"({air}_{lawName f t}{t} {argFuel f t}).inv _ {h}" }
  | some (.optional _) | some (.errorUnion ..) => (fieldScalar? f t).map fun sc => { sc with
      ok := fun air v => argTest air t v,
      inv := fun air h => s!"({air}_{lawName f t}{t} {argFuel f t}).inv _ {h}" }
  -- A value with undefined parts is its bytes (`Sem.carryProgram`), `Zig.Bytes T` in the generated code.
  | none => (Sem.carriedTy? f t).map fun _ => {
      lean := "Array Zig.Byte", enc := fun v => s!"(Value.bytes {v})", encF := "Value.bytes",
      dec := fun i => s!"((args.getD {i} .void).toBytes)", decVar := fun i => s!"v{i}.toBytes",
      decT := fun t => s!"(Value.toBytes {t})", decF := "Value.toBytes",
      ok := fun air v => argTest air t v,
      inv := fun air h => s!"({air}_{lawName f t}{t} {argFuel f t}).inv _ {h}" }
  | _ => none

end

/-- Why the struct type `t` (or the struct in the optional or error union `t`) has no `scalar?`. -/
partial def structReason (f : Func) (t : TyId) : Option String :=
  match f.types[t]? with
  | some (.struct n layout fields) =>
    if layout == "packed" then if (scalar? f t).isSome then none else some s!"the packed struct `{n}`"
    else fields.findSome? fun (name, c) => if (fieldScalar? f c).isSome then none else
      some <| match structReason f c, f.types[c]? with
      | some r, _ => r
      | _, some (.errorUnion ..) => s!"the struct `{n}`, whose field `{name}` has a payload outside the fragment"
      | _, _ => s!"the struct `{n}`, whose field `{name}` has a type outside the fragment"
  | some (.array _ c _) | some (.optional c) | some (.errorUnion _ c) => structReason f c
  | some (.tuple fields) => fields.findSome? (structReason f)
  | _ => none

/-- The struct and tagged union types among the values of the types `ts` of `f`, through optionals, error
unions, arrays and fields: a type after those of its fields. -/
partial def structsIn (f : Func) (ts : Array TyId) : Array TyId := Id.run do
  let mut out : Array TyId := #[]
  for t in ts do
    let inner : Array TyId := match f.types[t]? with
      | some (.struct _ _ fields) | some (.union _ _ _ fields) => structsIn f (fields.map fun (_, c) => c) ++
          if (scalar? f t).isSome then #[t] else #[]
      | some (.optional c) | some (.errorUnion _ c) | some (.array _ c _) | some (.future c) => structsIn f #[c]
      | some (.tuple fields) => structsIn f fields
      | _ => #[]
    for c in inner do unless out.contains c do out := out.push c
  return out

def retScalar? (f : Func) (t : TyId) : Option Scalar :=
  -- The payload of an optional or error union: a `scalar?` type (`void` for `E!void`).
  let payload (c : TyId) : Option (String × String) :=
    match f.types[c]? with
    | some .void => some ("Unit", "(fun _ => Value.void)")
    | _ => (scalar? f c).map fun sc => (sc.lean, s!"(fun x => {sc.enc "x"})")
  -- A return value is never decoded (no `inv`): `dec` is a placeholder of the type.
  let wrap (ty enc dflt : String) (c : TyId) : Option Scalar := (payload c).map fun (lean, g) =>
    { lean := s!"{ty} ({lean})", enc := fun v => s!"({enc} {g} {v})", dec := fun _ => dflt,
      decVar := fun _ => dflt }
  match f.types[t]? with
  | some .void => some {
      lean := "Unit", enc := fun _ => "Value.void", dec := fun _ => "()",
      decVar := fun _ => "()", ignoresValue := true }
  | some (.optional c) => wrap "Option" "Value.ofOpt" "none" c
  | some (.errorUnion _ c) => wrap "Except Zig.ErrName" "Value.ofExcept" "(.error \"\")" c
  | _ => scalar? f t

/-- The value of a block: also an optional (that of a `cmpxchg`), which an exit only encodes. -/
def blockScalar? (f : Func) (t : TyId) : Option Scalar :=
  if f.types[t]? matches some (.optional _) then retScalar? f t else scalar? f t

/-- The error of a safety-panic handler (`Sem.panicOf?`), as a term. -/
def panicCallee? (name : String) : Option String :=
  match Sem.panicOf? name with
  | some .overflow => some ".overflow"
  | some .outOfBounds => some ".outOfBounds"
  | some .divByZero => some ".divByZero"
  | some .unreachable => some ".unreachable"
  | some .panic => some ".panic"
  | _ => none

def isIntTy (f : Func) (t : TyId) : Bool :=
  match f.types[t]? with | some (.int ..) => true | _ => false

/-- A value type that memory holds in the fragment as one scalar: an integer, `bool` or plain pointer, also one to
bits or to a lane. -/
def memValTy (f : Func) (t : TyId) : Bool :=
  isIntTy f t || f.plainPtr t || f.placeTy t || f.types[t]? matches some .bool

/-- The dictionary that the generated code names for the type `t` in memory at each access (`emitStorageEnc`), by the
names `structNames` of the generated types; `none` for the registered instance. -/
def namedDict? (structNames : Array (String × String)) (f : Func) (t : TyId) : Option String :=
  emitStorageEnc structNames f.types f.errorSetBits t f.layouts (ptrBits := f.dialect.ptrBytes * 8)
    (intExt := f.dialect.intExtOrder?) (order := f.dialect.orderTerm)

/-- Why the tuple type `t` in memory has no rule (`Stored.tuple`): it has a field, each field's bytes have a known size,
and the fields fit in its size and do not overlap. `none`: it has one. -/
def tupleLayoutReason (f : Func) (t : TyId) (fields : Array TyId) : Option String :=
  if fields.isEmpty then some "a tuple without fields"
  else if !Sem.sizedTy f.noBody (f.types.size + 1) t then some "a tuple with a part whose size has no rule"
  else match f.layouts[t]?, fields.toList.mapM (Sem.encOf f.noBody f.types.size) with
    | some { size := some size, align := some _, offsets, .. }, some encs =>
      let ranges := offsets.toList.zip (encs.map (·.size))
      let apart := ranges.zipIdx.all fun ((o, n), i) => o + n ≤ size &&
        (ranges.drop (i + 1)).all fun (o', n') => o + n ≤ o' || o' + n' ≤ o
      if offsets.size == fields.size && apart then none else some "a tuple of another layout"
    | _, _ => some "a tuple without a layout"

/-- Why a value of the type `t` in memory, or a part of one, has no fact that the generated dictionary is the
interpreter's (`storedTerm`), at the profile of `f`: the part's kind. `none`: it has one. -/
partial def unstorable? (f : Func) (t : TyId) : Option String :=
  let slices := (Sem.sliceValEnc f).isSome
  match f.types[t]? with
  | some (.int s w) => if (Sem.intEnc f s w).isSome then none else some "an integer whose padding has no rule"
  | some (.float w) => if (Sem.floatFmt? w).any fun fmt => (Sem.floatEnc f t fmt).isSome then none
    else some "a float of another layout"
  | some .bool | some .void => none
  | some .thread | some .io | some .ioGroup =>
    if (Sem.encOf f.noBody 1 t).isSome then none else some "a handle of a target without its dictionary"
  | some (.ptr ..) =>
    if f.plainPtr t || f.nullPtr t || f.placeTy t then none
    else if !f.sliceTy t then some "a pointer that is volatile or whose type does not place its bits or lane"
    else if slices then none else some "a slice of a 32-bit big-endian target"
  | some (.array _ c _) => unstorable? f c
  | some (.optional c) =>
    if f.types[c]? matches some (.errorSet _) then
      if (Sem.optErr? f t).isSome then none else some "an optional error of no declared set"
    else if f.plainPtr c || (f.plainSlice c && slices) then none
    else if Sem.plainOpt f t then unstorable? f c else some "an optional of another kind"
  | some (.enum _ tag _ _) => unstorable? f tag
  | some (.struct _ layout fields) =>
    if layout == "packed" then
      if (scalar? f t).isSome && (Sem.packedEncOf f.noBody t (Sem.packable? f t)).isSome then none
      else some "a packed struct"
    else if fields.isEmpty then some "a struct without fields"
    else if (Sem.layoutOf f t).isNone || !(f.layouts[t]?).any (·.offsets.size == fields.size) then
      some "a struct without a layout"
    else fields.findSome? fun (_, c) => unstorable? f c
  | some (.vector n c) => if (Sem.vecEncOf f t n c).isSome then none else some "a vector of another layout"
  | some (.tuple fields) => (fields.findSome? (unstorable? f)).or (tupleLayoutReason f t fields)
  | some (.union _ _ (some tag) fields) =>
    if (Sem.unionAlts? f t).isNone || (Sem.unionOffsets? f t).isNone then some "a tagged union of another layout"
    else (#[tag] ++ fields.map (·.2)).findSome? (unstorable? f)
  | some (.union ..) => some "an `extern` or `packed` union"
  | some (.errorSet _) => if (Sem.errSetEncOf f t).isSome then none else some "an error of no declared set"
  | some (.errorUnion s p) => match unstorable? f p with
    | some r => some r
    | none => if (Sem.errUnionEncOf f t s (Sem.encOf f.noBody (f.types.size + 1) p)).isSome then none
      else some "an error union of another layout"
  | some (.future c) => match unstorable? f c with
    | some r => some r
    | none => if (Sem.futureEncOf f t (Sem.encOf f.noBody (f.types.size + 1) c)).isSome then none
      else some "an `Io.Future` of another layout"
  | _ => some "another type"

/-- A type of a value in memory, or of a part of one: `storedTerm` states that the generated dictionary is
the interpreter's. -/
def storable (f : Func) (t : TyId) : Bool := (unstorable? f t).isNone

/-- A struct of the fragment (`scalar?`). -/
def isStruct (f : Func) (t : TyId) : Bool :=
  f.types[t]? matches some (.struct ..) && (scalar? f t).isSome

/-- A tuple of the fragment (`scalar?`). -/
def isTuple (f : Func) (t : TyId) : Bool :=
  f.types[t]? matches some (.tuple _) && (scalar? f t).isSome

/-- A tagged union of the fragment (`scalar?`). -/
def isUnion (f : Func) (t : TyId) : Bool :=
  f.types[t]? matches some (.union ..) && (scalar? f t).isSome

/-- The optionals (`true`) and error unions (`false`) around the payload of `t` (`payloadTy`), the outer one first. -/
partial def wrapsOf (f : Func) (t : TyId) : List Bool := match f.types[t]? with
  | some (.optional c) => true :: wrapsOf f c
  | some (.errorUnion _ c) => false :: wrapsOf f c
  | _ => []

/-- The tag type of the tagged union `u`. -/
def unionTag? (f : Func) (u : TyId) : Option TyId := match f.types[u]? with
  | some (.union _ _ tag _) => tag
  | _ => none

/-- A vector of the fragment (`scalar?`). -/
def isVector (f : Func) (t : TyId) : Bool :=
  f.types[t]? matches some (.vector ..) && (scalar? f t).isSome

/-- An array of the fragment (`scalar?`). -/
def isArray (f : Func) (t : TyId) : Bool :=
  f.types[t]? matches some (.array ..) && (scalar? f t).isSome

/-- Is `t` a type whose values are carried as bytes (`Sem.carriedId`)? -/
def isCarried (f : Func) (t : TyId) : Bool := (Sem.carriedTy? f t).isSome

/-- The parameters of `f` that no function reads and that the program carries as bytes (`Sem.Carry.params`): the
generated definition has a parameter of the type itself there, and a caller passes `Zig.undefArg`
(`Air2Lean/CertUnread.lean`). -/
def unreadParams (f : Func) : Array Nat :=
  f.params.zipIdx.filterMap fun (t, k) => if isCarried f t && !f.raw.params.contains k then some k else none

/-- The types of the parts that a copy of a value of the type `t` copies each on its own (`FCtx.copyTerm`); empty
for a type that is copied as one value. -/
def copyParts (f : Func) (t : TyId) : Array TyId :=
  if Sem.leafTy f t then #[] else match f.types[t]? with
    | some (.struct _ _ fields) => fields.map (·.2)
    | some (.tuple fields) => fields
    | some (.array _ c _) | some (.optional c) | some (.errorUnion _ c) => #[c]
    | _ => #[]

/-- Why a copy of a value of the type `t` that is carried as bytes has no rule (`carriedFacts`): the part's kind. -/
partial def uncopyable? (f : Func) (t : TyId) : Option String :=
  if Sem.leafTy f t then
    if (Sem.vecTy? f t).isSome then some "a vector"
    else if hasDeclaredErr f t then some "an error of a declared set"
    else if (fieldScalar? f t).isNone then some "a type whose values have no rule"
    else unstorable? f t
  else match f.types[t]? with
    | some (.union ..) => some "a tagged union"
    | some (.struct _ _ #[]) | some (.tuple #[]) => some "a struct without fields"
    | _ => (copyParts f t).findSome? (uncopyable? f)

/-- `uncopyable?` of the values that the carried type `t` has as bytes. -/
def uncarried? (f : Func) (t : TyId) : Option String :=
  (Sem.carriedTy? f t).bind fun u =>
    if Sem.carriable f u then uncopyable? f u else some "a type with a slice in it, or without a dictionary"

/-- The types whose dictionaries an access to a value of the type `t` uses: its own, or for a carried type those of
the parts that are copied as one value. -/
partial def dictTys (f : Func) (t : TyId) : Array TyId :=
  let rec leaves (u : TyId) : Array TyId :=
    if Sem.leafTy f u then #[u] else (copyParts f u).flatMap leaves
  match Sem.carriedTy? f t with
  | some u => leaves u
  | none => #[t]

/-- A type whose values memory holds in the fragment through the type's own dictionary (`Sem.encOf`): any
storable one but an integer, a `bool` or a plain pointer (`memValTy`). A carried value has one for each part. -/
def memDict (f : Func) (t : TyId) : Bool :=
  Sem.hasDicts f && if isCarried f t then (uncarried? f t).isNone
    else storable f t && (scalar? f t).isSome && !memValTy f t

/-- What a reason about the type `t` in memory adds: the part of it that has no rule. -/
def memNote (f : Func) (t : TyId) : String :=
  if !Sem.hasDicts f then " (32-bit pointers at big endian)"
  else if isCarried f t then s!": a value carried as bytes with {(uncarried? f t).getD "a part of another kind"}"
  else match unstorable? f t with
    | some r => s!": {r}"
    | none => if (scalar? f t).isSome then "" else ": a type whose values have no rule"

/-- A value of the type `t` holds no pointer (`Sem.Value.noPtr`). -/
partial def noPtrTy (f : Func) (t : TyId) : Bool :=
  match f.types[t]? with
  | some (.ptr ..) => false
  | some (.optional c) | some (.errorUnion _ c) | some (.array _ c _) | some (.future c) => noPtrTy f c
  | some (.struct _ _ fields) | some (.union _ _ _ fields) => fields.all fun (_, c) => noPtrTy f c
  | some (.tuple fields) => fields.all (noPtrTy f)
  -- The bytes of a carried value can be a pointer's.
  | none => false
  | _ => true

/-- Any value type that memory holds in the fragment. Any other `scalar?` only a register local's cell
holds. -/
def memTy (f : Func) (t : TyId) : Bool := memValTy f t || memDict f t

/-- What the reason for a store or a viewed item of a value of the type `t` adds (`memNote`). -/
def storeNote (f : Func) (t : TyId) : String :=
  if memTy f t && hasDeclaredErr f t then ": an error of a declared set" else memNote f t

/-- A `[]const T` parameter of a function without memory, which the translator passes as an
`Array` that the caller read (`Zig.readSlice`): its index, its `arg` instruction, the item type
and its scalar (an integer or `bool`), the slice type's alignment and the caller's read alignment
(`FCtx.itemAlign`). The certificate runs the function with the items as a view (`Sem.execFuncV`,
docs/air-semantics.md §Pure-function slices). -/
structure ViewParam where
  idx : Nat
  arg : InstId
  sliceTy : TyId
  item : TyId
  sc : Scalar
  ptrAlign : Nat
  align : Nat
  /-- The slice is a `Zig.Slice32` (`narrowPtr`). -/
  narrow : Bool
  /-- The items hold tagged unions, which a read gives defined (`Sem.Stored.readUndo`). -/
  unions : Bool
  /-- The dictionary that the caller names at its read (`namedDict?`); `none` for the registered instance. -/
  dict : Option String

/-- `op` at the type of the items and the dictionary that the caller reads them through. -/
def ViewParam.atDict (v : ViewParam) (op : String) : String :=
  match v.dict with
  | some dict => s!"@{op} ({v.sc.lean}) ({dict})"
  | none => s!"{op} ({v.sc.lean})"

/-- The caller's read of the items of `slice`. -/
def ViewParam.readSlice (v : ViewParam) (slice : String) : String := s!"{v.atDict "Zig.readSlice"} {v.align} {slice}"

/-- The Lean type of the slice. -/
def ViewParam.lean (v : ViewParam) : String := if v.narrow then "Zig.Slice32" else "Zig.Slice"

/-- The slice `s` of that type as the interpreter has it. -/
def ViewParam.slice (v : ViewParam) (s : String) : String := if v.narrow then s!"(wideSlice {s})" else s

/-- The facts of the array of the items that the slice's size `hs<i>` gives: its length and its size. -/
def ViewParam.sizeRules (v : ViewParam) : List String :=
  [s!"{if v.narrow then "lenOf_of_size" else "len_of_size"} hs{v.idx}", s!"hs{v.idx}"]

/-- The view parameters of `f`, or why a slice parameter cannot be one. `structNames`: the names of the generated types,
which the text of a read needs (`ViewParam.dict`). -/
def viewParams (f : Func) (structNames : Array (String × String) := #[]) : Except String (Array ViewParam) := do
  let mut out := #[]
  for (p, idx) in f.params.zipIdx do
    unless f.plainSlice p do continue
    -- The translator's `Zig.index` has no item at the length.
    if f.sentinelTy p then throw "a slice parameter with a sentinel"
    let some item := Sem.pointee? f p | throw "a slice parameter without an item type"
    let outside := s!"a slice parameter whose items hold a pointer or have a type outside the fragment{storeNote f item}"
    let some sc := scalar? f item | throw outside
    unless memTy f item && noPtrTy f item && !hasDeclaredErr f item do throw outside
    let some arg := f.body.find? (fun i => match i.op with | .arg j => j == idx | _ => false)
      | throw "a slice parameter without its `arg`"
    let some pa := Sem.ptrAlignOf f p | throw "a slice parameter without an alignment"
    let some (_, ia) := Sem.layoutOf f item | throw "a slice item without a layout"
    let narrow := narrowPtr f
    out := out.push { idx, arg := arg.id, sliceTy := p, item, sc, ptrAlign := pa, align := Nat.min pa ia, narrow,
                      unions := hasUnion f item, dict := namedDict? structNames f item }
  pure out

/-- An enum of the fragment (`scalar?`). -/
def isEnumTy (f : Func) (t : TyId) : Bool :=
  match f.types[t]? with | some (.enum ..) => (scalar? f t).isSome | _ => false

/-- A packed struct of the fragment (`scalar?`). -/
def isPackedStruct (f : Func) (t : TyId) : Bool :=
  f.types[t]? matches some (.struct _ "packed" _) && (scalar? f t).isSome

/-- `==` of the optional type `t` has a rule (`Air2Lean/CertOptEq.lean`): it compares values (`Sem.plainEq`). -/
def plainOptEq (f : Func) (t : TyId) : Bool :=
  (f.types[t]? matches some (.optional _)) && !Sem.optPtrTy f t && Sem.plainEqTy f f.types.size t && (scalar? f t).isSome

/-- Is the backing integer `n` a value of the packed struct `t` of the fragment (`Sem.packedConst`)? -/
def packedConst? (f : Func) (t : TyId) (n : Int) : Bool :=
  isPackedStruct f t && (Sem.packable? f t).any fun d => d.inst.valid (Sem.litBV d.bits n)

/-- An exhaustive enum or a packed struct of the fragment: an atomic op on it goes through its bits
(`Sem.Cert.PackedVia`). -/
def atomicBits (f : Func) (t : TyId) : Bool :=
  isPackedStruct f t || (isEnumTy f t && f.types[t]? matches some (.enum _ _ true _))

/-- An optional pointer whose atomic ops read the pointer (`Sem.atomicKind?`). -/
def atomicOpt (f : Func) (t : TyId) : Bool :=
  f.dialect.ptrBytes == 8 && match f.types[t]? with
    | some (.optional c) => f.plainPtr c && (scalar? f t).isSome
    | _ => false

/-- Is `v` a NaN constant, whose exact bytes a `@memset` writes (`Sem.nanItem?`)? -/
def nanItem (f : Func) (v : Val) : Bool := v matches .float .. && Sem.nanIn f.noBody v

/-- Is `n` a value of the enum `t` of the fragment: a named tag, or any if the enum is not exhaustive? -/
def enumConst (f : Func) (t : TyId) (n : Int) : Bool :=
  isEnumTy f t && match f.types[t]? with
    | some (.enum _ _ exhaustive fields) => !exhaustive || fields.any (·.2 == n)
    | _ => false

/-- Do the bits of the type `t` have a rule that relates their two dictionaries (`packedLaw`)? -/
def packedTy (f : Func) (t : TyId) : Bool :=
  isIntTy f t || f.types[t]? matches some .bool || (Sem.floatTy? f t).isSome || isEnumTy f t || isPackedStruct f t

/-- A `bool` or an error: `==` compares the values (`Sem.plainEq`). -/
def isPlainEq (f : Func) (t : TyId) : Bool := f.types[t]? matches some .bool | some (.errorSet _)

/-- A handle of the model (`Value.handle`, `Air2Lean/SemHandle.lean`). -/
def isHandle (ty : Ty) : Bool := ty matches .thread | .io | .ioGroup

/-- Is `t` a packed struct, in the fragment or not? -/
def packedStructTy (f : Func) (t : TyId) : Bool := f.types[t]? matches some (.struct _ "packed" _)

/-- Is the kind `p` that of the type `t` or of a part of its values? -/
partial def hasKind (f : Func) (p : Ty → Bool) (t : TyId) : Bool :=
  (f.types[t]?).any fun ty => p ty || match ty with
    | .struct _ _ fields | .union _ _ _ fields => fields.any fun (_, c) => hasKind f p c
    | .optional c | .errorUnion _ c | .array _ c _ | .vector _ c => hasKind f p c
    | .tuple fields => fields.any (hasKind f p)
    | _ => false

/-- `packedTy`, or an array or a vector of such items: the types whose bits have a rule in a `@bitCast`. -/
partial def castTy (f : Func) (t : TyId) : Bool :=
  packedTy f t || match f.types[t]? with
    | some (.array _ c false) | some (.vector _ c) => (scalar? f t).isSome && castTy f c
    | _ => false

/-- Is a `@bitCast` from the type `s` to the type `t` a cast between bits that have a rule (`packedCastFacts`)? One of
them is a packed struct, or from Zig 0.17 on an array or a vector. -/
def packedCast (f : Func) (s t : TyId) : Bool :=
  s != t && castTy f s && castTy f t && !Sem.reprApplies f s t && !Sem.coerces f s t && (Sem.packedCast? f s t).isSome

/-- Is a `@bitCast` from the type `s` to the type `t` a cast of the bytes in memory (`Sem.reprCast`, up to Zig 0.16)
that has a rule (`reprCastFacts`)? The dictionaries of an optional and of an error are others in such a cast. -/
def reprCastOk (f : Func) (s t : TyId) : Bool :=
  let ok (u : TyId) : Bool := storable f u && (scalar? f u).isSome &&
    !hasKind f (· matches .optional _ | .errorSet _ | .errorUnion .. | .ptr ..) u
  Sem.hasDicts f && Sem.reprApplies f s t && !Sem.coerces f s t && ok s && ok t &&
    -- Of one Lean type the generated cast has one dictionary for both sides.
    ((scalar? f s).map (·.lean) != (scalar? f t).map (·.lean) || namedDict? #[] f s == namedDict? #[] f t)

/-- Is a `bitcast` from the type `s` to the type `t` a coercion in memory (`Sem.coerces`) that the generated code writes
as the operand: of one Lean type, with one encoding? -/
def coerceOk (f : Func) (s t : TyId) : Bool :=
  let decided (u : TyId) := Sem.Cert.decidedIn f.types f.layouts 4096 [] [u]
  Sem.coerces f s t && decided s && decided t && match scalar? f s, scalar? f t with
    | some a, some b => a.lean == b.lean && a.encF == b.encF && a.decF == b.decF
    | _, _ => false

/-- Why an access of type `c` through a pointer of the type `t` that names a place (`Sem.place?`) is outside the
fragment, or `none`. -/
def placeReason? (f : Func) (t c : TyId) : Option String :=
  if Sem.pointee? f t != some c then some "of another type than the pointer's"
  else match Sem.place? f t with
    | none => some "that names no place"
    | some (.bits ..) => if packedTy f c then none else some "to the bits of a type outside the fragment"
    | some (.cell ..) => if memTy f c then none else some s!"to a lane of a type outside the fragment{memNote f c}"

/-- A pointer constant into a global that has a block. -/
def globalPtr (f : Func) : Val → Bool
  | .ptrConst t g _ => (f.ptrTy t || f.placeTy t) && ((f.globals[g]?).bind Global.block).isSome
  | _ => false

/-- An operand the certificate fragment reads: an instruction, an integer, a value of an enum, `bool`
or `void`, a pointer into a global, another constant with a value (`constOk`), or a constant
of a struct, tuple, array or vector type of the fragment (`Sem.constAgg`; one with an undefined part has no value). -/
def simpleVal (f : Func) : Val → Bool
  | .inst _ | .bool _ | .void => true
  | .err t n => Sem.errIn f t n
  | .errUnionErr t n => Sem.errUnionIn f t n
  | .int t n => isIntTy f t || packedConst? f t n
  | .enumTag t n => enumConst f t n
  | .optNull t => Sem.optTy f t
  | .ptrNull t => f.nullPtr t
  | v@(.ptrConst ..) => globalPtr f v
  | v@(.optSome ..) | v@(.errUnionOk ..) | v@(.sliceConst ..) | v@(.ptrInt ..) => constOk f (scalar? f · |>.isSome) v
  | v@(.agg t _) => (isStruct f t || isArray f t || isVector f t || isTuple f t || f.types[t]? == some .ioGroup) &&
      (Sem.constAgg f.noBody v).run.isSome
  | v@(.unionVal t ..) => isUnion f t && (Sem.constAgg f.noBody v).run.isSome
  | .float t _ => (Sem.floatTy? f t).isSome
  | _ => false

partial def allInsts (body : Array Inst) : Array Inst :=
  body.flatMap fun i => #[i] ++ match i.op with
    | .block b | .loop b => allInsts b
    | .condBr _ t e => allInsts t ++ allInsts e
    | .«try» _ b | .tryPtr _ b => allInsts b
    | .switchBr _ cs e | .loopSwitchBr _ cs e => allInsts e ++ cs.flatMap (allInsts ·.body)
    | _ => #[]

/-- The instructions of `f` that make a constant carried as bytes, of constants and of each other's values
(`Air2Lean/CertMade.lean`), each with the instructions among its operands. An instruction comes after its operands. -/
def madeConsts (f : Func) : Array (Inst × List Inst) :=
  (allInsts f.body).foldl (init := #[]) fun made i =>
    let known (v : Val) : Option (List Inst) := match v with
      | .inst k => (made.find? (·.1.id == k)).map ([·.1])
      | _ => if i.op matches .structFieldVal .. then none else some []
    if !isCarried f i.ty then made else
      match (Sem.Cert.madeOf i.op).bind (·.mapM known) with
      | some ks => made.push (i, ks.flatten)
      | none => made

/-- The value of a captured tuple of constants (`Sem.constAgg`), integers and `bool`s. -/
def constTuple? (f : Func) (v : Val) : Option String := do
  let some (.ok w) := (Sem.constAgg f.noBody v).run | none
  let part : Sem.Value → Option String
    | .int s w x => some s!"Value.int {bool s} {w} {x.toNat}#{w}"
    | .bool b => some s!"Value.bool {b}"
    | _ => none
  let parts ← (← w.items?).mapM part
  return s!"Value.ofList [{", ".intercalate parts}]"

/-- The vector types among `f`'s values. -/
def vecTys (f : Func) : Array TyId :=
  (f.params ++ #[f.ret] ++ (allInsts f.body).map (·.ty)).foldl (init := #[]) fun out t =>
    if (Sem.vecTy? f t).isSome && !out.contains t then out.push t else out

/-- The constructor name of an operation, for a reason. -/
def opWord (op : Op) : String :=
  match (Lean.toExpr op).getAppFn with
  | .const (.str _ n) _ => n
  | _ => "?"

/-- The kind of the operand `v`, a constant or an instruction of the type `t`, that no rule reads: for a reason. -/
def operandWord (f : Func) (t : Option TyId) (v : Val) : String :=
  match v with
  | .inst _ => match t with
    | none => "a value of unknown type"
    | some t =>
      if (Sem.bitPtr? f t).isSome || (f.layouts[t]?).any (·.hostSize != 0) then "a pointer to bits"
      else if f.laneTy t then "a pointer to a lane"
      else if (f.layouts[t]?).any (·.isVolatile) then "a volatile pointer"
      else match f.types[t]? with
        | some (.ptr size ..) => if size == "slice" then "a slice" else "a pointer of another kind"
        | _ => "a value that is no pointer"
  | .undef _ => "an `undefined` constant"
  | .ptrConst t g _ => if !f.ptrTy t then "a constant pointer of another kind" else
      if ((f.globals[g]?).bind Global.block).isSome then "a constant pointer" else "a pointer to a global without a block"
  | .ptrNull _ => "a null pointer"
  | .ptrOther .. => "a pointer constant without a base"
  | .ptrInt .. => "an address constant"
  | .sliceConst _ (.ptrConst _ g _) _ =>
    if ((f.globals[g]?).bind Global.block).isSome then "a slice constant" else "a slice of a global without a block"
  | .sliceConst .. => "a slice constant"
  | .int t _ => if f.types[t]? matches some (.struct ..) | some (.union ..) then "a constant of a packed type without a rule" else "another constant"
  | .func .. => "a function"
  | .agg t _ => if (f.types[t]? matches some (.vector ..)) then "a vector constant" else "an aggregate constant"
  | .unionVal .. => "a union constant"
  | .optSome .. | .optNull _ => "an optional constant"
  | .errUnionOk .. | .errUnionErr .. | .err .. => "an error constant"
  | .enumTag .. => "an enum constant"
  | _ => "another constant"

/-- The kind of the type `t` of an operand or result of a `bitcast` without a rule: for a reason. -/
partial def castWord (f : Func) (t : TyId) : String := match f.types[t]? with
  | some (.int ..) => "an integer"
  | some .bool => "a `bool`"
  | some (.float _) => "a float"
  | some (.enum ..) => "an enum"
  | some (.array _ c z) => s!"an array{if z then " with a sentinel" else ""} ({castWord f c})"
  | some (.vector _ c) => s!"a vector ({castWord f c})"
  | some (.struct _ layout _) => s!"a struct ({layout})"
  | some (.union _ layout _ _) => s!"a union ({layout})"
  | some (.tuple _) => "a tuple"
  | some (.optional c) => s!"an optional ({castWord f c})"
  | some (.errorSet _) => "an error"
  | some (.errorUnion _ c) => s!"an error union ({castWord f c})"
  | some (.ptr size ..) => if size == "slice" then "a slice" else if f.ptrTy t then "a pointer" else "a pointer of another kind"
  | _ => "another type"

/-- The value that an instruction reads a part of, for the instructions with a rule of `Air2Lean/SemCarried.lean`. -/
def partOperand? : Op → Option Val
  | .structFieldVal a _ | .arrayElemVal a _ | .isNull a | .isNonNull a | .optPayload a | .isErr a | .isNonErr a
  | .errPayload a | .errCode a => some a
  | _ => none

/-- Does the instruction give a part of the value, not only its flag, error or tag? -/
def givesPart (op : Op) : Bool := op matches .structFieldVal .. | .arrayElemVal .. | .optPayload _ | .errPayload _

/-- Why the read `i` of a part of a value of the type `ct`, which is carried as bytes, has no rule (`partFacts`). -/
def partReason? (f : Func) (i : Inst) (ct : TyId) : Option String := do
  let some u := Sem.carriedTy? f ct | some "a part of a value that is not carried as bytes"
  if !Sem.hasDicts f then some "a value carried as bytes at a target without dictionaries"
  else if (Sem.partTys? f u).isNone && !(f.types[u]? matches some (.array ..) | some (.optional _) | some (.errorUnion ..)) then
    some "a part of a tagged or `extern` union carried as bytes"
  else if Sem.ptrOpt f u then some "an optional pointer carried as bytes"
  else if i.op matches .arrayElemVal .. && ptrBytesOf f.layouts != 8 then
    some "an item of an array carried as bytes at a 32-bit target"
  else if givesPart i.op && !isCarried f i.ty && !(storable f i.ty && (scalar? f i.ty).isSome && !hasUnion f i.ty) then
    some s!"a part of a value carried as bytes of a type outside the fragment{memNote f i.ty}"
  else none

/-- Does the cast `op` from an array or vector type `s` to `t` go item by item (`Sem.laneCast`)? Zig 0.17.1's
`@bitCast` goes through the logical bits. -/
def itemCast (f : Func) (op : Op) (s t : TyId) : Bool := op matches .arrayToVector _ || (Sem.packedCast? f s t).isNone

/-- The rows of the OS model that `f` calls, each with the operands. -/
def osCalls (f : Func) : Array (OsFn × Array Val) := (allInsts f.body).filterMap fun i => match i.op with
  | .call (.func n ..) args => match Sem.boundFn? f n with
    | some (.os fn) => some (fn, args)
    | _ => none
  | _ => none

/-- The operands of a call of the OS row `fn` that the row reads as 32 bits (`Sem.bits32`). -/
def osFlags : OsFn → List Nat
  | .mmap => [2, 3]
  | .mremap => [3]
  | .futex4 | .futexWaitRaw | .futex3 | .futexWakeRaw => [1]
  | .clockGettime | .cClockGettime | .ulockWait2 | .ulockWait | .ulockWake => [0]
  | .munmap | .schedYield | .cSchedYield | .cErrno | .cErrnoLinux | .cGetaffinity | .unfairLock | .unfairUnlock
  | .unfairTryLock => []

/-- The flags operands (`osFlags`) of `f`'s calls of OS rows. -/
def osFlagVals (f : Func) : Array Val :=
  (osCalls f).flatMap fun (fn, args) => (osFlags fn).toArray.filterMap (args[·]?)

/-- Where Sema checks the count of the shift `i` of `f`, whose width is not a power of two, if the generated code
relies on it (`shiftCountCheck?`). -/
def shiftCheck? (f : Func) (i : Inst) : Option Bool := match i.op, f.types[i.ty]? with
  | .shift .shl _ b, some (.int _ w) | .shift .shr _ b, some (.int _ w) =>
    if b matches .int .. || w &&& (w - 1) == 0 then none else
      let opOf? : Val → Option Op
        | .inst k => ((allInsts f.body).find? (·.id == k)).map (·.op)
        | _ => none
      shiftCountCheck? opOf? (bodyLists f.body) i.id b w
  | _, _ => none

/-- Has `f` a shift without a check of its own after Sema's? -/
def checksShift (f : Func) : Bool := (allInsts f.body).any (shiftCheck? f · == some true)

/-- Why one instruction is outside the certificate fragment (nested bodies are checked by
`localReason`, which visits every instruction). A lane-wise operation on vectors is in it if its scalar
arm on the lanes' types is. -/
partial def instReason (f : Func) (tyOfInst : InstId → Option TyId) (regs made : Array InstId) (i : Inst) :
    Except String Unit := do
  let vals (vs : List Val) : Except String Unit :=
    match vs.find? (!simpleVal f ·) with
    | some v => throw s!"inst {i.id}: an operand outside the fragment: {operandWord f none v}"
    | none => pure ()
  -- The type of a spawn's captured tuple; any other aggregate of the fragment is a struct.
  let captured (t : TyId) : Except String Unit := do
    unless (match f.types[t]? with | some (.tuple ts) => ts.all fun t => (scalar? f t).isSome | _ => false) do
      throw s!"inst {i.id}: an aggregate outside the fragment"
  let intRes : Except String Unit :=
    unless isIntTy f i.ty do throw s!"inst {i.id}: a non-integer result"
  -- An operand whose type satisfies `ok`: an instruction or a constant.
  let typed (ok : TyId → Bool) : Val → Bool
    | .inst x => (tyOfInst x).any ok
    | .bool _ => true
    | v => v.constTy?.any ok
  let selector (v : Val) : Except String Unit := do
    unless typed (fun t => isIntTy f t || isEnumTy f t || isPackedStruct f t ||
        (f.types[t]? matches some .bool | some (.errorSet _))) v do
      throw s!"inst {i.id}: a switch on a value that is no integer, enum, bool, error or packed struct of the fragment"
    unless v matches .inst _ do vals [v]
  -- A union from a place that does not say that its payload is defined (`Sig.unionNames`). A called function's result
  -- is defined (`definedReason?`), and so is the payload of a defined value (`definedSteps`).
  if hasUnion f i.ty then
    let known := match i.op with
      | .arg _ | .unionInit .. | .aggregateInit _ | .block _ | .load _ | .wrapOptional _ | .wrapErrPayload _ | .wrapErr _
        | .call (.func ..) _ | .optPayload _ | .errPayload _ | .«try» .. | .ptrElemVal .. | .sliceElemVal ..
        -- A cast has a reason of its own below: one with a rule gives the operand itself, or a read of its bytes.
        | .bitcast .. => true
      | .structFieldVal a _ => typed (fun t => isStruct f t || isUnion f t || isTuple f t) a
      | .arrayElemVal a _ => typed (isArray f) a
      | _ => false
    unless known do throw s!"inst {i.id}: a tagged union from a call, or from the payload of another value"
  -- A value carried as bytes is loaded, stored, passed and returned, and its parts are read.
  let carries (v : Val) : Bool := v matches .inst _ && typed (isCarried f) v
  if isCarried f i.ty || (i.op.effects.values ++ i.op.effects.places).any carries then
    if made.contains i.id then return
    match partOperand? i.op with
    | some a =>
      if let some r := partReason? f i ((match a with | .inst x => tyOfInst x | _ => none).getD 0) then
        throw s!"inst {i.id}: {r}"
      if let .arrayElemVal _ n := i.op then vals [n]
      return
    | none => unless i.op matches .arg _ | .block _ | .br .. | .ret _ | .call .. | .load _ | .store .. do
      let runTime := if (Sem.Cert.madeOf i.op).isSome then ", of operands known only at run time" else ""
      throw s!"inst {i.id}: `{opWord i.op}` of a value carried as bytes{runTime}"
  let isFloat (t : TyId) : Bool := (Sem.floatTy? f t).isSome
  -- A vector operand: an instruction of a vector type of `n` lanes (any number for `none`).
  let vecOf (n : Option Nat) (v : Val) : Except String TyId := match v with
    | .inst x => match (tyOfInst x).bind (Sem.vecTy? f) with
      | some (m, c) => if n.all (· == m) then pure c else throw s!"inst {i.id}: vectors of different lengths"
      | none => throw s!"inst {i.id}: a vector operand outside the fragment"
    | _ => throw s!"inst {i.id}: a vector operand outside the fragment"
  if let some (vs, op) := Sem.laneOf? i.op then if let some (n, c) := Sem.vecTy? f i.ty then
    let cs ← vs.mapM (vecOf (some n))
    return ← instReason f (cs[·]?) #[] #[] ⟨i.id, c, op⟩
  let numRes : Except String Unit := unless isFloat i.ty do intRes
  let floatRes : Except String Unit :=
    unless isFloat i.ty do throw s!"inst {i.id}: a float operation on a type outside the fragment"
  -- A pointer operand: an instruction of a pointer type (`Func.ptrTy`), address zero, or a pointer
  -- into a global.
  let ptrOf (v : Val) : Option TyId := match v with
    | .inst x => (tyOfInst x).filter f.ptrTy
    | .ptrNull t => if f.nullPtr t then some t else none
    | v@(.ptrConst t ..) => if f.ptrTy t && globalPtr f v then some t else none
    | _ => none
  -- A pointer operand whose type names a place: bits, or a lane of a vector (`Func.placeTy`).
  let placeOf (v : Val) : Option TyId := match v with
    | .inst x => (tyOfInst x).filter f.placeTy
    | v@(.ptrConst t ..) => if f.placeTy t && globalPtr f v then some t else none
    | _ => none
  let placeVal (t c : TyId) : Except String Unit := match placeReason? f t c with
    | some r => throw s!"inst {i.id}: an access through a pointer {r}"
    | none => pure ()
  -- `&v[k]`: the type of the result names the lane (`Sem.lanePtrAt`).
  let laneVal (v idx : Val) : Except String Unit := do
    let some t := ptrOf v | throw s!"inst {i.id}: a lane behind a pointer outside the fragment"
    unless (Sem.lanePtr? f t i.ty).any (·.any (Sem.laneIdx · idx)) do
      throw s!"inst {i.id}: a pointer to a lane known only at run time"
  let ptrVal (v : Val) : Except String TyId := do
    let some t := ptrOf v | throw s!"inst {i.id}: an access through a pointer outside the fragment: {operandWord f (match v with | .inst x => tyOfInst x | _ => none) v}"
    pure t
  let plainRes : Except String Unit :=
    unless f.ptrTy i.ty do throw s!"inst {i.id}: a payload pointer of a type outside the fragment"
  -- A slice operand: an instruction of a slice type.
  let sliceOf (v : Val) : Option TyId := match v with
    | .inst x => (tyOfInst x).filter (plainSliceTy f)
    | _ => none
  let sliceVal (v : Val) : Except String Unit := do
    unless (sliceOf v).isSome do throw s!"inst {i.id}: a slice outside the fragment"
  -- The kind of a field pointer without a rule.
  let fieldPtrWord (t : TyId) : String :=
    if !f.ptrTy i.ty then operandWord f (some i.ty) (.inst i.id)
    else match (Sem.pointee? f t).bind (f.types[·]?) with
      | some (.struct _ "packed" _) => "of a packed struct"
      | some (.union _ _ (some _) _) => "of a tagged union"
      | some (.union ..) => "of an `extern` or `packed` union"
      | some (.tuple _) => "of a tuple"
      | some (.ptr ..) => "of a slice"
      | _ => "of another type"
  -- A register local's cell holds any value of `scalar?`; memory only a `memTy`.
  let isReg : Val → Bool
    | .inst x => regs.contains x
    | _ => false
  -- A pointer to an optional or error union that memory holds in the fragment (`payloadFacts`).
  let payloadPtr (v : Val) : Except String Unit := do
    let some u := Sem.pointee? f (← ptrVal v) | throw s!"inst {i.id}: a payload behind no pointer"
    if isReg v || !Sem.hasDicts f then throw s!"inst {i.id}: a payload behind a pointer outside the fragment"
    match f.types[u]? with
    | some (.optional c) | some (.errorUnion _ c) =>
      unless storable f u && ((scalar? f c).isSome || f.types[c]? matches some .void) do
        throw s!"inst {i.id}: a payload behind a pointer to a type outside the fragment{memNote f u}"
    | _ => throw s!"inst {i.id}: a payload behind a pointer to a value without one"
  -- A cast between an array and a vector of its items (`Air2Lean/SemLaneCast.lean`).
  let laneCast (s t : TyId) : Bool := Sem.laneCastTys f s t && (scalar? f s).isSome && (scalar? f t).isSome
  -- A `?*T`, as an operand of a comparison.
  let optPtr (v : Val) : Bool := (v.constTy? <|> (match v with | .inst x => tyOfInst x | _ => none)).any (Sem.optPtrTy f)
  let cellTy (p : Val) (t : TyId) : Bool := memTy f t || (isReg p && (scalar? f t).isSome)
  -- The translator stores a constant with a NaN by its exact bits (`FCtx.nanConstBytes?`).
  let nanFree (v : Val) : Except String Unit :=
    unless (nanConstParts f.types f.layouts v).isEmpty do throw s!"inst {i.id}: a store of a constant with a NaN"
  -- An operand of a bulk memory operation: a slice or a pointer to items of the type `c` (`Sem.itemsTy?`).
  let itemsOf (v : Val) : Except String (TyId × TyId) := do
    let some t := (sliceOf v).or (ptrOf v) | throw s!"inst {i.id}: a bulk memory operation outside the fragment"
    let some c := Sem.itemsTy? f t | throw s!"inst {i.id}: a bulk memory operation outside the fragment"
    pure (t, c)
  let typeWord (t : TyId) : String := match f.types[t]? with
    | some (.enum ..) => "an open enum"
    | some (.optional _) => "an optional"
    | some (.struct ..) => "a packed struct"
    | some (.ptr ..) => "a pointer of another kind"
    | some (.float _) => "a float"
    | _ => "another type"
  let atomicPtr (u : Sem.AtomicUse) (p : Val) : Except String Unit := do
    let some c := Sem.pointee? f (← ptrVal p) | throw s!"inst {i.id}: an atomic op on no pointer"
    unless memValTy f c || atomicBits f c || atomicOpt f c do
      throw s!"inst {i.id}: an atomic op on a type outside the fragment: {typeWord c}"
    unless (Sem.atomicFor? f u c).isSome do
      throw s!"inst {i.id}: an atomic op that has no meaning in `Sem` (`Sem.atomicFor?`)"
  match i.op with
  | .arg _ | .line _ | .dbg .. | .unreach | .trap | .block _ => pure ()
  | .arith _ _ a b | .div _ a b | .minMax _ a b => do numRes; vals [a, b]
  | .bit _ a b => do intRes; vals [a, b]
  -- The vector operations that are not lane-wise.
  | .splat a => do
    vals [a]
    unless (Sem.vecTy? f i.ty).isSome do throw s!"inst {i.id}: a splat to a type outside the fragment"
  | .select p a b => do
    let some (n, _) := Sem.vecTy? f i.ty | throw s!"inst {i.id}: a selection outside the fragment"
    for v in [p, a, b] do let _ ← vecOf (some n) v
  | .reduce op a => do
    let c ← vecOf none a
    unless isIntTy f c || op matches .and | .or | .xor do
      throw s!"inst {i.id}: a reduction outside the fragment"
  | .shuffle a b mask => do
    unless (Sem.vecTy? f i.ty).isSome do throw s!"inst {i.id}: a shuffle outside the fragment"
    let _ ← vecOf none a
    if let some b := b then let _ ← vecOf none b
    unless mask.all (· matches .a _ | .b _) do
      throw s!"inst {i.id}: a shuffle with an undefined or a constant lane"
  | .divFloat a b => do floatRes; vals [a, b]
  | .mulAdd a b c => do floatRes; vals [a, b, c]
  | .neg a | .sqrt a | .floatRound _ a => do floatRes; vals [a]
  -- A transcendental function: both sides call `Zig.Float.libmCall` of the profile (`Sem.libmScalar`).
  | .libm _ a => do
    if (Sem.vecTy? f i.ty).isSome then throw s!"inst {i.id}: a transcendental function on vectors"
    floatRes
    vals [a]
  | .floatConv a => do
    floatRes
    vals [a]
    unless typed isFloat a do throw s!"inst {i.id}: a float operation on a type outside the fragment"
  | .floatFromInt a => do
    floatRes
    vals [a]
    unless typed (isIntTy f) a do throw s!"inst {i.id}: a conversion from a value that is no integer"
  | .intFromFloat _ a => do
    intRes
    vals [a]
    unless typed isFloat a do throw s!"inst {i.id}: a float operation on a type outside the fragment"
  | .shift op a b => do
    intRes
    vals [a, b]
    -- The semantics checks the count, and so does the emitted code, but where the width or Sema's check before the
    -- shift says that it is in range (`Sem.shlChk_log2`, `Sem.shlChk_const`, `Sem.shlChk_lt`).
    if (f.types[i.ty]? matches some (.int _ 0)) && op matches .shl | .shr then
      throw s!"inst {i.id}: a shift of an integer without bits"
    if shiftCheck? f i == some false then
      throw s!"inst {i.id}: a shift before the check of its count, illegal in the semantics and a panic in the generated code"
  | .countBits _ a | .permuteBits _ a | .abs a => do
    numRes
    vals [a]
    unless typed (isIntTy f) a || (i.op matches .abs _ && isFloat i.ty) do throw s!"inst {i.id}: a bit operation on a value that is no integer"
  | .withOverflow _ a b | .shlWithOverflow a b => do
    vals [a, b]
    unless (Sem.overflowTy? f i.ty).any (·.1.isNone) do
      throw s!"inst {i.id}: an overflow builtin on vectors"
  | .cmp op a b => do
    -- Two packed structs, `bool`s, errors or optionals of values by `==` and `!=` only, which is all that Zig has
    -- (`packedEqFacts`, `errEqFacts`, `optEqFacts`).
    let eq := op matches .eq | .ne
    unless (optPtr a && optPtr b) || ((eq || !(a matches .bool _)) &&
          typed (fun t => isIntTy f t || isEnumTy f t || isFloat t || (eq && (isPackedStruct f t || isPlainEq f t || plainOptEq f t))) a) ||
        ((ptrOf a).isSome && (ptrOf b).isSome) do
      throw s!"inst {i.id}: a comparison of values that are no integers, enums, floats, `bool`s, errors, pointers, packed structs or optionals of the fragment"
    vals [a, b]
  | .load p => do
    if let some t := placeOf p then return ← placeVal t i.ty
    let _ ← ptrVal p
    unless cellTy p i.ty do throw s!"inst {i.id}: a load of a type outside the fragment{memNote f i.ty}"
  -- The result, read from the return pointer: a register local, or memory.
  | .retLoad p => do
    let some t := Sem.retLoadTy? f (← ptrVal p) | throw s!"inst {i.id}: a result without bits, read through a pointer"
    unless cellTy p t do throw s!"inst {i.id}: a load of a type outside the fragment{memNote f t}"
  | .store p v => do
    if let some t := placeOf p then
      let some c := v.constTy? <|> (match v with | .inst x => tyOfInst x | .bool _ => Sem.pointee? f t | _ => none)
        | throw s!"inst {i.id}: a store of a value of unknown type"
      placeVal t c
      unless v matches .undef _ do
        if (Sem.place? f t matches some (.cell ..)) && constStored f v then return
        vals [v]
        -- The bits of a NaN are undefined on both sides (`Zig.writeLane`); a cell gets the constant's own.
        if Sem.place? f t matches some (.cell ..) then nanFree v
      return
    let _ ← ptrVal p
    let outside (t : TyId) := s!"inst {i.id}: a store of a type outside the fragment{storeNote f t}"
    match v with
    -- `undefined`: a register's cell then has no value (`localsReason` asks for one before any read).
    | .undef t => unless cellTy p t do throw (outside t)
    | v => do
      if !isReg p && constStored f v then return
      vals [v]
      unless typed (cellTy p) v do throw (outside ((v.constTy? <|> (match v with | .inst x => tyOfInst x | _ => none)).getD i.ty))
      unless isReg p do nanFree v
  | .fieldPtr b idx => do
    -- From or to a pointer to bits: the offset that the two types give (`bitPlaceFacts`).
    if let some t := (placeOf b).or (if f.placeTy i.ty then ptrOf b else none) then
      if !isReg b && (Sem.fieldPtrOffset? f t idx i.ty).isSome then return
    let t ← ptrVal b
    -- The field of a struct, or of a union or a packed struct in memory at a byte offset (`pointerFacts`).
    unless f.ptrTy i.ty && ((f.fieldOffset? t idx).isSome || (!isReg b && (Sem.fieldPtrOffset? f t idx i.ty).isSome)) do
      throw s!"inst {i.id}: a field pointer outside the fragment: {fieldPtrWord t}"
  -- The flag, the error code and the payload of an optional or error union behind a pointer
  -- (`Air2Lean/SemPayloadPtr.lean`).
  | .isNullPtr _ p => payloadPtr p
  | .optPayloadPtr _ p => do payloadPtr p; plainRes
  | .isErrPtr _ p | .errCodePtr p => payloadPtr p
  | .errPayloadPtr _ p | .tryPtr p _ => do payloadPtr p; plainRes
  | .sliceFieldPtr _ p => do
    let t ← ptrVal p
    unless (Sem.pointee? f t).any f.sliceTy do throw s!"inst {i.id}: a part of a slice through another pointer"
    plainRes
  -- The items of an array as the lanes of a vector.
  | .arrayToVector a => do
    vals [a]
    unless typed (laneCast · i.ty) a do throw s!"inst {i.id}: a vector of an array outside the fragment"
  -- The tag of a tagged union in memory, at its offset.
  | .setUnionTag p tag => do
    let u := (Sem.pointee? f (← ptrVal p)).getD 0
    -- Both sides do nothing (`untaggedTags`).
    if Sem.untaggedUnion f u && !isReg p then return
    let some tt := unionTag? f u | throw s!"inst {i.id}: a tag of a union without one"
    unless !isReg p && Sem.unionTy f u && (Sem.unionOffsets? f u).isSome && memTy f tt do
      throw s!"inst {i.id}: a tag of a union outside the fragment{memNote f u}"
    vals [tag]
    unless typed (· == tt) tag do throw s!"inst {i.id}: a tag of another type"
  | .fieldParentPtr p idx => do
    let _ ← ptrVal p
    plainRes
    unless (f.fieldOffset? i.ty idx).isSome && ((Sem.pointee? f i.ty).bind (Sem.parentCheck? f)).isSome do
      throw s!"inst {i.id}: a parent pointer to a type outside the fragment"
  | .runtimeNavPtr g => unless (Sem.navKey? f g i.ty).isSome do
      throw s!"inst {i.id}: the address of a global that has no instance per thread"
  | .bitcast _ a => do
    -- Zig 0.17.1's `&v[k]`.
    if f.laneTy i.ty then return ← laneVal a .void
    -- An `undefined` pointer: both sides read a word (`Sem.undefPtrProgram`).
    if Sem.readsUndefPtr f i then return
    -- `@bitCast` of a packed struct, from one or to one: through the bits (`Sem.packedBitCast`).
    let source := a.constTy? <|> (match a with | .inst x => tyOfInst x | _ => none)
    if let some s := source then
      if packedCast f s i.ty || reprCastOk f s i.ty || coerceOk f s i.ty then return ← vals [a]
      if packedStructTy f s || packedStructTy f i.ty then
        throw s!"inst {i.id}: a `@bitCast` between a packed struct and a type whose bits have no rule"
    -- A pointer `bitcast`, or `@bitCast` between integers of one width (`Sem.evalPure`).
    let width (t : TyId) : Option Nat := match f.types[t]? with | some (.int _ w) => some w | _ => none
    let enumWidth (t : TyId) : Option Nat := if isEnumTy f t then (Sem.enumTag? f t).map (·.2) else none
    let intCast := source.any fun t => (width t).isSome && width t == width i.ty
    -- `@intFromEnum`, and `@enumFromInt` at the tag's width.
    let enumCast := source.any fun t => match enumWidth t, enumWidth i.ty with
      | some w, none => width i.ty == some w
      | none, some w => width t == some w
      | _, _ => false
    -- `@bitCast` between a float and an integer of its width.
    let floatBits := source.any fun t => match Sem.floatTy? f t, Sem.floatTy? f i.ty with
      | some fmt, none => width i.ty == some fmt.width
      | none, some fmt => width t == some fmt.width
      | _, _ => false
    -- A cast of errors (`Sem.errCast`).
    let errCast := source.any fun t => (Sem.errCast? f t i.ty).isSome
    -- A slice or optional slice to one of a stricter alignment, which both sides check (`Sem.sliceCast`).
    let sliceAlign := source.any fun t => (Sem.sliceCast? f t i.ty).isSome && (scalar? f t).isSome && (scalar? f i.ty).isSome
    -- `@intFromBool` and its inverse, over one bit.
    let boolCast := source.any fun t =>
      (f.types[t]? == some .bool && width i.ty == some 1) || (width t == some 1 && f.types[i.ty]? == some .bool)
    -- `@intFromPtr`.
    let ptrAddr := source.any fun t => (f.ptrTy t || f.placeTy t) && (Sem.usizeOf? f i.ty).isSome
    -- A cast from a `?*T`, or of a pointer to one (`Sem.nullCast`).
    let ofOpt := source.any fun t => (Sem.plainOptPtr f t || (Sem.plainOptPtr f i.ty && f.ptrTy t)) &&
      (Sem.nullCast? f t i.ty).isSome
    -- Casts that the AIR semantics has of an instruction only. Of a constant Sema leaves none but the placeholder of a
    -- comptime-known local (`Sem.placeholder`).
    let ofInst := (a matches .inst _) && source.any fun t =>
      -- A cast between slices, and of a pointer, a slice or an optional of one to an optional pointer or slice.
      (((plainSliceTy f t && plainSliceTy f i.ty) || Sem.ptrOpt f i.ty) && Sem.optCastOk f i.ty t) ||
      -- `@ptrFromInt`, also to a `?*T`.
      ((Sem.usizeOf? f t).isSome && (f.ptrTy i.ty || (Sem.plainOptPtr f i.ty && (Sem.optAlignOf f i.ty).isSome))) ||
      -- An array to a vector of its items or back; Zig 0.17.1's goes through the logical bits (`Sem.packedCast?`).
      laneCast t i.ty
    if ofInst && source.any fun t => laneCast t i.ty && !itemCast f i.op t i.ty then
      throw s!"inst {i.id}: a `@bitCast` between an array and a vector through their logical bits"
    vals [a]
    unless intCast || floatBits || boolCast || errCast || sliceAlign || ptrAddr || enumCast || ofOpt || ofInst do
      let some t := (ptrOf a).or (placeOf a) | throw s!"inst {i.id}: a bitcast of {match source with | some s => castWord f s | none => operandWord f none a} to {castWord f i.ty}"
      unless f.ptrTy i.ty || (f.volatileTy i.ty && (Sem.castAlign? f (some t) i.ty).isSome) ||
          (f.nullPtr t && (Sem.nullCast? f t i.ty).isSome) do
        throw s!"inst {i.id}: a bitcast of {castWord f t} to {castWord f i.ty}"
  | .ptrAdd _ p n | .elemPtr p n => do
    if f.laneTy i.ty && i.op matches .elemPtr .. then return ← laneVal p n
    -- `slice_elem_ptr`: both sides check the index against the length (`Zig.checkIndex`).
    if (sliceOf p).isNone || i.op matches .ptrAdd .. then
      let _ ← ptrVal p
    vals [n]
    unless typed (isIntTy f) n && f.ptrTy i.ty do
      throw s!"inst {i.id}: pointer arithmetic outside the fragment"
  | .ptrElemVal p n => do
    let _ ← ptrVal p
    vals [n]
    unless typed (isIntTy f) n && memTy f i.ty do throw s!"inst {i.id}: an item load outside the fragment{memNote f i.ty}"
  | .sliceElemVal sl n => do
    let _ ← sliceVal sl
    vals [n]
    unless typed (isIntTy f) n && memTy f i.ty do throw s!"inst {i.id}: an item load outside the fragment{memNote f i.ty}"
  | .sliceLen sl => do
    let _ ← sliceVal sl
  | .slicePtr sl => do
    let _ ← sliceVal sl
    unless f.ptrTy i.ty do throw s!"inst {i.id}: a slice pointer outside the fragment"
  | .arrayToSlice p => do
    let t ← ptrVal p
    unless (Sem.countOf? f t).isSome && plainSliceTy f i.ty do
      throw s!"inst {i.id}: a slice of an array outside the fragment"
  -- The bounds that the translator checks here are those of Sema's own check (`boundsReason`).
  | .slice p n => do
    let _ ← ptrVal p
    vals [n]
    unless typed (fun t => (Sem.usizeOf? f t).isSome) n && plainSliceTy f i.ty do
      throw s!"inst {i.id}: a slicing outside the fragment"
  | .memset dst v => do
    let (t, c) ← itemsOf dst
    unless Sem.countedTy f t && Sem.hasDicts f && storable f c && (scalar? f c).isSome && !hasDeclaredErr f c do
      throw s!"inst {i.id}: a `@memset` of items of a type outside the fragment{storeNote f c}"
    -- The step decides that a constant is the encoding of its decoding only where the two compute.
    unless v matches .undef _ | .inst _ | .int .. | .float .. | .bool _ do
      throw s!"inst {i.id}: a `@memset` to a constant that is no number or `bool`"
    unless v matches .undef _ do
      vals [v]
      unless nanItem f v && f.dialect.ptrBytes == 8 do nanFree v
  | .memcpy _ dst src => do
    let (t, c) ← itemsOf dst
    let (u, _) ← itemsOf src
    unless (Sem.countedTy f t || Sem.countedTy f u) && (Sem.layoutOf f c).isSome do
      throw s!"inst {i.id}: a copy outside the fragment"
  -- An item of an array value: both sides check the index (`Zig.vindex`).
  | .arrayElemVal a n => do
    vals [a, n]
    -- A lane by an index of the run has its rule at 64-bit pointers only (`Cert.item_items`).
    unless typed (fun t => isArray f t || ((Sem.vecTy? f t).isSome && !narrowPtr f)) a &&
        typed (fun t => (Sem.usizeOf? f t).isSome) n do
      throw s!"inst {i.id}: an item of a value that is no array or vector of the fragment"
  -- Optionals, nullable pointers and error unions as values
  -- (`Sem.Value.optSome`, `errOk`, …).
  | .isNonNull a | .isNull a | .optPayload a => do
    vals [a]
    unless typed (fun t => Sem.optTy f t || f.nullPtr t) a do throw s!"inst {i.id}: an optional outside the fragment"
  | .wrapOptional a => do
    vals [a]
    unless Sem.optTy f i.ty do throw s!"inst {i.id}: an optional outside the fragment"
  | .isErr a | .isNonErr a | .errPayload a | .errCode a | .«try» a _ => do
    vals [a]
    unless typed (Sem.isErrorUnion f) a do throw s!"inst {i.id}: an error union outside the fragment"
  | .wrapErrPayload a | .wrapErr a => do
    vals [a]
    unless Sem.isErrorUnion f i.ty do throw s!"inst {i.id}: an error union outside the fragment"
  -- Structs as values (`Value.aggCons`): a field, and a struct of its fields.
  | .structFieldVal a _ => do
    vals [a]
    -- A struct, a tuple, a tagged union, or the pair of an overflow builtin (of vectors too).
    unless typed (fun t => isStruct f t || isTuple f t || isUnion f t || (Sem.overflowTy? f t).any (·.1.isNone)) a do
      throw s!"inst {i.id}: a field of a value that is no struct or tagged union of the fragment"
  | .unionTag a => do
    vals [a]
    unless typed (isUnion f) a do throw s!"inst {i.id}: the tag of a value that is no tagged union of the fragment"
  | .unionInit _ a => do
    vals [a]
    unless isUnion f i.ty do throw s!"inst {i.id}: a union outside the fragment"
  | .aggregateInit elems => do
    vals elems.toList
    -- The items of an array with a sentinel lack it: `Sem.initCount?` needs its value.
    unless isStruct f i.ty || isTuple f i.ty ||
        ((isArray f i.ty || (Sem.vecTy? f i.ty).isSome) && Sem.initCount? f i.ty == some elems.size) do captured i.ty
  -- Names (`Sem.tagNameOf`, `Sem.errorNameOf`), from the program's name blocks.
  | .isNamedEnum a =>
    unless typed (fun t => isEnumTy f t) a do throw s!"inst {i.id}: an enum outside the fragment"
  | .tagName a =>
    unless Sem.nameTy f i.ty && typed (fun t => isEnumTy f t && match f.types[t]? with
        | some (.enum n ..) => f.nameBlocks.tags.any (·.1 == n)
        | _ => false) a do
      throw s!"inst {i.id}: a tag name outside the fragment"
  | .errorName a =>
    unless Sem.nameTy f i.ty && !f.nameBlocks.errors.isEmpty &&
        typed (f.types[·]? matches some (.errorSet _)) a do
      throw s!"inst {i.id}: an error name outside the fragment"
  | .errorsLenLe a =>
    unless typed (fun t => (Sem.errInt? f t).isSome && f.errorTable.isSome) a do
      throw s!"inst {i.id}: an error code outside the fragment"
  -- `@returnAddress`: both sides read the next word of the oracle.
  | .retAddr => unless (Sem.usizeOf? f i.ty).isSome do throw s!"inst {i.id}: a return address outside the fragment"
  | .boolAnd a b | .boolOr a b => vals [a, b]
  | .not a => vals [a]
  | .intCast _ a => do
    unless isEnumTy f i.ty do intRes
    vals [a]
  | .trunc a => do intRes; vals [a]
  | .br _ v | .ret v => vals [v]
  | .call (.func n _ worker) args =>
    match Sem.boundFn? f n with
    -- One rule for every row (`Sem.Cert.osRun_pure`). `osConstReason` checks the constants among the flags.
    | some (.os fn) =>
      unless Sem.osRule fn do
        throw s!"inst {i.id}: calls `{n}`: the CPU mask in a sequential function, whose certificate gets no OS environment (not staged)"
      for (v, k) in args.toList.zipIdx do
        if (osFlags fn).contains k then
          unless typed (fun t => packedTy f t && (Sem.packable? f t).any (·.bits == 32)) v do
            throw s!"inst {i.id}: calls `{n}` with flags of a type outside the fragment"
        else vals [v]
    | some (.thread fn) => do
      -- The configuration of `Thread.spawn` is not read (`Sem.evalBound`).
      for (v, k) in (args.toList.zipIdx).drop (if fn == .spawn then 1 else 0) do
        match v with
        | .agg t _ => do
          unless fn.spawnArgs? == some k do throw s!"inst {i.id}: an operand outside the fragment"
          captured t
          unless (constTuple? f v).isSome do throw s!"inst {i.id}: a captured constant outside the fragment"
        | v => vals [v]
    | none => if worker.isSome then throw s!"inst {i.id}: a call with a function argument" else vals args.toList
  -- `indirectReason` checks the pointer's type.
  | .call callee args => vals (callee :: args.toList)
  | .condBr c _ _ => vals [c]
  | .switchBr v cs _ | .loopSwitchBr v cs _ => do
    if (i.op matches .switchBr ..) && !(v matches .inst _) then throw s!"inst {i.id}: a switch on a constant"
    selector v
    for c in cs do
      vals (c.items.toList ++ c.ranges.toList.flatMap fun (a, b) => [a, b])
      if c.items.isEmpty && c.ranges.isEmpty then throw s!"inst {i.id}: an empty switch case"
  | .switchDispatch _ v => selector v
  -- The atomic ops (`Sem.evalAtomic`), in a concurrent function only (`Sem.BodyMonad`).
  | .atomicLoad p _ => atomicPtr .load p
  | .atomicStore p v _ => do atomicPtr .store p; vals [v]
  | .atomicRmw op _ p v => do atomicPtr (.rmw op) p; vals [v]
  | .cmpxchg _ p a b _ _ => do atomicPtr .cmpxchg p; vals [a, b]
  | .loop _ | .«repeat» _ | .alloc => pure ()  -- checked with the function's shape (`localsReason`)
  | .asm _ _ _ outs ins => vals ((outs ++ ins).toList.filterMap (·.ref))  -- and by `AsmCert.reason`
  | op => throw s!"inst {i.id}: an instruction outside the fragment: `{opWord op}`"

/-- The registers (`Sem.regAlloc`) of `f`, by id. -/
def registers (f : Func) : Array InstId :=
  ((allInsts f.body).filterMap fun i => if (i.op matches .alloc) && Sem.regAlloc f i.id i.ty then some i.id else none)
    |>.qsort (· < ·)

/-- The read-only copies (`Sem.copyAlloc`) of `f`, by id. The semantics binds such an `alloc` to the value of its one
`store`, and the generated code keeps that value in a `Locals` field. Without a loop, a certificate runs both and
reads the same value on both sides. -/
def readOnlyCopies (f : Func) : Array InstId :=
  (allInsts f.body).filterMap fun i =>
    if (i.op matches .alloc) && !Sem.regAlloc f i.id i.ty && Sem.copyAlloc f i.id i.ty then some i.id else none

/-- The locals of `f` that have the value itself, not its bytes. -/
def valueLocals (f : Func) : Array InstId := registers f ++ readOnlyCopies f

/-- Is it a loop, plain or of a labelled switch? -/
def isLoop (op : Op) : Bool := op matches .loop _ | .loopSwitchBr ..

def hasLoop (f : Func) : Bool := (allInsts f.body).any (isLoop ·.op)

/-- The type of each instruction of `f`. -/
def instTys (f : Func) : Std.HashMap InstId TyId := (allInsts f.body).foldl (fun m i => m.insert i.id i.ty) {}

/-- The type of a value: an instruction's (`instTys`) or the constant's own. -/
def valTy? (tys : Std.HashMap InstId TyId) : Val → Option TyId
  | .inst k => tys[k]?
  | v => v.constTy?

/-- The labelled switches of `f` with the types of their selectors, by id. -/
def selectorTys (f : Func) : Array (InstId × TyId) :=
  let tys := instTys f
  ((allInsts f.body).filterMap fun i => match i.op with
    | .loopSwitchBr v .. => (valTy? tys v).map (i.id, ·)
    | _ => none).qsort (·.1 < ·.1)

/-- The cells that a run of `f` writes in its frame, by id: the registers and the selectors of the labelled switches. -/
def frameCells (f : Func) : Array InstId :=
  let switches := selectorTys f
  if switches.isEmpty then registers f else (registers f ++ switches.map (·.1)).qsort (· < ·)

/-- The cells that a certificate of `f` starts from the defaults of their fields (`startSelectors`), with the types of
their contents, by id: the selectors, and the registers whose `alloc` does not run before the first loop. -/
def startCells (f : Func) : Array (InstId × TyId) :=
  if !hasLoop f then #[] else
  let tys := instTys f
  let before := f.body.takeWhile fun i => !(allInsts #[i]).any (isLoop ·.op)
  let late := (registers f).filter fun a => !before.any (·.id == a)
  (selectorTys f ++ late.filterMap fun a => (tys[a]?.bind (Sem.pointee? f)).map (a, ·)).qsort (·.1 < ·.1)

/-- The functions that `f` calls by name (`calleesIn`: through pointers too). The task of an `Io.Group.async` or an
`Io.async` is one: the caller can run it itself. -/
def callsIn (f : Func) : Array String :=
  (allInsts f.body).flatMap fun i => match i.op with
    | .call (.func n _ worker) _ =>
      #[n] ++ if Sem.boundFn? f n matches some (.thread .groupAsync) | some (.thread .futureAsync) then worker.toArray else #[]
    | _ => #[]

/-- The functions that `f` starts as threads or as tasks of an `Io.Group` or an `Io.async`, each with the row of its call. -/
def tasksIn (f : Func) : Array (String × ThreadFn) :=
  (allInsts f.body).filterMap fun i => match i.op with
    | .call (.func n _ (some worker)) _ => (threadFn? n f.ioModel).map (worker, ·)
    | _ => none

def spawnsIn (f : Func) : Array String := (tasksIn f).map (·.1)

/-- The functions that `f` calls by name for a value that holds a tagged union. -/
def unionCalls (f : Func) : Array String :=
  ((allInsts f.body).filterMap fun i => match i.op with
    | .call (.func n ..) _ => if hasUnion f i.ty then some n else none
    | _ => none).toList.eraseDups.toArray

/-- Does a chain of `unionCalls` lead from one of `names` back to `target`? -/
partial def unionCallsReach (funcs : Array Func) (target : String) (names : List String) (seen : List String := []) : Bool :=
  match names with
  | [] => false
  | n :: rest => n == target || if seen.contains n then unionCallsReach funcs target rest seen else
      let next := ((funcs.find? (·.name == n)).map fun g => (unionCalls g).toList).getD []
      unionCallsReach funcs target (next ++ rest) (n :: seen)

/-- The functions that `f` can call: by name, and through its function pointers (`indirectTargets`). -/
def calleesIn (program : Program) (f : Func) : Array String := callsIn f ++ indirectTargets program f

/-- The functions of the program that `f` runs or spawns: a certificate of `f` needs theirs. -/
def usesIn (program : Program) (f : Func) : Array String := calleesIn program f ++ spawnsIn f

/-- The item types of `f`'s `@memset`s. -/
def memsetTys (f : Func) : Array TyId :=
  let insts := allInsts f.body
  insts.filterMap fun i => match i.op with
    | .memset (.inst x) _ => (insts.find? (·.id == x)).bind fun j => Sem.itemsTy? f j.ty
    | _ => none

/-- The type ids of the values of `f`: its parameters (the items of a slice parameter, which a view
holds), its result, its instructions, its aggregate, payload and `undefined` constants (a packed struct can be one that
is written as its backing integer) and the items of its `@memset`s. -/
def valueTypes (f : Func) : Array TyId :=
  f.params ++ f.params.filterMap (fun p => if f.plainSlice p then Sem.pointee? f p else none) ++ #[f.ret] ++
    ((allInsts f.body).flatMap fun i => #[i.ty] ++ (i.op.effects.values ++ i.op.effects.places).filterMap fun
      | .agg t _ | .unionVal t .. | .undef t | .optSome t _ | .errUnionOk t _ => some t
      | .int t _ => if isPackedStruct f t then some t else none
      | _ => none) ++ memsetTys f

/-- The optional and error union types behind the pointers of `f`'s payload operations (`Air2Lean/SemPayloadPtr.lean`),
each with the name of the operation's fact. -/
def payloadPtrs (f : Func) : Array (String × TyId) :=
  let tys := instTys f
  let pointee (p : Val) := (valTy? tys p).bind (Sem.pointee? f)
  (allInsts f.body).filterMap fun i => match i.op with
    | .isNullPtr _ p => (pointee p).map ("isSomeAt", ·)
    | .optPayloadPtr true p => (pointee p).map ("setSomeAt", ·)
    | .isErrPtr _ p => (pointee p).map ("isErrAt", ·)
    | .errCodePtr p => (pointee p).map ("errCodeAt", ·)
    | .errPayloadPtr set p => (pointee p).map (if set then "setOkAt" else "payloadAt", ·)
    | .tryPtr p _ => (pointee p).map ("tryAt", ·)
    | _ => none

/-- The payload of the optional or error union type `t`. -/
def payloadOf? (f : Func) (t : TyId) : Option TyId := match f.types[t]? with
  | some (.optional p) | some (.errorUnion _ p) => some p
  | _ => none

/-- The types of the payloads behind `f`'s pointers (`payloadPtrs`). -/
def payloadTys (f : Func) : Array TyId := (payloadPtrs f).filterMap fun (_, u) => payloadOf? f u

/-- The struct and tagged union types of `f`'s values, and of the payloads behind its pointers (`payloadTys`). -/
def structTys (f : Func) : Array TyId := structsIn f (valueTypes f ++ payloadTys f)

/-- The array types among the values of the types `ts` of `f`, through every other type: a type after those
of its items. -/
partial def arraysIn (f : Func) (ts : Array TyId) : Array TyId := Id.run do
  let mut out : Array TyId := #[]
  for t in ts do
    let inner : Array TyId := match f.types[t]? with
      | some (.array _ c _) => arraysIn f #[c] ++ if (scalar? f t).isSome then #[t] else #[]
      | some (.struct _ _ fields) | some (.union _ _ _ fields) => arraysIn f (fields.map fun (_, c) => c)
      | some (.optional c) | some (.errorUnion _ c) => arraysIn f #[c]
      | some (.tuple fields) => arraysIn f fields
      | _ => #[]
    for c in inner do unless out.contains c do out := out.push c
  return out

/-- The array types of `f`'s values. -/
def arrayTys (f : Func) : Array TyId := arraysIn f (valueTypes f)

/-- The addresses of register locals of `f` and of their parts (`Sem.cellPtr`), by id. -/
def cellPtrs (f : Func) : Array InstId :=
  let insts := allInsts f.body
  let byId : Std.HashMap InstId Inst := insts.foldl (fun m i => m.insert i.id i) {}
  insts.filterMap fun i => if Sem.cellPtr f (byId[·]?) (insts.size + 1) i.id then some i.id else none

/-- A pointer operand of `f` that is not a register local's. -/
def inMemory (f : Func) : Val → Bool :=
  let cells := cellPtrs f
  fun | .inst x => !cells.contains x | _ => true

/-- The pointer types that name a place (`Func.placeTy`) which `f` loads and stores through. -/
def placeTys (f : Func) : Array TyId :=
  let tys := instTys f
  ((allInsts f.body).filterMap fun i => match i.op with
    | .load p | .store p _ => (valTy? tys p).filter f.placeTy
    | _ => none).toList.eraseDups.toArray

/-- Is `p` a pointer to bits (`Sem.Place.bits`)? The dictionary in memory of the pointee's type is not theirs. -/
def toBits (f : Func) (tys : Std.HashMap InstId TyId) (p : Val) : Bool :=
  ((valTy? tys p).bind (Sem.place? f)).any (· matches .bits ..)

/-- The types whose values `f` loads from bits or stores to them. -/
def bitsTys (f : Func) : Array TyId :=
  ((placeTys f).filter fun t => Sem.place? f t matches some (.bits ..)).filterMap (Sem.pointee? f)
    |>.toList.eraseDups.toArray

/-- The types with a dictionary of their own (`memDict`) that `f` loads from memory, the items of its slices
included. -/
def readTys (f : Func) : Array TyId :=
  let tys := instTys f
  let mem := inMemory f
  let inMem (p : Val) : Bool := mem p && !toBits f tys p
  let retTy : Val → Option TyId
    | .inst x => (tys[x]?).bind (Sem.retLoadTy? f)
    | _ => none
  let read := ((allInsts f.body).filterMap fun i => match i.op with
    | .load p => if inMem p then some i.ty else none
    | .retLoad p => if inMem p then retTy p else none
    -- The test of an optional pointer reads it (`Sem.optIsSomeAt`).
    | .isNullPtr _ p => ((valTy? tys p).bind (Sem.pointee? f)).filter (Sem.ptrOpt f)
    | .ptrElemVal .. | .sliceElemVal .. => some i.ty
    | _ => none) ++ f.params.filterMap fun p => if f.plainSlice p then Sem.pointee? f p else none
  read.filter (memDict f)

/-- The unions behind the pointers of `f`'s `set_union_tag`s. -/
def tagUnions (f : Func) : Array TyId :=
  let tys := instTys f
  (allInsts f.body).filterMap fun i => match i.op with
    | .setUnionTag p _ => (valTy? tys p).bind (Sem.pointee? f)
    | _ => none

/-- The `extern` and `packed` unions whose tag an old AIR of `f` sets: they have none. -/
def untaggedTags (f : Func) : Array TyId := ((tagUnions f).filter (Sem.untaggedUnion f)).toList.eraseDups.toArray

/-- The types with a dictionary of their own (`memDict`) that `f` stores to memory. -/
def writtenTys (f : Func) : Array TyId :=
  let tys := instTys f
  let mem := inMemory f
  let inMem (p : Val) : Bool := mem p && !toBits f tys p
  let written := (allInsts f.body).filterMap fun i => match i.op with
    | .store p v => if inMem p && !constStored f v then valTy? tys v else none
    | _ => none
  (written ++ (tagUnions f).filterMap (unionTag? f)).filter (memDict f)

/-- The optional, error union and tuple types of `f`'s parameters and register locals, and those that it
reads or writes. Those of its other values need no law of `SemStruct`: a step computes on them. -/
def wrappedTys (f : Func) : Array TyId :=
  (f.params ++ (registers f).filterMap (fun a =>
      ((allInsts f.body).find? (·.id == a)).bind fun i => Sem.pointee? f i.ty) ++ readTys f ++ writtenTys f).filter
    (f.types[·]? matches some (.optional _) | some (.errorUnion ..) | some (.tuple _)) |>.toList.eraseDups.toArray

/-- The types of `f`'s values that are aggregates, optionals or error unions with a law, and of its parameters that
are carried as bytes. -/
def lawTys (f : Func) : Array TyId := structTys f ++ arrayTys f ++ wrappedTys f ++ f.params.filter (isCarried f)

/-- The types that a certificate states facts of (`structFacts`): those with a law, those that `f` loads and
stores through a dictionary, and the items of its `@memset`s. -/
def factTys (f : Func) : Array TyId :=
  (lawTys f ++ readTys f ++ writtenTys f ++ memsetTys f).toList.eraseDups.toArray

/-- Has `f` a value with rules in `SemStruct`: one of `factTys`, or the pair of an overflow builtin? -/
def hasAggregates (f : Func) : Bool :=
  !(factTys f).isEmpty || (valueTypes f).any fun t => (Sem.overflowTy? f t).isSome

/-- Has `f` a value, a type with facts (`factTys`), a payload behind a pointer or an instruction with rules in
`SemArray`: an array, a `@memset`, `@memcpy` or `@memmove`, or a slicing? -/
def hasArrays (f : Func) : Bool :=
  !(arraysIn f (factTys f ++ payloadTys f)).isEmpty ||
    (allInsts f.body).any (·.op matches .memset .. | .memcpy .. | .slice ..)

/-- The formats of the floats and of the float lanes among `f`'s values: of its parameters, its result, its
instructions and its constants. -/
def floatFmts (f : Func) : Array Zig.FloatFmt :=
  let consts := (allInsts f.body).flatMap fun i => (i.op.effects.values ++ i.op.effects.places).filterMap fun
    | .float t _ => some t
    | _ => none
  (valueTypes f ++ consts).foldl (init := #[]) fun out t => match Sem.floatTy? f (((Sem.vecTy? f t).map (·.2)).getD t) with
    | some fmt => if out.contains fmt then out else out.push fmt
    | none => out

/-- Is `i` a store to memory of a constant by its bytes, or a `@memset` to a NaN (`Air2Lean/CertConstStore.lean`)? -/
def storesConst (f : Func) (i : Inst) : Bool := match i.op with
  | .memset _ v => nanItem f v
  | .store p v => constStored f v && inMemory f p && !toBits f (instTys f) p
  | _ => false

/-- The enum types that `f` converts integers to (`Sem.enumCast`). -/
def enumCasts (f : Func) : Array TyId :=
  ((allInsts f.body).filterMap fun i => match i.op with
    | .intCast .. | .bitcast .. => if isEnumTy f i.ty then some i.ty else none
    | _ => none).toList.eraseDups.toArray

/-- Has `f` a value with rules in `SemTuple`: a tuple, or a value with one in it? The pair of an overflow builtin is one
only where another instruction or a loop holds it. -/
def hasTuples (f : Func) : Bool :=
  let insts := (allInsts f.body).filter fun i => hasLoop f || !(i.op matches .withOverflow .. | .shlWithOverflow ..)
  let consts := (allInsts f.body).flatMap fun i => (i.op.effects.values ++ i.op.effects.places).filterMap (·.constTy?)
  (factTys f ++ f.params ++ #[f.ret] ++ insts.map (·.ty) ++ consts).any (hasKind f (· matches .tuple _))

/-- Has `f` a vector with rules in `SemVecLane`: one of floats, one whose lane is read by an index of the run, or one
given lane by lane (made of its lanes or of an array, or `@shuffle`)? -/
def hasVecLanes (f : Func) : Bool :=
  let vecs := vecTys f
  (vecs ++ factTys f).any (hasKind f fun | .vector _ c => (Sem.floatTy? f c).isSome | _ => false) || !vecs.isEmpty && (allInsts f.body).any fun i =>
    i.op matches .arrayElemVal .. | .shuffle .. ||
      (i.op matches .aggregateInit _ | .arrayToVector _ | .bitcast .. && (Sem.vecTy? f i.ty).isSome)

/-- The hypotheses that the value `w` is the aggregate of `n` lanes of the kind `sc`, and the lanes as a `Vector`
(`Cert.item_items`). -/
def laneItems (sc : Scalar) (n : Nat) : String × String :=
  let xs := s!"((w.items?.getD []).map {sc.decF}).toArray"
  (s!"(w : Value) (hc : w.hasCount {n} = true) (h : Cert.EncodesItems {sc.encF} {sc.decF} w) (hn : {xs}.size = {n})",
    s!"(⟨{xs}, hn⟩ : Vector ({sc.lean}) {n})")

/-- The reads of a part of a value that is carried as bytes (`partOperand?`), each with the value's type. A read that
gives a constant has its own fact (`madeFacts`). -/
def partReads (f : Func) : Array (Inst × TyId) :=
  let tys := instTys f
  let made := madeConsts f
  (allInsts f.body).filterMap fun i => match partOperand? i.op with
    | some (.inst a) => if made.any (·.1.id == i.id) then none else (tys[a]?.filter (isCarried f)).map (i, ·)
    | _ => none

/-- The two types of each coercion in memory of `f` (`coerceOk`). -/
def coercions (f : Func) : Array (TyId × TyId) :=
  let tys := instTys f
  ((allInsts f.body).filterMap fun i => match i.op with
    | .bitcast _ a => ((valTy? tys a).filter (coerceOk f · i.ty)).map (·, i.ty)
    | _ => none).toList.eraseDups.toArray

/-- The two types of each `@bitCast` of `f` through the bits (`packedCast`). -/
def packedCasts (f : Func) : Array (TyId × TyId) :=
  let tys := instTys f
  ((allInsts f.body).filterMap fun i => match i.op with
    | .bitcast _ a => ((valTy? tys a).filter (packedCast f · i.ty)).map (·, i.ty)
    | _ => none).toList.eraseDups.toArray

/-- The two types of each `@bitCast` of `f` through the bytes in memory (`reprCastOk`). -/
def reprCasts (f : Func) : Array (TyId × TyId) :=
  let tys := instTys f
  ((allInsts f.body).filterMap fun i => match i.op with
    | .bitcast _ a => ((valTy? tys a).filter (reprCastOk f · i.ty)).map (·, i.ty)
    | _ => none).toList.eraseDups.toArray

/-- The types whose dictionaries `f` uses (`dictTys`): in memory, and for the parts that it decodes from a value
carried as bytes. -/
def storedTys (f : Func) : Array TyId :=
  (readTys f ++ writtenTys f ++ memsetTys f).flatMap (dictTys f) ++
    ((partReads f).filterMap fun (i, _) => if givesPart i.op && !isCarried f i.ty then some i.ty else none) ++
    (reprCasts f).flatMap fun (s, t) => #[s, t]

/-- Has `f` a type in memory with a rule of `SemStored`? -/
def hasStored (f : Func) : Bool :=
  (storedTys f).any (hasKind f (· matches .errorSet _ | .errorUnion .. | .vector .. | .union ..))

/-- Has `f` a model handle with rules in `SemHandle`: as a parameter, in memory or in another value? -/
def hasHandles (f : Func) : Bool :=
  (factTys f ++ f.params ++ storedTys f).any (hasKind f isHandle)

/-- Has `f` a tuple in memory (`Air2Lean/SemTupleStored.lean`)? -/
def hasStoredTuples (f : Func) : Bool := (storedTys f).any (hasKind f (· matches .tuple _))

/-- Has `f` a value that is carried as bytes: a parameter, its result or an instruction? -/
def hasCarried (f : Func) : Bool := (f.params ++ #[f.ret] ++ (allInsts f.body).map (·.ty)).any (isCarried f)

/-- What `f`'s tag writes, pointers to fields of a union or a packed struct, parent pointers and pointers to
`threadlocal` globals read from its types and globals: per fact its name, its left side and its value. -/
def pointerFacts (f : Func) : Array (String × String × String) :=
  let tys := instTys f
  (tagUnions f).flatMap (fun u => match Sem.unionOffsets? f u with
    | some (t, p) => #[(s!"tagOffset{u}", s!"Sem.unionOffsets? · {u}", s!"some ({t}, {p})"),
        (s!"tagged{u}", s!"Sem.unionTy · {u}", "true")]
    | none => #[]) ++
  (allInsts f.body).flatMap fun i => match i.op with
    -- Also as `fieldPtrOffset?` opens: `simp` can open it before it knows the base's type. A pointer to bits has its
    -- facts in `placeFacts`.
    | .fieldPtr b idx => match (valTy? tys b).filter (fun t => (f.fieldOffset? t idx).isNone && !(f.placeTy t || f.placeTy i.ty)) with
      | some t => match Sem.fieldPtrOffset? f t idx i.ty with
        | some off => #[(s!"field{t}_{idx}_{i.ty}", s!"Sem.fieldPtrOffset? · {t} {idx} {i.ty}", s!"some {off}"),
            (s!"fieldAt{t}_{idx}_{i.ty}",
              s!"(Sem.unionFieldOffset? · {t} {idx} {i.ty}).or (Sem.packedFieldOffset? · {t} {idx} {i.ty})", s!"some {off}")]
        | none => #[]
      | none => #[]
    | .fieldParentPtr .. => match Sem.pointee? f i.ty with
      | some c => match Sem.parentCheck? f c with
        | some none => #[(s!"parent{c}", s!"Sem.parentCheck? · {c}", "some none")]
        | some (some (n, a)) => #[(s!"parent{c}", s!"Sem.parentCheck? · {c}", s!"some (some ({n}, {a}))")]
        | none => #[]
      | none => #[]
    -- The cast that reads the word of an `undefined` pointer (`Sem.undefCast`).
    | .bitcast _ (.undef t) =>
      if Sem.readsUndefPtr f i then #[(s!"undefPtr{t}", s!"(·).admitsUndefPtr {t}", "true")] else #[]
    | .runtimeNavPtr g => match Sem.navKey? f g i.ty with
      | some k => #[(s!"nav{g}_{i.ty}", s!"Sem.navKey? · {g} {i.ty}", s!"some {k}")]
      | none => #[]
    | _ => #[]

/-- The types of the array or vector and of the result of `f`'s casts between them (`Sem.laneCast`). -/
def laneCasts (f : Func) : List (TyId × TyId) :=
  let tys := instTys f
  (allInsts f.body).toList.filterMap (fun i => match i.op with
    | .arrayToVector a | .bitcast _ a =>
      ((a.constTy? <|> valTy? tys a).filter fun s => Sem.laneCastTys f s i.ty && itemCast f i.op s i.ty).map (·, i.ty)
    | _ => none) |>.eraseDups

/-- Has `f` an access through a pointer whose type names its place, or an instruction that makes one? -/
def hasPlaces (f : Func) : Bool :=
  let tys := instTys f
  !(placeTys f).isEmpty || (allInsts f.body).any fun i => match i.op with
    | .fieldPtr b _ => f.placeTy i.ty || (valTy? tys b).any f.placeTy
    | .elemPtr .. | .bitcast .. => f.placeTy i.ty
    | _ => false

/-- Does `f` stay folded in its proofs? They then rewrite by facts about it (`openFacts`): the laws of its
structs, unions, arrays and vectors, the test of its slice parameters at 32-bit pointers, the places that its pointers
name, the parts of values behind them, the conversions to its enums, what its
floats' operations and a capped target's integers read from its dialect, the functions behind its pointers
(`indirectFacts`), their alignment (`fnAlignFacts`), the conversions of its calls (`abiFacts`), the target and the flags of its calls of OS rows (`osFacts`), and the classes of its `alloc`s (`localFacts`), which `simp` would not find once the
function is open. -/
def folded (f : Func) : Bool := !(factTys f).isEmpty || !(partReads f).isEmpty || !(madeConsts f).isEmpty || !(enumCasts f).isEmpty || hasPlaces f || !(payloadPtrs f).isEmpty ||
  !(pointerFacts f).isEmpty || !(laneCasts f).isEmpty || !(coercions f).isEmpty ||
  !(floatFmts f).isEmpty || !(vecTys f).isEmpty || f.params.any (slice32 f) || f.dialect.intAlignCap.isSome || callsIndirect f || castsFnPtr f || !f.abiCalls.isEmpty ||
  !(osCalls f).isEmpty || (allInsts f.body).any (·.op matches .alloc) || AsmCert.hasBlocks f || (allInsts f.body).any (storesConst f)

/-- The type `t` below its optionals and error unions. -/
partial def payloadTy (f : Func) (t : TyId) : TyId := match f.types[t]? with
  | some (.optional p) | some (.errorUnion _ p) => payloadTy f p
  | _ => t

/-- The types of the fields or items of the struct, tagged union or array type `t`, below optionals and error
unions; the tag's type of a union is one. -/
def fieldTys (f : Func) (t : TyId) : Array TyId :=
  match f.types[t]? with
  | some (.struct _ _ fields) => fields.map fun (_, c) => payloadTy f c
  | some (.union _ _ tag fields) => tag.toArray ++ fields.map fun (_, c) => payloadTy f c
  | some (.array _ c _) => #[payloadTy f c]
  | _ => #[]

/-- The types in `t` that hold no others: those of the fields of its tuples and structs, and of its items and payloads. -/
partial def tupleParts (f : Func) (t : TyId) : Array TyId :=
  match f.types[t]? with
  | some (.tuple fields) => fields.flatMap (tupleParts f)
  | some (.optional c) | some (.errorUnion _ c) | some (.array _ c _) => tupleParts f c
  | some (.struct _ _ fields) | some (.union _ _ _ fields) => fields.flatMap fun (_, c) => tupleParts f c
  | _ => #[t]

/-- The types that `f`'s atomic operations access. -/
def atomicTys (f : Func) : Array TyId :=
  let tys := instTys f
  (allInsts f.body).filterMap fun i => match i.op with
    | .atomicLoad p _ | .atomicStore p .. | .atomicRmw _ _ p _ | .cmpxchg _ p .. => (valTy? tys p).bind (Sem.pointee? f)
    | _ => none

/-- The enums of the fragment's functions, by Zig name: each with a function that has it and its type
there. -/
def enumsOf (frag : Array Func) : Array (String × Func × TyId) := Id.run do
  let mut out := #[]
  for f in frag do
    let ts := f.params ++ #[f.ret] ++ (allInsts f.body).map (·.ty) ++ (selectorTys f).map (·.2) ++ storedTys f ++
      bitsTys f ++ atomicTys f ++ (allInsts f.body).flatMap (·.op.effects.values.filterMap (·.constTy?)) ++ payloadTys f
    let ts := ts.flatMap fun t => if hasKind f (· matches .tuple _) t then #[t] ++ tupleParts f t else #[t]
    for t in ts.map (payloadTy f) ++ (structTys f ++ arrayTys f).flatMap (fieldTys f) do
      if let some (.enum n ..) := f.types[t]? then
        if isEnumTy f t && !out.any (·.1 == n) then out := out.push (n, f, t)
  return out

/-- A proof of a conjunction of `parts`, and the projection to its part `j` of `n`. -/
def conjIntro : List String → String
  | [p] => p
  | ps => "⟨" ++ ", ".intercalate ps ++ "⟩"

def conjPart (n j : Nat) : String :=
  String.join (List.replicate j ".2") ++ if j + 1 < n then ".1" else ""

/-- The definitions and lemmas of the enum type `t` of `f`, the generated type `E`: its tag, the
value of a tag, and (in the certificates' simp set) the tags of its names, its `==` as that of the tags, and
the agreement of its `isNamed` and `tagName` with the interpreter's (`Air2Lean/SemNames.lean`). `passed`: a function
has a parameter that holds one, so a call may pass a constant without a name. -/
def enumDecls (f : Func) (t : TyId) (ns : String) (structNames : Array (String × String)) (passed : Bool) :
    Except String (Array String) := do
  let some ty := f.types[t]? | throw "enumDecls of an unknown type"
  let .enum n tagTy exhaustive fields := ty | throw "enumDecls of a type that is no enum"
  let some (.int s w) := f.types[tagTy]? | throw s!"the enum {n} without a tag type"
  let e := enumName n
  let some (_, lean) := structNames.find? (·.1 == n) | throw s!"the enum {n} without a generated type"
  let E := s!"{ns}.{lean}"
  let hn := helperLookup ty (structNames.map (·.2))
  let fm := memberLookup ty (structNames.map (·.2))
  let fieldsL := list (fun (a, b) => s!"({str a}, {int b})") fields
  let fact (exh open_ : String) := if exhaustive then exh else open_
  -- `Sem.litBV` has a negative tag as a negation.
  let negative := fields.toList.filterMap fun (_, k) =>
    if k < 0 then some s!"(-{(-k).toNat}#{w} : BitVec {w}) = {(Sem.litBV w k).toNat}#{w}" else none
  let mut out := #[
    s!"/-- The enum `{n}`: its tag, and the value with a tag. -/",
    s!"abbrev {e} : Type := {E}",
    s!"def {e}.bits (v : {e}) : BitVec {w} := {E}.{hn "toBits"} v",
    s!"def {e}.ofBits (x : BitVec {w}) : {e} := " ++
      fact s!"({E}.{hn "ofInt?"} (Zig.val {bool s} x)).getD default" "⟨x⟩",
    s!"theorem {e}.ofBits_bits (v : {e}) : {e}.ofBits ({e}.bits v) = v := by {fact "cases v <;> rfl" "rfl"}",
    -- For every id `tag` of the tag type: each function has its own type table.
    s!"theorem {e}.inv \{tag : TyId} \{v : Value}",
    s!"    (h : (valOk {printTy (.int s w)} v && valOk (.enum {str n} tag {bool exhaustive} #{fieldsL}) v) = true) :",
    s!"    v = .int {bool s} {w} ({e}.bits ({e}.ofBits (v.toBV {w}))) := " ++
      fact "valOk_enum _ _ (by decide) h" "valOk_openEnum _ _ (fun _ => rfl) h",
    s!"theorem {e}.named (v : {e}) :",
    s!"    Value.named #{fieldsL} (.int {bool s} {w} ({e}.bits v)) = {E}.{hn "isNamed"} v := " ++
      fact "by rw [named_int]; cases v <;> rfl" s!"named_tree {E}.{hn "tags"} (by decide +kernel) (by decide +kernel) _",
    -- The generated code compares two values of the enum, the semantics their tags.
    s!"theorem {e}.beq (a b : {e}) : (a == b) = ({e}.bits a == {e}.bits b) := beq_bits {e}.ofBits_bits a b",
    s!"theorem {e}.bne (a b : {e}) : (a != b) = ({e}.bits a != {e}.bits b) := congrArg not ({e}.beq a b)",
    s!"theorem {e}.toBits (v : {e}) : {E}.{hn "toBits"} v = {e}.bits v := rfl"] ++
    -- Decoding a tag gives its value: `Value.arrOf` decodes each item of an array. A constant without a name is
    -- written as `BitVec.ofInt`.
    (if exhaustive then #[] else #[s!"theorem {e}.bits_ofBits (x : BitVec {w}) : {e}.bits ({e}.ofBits x) = x := rfl",
      s!"theorem {e}.bits_mk (x : BitVec {w}) : {e}.bits ⟨x⟩ = x := rfl",
      s!"attribute [local air_sem] {e}.bits_ofBits {e}.bits_mk BitVec.ofInt_ofNat"]) ++
    (if exhaustive || !passed then #[] else #[
      s!"theorem {e}.mk_eq (x : BitVec {w}) : (⟨x⟩ : {e}) = {e}.ofBits x := rfl", s!"attribute [local air_sem] {e}.mk_eq"]) ++
    (if fields.isEmpty then #[] else #[
      s!"theorem {e}.ofTags :\n    " ++ " ∧\n    ".intercalate (fields.toList.map fun (c, k) =>
        s!"{e}.ofBits {(Sem.litBV w k).toNat}#{w} = {E}.{fm c}") ++ " := " ++ conjIntro (fields.toList.map fun _ => "rfl"),
      s!"attribute [local air_sem] {e}.ofTags"]) ++
    (if negative.isEmpty then #[] else #[
      s!"theorem {e}.negTags :\n    " ++ " ∧\n    ".intercalate negative ++ " := " ++ conjIntro (negative.map fun _ => "rfl"),
      s!"attribute [local air_sem] {e}.negTags"]) ++
    (if fields.isEmpty then #[] else #[
      s!"theorem {e}.tags :\n    " ++ " ∧\n    ".intercalate (fields.toList.map fun (c, k) =>
        s!"{e}.bits {E}.{fm c} = {(Sem.litBV w k).toNat}#{w}") ++ " := " ++ conjIntro (fields.toList.map fun _ => "rfl"),
      s!"attribute [local air_sem] {e}.tags"]) ++ #[
    s!"attribute [local air_sem] {e}.beq {e}.bne {e}.toBits {e}.ofBits_bits {e}.named" ++
      -- `isNamed` is `true` for every value of an exhaustive enum.
      if exhaustive then s!" {E}.{hn "isNamed"}" else "", ""]
  if let some (_, first) := f.nameBlocks.tags.find? (·.1 == n) then
    let (enc, tree) := if narrowPtr f then (encSlice32, "tagNameIn_tree32")
      else ("Value.slice", "tagNameIn_tree")
    out := out ++ #[
      s!"theorem {e}.tagName (v : {e}) :",
      s!"    tagNameIn {first} {fieldsL} ({e}.bits v) = {enc} <$> {E}.{hn "tagName"} v := by"] ++
      (if exhaustive then #["  cases v <;> rfl"] else
        #[s!"  refine {tree} _ ?_ ?_ _ <;> decide"]) ++
      #[s!"attribute [local air_sem] {e}.tagName", ""]
  pure out

/-! ### Structs

A struct type gets its encoding `<X>.enc` and decoding `<X>.dec`, field by field (`structDecls`). A
function `f` that uses the struct type `t` gets, by the generic laws of `Air2Lean/SemStruct.lean`:

* `<air>_typed<t>` (`Sem.Typed`): an encoding is a value of the type, a value of the type an encoding;
* `<air>_stored<t>` (`Sem.Stored`): the dictionaries of the type in memory agree.

Its AIR then stays opaque: a step rewrites its fields (`fieldFacts`) and these facts only. -/

/-- The names that the structs' declarations use. -/
structure StructCtx where
  ns : String
  structNames : Array (String × String)
  /-- For each function, its stores of a constant by its bytes (`CertShape.constStores`). -/
  constStores : Array (String × Array (InstId × String)) := #[]
  /-- For each function, its constants written as bytes (`CertShape.madeConsts`). -/
  madeConsts : Array (String × Array (InstId × Nat × String)) := #[]
  /-- For each function, what its proofs use to know that an error is one of its declared set (`errPlan`). -/
  errFacts : Array (String × Array ErrFact) := #[]

/-- What the proofs of `f` use of `errFacts`. -/
def StructCtx.errs (c : StructCtx) (f : Func) : Array ErrFact :=
  ((c.errFacts.find? (·.1 == f.name)).map (·.2)).getD #[]

/-- The context of the program with the emitter's shapes `shapes`. -/
def StructCtx.of (ns : String) (structNames : Array (String × String)) (shapes : Array (String × CertShape)) : StructCtx :=
  { ns, structNames, constStores := shapes.map fun (n, sh) => (n, sh.constStores)
    madeConsts := shapes.map fun (n, sh) => (n, sh.madeConsts) }

/-- The Lean names of the fields of a struct type, in the generated structure. -/
def StructCtx.fields (c : StructCtx) (ty : Ty) (fields : Array (String × TyId)) : List String :=
  let fm := memberLookup ty (c.structNames.map (·.2))
  fields.toList.map fun (n, _) => fm n

/-- The structure as the right-nested product of its fields and back, as `recordEnc` has them. -/
def StructCtx.maps (c : StructCtx) (f : Func) (n : String) (ty : Ty) (fields : Array (String × TyId)) :
    String × String :=
  let names := c.fields ty fields
  let k := names.length
  let proj (i : Nat) := "t" ++ String.join (List.replicate i ".2") ++ (if i + 1 == k then "" else ".1")
  let tys := fields.toList.map fun (_, t) => s!"({((fieldScalar? f t).map (·.lean)).getD "Unit"})"
  let x := structName n
  (s!"(fun v : {x} => ({", ".intercalate (names.map (s!"v.{·}"))}))",
    s!"(fun t : {if k == 0 then "Unit" else " × ".intercalate tys} => (\{ {", ".intercalate
      (names.zipIdx.map fun (m, i) => s!"{m} := {proj i}")} } : {x}))")

/-- The proof term of `Typed air (n + k) t _ _` (`n` a variable of the statement, `k ≥ 1` the levels
left): the law of the type's kind. -/
partial def typedTerm (c : StructCtx) (f : Func) (air : String) (k : Nat) (t : TyId) : String :=
  let at_ := s!"(f := {air}) (n := n + {k - 1}) (t := {t})"
  let sub := typedTerm c f air (k - 1)
  match f.types[t]? with
  | some (.int s w) => s!"(Typed.int {at_} (s := {bool s}) (w := {w}) rfl)"
  | some .bool => s!"(Typed.bool {at_} rfl)"
  | some (.float _) => s!"(Typed.float {at_} rfl rfl)"
  | some (.vector _ c) => s!"(Typed.vec {at_.replace "(n := " "(m := "} rfl rfl {sub c})"
  | some (.array _ c _) => s!"(Typed.array {at_.replace "(n := " "(m := "} rfl rfl {sub c})"
  | some .void => s!"(Typed.void {at_} rfl)"
  | some .thread => s!"(Typed.thread {at_} rfl)"
  | some .io => s!"(Typed.io {at_} rfl)"
  | some .ioGroup => s!"(Typed.ioGroup {at_} rfl)"
  | some (.ptr size _ _) =>
    if size == "slice" then s!"(Typed.slice{if narrowPtr f then "32" else ""} {at_} rfl)" else s!"(Typed.ptr {at_} rfl (by decide))"
  | some (.enum n _ exhaustive _) =>
    let e := enumName n
    s!"(Typed.enum {at_} (bits := {e}.bits) (dec := {e}.ofBits) rfl rfl " ++
      s!"{if exhaustive then s!"(fun e => {e}.named e)" else "(fun _ => rfl)"} (fun _ h => {e}.inv h))"
  | some (.errorSet _) => s!"(Typed.err {at_} rfl)"
  | some (.optional p) => s!"(Typed.opt {at_} rfl rfl {sub p})"
  | some (.errorUnion _ p) => s!"(Typed.errUnion {at_} rfl rfl {sub p})"
  | some (.future p) => s!"(Typed.future {at_} rfl {sub p})"
  | some (.struct _ "packed" _) => s!"(Typed.packed {at_} rfl rfl {air}_packed{t})"
  | some ty@(.struct n _ fields) =>
    let (to, of) := c.maps f n ty fields
    let rec go : List TyId → String
      | [] => s!"(TypedFields.nil (f := {air}) (n := n + {k - 1}))"
      | [p] => s!"(TypedFields.last {sub p})"
      | p :: ps => s!"(TypedFields.cons {sub p} {go ps})"
    s!"(Typed.struct {at_} (toFields := {to}) (ofFields := {of}) (fields := {arr (fun (a, p) => s!"({str a}, {p})") fields}) " ++
      s!"rfl rfl (fun _ => rfl) {go (fields.toList.map (·.2))})"
  | some (.tuple fields) =>
    s!"(Typed.tuple {at_} (fields := {arr toString fields}) rfl " ++
      s!"{tupleProof "TypedTuple.last" "TypedTuple.cons" (fields.toList.map sub)})"
  | some (.union n _ _ fields) =>
    let rec alts : List TyId → String
      | [] => "?"
      | [p] => s!"(TypedAlts.last {sub p})"
      | p :: ps => s!"(TypedAlts.cons {sub p} {alts ps})"
    s!"(Typed.union (f := {air}) (n := n + {k - 2}) (t := {t}) (ofSum := {unionName n}.ofSum) rfl rfl " ++
      s!"{unionName n}.enc_ofSum {alts (fields.toList.map (·.2))})"
  | _ => "?"

/-- The proof about the fields of a tagged union from those of its payloads, by the rules `last` and `cons` of `law`. The
tags are distinct. -/
def altsProof (law : String) : List String → String
  | [] => "?"
  | [p] => s!"({law}.last {p})"
  | p :: ps => s!"({law}.cons {p} {altsProof law ps} (by decide))"

/-- `rfl` at each place in the sum of the payloads of a tagged union with `size` fields. -/
def eachAlt (size : Nat) : String :=
  "(fun" ++ String.join ((List.range size).map fun k =>
    let v := if k + 1 == size then "_" else "(.inl _)"
    s!" | {(List.range k).foldl (fun v _ => s!"(.inr {v})") v} => rfl") ++ ")"

/-- The proof term of `TypedOn air (n + k) t _ _ ok`, as `typedTerm`, for a type with a test (`errTest`). -/
partial def typedOnTerm (c : StructCtx) (f : Func) (air : String) (k : Nat) (t : TyId) : String :=
  if !hasDeclaredErr f t then s!"(TypedOn.typed {typedTerm c f air k t})" else
  let at_ := s!"(f := {air}) (n := n + {k - 1}) (t := {t})"
  let sub := typedOnTerm c f air (k - 1)
  match f.types[t]? with
  | some (.errorSet _) => s!"(TypedOn.err {at_} rfl)"
  | some (.optional p) => s!"(TypedOn.opt {at_} rfl rfl {sub p})"
  | some (.errorUnion e p) =>
    s!"(TypedOn.errUnion{if f.types[e]? matches some (.errorSet none) then "Any" else ""} {at_} rfl rfl {sub p})"
  | some (.future p) => s!"(TypedOn.future {at_} rfl {sub p})"
  | some (.array _ p _) => s!"(TypedOn.array {at_.replace "(n := " "(m := "} rfl rfl {sub p})"
  | some ty@(.struct n _ fields) =>
    let (to, of) := c.maps f n ty fields
    let rec go : List TyId → String
      | [] => "?"
      | [p] => s!"(TypedFieldsOn.last {sub p})"
      | p :: ps => s!"(TypedFieldsOn.cons {sub p} {go ps})"
    s!"(TypedOn.struct {at_} (toFields := {to}) (ofFields := {of}) (fields := {arr (fun (a, p) => s!"({str a}, {p})") fields}) " ++
      s!"rfl rfl (fun _ => rfl) {go (fields.toList.map (·.2))})"
  | some (.tuple fields) =>
    s!"(TypedOn.tuple {at_} (fields := {arr toString fields}) rfl " ++
      s!"{tupleProof "TypedTupleOn.last" "TypedTupleOn.cons" (fields.toList.map sub)})"
  | some (.union n _ _ fields) =>
    let x := unionName n
    s!"(TypedOn.union (f := {air}) (n := n + {k - 2}) (t := {t}) (ofSum := {x}.ofSum) (ok := {x}.errs) rfl rfl {x}.enc_ofSum " ++
      s!"{altsProof "TypedAltsOn" (fields.toList.map (sub ·.2))} {eachAlt fields.size})"
  | _ => "?"

/-- The dictionary of the type `t` in the generated code, as a term of the type `Zig.Enc X`. -/
def StructCtx.dict (c : StructCtx) (f : Func) (t : TyId) (X : String) : String :=
  s!"({(namedDict? c.structNames f t).getD "inferInstance"} : Zig.Enc {X})"

/-- Why a read of the items of the slice parameter `v` of `f` has no error but a read's (`DecodesUb`), as a term
(`Air2Lean/SemReadErrs.lean`); `none` for a registered instance that says so, as no big-endian one does. -/
def ViewParam.readErrs? (v : ViewParam) (f : Func) (air : String) : Option String :=
  if memDict f v.item then some s!"Stored.decodesUb ({air}_stored{v.item} {argFuel f v.item})"
  else if v.dict.isNone && !(f.dialect.bigEndian && isIntTy f v.item) then none
  else match f.types[v.item]? with
    | some (.int s _) => some s!"intEnc_decodesUb (f := {air}) (s := {bool s}) rfl"
    | _ => some s!"boolEnc_decodesUb {air}"

/-- Does the read of the items of a slice parameter of `f` need such a fact? -/
def readsNeedErrs (structNames : Array (String × String)) (f : Func) : Bool :=
  (viewParams f structNames).toOption.any (·.any fun v => (v.readErrs? f "").isSome)

/-- The proof term of `Stored air.noBody (n + k) t _ _`, as `typedTerm`, for a `storable` type. -/
partial def storedTerm (c : StructCtx) (f : Func) (air : String) (k : Nat) (t : TyId) : String :=
  let at_ := s!"(f := {air}.noBody) (n := n + {k - 1}) (t := {t})"
  let sub := storedTerm c f air (k - 1)
  -- The rules of a pointer at another width, and of a slice at another width or at big endian, have the target as a
  -- hypothesis.
  let (wide, hw) := if Sem.ptrWidth? f == some .w64 then ("", "") else ("At", " rfl")
  let w16 := if f.errorSetBits == 16 then "16" else ""
  let (sliceAt, hs) := if f.dialect.bigEndian then ("At", " rfl rfl") else if narrowPtr f then ("32", " rfl rfl") else ("", "")
  match f.types[t]? with
  | some (.int s w) => s!"(Stored.int {at_} (s := {bool s}) (w := {w}) rfl rfl)"
  | some .bool => s!"(Stored.bool {at_} rfl rfl)"
  | some (.float _) => if f.dialect.bigEndian || (namedDict? #[] f t).isSome then s!"(Stored.floatAt {at_} rfl rfl rfl)"
    else s!"(Stored.float {at_} rfl rfl (by decide))"
  | some (.array _ c _) => s!"(Stored.array {at_.replace "(n := " "(m := "} rfl rfl {sub c})"
  | some .void => s!"(Stored.void {at_} rfl)"
  | some .thread => s!"(Stored.thread {at_} rfl rfl rfl)"
  | some .io => s!"(Stored.io {at_} rfl rfl)"
  | some .ioGroup => s!"(Stored.ioGroup {at_} rfl rfl)"
  | some (.ptr ..) =>
    if f.plainPtr t then s!"(Stored.ptr{wide} {at_} rfl rfl{hw})"
    else if f.placeTy t then s!"(Stored.placePtr{wide} {at_} rfl{hw})"
    else if f.plainSlice t then s!"(Stored.slice{sliceAt} {at_} rfl rfl rfl{hs})"
    else if f.nullPtr t then s!"(Stored.nullPtr{wide} {at_} rfl rfl rfl rfl{hw})"
    else s!"(Stored.nullSlice{sliceAt} {at_} rfl rfl rfl rfl rfl{hs})"
  | some ty@(.enum n _ exhaustive _) =>
    let e := enumName n
    let E := s!"{c.ns}.{((c.structNames.find? (·.1 == n)).map (·.2)).getD n}"
    let hn := helperLookup ty (c.structNames.map (·.2))
    let head := s!"{at_} (g := {c.dict f t e}) (bits := {e}.bits) (dec := {e}.ofBits)"
    if exhaustive then
      s!"(Stored.enum {head} (ofInt := {E}.{hn "ofInt?"}) (dflt := default) rfl rfl rfl rfl rfl (fun _ => rfl) " ++
        s!"(fun _ => bind_congr fun _ => by generalize {E}.{hn "ofInt?"} _ = x; cases x <;> rfl) (fun b => named_tree {E}.{hn "tags"} (by decide +kernel) (by decide +kernel) b) (fun _ => rfl) (fun _ h => {e}.inv h))"
    else s!"(Stored.openEnum {head} rfl rfl rfl rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))"
  | some (.optional p) =>
    if f.types[p]? matches some (.errorSet _) then
      s!"(Stored.optErr{w16} {at_} rfl rfl (by decide) (by decide) rfl rfl rfl)"
    else if f.plainPtr p then s!"(Stored.optPtr{wide} {at_} rfl rfl{hw})"
    else if f.plainSlice p then s!"(Stored.optSlice{sliceAt} {at_} rfl rfl rfl{hs})"
    else s!"(Stored.opt {at_} rfl rfl rfl rfl rfl {sub p})"
  | some (.struct n "packed" _) => Id.run do
    let (some d, some (size, _)) := (Sem.packable? f t, Sem.layoutOf f t) | return "?"
    let s := Sem.packedStore f d.bits size
    let order := match s.order with | .little => ".little" | .big => ".big"
    let cap := match s.cap with | some n => s!"(some {n})" | none => "none"
    return s!"(Stored.packed {at_} (g := {c.dict f t (structName n)}) (s := ⟨{order}, {cap}, {bool s.padFirst}⟩) rfl rfl " ++
      s!"{air}_packed{t}.via rfl rfl (fun _ => rfl) (fun _ => rfl))"
  | some ty@(.struct n _ fields) =>
    let (to, of) := c.maps f n ty fields
    let rec go : List TyId → String
      | [] => "?"
      | [p] => s!"(StoredFields.last {sub p})"
      | p :: ps => s!"(StoredFields.cons {sub p} {go ps})"
    let l := (f.layouts[t]?).getD {}
    s!"(Stored.struct {at_} (toFields := {to}) (ofFields := {of}) (fields := {arr (fun (a, p) => s!"({str a}, {p})") fields}) " ++
      s!"(l := {printLayout l}) rfl rfl rfl rfl rfl rfl (fun _ => rfl) {go (fields.toList.map (·.2))})"
  | some (.tuple fields) =>
    s!"(Stored.tuple {at_} (fields := {arr toString fields}) (l := {printLayout ((f.layouts[t]?).getD {})}) " ++
      s!"rfl rfl rfl rfl rfl {tupleProof "TupleParts.last rfl" "TupleParts.cons rfl" (fields.toList.map sub)} rfl)"
  -- The rules of `Air2Lean/SemStored.lean`: the default width of the error integer has dictionaries of its own names.
  | some (.vector _ p) =>
    let (proj, lane) := match f.types[p]?.getD .void with
      | .int s w => (s!"(intLane {w})", s!"(intLane_int {bool s} {w})")
      | .float w => match Sem.floatFmt? w with
        | some fmt => (s!"(floatLane {floatFmt fmt})", s!"(floatLane_float {floatFmt fmt})")
        | none => ("?", "?")
      | _ => ("boolLane", "boolLane_bool")
    s!"(Stored.vec {at_} {proj} rfl rfl (by decide) {lane})"
  | some (.errorSet _) => s!"(Stored.err{w16} {at_} rfl (by decide) (by decide) rfl)"
  | some (.errorUnion e p) =>
    let any := if f.types[e]? matches some (.errorSet none) then "Any" else ""
    let names := if any.isEmpty then " (by decide)" else ""
    s!"(Stored.errUnion{any}{w16} {at_} rfl rfl (by decide){names} (by decide) (by decide) {sub p})"
  | some (.future p) => s!"(Stored.future {at_} rfl rfl (by decide) {sub p})"
  | some (.union n _ (some tag) fields) =>
    let arm (p : TyId) := if f.types[p]? matches some .void then "(StoredArm.unit rfl)" else s!"(StoredArm.payload {sub p})"
    let each := eachAlt fields.size
    let x := unionName n
    s!"(Stored.union (f := {air}.noBody) (n := n + {k - 2}) (t := {t}) (ofSum := {x}.ofSum) rfl rfl rfl rfl rfl {sub tag} " ++
      s!"{altsProof "StoredAlts" (fields.toList.map (arm ·.2))} {x}.enc_ofSum {x}.of_count {each} {each} (fun g _ => by cases g <;> rfl))"
  | _ => "?"

/-- The encoding and decoding of the struct type `t` of `f`, a structure of the generated code. A
certificate unfolds both; a structure rebuilt from its own fields is itself by `rfl`. -/
def structDecls (c : StructCtx) (f : Func) (t : TyId) : Except String (Array String) := do
  let some ty := f.types[t]? | throw "structDecls of an unknown type"
  let .struct n _ fields := ty | throw "structDecls of a type that is no struct"
  let some (_, lean) := c.structNames.find? (·.1 == n) | throw s!"the struct {n} without a generated type"
  let x := structName n
  let some scs := (fields.mapM fun (_, p) => fieldScalar? f p) | throw s!"the struct {n} with a field without values"
  let names := c.fields ty fields
  let enc := (names.zip scs.toList).foldr (fun (m, sc) rest => s!"(.aggCons {sc.enc s!"v.{m}"} {rest})") ".aggNil"
  let dec := ", ".intercalate <| (names.zip scs.toList).zipIdx.map fun ((m, sc), i) =>
    s!"{m} := {sc.decT s!"v{String.join (List.replicate i ".rest")}.first"}"
  pure <| #[
    s!"/-- struct `{n}`: the aggregate of its fields' values, and the structure of an aggregate. -/",
    s!"abbrev {x} : Type := {c.ns}.{lean}",
    s!"def {x}.enc ({if names.isEmpty then "_" else "v"} : {x}) : Value := {enc}",
    s!"def {x}.dec ({if names.isEmpty then "_" else "v"} : Value) : {x} := \{ {dec} }",
    s!"attribute [local air_sem] {x}.enc {x}.dec"] ++
    (if !hasDeclaredErr f t then #[] else
      #[s!"/-- Is every error in the structure one of its declared set? -/",
        s!"def {x}.errs (v : {x}) : Bool := {" && ".intercalate ((names.zip fields.toList).map fun (m, (_, p)) => s!"{errTest f p} v.{m}")}",
        s!"attribute [local air_sem] {x}.errs"]) ++
    -- A union in a field has no undefined payload if the struct has none.
    ((names.zip (fields.toList.zip scs.toList)).zipIdx.filter fun ((_, (_, p), _), _) => hasUnion f p).toArray.flatMap (fun ((m, _, sc), k) => #[
      s!"theorem {x}.defined_{k} (v : {x}) (h : {x}.dec ({x}.enc v) = v) :",
      s!"    {sc.decT (sc.enc s!"v.{m}")} = v.{m} := congrArg (fun v : {x} => v.{m}) h",
      s!"attribute [local air_sem ↓] {x}.defined_{k}"]) ++ #[""]

/-- The tuple types with a tagged union in them, among the types `ts` of `f` and their parts. -/
partial def unionTuplesIn (f : Func) (ts : Array TyId) : Array TyId :=
  (ts.flatMap fun t => if !hasUnion f t then #[] else match f.types[t]? with
    | some (.struct _ _ fields) | some (.union _ _ _ fields) => unionTuplesIn f (fields.map (·.2))
    | some (.optional c) | some (.errorUnion _ c) | some (.array _ c _) => unionTuplesIn f #[c]
    | some (.tuple fields) => unionTuplesIn f fields |>.push t
    | _ => #[]).toList.eraseDups.toArray

/-- A field with a tagged union of a defined tuple is defined, as that of a struct (`structDecls`). -/
def tupleFacts (f : Func) (air : String) : Array String :=
  (unionTuplesIn f (valueTypes f ++ payloadTys f)).flatMap fun (t : TyId) => match f.types[t]?, scalar? f t with
    | some (Ty.tuple fields), some sc => fields.zipIdx.flatMap fun (p, k) => match fieldScalar? f p with
      | some part =>
        if !hasUnion f p then #[] else
        let at_ := "v" ++ String.join (List.replicate k ".2") ++ if k + 1 == fields.size then "" else ".1"
        #[s!"theorem {air}_part{t}_{k} (v : {sc.lean}) (h : {sc.decT (sc.enc "v")} = v) :",
          s!"    {part.decT (part.enc at_)} = {at_} := congrArg (fun v : {sc.lean} => {at_}) h",
          s!"attribute [local air_sem ↓] {air}_part{t}_{k}"]
      | none => #[]
    | _, _ => #[]

/-- The proof of `∀ a, dec (enc a) = a` for the type `t` of `f`, which holds no tagged union (`fieldScalar?`): `none`
where the two compute (`fun _ => rfl`), else the composition of its parts' proofs. -/
partial def leftInverse? (c : StructCtx) (f : Func) (t : TyId) : Option String :=
  let orRfl (p : TyId) : String := (leftInverse? c f p).getD "(fun _ => rfl)"
  let wrap (rule enc dec : String) (p : TyId) : Option String := (fieldScalar? f p).map fun sc =>
    s!"({rule} ({enc} := {sc.encF}) ({dec} := {sc.decF}) {orRfl p})"
  match f.types[t]? with
  | some (.enum n ..) => some s!"{enumName n}.ofBits_bits"
  | some (.ptr ..) => if slice32 f t then some "toSlice32_wide" else none
  | some (.optional p) => wrap "toOpt_ofOpt" "g" "d" p
  | some (.errorUnion _ p) => wrap "toExcept_ofExcept" "g" "d" p
  | some (.future p) => wrap "toFuture_ofFuture" "enc" "dec" p
  | some (.array _ p _) => wrap "toArr_ofArr" "enc" "dec" p
  | some (.vector _ p) => wrap "toVec_ofVec" "enc" "dec" p
  | some (.tuple fields) =>
    let rec go : List TyId → String
      | [] => "(fun _ => rfl)"
      | [p] => s!"(unLast_tupLast {orRfl p})"
      | p :: ps => s!"(unCons_tupCons {orRfl p} {go ps})"
    if fields.all fun p => (leftInverse? c f p).isNone then none else some (go fields.toList)
  | some ty@(.struct n _ fields) =>
    if fields.all fun (_, p) => (leftInverse? c f p).isNone then none
    else
      let lean := ((c.structNames.find? (·.1 == n)).map (·.2)).getD n
      let proof := ((c.fields ty fields).zip fields.toList).foldl (init := none) fun done (m, (_, p)) =>
        let part := s!"({orRfl p} v.{m})"
        some <| match done with
          | none => s!"(congrArg {c.ns}.{lean}.mk {part})"
          | some fn => s!"(congr {fn} {part})"
      some s!"(fun v : {structName n} => {proof.getD "rfl"})"
  | _ => none

/-- The proof term of `Undo air (n + k) t _ _`, as `typedTerm`: each value with a payload in each tagged union is the
decoding of its encoding. -/
partial def undoTerm (c : StructCtx) (f : Func) (air : String) (k : Nat) (t : TyId) : String :=
  if !hasUnion f t then
    let maps := ((fieldScalar? f t).map fun sc => s!" (enc := fun {sc.binder} => {sc.enc "v"}) (dec := fun x => {sc.decT "x"})").getD ""
    s!"(Undo.of{maps} {(leftInverse? c f t).getD "(fun _ => rfl)"})"
  else
  let at_ := s!"(f := {air}) (n := n + {k - 1}) (t := {t})"
  let sub := undoTerm c f air (k - 1)
  match f.types[t]? with
  | some (.optional p) => s!"(Undo.opt {at_} rfl {sub p})"
  | some (.errorUnion _ p) => s!"(Undo.errUnion {at_} rfl {sub p})"
  | some (.array _ p _) => s!"(Undo.array {at_.replace "(n := " "(m := "} rfl {sub p})"
  | some ty@(.struct n _ fields) =>
    let (to, of) := c.maps f n ty fields
    let rec go : List TyId → String
      | [] => "?"
      | [p] => s!"(UndoFields.last {sub p})"
      | p :: ps => s!"(UndoFields.cons {sub p} {go ps})"
    s!"(Undo.struct {at_} (toFields := {to}) (ofFields := {of}) (fields := {arr (fun (a, p) => s!"({str a}, {p})") fields}) " ++
      s!"rfl rfl (fun _ => rfl) {go (fields.toList.map (·.2))})"
  | some (.tuple fields) =>
    s!"(Undo.tuple {at_} (fields := {arr toString fields}) rfl " ++
      s!"{tupleProof "UndoTuple.last" "UndoTuple.cons" (fields.toList.map sub)})"
  | some (.union n _ _ fields) =>
    let x := unionName n
    s!"(Undo.union {at_} (ofSum := {x}.ofSum) rfl rfl {x}.enc_ofSum {x}.of_count " ++
      s!"{altsProof "UndoAlts" (fields.toList.map (sub ·.2))})"
  | _ => "?"

/-- What `simp` proves `Value.noPtr` of an encoded value of one of the types `vals` of `f` with, whose structs and tagged
unions are `tys`. -/
def noPtrSetOf (f : Func) (tys vals : Array TyId) : String :=
  let encs := tys.toList.filterMap fun (t : TyId) =>
    match f.types[t]? with
    | some (.struct n ..) => some s!"{structName n}.enc"
    | some (.union n ..) => if noPtrTy f t then some s!"{unionName n}.enc_noPtr" else none
    | _ => none
  let has (p : Ty → Bool) := vals.any (hasKind f p)
  ", ".intercalate <| "Value.noPtr" ::
    (if encs.isEmpty && !has (· matches .optional _) then [] else ["noPtr_ofOpt"]) ++ encs ++
    (if has (· matches .union ..) || has (· matches .errorUnion ..) then ["noPtr_ofExcept"] else []) ++
    (if (arrayTys f).isEmpty then [] else ["noPtr_ofArr", "arrAll_true"]) ++
    (if has (· matches .vector ..) then ["Cert.noPtr_ofVec", "Cert.lanesAll_true"] else []) ++
    if hasTuples f then ["tupNil_eq", "tupLast_eq", "tupCons_eq"] else []

/-- `noPtrSetOf` for the arguments of `f` and the items of its slices. `simp` states that an array holds only encoded
values by quantifiers, which it must not split into the two values of a `bool` or the parts of a tuple. -/
def noPtrSet (f : Func) : String :=
  let items := f.params.filterMap fun p => if f.plainSlice p then Sem.pointee? f p else none
  noPtrSetOf f (structTys f) (f.params ++ items) ++
    (if items.any (f.types[·]? matches some .bool) then ", -Bool.exists_bool, -Bool.forall_bool" else "") ++
    if items.any (f.types[·]? matches some (.tuple _)) then ", -Prod.exists, -Prod.forall" else ""

/-- The encoding and decoding of the tagged union type `t` of `f`, an inductive type of the generated code,
with the rules of its tag, its fields and its values (`Air2Lean/SemUnion.lean`). The encoding of a value
with an undefined payload is its tag alone, which is no value of the AIR type. -/
def unionDecls (c : StructCtx) (f : Func) (t : TyId) : Except String (Array String) := do
  let some ty := f.types[t]? | throw "unionDecls of an unknown type"
  let .union n _ (some tag) fields := ty | throw "unionDecls of a type that is no tagged union"
  let some (_, lean) := c.structNames.find? (·.1 == n) | throw s!"the union {n} without a generated type"
  let some tagTy@(.enum tagName ..) := f.types[tag]? | throw s!"the union {n} without a tag enum"
  let some (_, tagLean) := c.structNames.find? (·.1 == tagName) | throw s!"the enum {tagName} without a generated type"
  let x := unionName n
  let U := s!"{c.ns}.{lean}"
  let reserved := c.structNames.map (·.2)
  let (fm, hn) := (memberLookup ty reserved, helperLookup ty reserved)
  let tagMember := memberLookup tagTy reserved
  let mut alts : List (String × String × Bool × Bool × Scalar) := []
  let mut sw := ""
  for ((m, p), k) in fields.toList.zipIdx do
    let some (s, w, v) := Sem.unionTagOf? f t k | throw s!"the union {n} with a field without a tag"
    let some sc := fieldScalar? f p | throw s!"the union {n} with a field without values"
    sw := s!"{bool s} {w}"
    alts := alts ++ [(m, s!"(.int {bool s} {w} {(Sem.litBV w v).toNat}#{w})", f.types[p]? matches some .void,
      (unionFreshPayload f.types ty k reserved).isSome, sc)]
  let size := alts.length
  -- The payload as the argument of its constructor (none for `void`), and its place in the sum.
  -- By its full name: `x` has names of its own (`x.count`).
  let ctor (m : String) (unit : Bool) (v : String) := if unit then s!"{U}.{fm m}" else s!"({U}.{fm m} {v})"
  let inj (k : Nat) (v : String) :=
    let v := if k + 1 == size then v else s!"(.inl {v})"
    (List.range k).foldl (fun v _ => s!"(.inr {v})") v
  let sum (last cons : String) (fn : Scalar → String) (g : Bool) := ((alts.dropLast.foldr fun (_, tv, _, _, sc) rest =>
      s!"({cons} {tv} {fn sc} {rest})") (match alts.getLast? with
    | some (_, tv, _, _, sc) => s!"({last} {if g then tv ++ " " else ""}{fn sc})"
    | none => "?"))
  let mut out := #[
    s!"/-- tagged union `{n}`: its tag and its payload, and the union of such a pair. -/",
    s!"abbrev {x} : Type := {U}",
    s!"def {x}.enc : {x} → Value"] ++
    alts.toArray.map (fun (m, tv, unit, _, sc) =>
      s!"  | {ctor m unit "v"} => .ofList [{tv}, {sc.enc "v"}]") ++
    (alts.filter (·.2.2.2.1)).toArray.map (fun (m, tv, _) => s!"  | ({U}.{hn s!"undef_{m}"} _ _) => .ofList [{tv}]") ++ #[
    s!"def {x}.ofSum : {" ⊕ ".intercalate (alts.map fun (_, _, _, _, sc) => s!"({sc.lean})")} → {x}"] ++
    alts.toArray.mapIdx (fun k (m, _, unit, _) => s!"  | {inj k (if unit then "_" else "v")} => {ctor m unit "v"}") ++ #[
    s!"def {x}.dec (v : Value) : {x} :=",
    s!"  {x}.ofSum ({sum "decLast" "decCons" (fun sc => s!"(fun x => {sc.decT "x"})") false} v)",
    s!"theorem {x}.enc_ofSum : ∀ v, {x}.enc ({x}.ofSum v) =",
    s!"    {sum "encLast" "encCons" (fun sc => s!"(fun {sc.binder} => {sc.enc "v"})") true} v"] ++
    alts.toArray.mapIdx (fun k _ => s!"  | {inj k "_"} => rfl") ++
    #[s!"theorem {x}.of_count : ∀ u, ({x}.enc u).hasCount 2 = true → ∃ v, {x}.ofSum v = u"] ++
    alts.toArray.mapIdx (fun k (m, _, unit, _) => s!"  | {ctor m unit "v"}, _ => ⟨{inj k (if unit then "()" else "v")}, rfl⟩") ++
    (alts.filter (·.2.2.2.1)).toArray.map (fun (m, _) => s!"  | ({U}.{hn s!"undef_{m}"} _ _), h => by cases h")
  if noPtrTy f t then
    let inner := structsIn f (fields.map (·.2))
    out := out ++ #[s!"theorem {x}.enc_noPtr (u : {x}) : ({x}.enc u).noPtr = true := by",
      s!"  cases u <;> simp [{x}.enc, Value.ofList, {noPtrSetOf f inner (fields.map (·.2))}]"]
  let mut names := []
  for ((m, tv, unit, _, sc), k) in alts.zipIdx do
    names := names ++ [s!"{x}.enc_{k}", s!"{x}.dec_{k}"]
    out := out ++ #[
      s!"theorem {x}.enc_{k}{if unit then "" else s!" (v : {sc.lean})"} :",
      s!"    {x}.enc {ctor m unit "v"} = .aggCons {tv} (.aggCons {sc.enc "v"} .aggNil) := rfl",
      s!"theorem {x}.dec_{k} (x : Value) :",
      s!"    {x}.dec (.aggCons {tv} (.aggCons x .aggNil)) = {ctor m unit (sc.decT "x")} := rfl"]
  -- A union whose payload is undefined is no encoding: `cases h` closes its case.
  let defined := s!"(u : {x}) (h : {x}.dec ({x}.enc u) = u)"
  out := out ++ #[
    s!"theorem {x}.tag (u : {x}) : ({x}.enc u).field 0 = pure (.int {sw} ({enumName tagName}.bits ({U}.{hn "tag"} u))) := by",
    "  cases u <;> rfl",
    s!"theorem {x}.count {defined} : ({x}.enc u).hasCount 2 = true := by",
    "  cases u <;> first | rfl | cases h",
    -- `hasCount` unfolded, for a union that is known to be defined only later: that of an exit or a state of a loop.
    s!"theorem {x}.count_items {defined} : (({x}.enc u).items?.map (fun x => x.length) == some 2) = true := {x}.count u h",
    s!"theorem {x}.noCell (u : {x}) : ({x}.enc u).noCell = true := by",
    "  cases u <;> simp only [air_sem, ↓reduceIte, " ++ s!"{x}.enc]",
    s!"theorem {x}.storeAs \{motive : Type} (u : {x}) (int : ∀ (_ : Bool) (w : Nat), BitVec w → motive) (bool : Bool → motive)",
    s!"    (ptr : Zig.Ptr → motive) (other : Value → motive) :",
    s!"    storeAs.match_1 (motive := fun _ => motive) ({x}.enc u) int bool ptr other = other ({x}.enc u) := by",
    "  cases u <;> rfl"]
  names := names ++ [s!"{x}.tag", s!"{x}.noCell", s!"{x}.storeAs"]
  for ((m, tv, _, _, sc), i) in alts.zipIdx do
    names := names ++ [s!"{x}.field_{i}"]
    out := out ++ #[
      s!"theorem {x}.field_{i} \{f : _root_.Air2Lean.Func} \{t : TyId} \{k : Nat}",
      s!"    (hk : unionTagVal? f t k = some {tv}) {defined} :",
      s!"    unionField f t k ({x}.enc u) = (fun {sc.binder} => {sc.enc "v"}) <$> {U}.{hn s!"get_{m}"} u := by",
      "  cases u <;> first | exact (unionField_pair hk).trans rfl | cases h"]
  for ((_, p), i) in fields.toList.zipIdx do
    let some (m, _, _, _, sc) := alts[i]? | continue
    if hasUnion f p then
      out := out ++ #[
        s!"theorem {x}.got_{i} \{u : {x}} \{r : {sc.lean}} (h : {x}.dec ({x}.enc u) = u)",
        s!"    (hr : ({U}.{hn s!"get_{m}"} u).run = some (.ok r)) : {sc.decT (sc.enc "r")} = r := by",
        s!"  cases u <;> first | (cases hr; rw [{x}.enc_{i}, {x}.dec_{i}] at h; injection h) | cases hr | cases h"]
  if hasDeclaredErr f t then
    names := names ++ [s!"{x}.errs"]
    out := out ++ #[s!"/-- Is every error in the payload one of its declared set? -/", s!"def {x}.errs : {x} → Bool"] ++
      (alts.zip fields.toList).toArray.map (fun ((m, _, unit, _), (_, p)) => s!"  | {ctor m unit "v"} => {if unit then "true" else s!"{errTest f p} v"}") ++
      (alts.filter (·.2.2.2.1)).toArray.map (fun (m, _) => s!"  | ({U}.{hn s!"undef_{m}"} _ _) => false")
    for ((_, p), i) in fields.toList.zipIdx do
      let some (m, _, _, _, sc) := alts[i]? | continue
      if hasDeclaredErr f p then
        out := out ++ #[
          s!"theorem {x}.gotErrs_{i} \{u : {x}} \{r : {sc.lean}} (h : {x}.errs u = true)",
          s!"    (hr : ({U}.{hn s!"get_{m}"} u).run = some (.ok r)) : {errTest f p} r = true := by",
          "  cases u <;> first | (cases hr; exact h) | cases hr | cases h"]
  -- The generated accessors at a constructor: a union that the function makes itself.
  for ((m, _, unit, _, sc), i) in alts.zipIdx do
    let (tagOf, get) := (s!"{U}.{hn "tag"}", s!"{U}.{hn s!"get_{m}"}")
    let binder := if unit then "" else s!" (v : {sc.lean})"
    let tagCtor := s!"{c.ns}.{tagLean}.{tagMember m}"
    names := names ++ [s!"{x}.tag_{i}", s!"{x}.get_{i}", s!"{x}.other_{i}"]
    out := out ++ #[
      s!"theorem {x}.tag_{i}{binder} : {tagOf} {ctor m unit "v"} = {tagCtor} := rfl",
      s!"theorem {x}.get_{i}{binder} : {get} {ctor m unit "v"} = pure {if unit then "()" else "v"} := rfl",
      s!"theorem {x}.other_{i} (u : {x}) (h : {tagOf} u ≠ {tagCtor}) : {get} u = throw .illegal := by",
      "  cases u <;> first | rfl | exact absurd rfl h"]
  -- `↓`: before the simp set unfolds `hasCount`.
  return out ++ #[s!"attribute [local air_sem] {" ".intercalate names}", s!"attribute [local air_sem ↓] {x}.count {x}.count_items", ""]

/-- The structs, enums and tagged unions among the type `t` and its fields, payloads or items, by Zig name: a type
after those of its parts. -/
partial def namedIn (f : Func) (t : TyId) : Array String := match f.types[t]? with
  | some (.struct n _ fields) => fields.flatMap (fun (_, c) => namedIn f c) |>.push n
  | some (.enum n ..) => #[n]
  | some (.union n _ (some tag) fields) => (#[tag] ++ fields.map (·.2)).flatMap (namedIn f) |>.push n
  | some (.optional c) | some (.array _ c _) | some (.errorUnion _ c) => namedIn f c
  | some (.tuple fields) => fields.flatMap (namedIn f)
  | _ => #[]

/-- Does `f` switch on an exhaustive enum? The generated code matches on its constructors, the semantics
compares its tag. -/
def enumSwitch (f : Func) : Bool :=
  let insts := allInsts f.body
  let exhaustive (t : TyId) : Bool := f.types[t]? matches some (.enum _ _ true _)
  (selectorTys f).any (exhaustive ·.2) || insts.any fun i => match i.op with
    | .switchBr (.inst x) .. => (insts.find? (·.id == x)).any (exhaustive ·.ty)
    | _ => false

/-- Is there a `switch` of `f` on a `bool` or an error? Such a case has items and no ranges (`Sem.caseHit`). -/
def itemSwitch (f : Func) : Bool :=
  let tys := instTys f
  (allInsts f.body).any fun i => match i.op with
    | .switchBr v .. | .loopSwitchBr v .. =>
      (valTy? tys v).any fun t => (f.types[t]? matches some .bool | some (.errorSet _))
    | _ => false

/-- The rules of the comparisons in a `switch`: of an `enumSwitch`, a constructor's tag against the items' tags; of an
`itemSwitch`, the interpreter's of an item. -/
def switchRules (f : Func) : List String :=
  (if enumSwitch f then ["BitVec.reduceBEq"] else []) ++ if itemSwitch f then ["itemEq", "List.isEmpty_nil"] else []

/-- How a `simp` call opens the AIR `air` of `f`: by its definition, or by the facts of a function that
stays `folded`, in the simp set (`openFacts`). -/
def openAir (f : Func) (air : String) : List String := (if folded f then [] else [air]) ++ switchRules f

/-- The nesting of the copy of a value of the type `t` (`copyParts`): the fuel that `Sem.copyOf` spends on it. -/
partial def copyDepth (f : Func) (t : TyId) : Nat :=
  1 + (copyParts f t).foldl (fun n c => max n (copyDepth f c)) 0

/-- `<air>_copyOf<t>` for the type `t` and its parts (`copyParts`), those first: the interpreter's copy of a value from
its bytes in memory (`Sem.copyOf`) is the generated one (`FCtx.copyTerm`), whose leaves name the generated
dictionaries. `done`: the types that have theirs. The second result is the generated copy as a term. -/
partial def copyFacts (c : StructCtx) (f : Func) (air : String) (done : Array (TyId × String)) (t : TyId) :
    Array String × Array (TyId × String) := Id.run do
  if done.any (·.1 == t) then return (#[], done)
  let mut out := #[]
  let mut done := done
  let parts := copyParts f t
  for p in parts do
    let (ls, ds) := copyFacts c f air done p
    (out, done) := (out ++ ls, ds)
  let k := copyDepth f t
  let at_ := s!"(f := {air}.noBody) (n := n + {k - 1}) (t := {t})"
  let copyT (p : TyId) := ((done.find? (·.1 == p)).map (·.2)).getD "?"
  let part (p : TyId) := s!"({air}_copyOf{p} (n + {k - 1 - copyDepth f p}))"
  let size := Sem.byteSize f
  let (term, proof) : String × String := match f.types[t]?, parts[0]? with
    | some (.array n p s), some _ =>
      (s!"(Zig.Bytes.Copy.items {n + if s then 1 else 0} {size p} {copyT p})", s!"(copyOf_array {at_} rfl rfl rfl rfl {part p})")
    | some (.optional p), some _ =>
      (s!"(Zig.Bytes.Copy.option {size t} {size p} {copyT p})", s!"(copyOf_option {at_} rfl rfl rfl rfl rfl {part p})")
    | some (.errorUnion s p), some _ =>
      let dom := match f.types[s]? with | some (.errorSet (some names)) => s!"(some {emitErrorDomain names})" | _ => "none"
      let (n, al) := (Sem.layoutOf f p).getD (0, 0)
      (s!"(Zig.Bytes.Copy.errUnion {f.errorSetBits} {dom} {size t} {n} {al} {copyT p})",
        s!"(copyOf_errUnion {at_} rfl rfl rfl rfl rfl {part p})")
    | some ty, some _ =>
      let offs : List Nat := ((f.layouts[t]?).getD {}).offsets.toList
      let fields := (offs.zip parts.toList).map fun ((off, p) : Nat × TyId) => s!"({off}, {size p}, {copyT p})"
      let rule := if ty matches .tuple _ then "copyOf_tuple" else "copyOf_struct"
      (s!"(Zig.Bytes.Copy.fields {size t} [{", ".intercalate fields}])",
        s!"({rule} {at_} (offs := {offs}) rfl {if ty matches .tuple _ then "" else "rfl "}rfl rfl rfl " ++
          s!"{parts.foldr (fun p rest => s!"(CopiedFields.cons rfl {part p} {rest})") "CopiedFields.nil"})")
    | _, _ =>
      let x : String := match fieldScalar? f t with | some sc => sc.lean | none => "?"
      let d := typeDepth f t
      let fuel := argFuel f t
      let at_ := s!"(f := {air}.noBody) (n := n) (t := {t})"
      (if (namedDict? c.structNames f t).isSome then s!"(@Zig.Bytes.Copy.leaf ({x}) {c.dict f t s!"({x})"})"
          else s!"(Zig.Bytes.Copy.leaf ({x}))",
        s!"(copyOf_leaf {at_} (e := {c.dict f t s!"({x})"}) rfl rfl ((fun n : Nat => {storedTerm c f air d t}) {fuel}) " ++
          s!"((fun n : Nat => {typedTerm c f s!"{air}.noBody" d t}) {fuel}) {(leftInverse? c f t).getD "(fun _ => rfl)"})")
  out := out.push s!"theorem {air}_copyOf{t} (n : Nat) : copyOf {air}.noBody (n + {k}) {t} =\n    {term} :=\n  {proof}"
  return (out, done.push (t, term))

/-- The facts of the types of `f` that are carried as bytes (`Air2Lean/SemCarried.lean`): the law of a parameter's
type, a load as the generated copy, and a store of the bytes. With the names of those that a step rewrites by. -/
def carriedFacts (c : StructCtx) (f : Func) (air : String) : Array String × Array String := Id.run do
  let mut out := #[]
  let mut names := #[]
  let mut done := #[]
  let (read, written) := (readTys f, writtenTys f)
  for t in factTys f do
    let some u := Sem.carriedTy? f t | continue
    if f.params.contains t then
      out := out ++ #[s!"theorem {air}_typed{t} (n : Nat) : Typed {air} (n + 1) {t} Value.bytes Value.toBytes := Typed.carried rfl",
        s!"theorem {air}_ok{t} (w : Value) (h : Encodes Value.bytes Value.toBytes w) : {argTest air t "w"} :=\n  ({air}_typed{t} {argFuel f t}).ok_of h"]
      names := names.push s!"{air}_ok{t}"
    if read.contains t then
      let (ls, ds) := copyFacts c f air done u
      (out, done) := (out ++ ls, ds)
      let size := Sem.byteSize f u
      let term := ((done.find? (·.1 == u)).map (·.2)).getD "?"
      out := out.push s!"theorem {air}_load{t} (p : Zig.Ptr) (al : Nat) : loadEnc {air} {t} p al =\n    Value.bytes <$> copyAt {size} al p\n    {term} :=\n  loadEnc_carried (u := {u}) rfl rfl (by decide +kernel) rfl ({air}_copyOf{u} {f.types.size + 1 - copyDepth f u}) p al"
      names := names.push s!"{air}_load{t}"
    if written.contains t then
      out := out.push s!"theorem {air}_store{t} (p : Zig.Ptr) (al : Nat) (bs : Array Zig.Byte) :\n    storeEnc {air} (some {t}) p al (.bytes bs) = Zig.storeBytes p al bs :=\n  storeEnc_carried rfl rfl p al bs"
      names := names.push s!"{air}_store{t}"
  return (out, names)

/-- The facts of the reads of a part of a value that is carried as bytes (`Sem.carriedPart`): per type of a value the
place of the part, and per type of a part its bytes or the value decoded from them, through the generated
dictionary. -/
def partFacts (c : StructCtx) (f : Func) (air : String) : Array String := Id.run do
  let mut facts : Array (String × String) := #[]
  for (i, ct) in partReads f do
    let some u := Sem.carriedTy? f ct | continue
    let lhs (rt part : String) := s!"carriedPart {air} {rt} (some {ct}) (pure (.bytes bs)) {part}"
    let decoded := givesPart i.op && !isCarried f i.ty
    let x : String := match scalar? f i.ty with | some sc => s!"({sc.lean})" | none => "?"
    -- `Zig.Enc.decodeAt` at the registered instance, or at the named one.
    let decodeAt := if (namedDict? c.structNames f i.ty).isSome then s!"@Zig.Enc.decodeAt {x} {c.dict f i.ty x}"
      else s!"Zig.Enc.decodeAt (α := {x})"
    let rule : Array (String × String) := match i.op, f.types[u]? with
      | .structFieldVal _ k, _ =>
        let cs := (Sem.partTys? f u).getD []
        let off := (((f.layouts[u]?).getD {}).offsets[k]?).getD 0
        let bytes := s!"(bs.extract {off} {off + Sem.dictSize f (cs[k]?.getD 0)})"
        #[(s!"{air}_field{ct}_{k}", s!"(rt : TyId) (bs : Array Zig.Byte) :\n    {lhs "rt" s!"(.field {k})"} = partVal {air} rt (.bytes {bytes}) :=\n  carriedPart_field (t := {u}) (cs := {cs}) rfl rfl rfl rfl rfl (by rfl) rt bs"),
          (s!"{air}_noUnion{ct}", s!": unionTy {air} {ct} = false ∧ untaggedUnion {air} {ct} = false := ⟨rfl, rfl⟩")] ++
          if decoded then #[(s!"{air}_get{ct}_{k}_{i.ty}", s!"(bs : Array Zig.Byte) : {decodeAt} {bytes} 0 = {decodeAt} bs {off} :=\n  decodeAt_part rfl")] else #[]
      | .arrayElemVal .., some (.array n p s) =>
        #[(s!"{air}_item{ct}", s!"(rt : TyId) (bs : Array Zig.Byte) (i : BitVec 64) :\n    {lhs "rt" "(.item (pure i))"} =\n      itemAt bs {n + if s then 1 else 0} {Sem.dictSize f p} i >>= fun b => partVal {air} rt (.bytes b) :=\n  carriedPart_item (f := {air}) (ct := {ct}) (t := {u}) (c := {p}) (len := {n}) (s := {s}) (k := {n + if s then 1 else 0}) (size := {Sem.dictSize f p})\n    rfl rfl rfl rfl rfl rt bs i")]
      | _, some (.optional p) =>
        let o := s!"optionAt {Sem.dictSize f p} bs"
        #[(s!"{air}_option{ct}", s!"(rt : TyId) (bs : Array Zig.Byte) :\n    {lhs "rt" "(.isSome false)"} = Value.bool <$> (·.isSome) <$> {o} ∧\n    {lhs "rt" "(.isSome true)"} = Value.bool <$> (·.isNone) <$> {o} ∧\n    {lhs "rt" ".optPayload"} =\n      {o} >>= fun o => Zig.optPayload o >>= fun b => partVal {air} rt (.bytes b) :=\n  carriedPart_option (t := {u}) rfl rfl rfl rfl rfl (by rfl) rt bs")]
      | _, some (.errorUnion s p) =>
        let dom := match f.types[s]? with | some (.errorSet (some names)) => s!"(some {emitErrorDomain names})" | _ => "none"
        let (n, al) := (Sem.layoutOf f p).getD (0, 0)
        let e := s!"errUnionAt {f.errorSetBits} {dom} {n} {al} bs"
        #[(s!"{air}_errUnion{ct}", s!"(rt : TyId) (bs : Array Zig.Byte) :\n    {lhs "rt" "(.isErr false)"} = Value.bool <$> Zig.isErr <$> {e} ∧\n    {lhs "rt" "(.isErr true)"} = Value.bool <$> Zig.isNonErr <$> {e} ∧\n    {lhs "rt" ".errPayload"} =\n      ({e} >>= fun u => Zig.unwrapPayload u >>= fun b => partVal {air} rt (.bytes b)) ∧\n    {lhs "rt" ".errCode"} = Value.errName <$> ({e} >>= Zig.unwrapErr) :=\n  carriedPart_errUnion (t := {u}) rfl rfl rfl rfl (by rfl) rt bs")]
      | _, _ => #[]
    let part := if !givesPart i.op then #[]
      else if !decoded then #[(s!"{air}_part{i.ty}", s!"(v : Value) : partVal {air} {i.ty} v = pure v := partVal_carried rfl v")]
      else match scalar? f i.ty with
        | some sc => #[(s!"{air}_part{i.ty}", s!"(bs : Array Zig.Byte) :\n    partVal {air} {i.ty} (.bytes bs) = {sc.encF} <$> {decodeAt} bs 0 :=\n  partVal_value rfl rfl ((fun n : Nat => {storedTerm c f air (typeDepth f i.ty) i.ty}) {argFuel f i.ty}) bs")]
        | none => #[]
    for (n, text) in rule ++ part do
      unless facts.any (·.1 == n) do facts := facts.push (n, text)
  if facts.isEmpty then return #[]
  return facts.map (fun (n, text) => s!"theorem {n} {text}") ++
    #[s!"attribute [local air_sem] {" ".intercalate (facts.map (·.1)).toList}"]

/-- The generic proofs about encodings and memory for the types `factTys` of `f`: the law of a parameter's type,
what a load, a store, a store of `undefined` and a `@memset` through a type's dictionary are in the generated
code, and that decoding an array undoes its encoding. -/
def structFacts (c : StructCtx) (f : Func) (air : String) : Array String := Id.run do
  let (carried, carriedNames) := carriedFacts c f air
  let mut out := carried ++ partFacts c f air ++ tupleFacts f air
  let mut names := carriedNames.toList
  let (laws, read, written, memsets) := (lawTys f, readTys f, writtenTys f, memsetTys f)
  for t in factTys f do
    if isCarried f t then continue
    let some sc := scalar? f t | continue
    let (enc, dec) := (sc.encF, sc.decF)
    let x := if sc.lean.contains ' ' then s!"({sc.lean})" else sc.lean
    let d := typeDepth f t
    let isParam := laws.contains t && f.params.contains t
    let sets := memsets.contains t
    let stores := written.contains t || sets
    let dict := c.dict f t x
    -- The access through the generated dictionary: `Zig.<op>` at the registered instance, or at the named one.
    let access (op : String) := if (namedDict? c.structNames f t).isSome then s!"@Zig.{op} {x} {dict}"
      else s!"Zig.{op}"
    let encFor := if f.types[t]? matches some (.future _) then "(encFor_future rfl rfl rfl)"
      else if f.types[t]?.any isHandle then "(encFor_handle rfl rfl rfl)" else "(encFor_dict rfl rfl rfl)"
    let undefOp := if (namedDict? c.structNames f t).isSome then access "storeUndef" else s!"Zig.storeUndef {x}"
    let setOp := if (namedDict? c.structNames f t).isSome then access "memset" else s!"Zig.memset (α := {x})"
    let loadOp := if (namedDict? c.structNames f t).isSome then access "load" else s!"Zig.load {x}"
    -- Without this fact `simp` proves it from the parts at each use, and stops at its depth of side conditions.
    let nests (p : TyId) := f.types[p]? matches some (.optional _) | some (.errorUnion ..)
    let undo := match f.types[t]? with
      | some (.future _) => some "toFuture_ofFuture"
      | some (.optional p) => if hasUnion f t then none else if nests p then some "toOpt_ofOpt" else none
      | some (.errorUnion _ p) => if hasUnion f t then none else if nests p then some "toExcept_ofExcept" else none
      | _ => if isArray f t && !hasUnion f t then some "toArr_ofArr" else none
    if let some rule := undo then
      out := out ++ #[
        s!"theorem {air}_dec{t} (v : {x}) : {sc.decT (sc.enc "v")} = v :=\n  {rule} (fun _ => by first | rfl | simp only [air_sem]) v",
        s!"attribute [local air_sem ↓] {air}_dec{t}"]
    -- A store of a type with an error of a declared set is one of a value that passes the test of the names.
    let tested := hasDeclaredErr f t
    let loaded := (c.errs f).contains (.load t)
    if tested then
      if stores || isParam || loaded then
        out := out.push s!"theorem {air}_typedOn{t} (n : Nat) : TypedOn {air} (n + {d}) {t} {enc} {dec} {errTest f t} :=\n  ({typedOnTerm c f air d t} : _)"
    else if isParam || stores then
      out := out.push s!"theorem {air}_typed{t} (n : Nat) : Typed {air} (n + {d}) {t} {enc} {dec} :=\n  ({typedTerm c f air d t} : _)"
    if isParam then
      let (known, arg) := if tested then (s!" (hk : {errTest f t} ({dec} w) = true)", " hk") else ("", "")
      out := out.push s!"theorem {air}_ok{t} (w : Value) (h : Encodes {enc} {dec} w){known} : {argTest air t "w"} :=\n  ({air}_{lawName f t}{t} {argFuel f t}).ok_of h{arg}"
      names := names ++ [s!"{air}_ok{t}"]
    let cast := hasUnion f t && (reprCasts f).any (·.2 == t)
    if read.contains t || stores || cast then
      out := out.push s!"theorem {air}_stored{t} (n : Nat) :\n    Stored {air}.noBody (n + {d}) {t} {enc} {dict} :=\n  ({storedTerm c f air d t} : _)"
    let fuel := argFuel f t
    let undo := s!"((fun n : Nat => {undoTerm c f air d t}) {fuel})"
    if cast || (hasUnion f t && read.contains t) then
      out := out.push s!"theorem {air}_range{t} (bs : Array Zig.Byte) (v : {x}) (h : (({dict}).decode bs).run = some (.ok v)) : {dec} ({enc} v) = v :=\n  Stored.readUndo ({air}_stored{t} {fuel}) {undo} bs v h"
    if read.contains t then
      out := out.push s!"theorem {air}_load{t} (p : Zig.Ptr) (al : Nat) : loadEnc {air} {t} p al = (fun v => {enc} v) <$> {loadOp} al p :=\n  Stored.loadEnc ({air}_stored{t} {fuel}) {encFor} p al"
      names := names ++ [s!"{air}_load{t}"]
      if loaded then
        out := out.push s!"theorem {air}_loadErrs{t} \{al : Nat} \{p : Zig.Ptr} \{m : Zig.Mem} \{r : {x} × Zig.Mem}\n    (h : (({loadOp} al p).run m).run = some (.ok r)) : {errTest f t} r.1 = true :=\n  load_range (Q := fun v : {x} => {errTest f t} v = true) (Stored.readErrs ({air}_stored{t} {fuel}) ({air}_typedOn{t} {fuel}) {undo}) h"
      if hasUnion f t then
        out := out.push s!"theorem {air}_loaded{t} \{al : Nat} \{p : Zig.Ptr} \{m : Zig.Mem} \{r : {x} × Zig.Mem}\n    (h : (({loadOp} al p).run m).run = some (.ok r)) : {dec} ({enc} r.1) = r.1 :=\n  load_range (Q := fun u : {x} => {dec} ({enc} u) = u) {air}_range{t} h"
    if written.contains t then
      let (known, rule) := match tested with
        | true => (s!" (hk : {errTest f t} ({dec} w) = true)", s!"Stored.storeEncOn ({air}_stored{t} {fuel}) {encFor} ({air}_typedOn{t} {fuel}) p al h hk")
        | false => ("", s!"Stored.storeEnc ({air}_stored{t} {fuel}) {encFor} ({air}_typed{t} {fuel}) p al h")
      out := out ++ #[
        s!"theorem {air}_store{t} (p : Zig.Ptr) (al : Nat) (w : Value) (h : Encodes {enc} {dec} w){known} :\n    storeEnc {air} (some {t}) p al w = {access "store"} al p ({dec} w) :=\n  {rule}",
        s!"theorem {air}_storeUndef{t} (p : Zig.Ptr) (al : Nat) : storeUndefEnc {air} {t} p al = {undefOp} al p :=\n  Stored.storeUndefEnc ({air}_stored{t} {fuel}) {encFor} p al"]
      names := names ++ [s!"{air}_store{t}", s!"{air}_storeUndef{t}"]
      -- The semantics stores an enum as its tag.
      if let some (_, w) := Sem.enumTag? f t then if let some (.enum _ tag _ _) := f.types[t]? then
        out := out.push s!"theorem {air}_storeTag{t} (p : Zig.Ptr) (al : Nat) (v : {x}) :\n    Zig.store al p v = @Zig.store (BitVec {w}) {c.dict f tag s!"(BitVec {w})"} al p ({x}.bits v) := rfl"
        names := names ++ [s!"{air}_storeTag{t}"]
    if sets then
      let mem := s!"({air}_stored{t} {fuel})"
      out := out ++ #[
        s!"theorem {air}_memset{t} (env : Env) (p : Zig.Ptr) (k : BitVec 64) (al : Nat) (v : Val) : memsetAs {air} env {t} p k al v =\n    (do memsetItem {air} {t} p k al (← StateT.lift (cellVal {air} env v))) :=\n  memsetAs_item ({mem}.itemEnc_isSome rfl) env p k al v",
        s!"theorem {air}_memsetTo{t} (p : Zig.Ptr) (k : BitVec 64) (al : Nat) (w : Value) (h : Encodes {enc} {dec} w) :\n    memsetItem {air} {t} p k al (some w) = {access "memset"} al p k (some ({dec} w)) :=\n  {mem}.memset rfl ({air}_typed{t} {fuel}) p k al h",
        s!"theorem {air}_memsetUndef{t} (p : Zig.Ptr) (k : BitVec 64) (al : Nat) :\n    memsetItem {air} {t} p k al none = {setOp} al p k none :=\n  {mem}.memset_undef rfl p k al"]
      names := names ++ [s!"{air}_memset{t}", s!"{air}_memsetTo{t}", s!"{air}_memsetUndef{t}"]
  -- `↓`: before the simp set unfolds `valOkIn`, `loadEnc` and `storeEnc`.
  unless names.isEmpty do out := out.push s!"attribute [local air_sem ↓] {" ".intercalate names}"
  return out.push ""

/-- The agreement of the generated `errorNameOf` with the interpreter's `errorNameIn`. The generated
code finds a name by the error's position in the error table when there is one (`errorTable`). -/
def errorNameDecls (f : Func) (ns : String) : Array String :=
  let errors := f.nameBlocks.errors
  let enc := if narrowPtr f then encSlice32 else "Value.slice"
  let first := ((errors[0]?).map (·.2)).getD 0
  #["theorem errorName (e : Zig.ErrName) :",
    s!"    errorNameIn {list (fun (a, b) => s!"({str a}, {b})") errors} e = {enc} <$> {ns}.errorNameOf e := " ++
    if f.errorTable.isSome then
      if narrowPtr f then s!"by\n  exact errorNameIn_idxOf32 e {ns}.errorTable {first} (by decide)"
      else s!"by\n  exact errorNameIn_idxOf e {ns}.errorTable {first}"
    else s!"by\n  simp only [errorNameIn, {ns}.errorNameOf, Cert.map_ite, Cert.map_throw, map_pure]\n  rfl",
    "attribute [local air_sem] errorName", ""]

/-- The parameters that hold an error of a declared set (not `anyerror`), each with its type. -/
def errParams (f : Func) : Array (Nat × TyId) :=
  f.params.zipIdx.filterMap fun (p, i) => if hasDeclaredErr f p then some (i, p) else none

/-- The parameters of `f` that hold a tagged union. -/
def unionParams (f : Func) : Array Nat :=
  f.params.zipIdx.filterMap fun (p, i) => if hasUnion f p then some i else none

/-- What the certificate assumes of an argument of `f` beyond its Lean type, if it does: an error is one of the
declared set, a union has no undefined payload (`Sig.errNames`, `Sig.unionNames`). -/
def restricted? (f : Func) : Option String :=
  if !(errParams f).isEmpty then some "a declared error set"
  else if !(unionParams f).isEmpty then some "a tagged union"
  else none

/-- Why a parameter of `f` is outside the fragment. -/
def paramReason (f : Func) : Option String := f.params.findSome? fun p =>
  if let some r := structReason f p then some s!"a parameter of {r}"
  else if (scalar? f p).isNone then
    some "a parameter that is not an integer, float, bool, vector, enum, error, plain pointer, slice, or a struct, tagged union, optional or error union of these"
  else none

/-- `errStores` of `f`, but of a constant that is stored as bytes and of a store to a register local. -/
def declaredErrStores (f : Func) (src : ErrSource) : Array (InstId × Except String (Array ErrFact)) :=
  let mem := inMemory f
  errStores f (valueLocals f) (fun p v => !constStored f v && mem p) src

/-- The local reason a function is outside the fragment, or its non-panic callees. -/
def localReason (f : Func) (mem : Bool) (errSrc : ErrSource) : Except String (Array String) := do
  if let some r := paramReason f then throw r
  if !mem then
    if f.params.any f.nullSlice then throw "a slice parameter of a nullable pointer"
    let views ← viewParams f
    unless views.isEmpty do
      -- `Sem.ArgsView`: no argument but the slices is a pointer.
      if f.params.any f.ptrTy then
        throw "a function with a slice parameter and a pointer parameter"
      unless (errParams f).isEmpty do throw "a function with a slice parameter and a parameter of a declared error set"
      -- Its statement is for every memory (`GlobalsRo.of_noBlocks`).
      if f.globals.any (·.block.isSome) then
        throw "a function with a slice parameter that names a global (its block is an assumption on the memory, `Sem.GlobalsRo`)"
      -- The view runs only where the function reads memory through its viewed slices (`roBody`).
      -- `fragment` checks the slices that a call passes on (`viewCall`), once the callees are known.
      let keys := views.map (·.arg)
      let V : InstId → Option (Array Sem.Value) := fun k => if keys.contains k then some #[] else none
      let VT : InstId → TyId := fun k => ((views.find? (·.arg == k)).map (·.item)).getD 0
      let S : List Sem.ViewCall := (callsIn f).toList.map ({ name := ·, slots := [] })
      unless Sem.roBody f V VT S f.body.toList do
        -- The first instruction that `roInst` rejects names the cause.
        let bad := (allInsts f.body).find? (!Sem.roInst f V VT S ·)
        throw <| match bad.map (·.op) with
          | some (.call ..) => "a function with a slice parameter that makes an indirect or spawn call (`Sem.roBody`)"
          | some .alloc => "a function with a slice parameter and a local whose address is taken (`Sem.roBody`)"
          | _ => "a function with a slice parameter that reads memory other than through its items (`Sem.roBody`)"
  if let some r := structReason f f.ret then throw s!"a result of {r}"
  unless (retScalar? f f.ret).isSome do
    throw "a return type that is not an integer, float, bool, vector, enum, error, plain pointer, slice, void, or a struct or tagged union of these, or an optional or error union of one"
  let insts := allInsts f.body
  let tys : Std.HashMap InstId TyId := insts.foldl (fun m i => m.insert i.id i.ty) {}
  let tyOfInst (x : InstId) := tys[x]?
  let cells := cellPtrs f
  let errs := declaredErrStores f errSrc
  let made := (madeConsts f).map (·.1.id)
  for i in insts do
    instReason f tyOfInst cells made i
    -- What the interpreter itself does not cover has no certificate either.
    if let r :: _ := (Sem.carriedReasons f tyOfInst i).getD (Sem.shapeReasons f cells.contains tyOfInst i) then throw s!"inst {i.id}: {r}"
    if let some (_, .error why) := errs.find? (·.1 == i.id) then
      throw s!"inst {i.id}: a store of a type outside the fragment: an error of a declared set {why}"
  boundsReason f
  -- The body printer that the certificate's statements use (`Reify` quotes every operation).
  unless (printBody f.body).isSome do throw "an instruction the certificate printer does not print"
  pure ((callsIn f).filter fun n => (panicCallee? n).isNone && (Sem.boundFn? f n).isNone)

/-! ## Locals and loops -/

/-- Every loop, plain or of a labelled switch, with its body, its enclosing blocks and loops, outer loops first. The body
of a labelled switch is its case chain. -/
partial def loopCtx (bs ls : List InstId) (body : Array Inst) :
    Array (Inst × Array Inst × List InstId × List InstId) :=
  body.flatMap fun i => match i.op with
    | .block b => loopCtx (i.id :: bs) ls b
    | .loop b => #[(i, b, bs, ls)] ++ loopCtx bs (i.id :: ls) b
    | .condBr _ t e => loopCtx bs ls t ++ loopCtx bs ls e
    | .switchBr _ cs e => cs.flatMap (loopCtx bs ls ·.body) ++ loopCtx bs ls e
    | .loopSwitchBr _ cs e => #[(i, dispatchCaptureBody i, bs, ls)] ++
        cs.flatMap (loopCtx bs (i.id :: ls) ·.body) ++ loopCtx bs (i.id :: ls) e
    | .«try» _ b | .tryPtr _ b => loopCtx bs ls b
    | _ => #[]

/-- The registers a body reads or writes. -/
def cellsIn (regs : Array InstId) (body : Array Inst) : Array InstId :=
  ((allInsts body).toList.flatMap fun i => instIdsOf (opVals i.op)).eraseDups.filter regs.contains |>.toArray
    |>.qsort (· < ·)

/-- The lemmas of the loops of `f` have hypotheses: a loop reads a tagged union or an error of a declared set from
outside, or has a tagged union in its state or its result (`Held`, `capHyps`). -/
def assumesInLoop (f : Func) (sh : CertShape) : Bool :=
  let tys := instTys f
  let values := (sh.loops.flatMap (·.2)).filterMap (tys[·.1]?)
  let state := ((frameCells f).filterMap fun a => tys[a]?.bind (Sem.pointee? f)) ++ (selectorTys f).map (·.2)
  let exits := (if hasLoop f then #[f.ret] else #[]) ++ sh.brT.filterMap fun k => (sh.blockTys.find? (·.1 == k)).map (·.2)
  values.any (fun t => hasUnion f t || hasDeclaredErr f t) || (hasLoop f && (state ++ exits).any (hasUnion f))

/-- Why `f`'s locals or loops are outside the certificate fragment. `sh`: its emitted shape. -/
def localsReason (f : Func) (sh : CertShape) : Except String Unit := do
  let insts := allInsts f.body
  let tys : Std.HashMap InstId TyId := insts.foldl (fun m i => m.insert i.id i.ty) {}
  let allocs := insts.filterMap fun i => if i.op matches .alloc then some i.id else none
  let hasLoop := hasLoop f
  if sh.marked then throw "memory accesses in the scope of `noalias` parameters (`Zig.naMark`), which the semantics does not have"
  -- `Sem.carryProgram` gives such a load the type of plain bytes (`Sem.copyAt_discard`).
  if let some i := sh.discarded.find? fun i => !(tys[i]?).any (isCarried f) then
    throw s!"inst {i}: a load that nothing reads (`Zig.loadDiscardBytes`) and that is no load of plain bytes in the semantics"
  if allocs.isEmpty && !hasLoop then return
  -- A loop's lemmas are over every state in which the tagged unions are defined (`Held`).
  let looped := (sh.loops.flatMap (·.2)).filterMap (tys[·.1]?) ++
    sh.brT.filterMap (fun k => (sh.blockTys.find? (·.1 == k)).map (·.2)) ++
    if hasLoop then allocs.filterMap fun a => tys[a]?.bind (Sem.pointee? f) else #[]
  if looped.any fun t => hasUnion f t && (scalar? f t).isNone then
    throw "a tagged union in the state of a loop, or in its result, in a type without a decoding"
  for (k, t) in selectorTys f do
    unless (scalar? f t).isSome do throw s!"inst {k}: a selector of a type outside the fragment"
  unless sh.byteLocals.isEmpty do throw "a byte local (`Zig.Bytes`)"
  unless Sem.wfBody [] [] f.body.toList do throw "a `br` or `repeat` that leaves no enclosing block or loop"
  let regs := registers f
  let copies := readOnlyCopies f
  -- A loop's lemmas do not say that the field holds the value.
  if hasLoop then if let some a := copies[0]? then
    throw s!"inst {a}: a read-only copy, a value in the semantics and a local of the translator, in a function with a loop"
  for a in allocs do
    if (regs.contains a || copies.contains a) == sh.escaping.contains a then
      throw s!"inst {a}: a local that the translator and the semantics place differently"
  let top := f.body
  unless (Sem.slotsOf f).map (·.1) == sh.escaping.toList do
    throw "escaping locals out of the translator's order"
  -- The first top-level instruction that contains a loop.
  let firstLoop := top.findIdx? fun i => (allInsts #[i]).any (isLoop ·.op)
  -- A loop's lemmas read the escaping locals' addresses from the environment of the loop, and a state
  -- after a loop does not name them: their `alloc`s come before it.
  if let some l := firstLoop then
    let before := (top.extract 0 l).map (·.id)
    unless sh.escaping.all before.contains do throw "an escaping local allocated in or after a loop"
  -- A register starts undefined; the translator's field starts at its default (`Air2Lean/CertLocals.lean`).
  for a in regs do
    let some t := (tys[a]?).bind (Sem.pointee? f) | throw s!"inst {a}: a register local of no pointer type"
    unless (scalar? f t).isSome do throw s!"inst {a}: a register local of a type outside the fragment"
  openReason f (regs.toList.filterMap fun a => (tys[a]?.bind (Sem.pointee? f)).map (a, ·)) insts
  for (k, t) in sh.blockTys do
    if sh.brT.contains k && !(f.types[t]? matches some .void) && (blockScalar? f t).isNone then
      throw s!"inst {k}: a block value outside the fragment"
  -- An inner loop's generated state keeps the escaping locals' fields of the outer state, which
  -- the semantics' frame does not name.
  if !sh.escaping.isEmpty && (loopCtx [] [] f.body).any (fun (_, _, _, ls) => !ls.isEmpty) then
    throw "a nested loop in a function with escaping locals"
  -- The same after a loop: the next one starts from the state that the lemma of the first gives.
  if !sh.escaping.isEmpty then for body in bodyLists f.body do
    if let some i := (body.filter fun i => (allInsts #[i]).any (isLoop ·.op))[1]? then
      throw s!"inst {i.id}: a loop after a loop in a function with escaping locals"
  for (l, caps) in sh.loops do
    let some li := insts.find? (·.id == l) | throw s!"inst {l}: a loop the translator does not name"
    let body := match li.op with | .loop b => b | _ => dispatchCaptureBody li
    let defined := (allInsts body).map (·.id)
    let free := ((allInsts body).toList.flatMap fun i => instIdsOf (opVals i.op)).eraseDups.filter (!defined.contains ·)
    for k in free do
      unless caps.any (·.1 == k) || regs.contains k do throw s!"inst {l}: a loop reads a value it does not capture"
    for (k, _) in caps do
      unless (tys[k]?.bind (scalar? f)).isSome do throw s!"inst {l}: a loop capture outside the fragment"

/-- Does `f` call a function? A panic handler's call does not ask the oracle (`Renumber.asks`). -/
def asksOracle (f : Func) : Bool := (allInsts f.body).any fun i => match i.op with
  | .call (.func n ..) _ => (Sem.panicOf? n).isNone
  | op => op matches .call ..

/-- A function without memory with a slice parameter: certified through a view of its items. -/
def isView (f : Func) (memFuncs : Array String) : Bool :=
  !memFuncs.contains f.name && f.params.any f.plainSlice

/-- The result of `g` can hold a pointer (`Sem.Value.noPtr`). -/
def returnsPtr (g : Func) : Bool := !noPtrTy g g.ret

/-- Why no theorem says that the payload of the tagged union in `name`'s result is defined (`resultCert`). -/
def definedReason? (funcs : Array Func) (name : String) : Option String :=
  match funcs.find? (·.name == name) with
  | none => some "and is no function of the fragment, which says nothing of the payload"
  | some g =>
    if (scalar? g g.ret).isNone then some "whose result has no decoding"
    -- The fixpoint induction (`cliqueResultCert`) has no motives for loops.
    else if hasLoop g && unionCallsReach funcs name (unionCalls g).toList then some "which has a loop and calls itself for one"
    else none

/-- The functions of `funcs` in `Zig.MemM` that call a view function, directly or through others. -/
def viewCallers (callsIn : Func → Array String) (funcs : Array Func) (memFuncs : Array String) : Array String := Id.run do
  let mut out : Array String := #[]
  let mut changed := true
  while changed do
    changed := false
    for f in funcs do
      if isView f memFuncs || out.contains f.name then continue
      if (callsIn f).any fun c => out.contains c || funcs.any fun g => g.name == c && isView g memFuncs then
        out := out.push f.name
        changed := true
  pure out

/-- The call of `g` with the operands `as` in the view function `f` (`Sem.ViewCall`): for each slice
parameter of `g`, the slice parameter of `f` that it gets. The items that `f`'s caller read are then
`g`'s items, so the item type and the read's alignment (`Zig.readSlice`) must be the same. -/
def viewCall (f g : Func) (as : Array Val) : Except String Sem.ViewCall := do
  let own ← viewParams f
  if returnsPtr g then throw s!"calls `{g.name}`, which returns a pointer"
  let slots ← (← viewParams g).toList.mapM fun (w : ViewParam) => do
    let passed : Option ViewParam := match as[w.idx]? with
      | some (.inst k) => own.find? (·.arg == k)
      | _ => none
    let some v := passed
      | throw s!"calls `{g.name}` with a slice that is not its own slice parameter"
    unless v.sc.lean == w.sc.lean && v.align == w.align && v.dict == w.dict do
      throw s!"calls `{g.name}` with its slice parameter at another item type or alignment"
    pure (w.idx, v.idx)
  pure { name := g.name, slots }

/-- The calls of the view function `f` to the functions `funcs` (every other callee is a panic
handler), each distinct one once. -/
def viewCallsOf (funcs : Array Func) (f : Func) : Except String (List Sem.ViewCall) := do
  let cs ← (allInsts f.body).toList.filterMapM fun i => match i.op with
    | .call (.func n ..) as =>
      if (panicCallee? n).isSome then pure none else (funcs.find? (·.name == n)).mapM (viewCall f · as)
    | _ => pure none
  pure (cs.foldl (init := []) fun seen c =>
    if seen.any fun s => s.name == c.name && s.slots == c.slots then seen else seen ++ [c])

/-- The type of the value that a futex wait expects in its word. -/
def futexTy? (tys : Std.HashMap InstId TyId) (args : Array Val) : Option TyId :=
  args[2]?.bind (valTy? tys)

/-- The dictionary of a futex word of type `t` as a term, with the rules for it (`Sem.Cert.futexWait_int`,
`futexWait_enum`). -/
def futexDict? (f : Func) (t : TyId) : Option String :=
  match f.types[t]? with
  | some (.int s 32) => some s!"intPacked {bool s} 32"
  | some (.enum _ tag exhaustive fields) => match f.types[tag]? with
    | some (.int s 32) => if isEnumTy f t then
        some s!"enumPacked {bool s} 32 {bool exhaustive} #{list (fun (a, b) => s!"({str a}, {int b})") fields}" else none
    | _ => none
  | _ => none

/-- The result type of the future that the operand `p` of an await or a cancel points to. -/
def futureResultTy? (f : Func) (tys : Std.HashMap InstId TyId) (p : Option Val) : Option (TyId × TyId) := do
  let pt ← p.bind (valTy? tys)
  let .ptr "one" _ t ← f.types[pt]? | none
  let .future c ← f.types[t]? | none
  some (pt, c)

/-- Has `f` an `Io.Future`? -/
def hasFuture (f : Func) : Bool := f.types.any (· matches .future _)

/-- The functions that `f` runs by `Io.async`, each with `f` and the result type of the future. -/
def futureResults (f : Func) : Array (String × Func × TyId) :=
  (allInsts f.body).filterMap fun i => match i.op with
    | .call (.func n _ (some w)) _ => match threadFn? n f.ioModel, f.types[i.ty]? with
      | some .futureAsync, some (.future r) => some (w, f, r)
      | _, _ => none
    | _ => none

/-- Is the result type of `g` the type `r` of `f` in the generated code, with the same dictionary? The child writes
the result by the one and the awaiter reads it by the other. -/
def sameResult (f : Func) (r : TyId) (g : Func) : Bool :=
  storable g g.ret && !hasUnion g g.ret && Sem.hasDicts g && namedDict? #[] f r == namedDict? #[] g g.ret &&
    (fieldScalar? g g.ret).any fun sc => (fieldScalar? f r).any fun sc' => sc.lean == sc'.lean && sc.encF == sc'.encF

/-- Has a future's result of the type `c` a rule for `Future.await`, which stores the result that it read from the
runtime record (`Sem.StoredAll`)? Of an error in it nothing says that the declared set has it: only an error union by
itself is written the same for every error. -/
def awaitable (f : Func) (c : TyId) : Bool :=
  storable f c && (fieldScalar? f c).isSome && !hasUnion f c && (!hasDeclaredErr f c || match f.types[c]? with
    | some (.errorUnion _ p) => !hasDeclaredErr f p
    | _ => false)

/-- Why the concurrent function `f` (`Zig.ConcM`) is outside the certificate fragment, before the
reasons that every function has (`localReason`). -/
def concReason (f : Func) (spawn : CertSpawn) : Except String Unit := do
  if ownerCheckedUnlocks.contains f.name then
    throw "starts with the owner check of a mutex unlock, which no AIR operation does"
  let tys := instTys f
  for i in allInsts f.body do
    let .call (.func n _ worker) args := i.op | continue
    let some fn := threadFn? n f.ioModel | continue
    -- Every row but the futures' (`Air2Lean/CertFuture.lean`) has the one rule `Sem.RowCall.run_eq`. No wildcard: a
    -- new row needs a decision.
    match fn with
    | .spawn | .groupAsync | .groupConcurrent | .futureAsync =>
      let some (w, _, g, fields) := worker.bind fun w =>
          (match fn with
            | .spawn => spawn.targets
            | .futureAsync => spawn.futures.map fun (n, ctor, g, fields, _) => (n, ctor, g, fields)
            | _ => spawn.groups : Array (String × String × Func × Array TyId)).find? (·.1 == w)
        | throw s!"calls `{n}`, whose spawned function is unknown"
      unless fields.all fun t => (scalar? g t).isSome do
        throw s!"spawns `{w}` with a captured value outside the fragment"
    | .futexWait | .futexWaitU =>
      unless ((futexTy? tys args).bind (futexDict? f)).isSome do
        throw s!"calls `{n}` on a word that is no 32-bit integer or enum"
    | .join | .detach | .futexWake | .groupAwait | .groupCancel | .checkCancel =>
      pure ()
    | .futureAwait | .futureCancel =>
      unless (futureResultTy? f tys args[0]?).any fun ((_, c) : TyId × TyId) => awaitable f c do
        throw s!"calls `{n}` on a future whose result has no rule in memory"

/-- The certificate's program: with the blocks of the memory at program start (`Sem.withGlobals`), where
the emitter's table (`ids`) gives every global of a pointer constant the same one. Else without blocks:
then no such constant and no name has a value, and the functions that use one are outside. -/
def withBlocks (program : Program) (ids : Array (String × Array Nat)) : Program :=
  match Sem.withGlobals program with
  | .ok s =>
    let same := s.prog.funcs.all fun f =>
      let own := ((ids.find? (·.1 == f.name)).map (·.2)).getD #[]
      f.globals.toList.zipIdx.all fun (g, j) => (g.block <|> g.tlsKey).all fun b => own[j]? == some b
    if same then s.prog else program
  | .error _ => program

/-- The program that the certificates are of, and the emitter's shapes of its functions: `program` with its values
with undefined parts carried as bytes (`Sem.carryProgram`; the theorems about the AIR are about its result), a word
read for each `undefined` pointer in an operand (`Sem.undefPtrProgram`, before it, as for the interpreter), and a
block that gives a carried value with the carried type. A function without one stays as it is. A parameter that no
function reads is bytes too, and its argument `Zig.undefArg` bytes of the run's own (`unreadParams`). -/
def carriedInput (program : Program) (shapes : Array (String × CertShape)) : Program × Array (String × CertShape) :=
  let p := Sem.carryProgram (Sem.undefPtrProgram program) (closed := false)
  let shape (f : Func) (sh : CertShape) : CertShape :=
    let tys := instTys f
    { sh with blockTys := sh.blockTys.map fun (k, t) => (k, (tys[k]?.filter (isCarried f)).getD t) }
  (p, shapes.map fun (n, sh) => (n, ((p.funcs.find? (·.name == n)).map (shape · sh)).getD sh))

/-- The functions of `canonical` that read a word for an `undefined` pointer in an operand, by an instruction that
`Sem.undefPtrProgram` writes. -/
def wordReaders (canonical : Program) : Array String :=
  ((canonical.funcs.zip (Sem.undefPtrProgram canonical).funcs).filter fun (f, g) =>
    (allInsts f.body).size != (allInsts g.body).size).map (·.1.name)

/-- A registry model that a certified function calls (`Sem.modelCall`): its index in the registry
(`air2lean_model_<index>`) and its signature as a function without a body, over the types of the function
with the program's first direct call, or with the signature of its address (`Program.callRet?`), at the index `source`
of the program. -/
structure CertModel where
  index : Nat
  source : Nat
  func : Func

/-- The model `name` of the program, or why its calls have no equation (`modelsCert`): every value of a
parameter's type and of the result's type must be one of the call's. -/
def certModel (program : Program) (name : String) : Except String CertModel := do
  let some index := program.models.findIdx? (·.symbol == name) | throw "which is outside the fragment"
  let some (f, ret) := program.callRet? name | throw "a registry model without a direct call and without a signature"
  let some source := program.funcs.findIdx? (·.name == f.name) | throw "a registry model whose caller the program does not have"
  let insts := allInsts f.body
  let direct := insts.findSome? fun i => match i.op with
    | .call (.func n ..) as => if n == name then some as else none
    | _ => none
  let params ← match direct with
    | some args => ModelRegistry.argumentTypeIds (ModelRegistry.valueTypeIndex f.types insts) args
    | none => takenParams program f name
  let func := { f with name, params, ret, body := #[] }
  for p in params do
    unless (scalar? f p).isSome do throw "a registry model with a parameter type outside the fragment"
  unless (retScalar? f ret).isSome do throw "a registry model with a result type outside the fragment"
  if let some why := restricted? func then throw s!"a registry model with a parameter of {why}"
  unless (lawTys func).isEmpty do throw "a registry model with an aggregate, optional or error union"
  -- The declarations of an enum (`enumDecls`) come after the equations of the models.
  if (params.push ret).any (isEnumTy f) then throw "a registry model with an enum"
  return { index, source, func }

/-- The environment's functions of the open type `tn` (`Sem.openCall`), as `certModel` has a registry model: the
index is that of `Ext`'s field, and the first parameter is the pointer that is called. -/
def certOpen (program : Program) (tn : String) : Except String CertModel := do
  let some (f, ret) := program.openRet? tn | throw "an open function type without a call"
  let some index := f.openFnTys.idxOf? tn | throw "a function type that is not open"
  let some source := program.funcs.findIdx? (·.name == f.name) | throw "an open function type without a call"
  let insts := allInsts f.body
  let some args := insts.findSome? fun i => match i.op with
      | .call v as => if f.calleeValFnTy? v == some tn then some (#[v] ++ as) else none
      | _ => none
    | throw "an open function type without a call"
  let params ← ModelRegistry.argumentTypeIds (ModelRegistry.valueTypeIndex f.types insts) args
  let func := { f with name := tn, params, ret, body := #[] }
  if let some why := paramReason func then throw s!"an open function type with {why}"
  if params.any (isCarried f) then throw "an open function type with a parameter that is carried as bytes"
  unless (retScalar? f ret).isSome do throw "an open function type with a result type outside the fragment"
  return { index, source, func }

/-- The open types of the program (`Program.isOpen`). -/
def openTypes (program : Program) : Array String :=
  ((program.funcs[0]?.map (·.openFnTys)).getD #[]).filter program.isOpen

/-- The generated code's term of the constant `v` of a type of the fragment (`FCtx.resolveVal`). -/
partial def constTerm (c : StructCtx) (f : Func) (v : Val) : Option String := do
  let typed (t : TyId) (s : String) := (fieldScalar? f t).map fun sc => s!"({s} : {sc.lean})"
  let named (n : String) := (c.structNames.find? (·.1 == n)).map fun (_, lean) => s!"{c.ns}.{lean}"
  let member (ty : Ty) := memberLookup ty (c.structNames.map (·.2))
  match v with
  | .int t n => match f.types[t]? with
    | some (.int _ w) => some (tagLit w n)
    | some (.struct _ "packed" _) => do typed t s!"Zig.Packed.ofBits {tagLit (← Sem.packable? f t).bits n}"
    | _ => none
  | .float t bits => typed t s!"Zig.Float.ofBits ({bits} : BitVec {(← Sem.floatTy? f t).width})"
  | .bool b => some (bool b)
  | .void => some "()"
  | .optNull _ => some "none"
  | .optSome _ v => return s!"(some {← constTerm c f v})"
  | .err _ n => some (str n)
  | .errUnionErr t n => typed t s!".error {str n}"
  | .errUnionOk t v => typed t s!".ok {← constTerm c f v}"
  | .enumTag t n => do
    let some ty@(.enum name _ _ fields) := f.types[t]? | none
    let e ← named name
    match fields.find? (·.2 == n) with
    | some (tag, _) => some s!"{e}.{member ty tag}"
    | none => return s!"({e}.{helperLookup ty (c.structNames.map (·.2)) "mk"} (BitVec.ofInt {(← Sem.enumTag? f t).2} ({n})))"
  | .unionVal t k v => do
    let some ty@(.union name _ _ fields) := f.types[t]? | none
    let (m, p) ← fields[k]?
    let head := s!"{← named name}.{member ty m}"
    if f.types[p]? matches some .void then head else s!"({head} {← constTerm c f v})"
  | .agg t elems => do
    let parts ← elems.mapM (constTerm c f)
    match f.types[t]? with
    | some (.array ..) => typed t (vectorLit parts)
    | some (.vector ..) => typed t s!"⟨{vectorLit parts}⟩"
    | some (.tuple _) => typed t (tupleLit parts)
    | some .ioGroup => some "Zig.IoGroup.init"
    | some ty@(.struct _ _ fields) =>
      typed t s!"\{ {", ".intercalate ((c.fields ty fields).zipWith (s!"{·} := {·}") parts.toList)} }"
    | _ => none
  | v => ptrTerm? f v

/-- The arrays and vectors in the constant `v` that are in no other one, and `Io.Group.init`. -/
partial def constArrays (f : Func) (v : Val) : Array Val := match v with
  | .agg t elems => if isArray f t || isVector f t || f.types[t]? == some .ioGroup then #[v] else elems.flatMap (constArrays f)
  | .optSome _ v | .errUnionOk _ v | .unionVal _ _ v => constArrays f v
  | _ => #[]

/-- The array and vector constants of `f` that `arrayFacts` states. -/
def arrayConsts (f : Func) : List Val :=
  (((allInsts f.body).flatMap fun i => if storesConst f i then #[] else
      (i.op.effects.values ++ i.op.effects.places).flatMap (constArrays f)).filter
    fun v => (v.constTy?.bind (scalar? f)).isSome).toList.eraseDups

/-- An array constant without a generated term (`constTerm`) is outside the fragment: `arrayFacts` cannot state its value. -/
def arrayConstReason (c : StructCtx) (f : Func) : Except String Unit := do
  if (arrayConsts f).any (constTerm c f · |>.isNone) then
    throw "an operand outside the fragment: an array constant without a generated term"

/-- The constants among the flags operands of `f`'s calls of OS rows. -/
def osFlagConsts (f : Func) : List Val := ((osFlagVals f).filter fun v => !(v matches .inst _)).toList.eraseDups

/-- The 32 bits of the value `x` of the type `t`, as the generated call of an OS row has them (`FCtx.osCall`). `own`: an
enum's by the certificate's function (`enumDecls`), else by the generated one. -/
def osBitsTerm (c : StructCtx) (f : Func) (t : TyId) (own : Bool) (x : String) : Option String := do
  match ← f.types[t]? with
  | .int .. => some x
  | ty@(.enum n ..) =>
    let (_, lean) ← c.structNames.find? (·.1 == n)
    let bits := if own then s!"{enumName n}.bits" else s!"{c.ns}.{lean}.{helperLookup ty (c.structNames.map (·.2)) "toBits"}"
    some s!"({bits} {x})"
  | _ => some s!"(Zig.Packed.toBits {x})"

/-- The generated code must store by its bytes each constant that the semantics does (`storesConst`), and no other. -/
def constStoreReason (f : Func) (sh : CertShape) : Except String Unit := do
  let own := ((allInsts f.body).filter (storesConst f)).map (·.id)
  unless own == sh.constStores.map (·.1) do
    throw "a store of a constant that the translator and the semantics write differently"

/-- The term that the translator writes (`texts`, `CertShape.madeConsts`) for the constant that the instruction `x` of
`f` makes (`madeConsts`): what `x` itself is in the generated code, or the operand of a `ret`, `br` or call. -/
def madeText? (f : Func) (texts : Array (InstId × Nat × String)) (x : InstId) : Option String :=
  let text (i : InstId) (k : Nat) := (texts.find? fun (j, l, _) => j == i && l == k).map (·.2.2)
  text x 0 <|> (allInsts f.body).findSome? fun i => match i.op with
    | .ret (.inst y) | .br _ (.inst y) => if y == x then text i.id 0 else none
    | .call _ args => args.zipIdx.findSome? fun (a, k) => if a == .inst x then text i.id k else none
    | _ => none

/-- The bytes of the constants carried as bytes of `f` (`madeConsts`), as the kernel evaluates them (`madeFacts`). -/
def madeBytes (f : Func) : Std.HashMap InstId (Array Zig.Byte) :=
  (madeConsts f).foldl (init := {}) fun known (i, ks) =>
    let entries := ks.map fun k => (k.id, (known[k.id]?).map fun bs => (k.ty, Sem.Value.bytes bs))
    match Sem.Cert.bytes? (Sem.Cert.made f i entries) with
    | some bs => known.insert i.id bs
    | none => known

/-- A constant carried as bytes that something other than another constant reads must be a term of the translator. Not
so an argument for a parameter that no function reads (`unread`, by the callee and the index): the generated code passes
`Zig.undefArg`, and the run any bytes, which the constant must have. -/
def madeReason (f : Func) (texts : Array (InstId × Nat × String)) (unread : Val → Nat → Bool) : Except String Unit := do
  let made := madeConsts f
  if made.isEmpty then return
  let bytes := madeBytes f
  for i in allInsts f.body do
    if let .call callee args := i.op then
      for (a, k) in args.zipIdx do
        if let .inst x := a then
          if unread callee k && made.any (·.1.id == x) && !bytes.contains x then
            throw s!"inst {i.id}: an `undefined` argument of a type without bytes in the semantics"
  for i in allInsts f.body do
    if made.any (·.1.id == i.id) then continue
    let read := match i.op with
      | .call callee args => (args.zipIdx.filter fun (_, k) => !unread callee k).toList.map (·.1)
      | op => opVals op
    for x in instIdsOf read do
      if made.any (·.1.id == x) && (madeText? f texts x).isNone then
        throw s!"inst {i.id}: a constant carried as bytes that the translator does not write as one"

/-- What a step of `f` rewrites the instructions that make its constants carried as bytes by (`madeConsts`): the bytes
as the translator writes them, or for a constant that only others are made of, those that the instruction gives. -/
def madeFacts (c : StructCtx) (f : Func) (air : String) : Array String := Id.run do
  let made := madeConsts f
  if made.isEmpty then return #[]
  let texts := ((c.madeConsts.find? (·.1 == f.name)).map (·.2)).getD #[]
  let mut out := #[]
  for (i, ks) in made do
    let some op := printOp i.op | continue
    let inst := s!"⟨{i.id}, {i.ty}, {op}⟩"
    -- What `i` gives where the environment has the entries `e` at its operands.
    let gives (e : Inst → String) := s!"Cert.made {air} {inst} {list (fun k => s!"({k.id}, {e k})") ks.toArray}"
    let value := gives fun k => s!"some ({k.ty}, .bytes {air}_bytes{k.id})"
    let text := madeText? f texts i.id
    out := out ++ #[s!"def {air}_bytes{i.id} : Array Zig.Byte := {text.getD s!"Cert.bytesOf ({value})"}",
      s!"theorem {air}_made{i.id} (env : Env) : evalPure {air} env {inst} =\n    {gives (s!"env {·.id}")} :=\n" ++
        s!"  Cert.evalPure_made {list (toString ·.id) ks.toArray} rfl",
      s!"theorem {air}_value{i.id} : {value} =\n    pure (.bytes {air}_bytes{i.id}) :=\n" ++
        s!"  Cert.{if text.isSome then "made_bytes" else "made_bytesOf"} (by decide +kernel)"]
    if let some text := text then
      out := out.push s!"theorem {air}_text{i.id} : {text} = {air}_bytes{i.id} := rfl"
  let names (kind : String) (is : Array (Inst × List Inst)) := " ".intercalate (is.map (s!"{air}_{kind}{·.1.id}")).toList
  let all := s!"{names "made" made} {names "value" made} {names "text" (made.filter fun (i, _) => (madeText? f texts i.id).isSome)}"
  return out ++ #[s!"attribute [local air_sem ↓] {all}", s!"attribute [local air_sem high] {all}", ""]

/-- What a step of `f` rewrites its stores of constants by (`storesConst`): the store of the bytes, as the translator
writes it. A step opens a `@memset`, so its facts are of the item's dictionary, its bytes and the `Zig.memset`. -/
def constStoreFacts (c : StructCtx) (f : Func) (air : String) : Array String := Id.run do
  let stores := ((c.constStores.find? (·.1 == f.name)).map (·.2)).getD #[]
  let tys := instTys f
  let mut facts : Array (String × String × String) := #[]
  for i in allInsts f.body do
    let some (_, text) := stores.find? (·.1 == i.id) | continue
    let bytes := s!"({text} : Zig.MemM Unit)"
    match i.op with
    | .store _ v =>
      let some t := v.constTy? | continue
      facts := facts.push (s!"constStore{i.id} (p : Zig.Ptr) (al : Nat)",
        s!"storeConst {air} (some {t}) p al {printVal v} = {bytes}", "Cert.storeConst_bytes (by decide +kernel) p al")
    | .memset dst v =>
      let some t := (valTy? tys dst).bind (Sem.itemsTy? f) | continue
      let item := s!"Cert.itemBytes {air} {t} {printVal v}"
      facts := facts ++ #[(s!"itemDict{i.id}", s!"itemEnc? {air} {t} = some (Cert.itemDict {air} {t})",
          "Cert.itemEnc_dict (by decide +kernel)"),
        (s!"itemBytes{i.id}", s!"constBytes {air}.noBody (globalBlock {air}) true {t} {printVal v} = some ({item})",
          "Cert.constBytes_item (by decide +kernel)"),
        (s!"constStore{i.id} (p : Zig.Ptr) (n : BitVec 64) (al : Nat)",
          s!"@Zig.memset Value \{ Cert.itemDict {air} {t} with encode := fun _ => {item} } al p n (some .void) =\n      {bytes}",
          "Cert.memset_bytes (by decide +kernel) (by decide +kernel) p n al")]
    | _ => continue
  if facts.isEmpty then return #[]
  let all := " ".intercalate (facts.map fun (n, _) => s!"{air}_{(n.splitOn " ").head!}").toList
  return facts.map (fun (n, stmt, proof) => s!"theorem {air}_{n} :\n    {stmt} :=\n  {proof}") ++
    #[s!"attribute [local air_sem ↓] {all}", s!"attribute [local air_sem high] {all}", ""]

/-- The bits of the constant `v` as the flags of an OS row (`osBitsTerm`). -/
def osConstBits (c : StructCtx) (f : Func) (v : Val) : Option String := do
  osBitsTerm c f (← v.constTy?) false (← constTerm c f v)

/-- Constant flags of an OS row without a generated term are outside the fragment: `osFacts` cannot state their bits. -/
def osConstReason (c : StructCtx) (f : Func) : Except String Unit := do
  if (osFlagConsts f).any (osConstBits c f · |>.isNone) then
    throw "calls an OS primitive with constant flags that have no generated term"

/-- The functions of the certificate's program whose generated definition is in `Zig.MemM`: a parameter or result that is
carried as bytes counts with its own type, as in the program that the translator reads. A pointer is so in a parameter
that no function reads. -/
def genMemFuncs (program : Program) : Array String :=
  let own (f : Func) (t : TyId) := (Sem.carriedTy? f t).getD t
  let typed := program.funcs.map fun f => { f with params := f.params.map (own f), ret := own f f.ret }
  Program.memFuncs { program with funcs := typed }

/-- The step policy (`Program.ticked`) reads the certificate's program, and a generated function in `Zig.MemM` pays for
its loops and its recursion. So the two differ for a function that only a parameter carried as bytes puts there. -/
def tickReason (program : Program) (memFuncs : Array String) (f : Func) (sh : CertShape) : Except String Unit := do
  if memFuncs.contains f.name && !program.ticked f.name && (program.recursive f.name || !sh.loops.isEmpty) then
    throw "a loop or a recursion in a function that has memory only by a parameter that no function reads"

/-- Does every function that the call of `callee` in `f` runs leave its parameter `k` unread (`unreadParams`)? -/
def unreadAt (program : Program) (f : Func) (callee : Val) (k : Nat) : Bool :=
  let names := match callee with
    | .func n .. => #[n]
    | _ => indirectTargets program f
  !names.isEmpty && names.all fun n => (program.funcs.find? (·.name == n)).any (unreadParams · |>.contains k)

/-- The functions with a parameter of `unreadParams` whose certificate has no rule for it. -/
def unreadReason (f : Func) (sh : CertShape) (view : Bool) : Except String Unit := do
  let unread := unreadParams f
  if unread.isEmpty then return
  if view then throw "a slice parameter in a function without memory, and a parameter that no function reads carried as bytes"
  let args := (allInsts f.body).filterMap fun i => match i.op with
    | .arg k => if unread.contains k then some i.id else none
    | _ => none
  if sh.loops.any fun (_, caps) => caps.any fun (x, _) => args.contains x then
    throw "a loop that passes on a parameter that no function reads, carried as bytes"

/-- Split the functions into the certificate fragment (closed under calls, `calleesIn`) and the
others, each with a reason. `canonFired`: as in `emit`. A certificate is over the canonical AIR, so a function
that a Canon rewrite made without a theorem that binds it (`CanonCertificate.boundRel`) has none. -/
def fragment (program : Program) (structs : StructCtx) (spawn : CertSpawn) (device : Option DeviceContract) (shapes : Array (String × CertShape))
    (canonFired : Array (String × Array String × Array String)) :
    Array Func × Array (String × String) := Id.run do
  let funcs := program.funcs
  let concFuncs := program.concFuncs
  -- A concurrent function runs over memory too (`isView`).
  let memFuncs := genMemFuncs program ++ concFuncs
  let models : Std.HashMap String (Except String CertModel) := .ofList <|
    (program.modelNames.filter program.isModel).toList.map fun n => (n, certModel program n)
  let opens : Std.HashMap String (Except String CertModel) := .ofList <|
    (openTypes program).toList.map fun tn => (tn, certOpen program tn)
  let trustedOf : Std.HashMap String (Array String) := .ofList (canonFired.toList.map fun (n, fired, _) => (n, fired))
  -- Over all functions, not only those of the fragment: a law needs the function's body, and a function with a body is no
  -- registry model (`Program.isModel`) and no open function type. So below, a caller stays only if each callee with a law does, and the
  -- callees that the law uses. `errPlan` makes the same laws from the fragment, and fails if one is not there.
  let errSrc := errLaws (funcs.filter fun f => !isView f memFuncs) valueLocals
  let mut out : Array (String × String) := #[]
  let mut cands : Array (Func × Array String) := #[]
  for f in funcs do
    let trusted := (trustedOf[f.name]?).getD #[]
    let reason : Except String (Array String) :=
      if !trusted.isEmpty then .error s!"a canonicalizer step without a theorem ({", ".intercalate trusted.toList})"
      else match shapes.find? (·.1 == f.name) with
        -- Fail closed: without the emitter's shape, its locals and loops are unknown.
        | none => .error "no emitted certificate shape (`Emit.CertShape`)"
        -- The semantics' run of a body has no step for a split-off continuation, so no
        -- iteration lemma relates the parts to it.
        | some (_, sh) => if sh.split then .error "a split body (`<fn>.part<id>` definitions)" else
          (if concFuncs.contains f.name then concReason f spawn else pure ()) *>
          localReason f (memFuncs.contains f.name) errSrc >>= fun cs => do
            localsReason f sh
            if cs.isEmpty && !concFuncs.contains f.name && asksOracle f && !(startCells f).isEmpty then
              throw <| (if (selectorTys f).isEmpty then "a register local allocated in or after a loop" else "a labelled switch") ++
                " in a function with a call that no function of the program answers"
            arrayConstReason structs f
            AsmCert.reason device f
            osConstReason structs f
            constStoreReason f sh
            madeReason f sh.madeConsts (unreadAt program f)
            tickReason program memFuncs f sh
            unreadReason f sh (!concFuncs.contains f.name && isView f memFuncs)
            indirectReason program f
            pure (cs ++ indirectTargets program f)
    match reason with
    | .ok cs => cands := cands.push (f, cs)
    | .error e => out := out.push (f.name, e)
  -- A function with a viewed slice is certified at the call boundary (no fixpoint equation,
  -- `execFunc_viewCalls`). A view that passes its own slices on composes with it (`viewCallsOf`); a
  -- caller in `Zig.MemM` reads the slice itself (`callersCert`).
  let mut changed := true
  while changed do
    changed := false
    let funcs := cands.map (·.1)
    let callers := viewCallers (calleesIn program) funcs memFuncs
    let mut keep := #[]
    for (f, cs) in cands do
      let reason : Except String Unit := do
        for c in cs do
          let calls := if (callsIn f).contains c then s!"calls `{c}`" else s!"can call `{c}` through a pointer"
          -- `Program.fnTargets` has the functions of every pointer type of `f`, also of the types that it does not call
          -- (`Program.concFuncs` reads the calls). The certificate of a function in `Zig.ConcM` answers no call in `Zig.MemM`.
          if concFuncs.contains c && !concFuncs.contains f.name then
            throw s!"{calls}, a concurrent function, and is not concurrent itself"
          if funcs.any (·.name == c) then continue
          match models[c]? <|> opens[c]? with
          | some (.ok _) => pure ()
          | some (.error why) => throw s!"{calls}, {why}"
          | none => throw s!"{calls}, which is outside the fragment"
        for w in spawnsIn f do
          let some g := funcs.find? (·.name == w) | throw s!"spawns `{w}`, which is outside the fragment"
          unless (unreadParams g).isEmpty do throw s!"spawns `{w}`, which has a parameter that no function reads carried as bytes"
          if isView g memFuncs || callers.contains w then
            throw s!"spawns `{w}`, which has or passes on a slice that a function without memory reads"
          for (n, u, r) in futureResults f ++ spawn.futures.map fun (n, _, u, _, r) => (n, u, r) do
            unless n != w || sameResult u r g do
              throw s!"calls `{w}` by `Io.async`, whose result has no rule or another one at the call"
        for n in unionCalls f do
          if let some why := definedReason? funcs n then
            throw s!"calls `{n}` for a tagged union, {why}"
        -- The induction over a recursive clique (`CompleteEnv.least`) has no hypotheses about its values.
        if (isView f memFuncs || callers.contains f.name) && program.recursive f.name then
          if let some why := restricted? f then throw s!"a recursive function with a slice parameter, its own or a callee's, and a parameter of {why}"
          if (shapes.find? (·.1 == f.name)).any (assumesInLoop f ·.2) then
            throw "a recursive function with a slice parameter, its own or a callee's, and a loop over a tagged union or an error of a declared set"
        if isView f memFuncs then
          discard <| viewCallsOf funcs f
          -- The tagged unions that it passes are defined (`definedSteps`), as at any other caller.
          if let some g := funcs.find? fun g => cs.contains g.name && !(errParams g).isEmpty then
            throw s!"a function with a slice parameter that calls `{g.name}`, which has a parameter of a declared error set"
        else if callers.contains f.name then
          -- `Sem.run_congr` needs that every model does the same from memories up to reads (`ModelsCongr`).
          if cands.any fun (_, cs) => cs.any models.contains then
            throw "calls a function with a slice parameter in a program whose functions call a registry model (`Sem.ModelsCongr`)"
          -- `Sem.RelN` relates runs in `Zig.MemM`, where the generated caller reads the slice.
          unless memFuncs.contains f.name do
            throw "a function without memory calls a function with a slice parameter"
          if concFuncs.contains f.name then
            throw "a concurrent function calls, directly or through others, a function with a slice parameter"
          -- `callGen` answers a call only with arguments of the parameters' types (`argsOk`), which
          -- the Lean type of an error or a union does not say.
          if let some e := funcs.find? fun g => (cs.push f.name).contains g.name && !(errParams g).isEmpty then
            throw s!"calls a function with a slice parameter, and `{e.name}` has a parameter of a declared error set"
          if let some v := cs.find? fun c => funcs.any fun g => g.name == c && isView g memFuncs && returnsPtr g then
            throw s!"calls `{v}`, which has a slice parameter and returns a pointer"
      match reason with
      | .ok _ => keep := keep.push (f, cs)
      | .error e =>
        changed := true
        out := out.push (f.name, e)
    cands := keep
  pure (cands.map (·.1), out)

/-! ## Emission -/

/-- Ordinary compiler facts, not a proof interface. Indices refer to the actual imported
induction theorem's telescope; names are retained for named application in the existing
certificate producer. The emitted certificate is still checked by Lean's kernel. -/
private structure CompiledBinder where
  index : Nat
  name : String
  binder : String

private structure CompiledApprox extends CompiledBinder where
  member : String

private structure CompiledIH extends CompiledApprox where
  approxIndex : Nat

private structure CompiledStep extends CompiledBinder where
  approxs : Array CompiledApprox
  ihs : Array CompiledIH

private structure CompiledMotive where
  member : String
  motive : CompiledBinder
  adm : CompiledBinder
  step : CompiledStep

private structure CompiledFixed extends CompiledBinder where
  groupIndex : Nat

private structure CompiledInduction where
  name : String
  target : String
  fixed : Array CompiledFixed
  members : Array CompiledMotive

private structure CompiledMember where
  name : String
  params : Array (String × String)
  fixed : Array (Option Nat)

private structure CompiledGroup where
  members : Array CompiledMember
  numFixed : Nat
  inductions : Array CompiledInduction

private def compiledName (ns : String) (decl : EmittedDecl) : String :=
  (((s!"{ns}.{decl.name}").splitOn ".").foldl
    (fun name part => Lean.Name.str name (plainName part)) Lean.Name.anonymous).toString

private def compiledBinder (j : Lean.Json) : Except String CompiledBinder := do
  let index ← j.getObjValAs? Nat "index"
  let name ← j.getObjValAs? String "name"
  let binder ← j.getObjValAs? String "binder"
  unless !name.isEmpty && #["default", "implicit", "strict_implicit", "inst_implicit"].contains binder do
    throw "invalid compiler binder name/kind"
  pure { index, name, binder }

private def compiledStep (j : Lean.Json) : Except String CompiledStep := do
  let b ← compiledBinder j
  let approxs ← (← j.getObjValAs? (Array Lean.Json) "approxs").mapM fun a => do
    let binder ← compiledBinder a
    let member ← a.getObjValAs? String "member"
    pure ({ toCompiledBinder := binder, member } : CompiledApprox)
  let ihs ← (← j.getObjValAs? (Array Lean.Json) "ihs").mapM fun h => do
    let binder ← compiledBinder h
    let member ← h.getObjValAs? String "member"
    let approxIndex ← h.getObjValAs? Nat "approx_index"
    let approx : CompiledApprox := { toCompiledBinder := binder, member }
    pure ({ toCompiledApprox := approx, approxIndex } : CompiledIH)
  let indices := approxs.map (·.index) ++ ihs.map (·.index)
  unless indices.toList == (List.range indices.size) do
    throw "compiler step binders are missing, duplicated or out of order"
  unless approxs.size == ihs.size &&
      (approxs.map (·.member)).toList.eraseDups.length == approxs.size &&
      (ihs.map (·.member)).toList.eraseDups.length == ihs.size do
    throw "compiler step has duplicate or unmatched retained members"
  for h in ihs do
    unless approxs.any (fun a => a.member == h.member && a.index == h.approxIndex) do
      throw "compiler induction hypothesis does not match its approximation"
  pure { toCompiledBinder := b, approxs, ihs }

private def compiledGroups (metadata : Lean.Json) : Except String (Array CompiledGroup) := do
  (← metadata.getObjValAs? (Array Lean.Json) "fixpoint_groups").mapM fun group => do
    let numFixed ← group.getObjValAs? Nat "num_fixed"
    let members ← (← group.getObjValAs? (Array Lean.Json) "members").mapM fun member => do
      let name ← member.getObjValAs? String "name"
      let params ← (← member.getObjValAs? (Array Lean.Json) "params").mapM fun p => do
        pure (← p.getObjValAs? String "name", ← p.getObjValAs? String "binder")
      let fixed ← member.getObjValAs? (Array (Option Nat)) "fixed"
      unless params.size == fixed.size && fixed.countP Option.isSome == numFixed do
        throw s!"compiler permutation has the wrong arity for {name}"
      for k in [:numFixed] do
        unless fixed.countP (· == some k) == 1 do
          throw s!"compiler permutation is not a bijection for {name}"
      unless fixed.all (fun k => k.all (· < numFixed)) do
        throw s!"compiler permutation has an out-of-range fixed index for {name}"
      pure { name, params, fixed : CompiledMember }
    let names := members.map (·.name)
    unless !members.isEmpty && names.toList.eraseDups.length == names.size do
      throw "compiler fixpoint group is empty or has duplicate members"
    let inductions ← (← group.getObjValAs? (Array Lean.Json) "inductions").mapM fun induction => do
      let name ← induction.getObjValAs? String "name"
      let target ← induction.getObjValAs? String "target"
      unless names.contains target do throw "compiler induction targets another group"
      let fixed ← (← induction.getObjValAs? (Array Lean.Json) "fixed").mapM fun f => do
        let binder ← compiledBinder f
        let groupIndex ← f.getObjValAs? Nat "group_index"
        pure ({ toCompiledBinder := binder, groupIndex } : CompiledFixed)
      unless (fixed.map (·.groupIndex)).toList == List.range numFixed do
        throw "compiler induction is missing or duplicates a fixed parameter"
      let roles ← (← induction.getObjValAs? (Array Lean.Json) "members").mapM fun m => do
        let member ← m.getObjValAs? String "name"
        let motive ← compiledBinder (← m.getObjVal? "motive")
        let adm ← compiledBinder (← m.getObjVal? "adm")
        let step ← compiledStep (← m.getObjVal? "step")
        pure ({ member, motive, adm, step } : CompiledMotive)
      unless roles.map (·.member) == names do throw "compiler motive membership/order disagrees with EqnInfo"
      let indices := fixed.map (·.index) ++ roles.flatMap (fun m => #[m.motive.index, m.adm.index, m.step.index])
      unless indices.toList.eraseDups.length == indices.size &&
          indices.all (· < indices.size) do
        throw "compiler induction outer binders are missing or duplicated"
      for role in roles do
        unless role.step.approxs.all (fun a => names.contains a.member) &&
            role.step.ihs.all (fun h => names.contains h.member) do
          throw "compiler step retains a member outside its group"
      pure { name, target, fixed, members := roles : CompiledInduction }
    unless (inductions.map (·.target)).toList.eraseDups.length == names.size &&
        inductions.size == names.size do
      throw "compiler group is missing or duplicates an induction theorem"
    pure { members, numFixed, inductions : CompiledGroup }

private def compiledGroupFor (groups : Array CompiledGroup) (ns : String)
    (group : DeclGroup) : Except String CompiledGroup := do
  let fullName := compiledName ns
  let expected := group.members.map fullName
  let candidates := groups.filter fun compiled => compiled.members.any (fun m => expected.contains m.name)
  unless candidates.size == 1 do throw "missing or ambiguous compiler fixpoint group for emitted declarations"
  let some compiled := candidates[0]?
    | throw "missing compiler fixpoint group for emitted declarations"
  unless compiled.members.size == expected.size && compiled.members.all (fun m => expected.contains m.name) do
    throw "compiler fixpoint members disagree with the actual emitted declaration group"
  for decl in group.members do
    let some member := compiled.members.find? (·.name == fullName decl)
      | throw "missing actual emitted declaration in compiler metadata"
    for (name, _) in decl.params do
      unless member.params.countP (fun (actual, binder) => actual == name && binder == "default") == 1 do
        throw s!"compiler parameters do not identify emitted parameter {fullName decl}.{name}"
  pure compiled

/-- One certified function's signature pieces. -/
structure Sig where
  ret : Scalar
  ps : Array (Nat × Scalar)
  /-- The arguments `p<i>`, then the hypotheses `e<i>` (`errParams`) and `u<i>` (`unionParams`). -/
  binders : String
  encArgs : String
  argNames : String
  /-- The arguments of the generated definition: `p<i>`, and `Zig.undefArg` for a parameter of `unreadParams`, whose
  `p<i>` is the bytes of the run. -/
  genArgs : String
  /-- The names of the hypotheses `e<i>`: an argument of a declared error set is one of its errors, and one with such
  errors in it passes their test (`errTest`).
  The Lean type `Zig.ErrName` does not say so, and the semantics gives another error no meaning. -/
  errNames : List String
  /-- Their binders, each after a space. -/
  errBinders : String
  /-- The names of the hypotheses `u<i>`, after those of `errNames`: the argument `p<i>` that holds a tagged
  union is the decoding of its encoding, so its payload is defined. -/
  unionNames : List String
  /-- Their binders, each after a space. -/
  unionBinders : String

/-- The names `errNames` as further arguments of a theorem with `binders`. -/
def Sig.errArgs (s : Sig) : String := String.join (s.errNames.map (" " ++ ·))

/-- The names of all the hypotheses, as `errArgs`. -/
def Sig.hypArgs (s : Sig) : String := s.errArgs ++ String.join (s.unionNames.map (" " ++ ·))

/-- The hypotheses as rewrites. `↓`: before the simp set unfolds an encoding. -/
def Sig.hypRules (s : Sig) : List String := s.errNames ++ s.unionNames.map ("↓" ++ ·)

def sig (f : Func) : Sig :=
  let blank : Scalar := { lean := "", enc := fun _ => "", dec := fun _ => "", decVar := fun _ => "" }
  let ret := (retScalar? f f.ret).getD blank
  let unread := unreadParams f
  let ps := f.params.mapIdx fun i p =>
    let sc := (scalar? f p).getD ret
    (i, if unread.contains i then { sc with dec := fun _ => "Zig.undefArg" } else sc)
  let errs := (errParams f).toList
  let errBinders := String.join <| errs.map fun (i, t) => match f.types[t]? with
    | some (.errorSet (some names)) => s!" (e{i} : List.contains {list str names} p{i} = true)"
    | _ => s!" (e{i} : {errTest f t} p{i} = true)"
  let unions := (unionParams f).toList
  let unionBinders := String.join <| unions.map fun i => match ps[i]? with
    | some (_, sc) => s!" (u{i} : {sc.decT (sc.enc s!"p{i}")} = p{i})"
    | none => ""
  { ret, ps, errNames := errs.map fun (i, _) => s!"e{i}", errBinders,
    unionNames := unions.map (s!"u{·}"), unionBinders,
    binders := " ".intercalate (ps.toList.map fun (i, s) => s!"(p{i} : {s.lean})") ++ errBinders ++ unionBinders,
    encArgs := ", ".intercalate (ps.toList.map fun (i, s) => s.enc s!"p{i}"),
    argNames := " ".intercalate (ps.toList.map fun (i, _) => s!"p{i}"),
    genArgs := " ".intercalate (ps.toList.map fun (i, _) => if unread.contains i then "Zig.undefArg" else s!"p{i}") }

/-- The rules by which `simp` has a test of errors in the form that the steps have it in. -/
def errRules : String := "air_sem, Bool.and_eq_true"

/-- The tactic line that gives the hypotheses `e<i>` of `f`, those in `names`, the form of the test in `argsOk`. -/
def errNormal (f : Func) (names : List String := (sig f).errNames) : Array String :=
  if names.isEmpty then #[] else
  let bare := (errParams f).all fun (i, t) => !names.contains s!"e{i}" || f.types[t]? matches some (.errorSet _)
  #[s!"  simp only [{if bare then "List.contains_cons, List.contains_nil, Bool.or_false" else errRules}] at {" ".intercalate names}"]

/-- Tactic lines that turn a hypothesis `h : argsOk air f.params args` into concrete
`args = [enc v0, …]` (`argsOk_cons`/`valOk_*`), leaving the decoded `v<i>`. -/
def invertArgs (f : Func) (air : String) (indent : String) : Array String := Id.run do
  let paramList := "[" ++ ", ".intercalate (f.params.toList.map toString) ++ "]"
  let mut out := #[s!"{indent}replace h : argsOk {air} {paramList} args = true := h"]
  for (_, i) in f.params.zipIdx do
    out := out.push s!"{indent}obtain ⟨v{i}, args, rfl, h{i}, h⟩ := argsOk_cons h"
  out := out.push s!"{indent}obtain rfl := argsOk_nil h"
  for (p, i) in f.params.zipIdx do
    let some sc := scalar? f p | continue
    -- `valOkIn` also bounds the length of a slice (`sliceFits`), which the test of a pointer (`valOk`) does not say; the
    -- two are equal by `rfl` at 64-bit pointers.
    let bounded := f.dialect.ptrBytes != 8 && f.types[p]? matches some (.ptr ..) && !slice32 f p
    out := out.push s!"{indent}replace h{i} : {sc.ok air s!"v{i}"} := {if bounded then s!"(Bool.and_eq_true_iff.mp h{i}).2" else s!"h{i}"}"
    if hasDeclaredErr f p && !(f.types[p]? matches some (.errorSet _)) then
      out := out.push s!"{indent}have e{i} := ({air}_typedOn{p} {argFuel f p}).arg h{i}"
    if hasUnion f p then
      out := out.push s!"{indent}have u{i} := congrArg (fun v => {sc.decT "v"}) ({sc.inv air s!"h{i}"}).symm"
    out := out.push s!"{indent}rw [{sc.inv air s!"h{i}"}]"
  for (i, t) in errParams f do
    if f.types[t]? matches some (.errorSet _) then out := out.push s!"{indent}have e{i} := valOk_err_contains h{i} rfl"
  out

/-- After `invertArgs`: the decoded arguments as variables `p<i>`, those with a hypothesis `u<i>` alone if
`all` is not set. -/
def generalizeArgs (f : Func) (indent : String) (all : Bool := true) : Array String :=
  let (unions, errs) := (unionParams f, errParams f)
  (sig f).ps.filterMap fun (i, sc) =>
    let union := unions.contains i
    let err := if errs.any (·.1 == i) then s!" e{i}" else ""
    if all || union then some s!"{indent}generalize {sc.decVar i} = p{i}{if union then s!" at u{i}{err} ⊢" else ""}" else none

/-- The arguments of `f_step` after `generalizeArgs f _ false`. -/
def stepArgs (f : Func) : String :=
  let (s, unions) := (sig f, unionParams f)
  " ".intercalate (s.ps.toList.map (fun (i, sc) => if unions.contains i then s!"p{i}" else sc.decVar i) ++
    s.errNames ++ s.unionNames)

/-- What a step runs in: no memory, `Zig.MemM`, or a call in `Zig.ConcM`, whose rule is of the tree (`Returns`). -/
inductive DefinedRun where
  | pure | mem | conc
  deriving BEq

/-- How a step knows that the tagged union in its result is defined, or that the errors there are of their declared
sets: `rule` gives it from the equation of the run
(`Air2Lean/SemDefined.lean`), for a result with `wraps` (`wrapsOf`) around the payload. -/
structure DefinedStep where
  run : DefinedRun
  wraps : List Bool
  rule : String
  /-- The rule says instead that the result passes the test of its errors (`errTest`). -/
  errs : Bool := false
  /-- The rule that the result passes that test too, for a result with both laws. -/
  also : Option String := none
  /-- The function that the step calls. -/
  callee : Option String := none

/-- How the certificate runs a function: in `Zig.MemM` (the generated code runs over the same
memory) or without memory (`Zig.M`), possibly with views of its slice parameters (`ViewParam`). -/
structure RunMode where
  mem : Bool
  /-- A concurrent function (`Zig.ConcM`): the spawn-target type of the program. Its statements are
  equations of trees, with no start memory `m`. -/
  conc : Option String := none
  views : Array ViewParam := #[]
  /-- The `Ctx.view` term of the run. -/
  view : String := "(fun _ => none)"
  /-- A view that calls certified functions: `viewGen m₀` answers it, from the items that
  `Zig.readSlice` reads from `m₀` (`ViewParam.read`). -/
  viewCalls : Bool := false
  /-- The oracle that answers the calls of a function without a view. -/
  answers : String := "gen"
  /-- The function's `ResultSteps`. -/
  results : Array DefinedStep := #[]

/-- The options of every `simp` call of a concurrent function's step. `simp` leaves out the proof of a
rewrite by `rfl`; the kernel then finds it again at each of the nested binds around it, in time
exponential in their number. -/
def explicitProofs : String := " (implicitDefEqProofs := false)"

def RunMode.simpOpt (rm : RunMode) : String := if rm.conc.isSome then explicitProofs else ""

/-- The slice `s` has the `items` in `m₀`, as `viewGen` reads them. -/
def ViewParam.reads (v : ViewParam) (s items : String) : String :=
  s!"readAt m₀ ({v.readSlice (v.slice s)}) = pure {items}"

/-- The hypothesis `r<i>` that the slice `s` has the items `a<i>`. -/
def ViewParam.read (v : ViewParam) (s : String) : String :=
  s!"(r{v.idx} : {v.reads s s!"a{v.idx}"})"

/-- The hypothesis `ho<i>` that every item is defined. -/
def ViewParam.defined (v : ViewParam) : String :=
  s!"(ho{v.idx} : ∀ x ∈ a{v.idx}, {v.sc.decT (v.sc.enc "x")} = x)"

/-- What a view function assumes of the items of the slice `s` beside their count: their read when it calls
(`viewCalls`), which has `ViewParam.defined` as a consequence (`definedItems`), and otherwise that. -/
def ViewParam.known (v : ViewParam) (viewCalls : Bool) (s : String) : String :=
  if viewCalls then " " ++ v.read s else if v.unions then " " ++ v.defined else ""

/-- The proof of `ViewParam.known`. -/
def ViewParam.knownArg (v : ViewParam) (viewCalls : Bool) : String :=
  if viewCalls then s!" r{v.idx}" else if v.unions then s!" ho{v.idx}" else ""

/-- `ViewParam.defined` of the slices `views` from the hypothesis `read` that the caller read them, by `rule`. -/
def definedItems (views : Array ViewParam) (air rule : String) (read : ViewParam → String) (items : ViewParam → String := (s!"a{·.idx}")) :
    Array String :=
  (views.filter (·.unions)).map fun v =>
    s!"have ho{v.idx} : ∀ x ∈ {items v}, {v.sc.decT (v.sc.enc "x")} = x := {rule} {air}_range{v.item} {read v}"

/-- Source and capture metadata of one extracted loop. Equality certificates and
completeness motives use the same capture, cell and enclosing-exit context. -/
structure LoopCertData where
  inst : Inst
  body : Array Inst
  blocks : List InstId
  parents : List InstId
  caps : Array (InstId × String)
  cells : Array InstId
  /-- `body` as the certificate prints it (`printBodyOrThrow`): of a labelled switch, its cases and its `else`. -/
  printed : List String
  /-- The labelled switches around the loop: an exit to one of them has written its selector in the interpreter's
  frame, and not in the generated state. -/
  outer : Array InstId

/-- Is the loop that of a labelled switch? -/
def LoopCertData.labelled (info : LoopCertData) : Bool := info.inst.op matches .loopSwitchBr ..

/-- One round of the loop, `Sem.execLoop`'s or `Sem.execDispatch`'s iteration. -/
def LoopCertData.round (info : LoopCertData) (ctx : String) : String :=
  let printed := " ".intercalate info.printed
  if info.labelled then s!"(execRound {ctx} {info.inst.id} {printed} env)"
  else s!"(execIteration {ctx} (Array.toList {printed}) env)"

/-- The loop of the interpreter, its body the term `parts` (default: as printed). -/
def LoopCertData.run (info : LoopCertData) (ctx : String) (parts : List String := info.printed) : String :=
  s!"({if info.labelled then "execDispatch" else "execLoop"} {ctx} {info.inst.id} {" ".intercalate parts} env)"

/-- The variables for the parts of the body with their types, so that a step finds the loop by its id. -/
def LoopCertData.parts (info : LoopCertData) : List (String × String) :=
  if info.labelled then [("B", "Array SwitchCase"), ("D", "Array Inst")] else [("B", "Array Inst")]

def LoopCertData.partBinders (info : LoopCertData) : String :=
  " ".intercalate (info.parts.map fun (x, t) => s!"({x} : {t})")

def LoopCertData.partHyps (info : LoopCertData) : String :=
  " ".intercalate (info.parts.zipWith (fun (x, _) text => s!"(h{x} : {x} = {text})") info.printed)

def LoopCertData.substParts (info : LoopCertData) : String :=
  "subst " ++ " ".intercalate (info.parts.map fun (x, _) => s!"h{x}")

/-- The tactic that opens the interpreter's loop. -/
def LoopCertData.unfold (info : LoopCertData) : String :=
  if info.labelled then "rw [execDispatch_eq]" else "unfold execLoop"

/-- The exits of the interpreter's loop (`Sem.execLoop_ok`, `Sem.execDispatch_ok`). -/
def LoopCertData.exitsOk (info : LoopCertData) : String :=
  let wf := "(by simp [wfBody, wfInst, wfCases])"
  if info.labelled then s!"(execDispatch_ok _ {info.inst.id} _ _ env {info.blocks} {info.parents} {wf} {wf})"
  else s!"(execLoop_ok _ {info.inst.id} _ env {info.blocks} {info.parents} {wf})"

/-- In a prong with a loop of a `switch` on an enum, the state is the generated one with the case's selector: `split` puts
the case into the state only if its fields are variables. -/
def LoopCertData.openState (info : LoopCertData) (f : Func) (inner : Bool) : Array String :=
  if info.labelled && inner && enumSwitch f then #["  cases s"] else #[]

/-- The write that an exit of the loop stands for (`Sem.settle`), if there is an enclosing labelled switch. -/
def LoopCertData.pend? (info : LoopCertData) (d : String) : Option String :=
  if info.outer.isEmpty then none else some s!"pend_{d}_{info.inst.id}"

/-- The state after the loop's result `(e, s)`, as the interpreter has it. -/
def LoopCertData.settled (info : LoopCertData) (d e s : String) : String :=
  match info.pend? d with | some p => s!"({p} {e} {s})" | none => s

/-- The map of a result `(exit, state)` of the generated loop to the interpreter's. -/
def LoopCertData.resMap (info : LoopCertData) (d enc F : String) : String :=
  match info.pend? d with | some p => s!"exitRes {enc} {F} {p}" | none => s!"mapRes {enc} {F}"

/-- The library rule `rule` of loops, up to the writes of the exits if there are any (`Air2Lean/SemDispatch.lean`). `pre`
and `post`: its arguments before and after the round's lemma. -/
def LoopCertData.rule (info : LoopCertData) (rule d again enc F pre body post : String) : List String :=
  let n := info.inst.id
  let ha := "(by intro e; cases e <;> rfl)"
  match info.pend? d with
  | none => [s!"exact {rule} _ _ (Exit.again {n}) {again} {enc} {F}{pre}", s!"  {body}", s!"  {ha} {post}"]
  | some p => [s!"exact {rule}_exit (a₁ := Exit.again {n}) (a₂ := {again}) (enc := {enc}) (F := {F}) (P := {p})",
      s!"  {ha} (by intro e s h; cases e <;> first | rfl | cases h){pre}", s!"  {body} {post}"]

/-- `rule` for a loop whose rounds keep the property of `name` (`Held.d`), from the states that have it (`hs`). `round`:
that they do. -/
def LoopCertData.heldRule (info : LoopCertData) (rule name d again enc F round body post : String) : List String :=
  let n := info.inst.id
  let (p, hPI, hP) := match info.pend? d with
    | none => ("(fun _ s => s)", "(fun _ _ _ hs => hs)", "(fun _ _ _ => rfl)")
    | some p => (p, s!"(by intro e s he hs; cases e <;> first | exact hs | (dsimp only [held_{name}, heldExit_{name}, {p}] at he hs ⊢; simp only [he, hs, and_self]))",
        "(by intro e s h; cases e <;> first | rfl | cases h)")
  [s!"exact {rule}_held (a₁ := Exit.again {n}) (a₂ := {again}) (enc := {enc}) (F := {F}) (P := {p}) (J := heldExit_{name}) (I := held_{name})",
   s!"  {round} {hPI}", s!"  (by intro e; cases e <;> rfl) {hP}", s!"  {body} hs {post}"]

private def loopCertDatum (sh : CertShape) (regs : Array InstId)
    (ctx : Inst × Array Inst × List InstId × List InstId) : Except String LoopCertData := do
  let (inst, body, blocks, parents) := ctx
  let what := s!"loop {inst.id}"
  let printed ← match inst.op with
    | .loopSwitchBr _ cs e => do
      let some cases := printCases cs | throw s!"{what}: an instruction the certificate printer does not print"
      pure [cases, ← printBodyOrThrow what e]
    | _ => do pure [← printBodyOrThrow what body]
  pure { inst, body, blocks, parents, printed
         caps := ((sh.loops.find? (·.1 == inst.id)).map (·.2)).getD #[]
         -- An `alloc` in the body binds its own address.
         cells := (cellsIn regs body).filter fun a => !(allInsts body).any (·.id == a)
         outer := (parents.filter sh.dispatches.contains).toArray }

def loopCertData (f : Func) (sh : CertShape) (regs : Array InstId) :
    Except String (Array LoopCertData) :=
  ((loopCtx [] [] f.body).reverse).mapM (loopCertDatum sh regs)

def loopTypes (f : Func) : Std.HashMap InstId TyId :=
  (allInsts f.body).foldl (fun m i => m.insert i.id i.ty) {}

def loopScalar (f : Func) (tys : Std.HashMap InstId TyId) (blank : Scalar) (k : InstId) : Scalar :=
  ((tys[k]?).bind (scalar? f)).getD blank

def loopCellScalar (f : Func) (tys : Std.HashMap InstId TyId) (blank : Scalar) (a : InstId) : Scalar :=
  let ty? := (tys[a]?).bind (Sem.pointee? f) <|> ((selectorTys f).find? (·.1 == a)).map (·.2)
  (ty?.bind (scalar? f)).getD blank

def loopField (sh : CertShape) (a : InstId) : String :=
  ((sh.fields.find? (·.1 == a)).map (·.2)).getD s!"local{a}"

/-- Encode the actual generated locals into the arbitrary reference frame. No fresh
environment or frame replaces the caller's capture and cell hypotheses. -/
def loopFrame (sh : CertShape) (regs : Array InstId) (cellScalar : InstId → Scalar)
    (st locals : String) : String :=
  regs.foldl (init := st) fun acc a =>
    s!"(Frame.setCell {acc} {a} (some {(cellScalar a).enc s!"{locals}.{loopField sh a}"}))"

def loopState (sh : CertShape) (regs : Array InstId) (cellScalar : InstId → Scalar)
    (localsTy st : String) : String :=
  let fs := (regs.map fun a =>
      s!"{loopField sh a} := {(cellScalar a).decT s!"({st}.cell {a})"}") ++
    sh.escaping.map fun e => s!"{loopField sh e} := Value.toPtr (env.val {e})"
  if fs.isEmpty then s!"(default : {localsTy})"
  else "{ (default : " ++ localsTy ++ ") with " ++ ", ".intercalate fs.toList ++ " }"

/-- The options of the `simp` call of a step. One step can need more than the default limit (100000): the
values of a struct or an array repeat in every state after them, and an optional parameter's in every read. -/
def stepOpt (opt : String := "") : String := opt ++ " (maxSteps := 2000000)"

/-- The deepest nesting of parentheses in the term `text`. -/
def nesting (text : String) : Nat :=
  (text.foldl (init := (0, 0)) fun (depth, deepest) c =>
    if c == '(' then (depth + 1, max deepest (depth + 1)) else (if c == ')' then depth - 1 else depth, deepest)).2

/-- The recursion depth of the definition of the quoted `term`: one level per list element, so the constant of a vector
of 300 lanes is past the default depth. -/
def deepOption (term : String) : String :=
  let depth := nesting term
  if depth ≤ 100 then "" else s!"set_option maxRecDepth {512 + 8 * depth} in\n"

/-- The levels, in units of 8, that a comparison of names takes: some for each character. A name of up to 100 stays
within the default depth. -/
def nameLevels (names : Array String) : Nat :=
  let longest := names.foldl (fun n s => max n s.length) 0
  if longest ≤ 100 then 0 else 2 * longest

/-- The most parts of an aggregate in the constant `v`. -/
partial def constItems (v : Val) : Nat := match v with
  | .agg _ es => es.foldl (fun n e => max n (constItems e)) es.size
  | .optSome _ v | .errUnionOk _ v | .unionVal _ _ v => constItems v
  | _ => 0

/-- The most parts of an aggregate constant in `insts`: a step goes a few levels deeper for each. -/
def longestConst (insts : Array Inst) : Nat :=
  insts.foldl (fun n i => (i.op.effects.values ++ i.op.effects.places).foldl (fun n v => max n (constItems v)) n) 0

/-- The recursion depth for a constant of `items` parts. -/
def itemsOption (items : Nat) : String :=
  if items ≤ 32 then "" else s!"set_option maxRecDepth {512 + 16 * items} in\n"

/-- The budget of the step of `f`, or of one iteration of a loop of it with the instructions `insts`. Every
state after the entry has the frees of all stack blocks at its returns, so the cost of a normalization grows
with their number, with the length of the body, and with its branches, as each one has a copy of what follows
it: Lean's default for each block, for each branch, for each 4 instructions and for the rest. `simp` goes one
binder deeper for each instruction, so a body of more than 64 also gets a recursion depth for its length, which is
at least the depth for the names in it, as does one with a long constant (`longestConst`). -/
def stepBudget (f : Func) (insts : Array Inst := allInsts f.body) : Array String :=
  let branches := insts.filter (·.op matches .condBr .. | .switchBr .. | .loopSwitchBr ..)
  let units := (Sem.slotsOf f).length + branches.size + insts.size / 4
  (if units == 0 then #[] else #[s!"set_option maxHeartbeats {200000 * (units + 1)} in"]) ++
    if insts.size ≤ 64 && longestConst insts ≤ 64 then #[] else
      #[s!"set_option maxRecDepth {512 + 8 * max (2 * max insts.size (longestConst insts)) (nameLevels ((callsIn f).push f.name))} in"]

def hasTry (f : Func) : Bool := (allInsts f.body).any (·.op matches .«try» .. | .tryPtr ..)

/-- Is a `try` of `f` on a parameter? -/
def paramTry (f : Func) : Bool :=
  let insts := allInsts f.body
  insts.any fun i => match i.op with
    | .«try» (.inst x) _ => insts.any fun j => j.id == x && (j.op matches .arg _)
    | _ => false

/-- The rule that unfolds the generated definition `gen` of `f`: a definition that is one `match` on a
parameter has an equation per constructor, and only its `eq_def` rewrites it at a variable. -/
def unfoldName (f : Func) (gen : String) : String := if enumSwitch f || paramTry f then gen ++ ".eq_def" else gen

/-- The first alternatives of the closing of a step of `f` (`closeAlts`) where the generated code checks a bound
that the AIR does not have (`boundsReason`): each branch and each result of `numLaws` that returns gives its
inequality, and a check that these decide goes away. `with_reducible`: the result of any other step (a read of a
slice) is no sum, and unfolding it to find out is slow. `conc`: the step is one of trees (`Air2Lean/SemConc.lean`),
where a pure step and a check are lifted. Unfolding two trees that differ goes as deep as the function is long, and no
alternative after a recursion limit is tried, so there every alternative is reducible (`closeAlts`). -/
def boundsStep (f : Func) (conc : Bool) : Array String :=
  if !checksBounds f then #[] else
  let nums := "BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod"
  let simpOnly (rules : String) := s!"simp (config := \{ failIfUnchanged := false }) only [{rules}]"
  let at_ := simpOnly s!"le_toNat, lt_toNat, eq_toNat, {nums}" ++ " at h"
  let (done, count, congr) := if conc then ("Zig.CNorm.liftMem_pure", "memcpy_countC", "bind_congr_pureC")
    else ("StateT.run_pure", "memcpy_count", "bind_congr_result")
  let refine := if conc then "with_reducible refine" else "refine"
  -- The bound is a goal of its own: only the rewrite knows its numbers.
  let drop (rule : String) :=
    s!"    | (rw [{rule} ?bound]; (case bound => {simpOnly nums}; omega); simp only [{done}, pure_bind])"
  let results := " | ".intercalate ((numLaws f).map fun law => s!"(with_reducible replace h := {law} h; {at_})")
  -- The counts of a 32-bit target are widened (`memcpyOf_32`), and only the goal has both.
  let counts := s!"(case count => {simpOnly (if narrowPtr f then s!"toNat_wide32, {nums}" else nums)}; omega)"
  -- Reducible, a copy that is the last step of a tree is no bind.
  let last := if conc then #[s!"    | (with_reducible refine {count}_map ?count ..; {counts})"] else #[]
  #[drop "checkSliceEnd_of", drop "checkCopyLen_of"] ++ last ++ #[
    if narrowPtr f then s!"    | ({refine} ({count} ?count ..).trans (bind_congr fun _ => ?_); {counts})"
      else s!"    | ({refine} ({count} (by omega) ..).trans ?_)",
    s!"    | ({refine} {congr} fun _ h => ?_; first | {results})",
    s!"    | ({refine} ite_congr rfl (fun h => ?_) fun h => ?_ <;> {at_})"]

/-- At Sema's check of a shift count, the rules for the branch `h` where it holds: the semantics' check holds too. One
group for each width, the smallest first: the check of a count against a width is none for a smaller one. -/
def shiftRules (f : Func) : Array String :=
  let widths : Array Nat := (allInsts f.body).filterMap fun i => do
    guard (shiftCheck? f i == some true)
    let .int _ w ← f.types[i.ty]? | none
    return w
  (widths.toList.eraseDups.toArray.qsort (fun v w => decide (v < w))).map fun w =>
    s!"shlChk_lt (n := {w}) h (by decide), shrChk_lt (n := {w}) h (by decide)"

/-- The types with a tagged union that `f` loads from memory: the step after such a load knows that each payload in the
value is defined. -/
def loadedUnions (f : Func) : Array TyId := ((readTys f).filter (hasUnion f)).toList.eraseDups.toArray

/-- The alternatives of `closeAlts` at a load that nothing reads (`Air2Lean/SemDiscard.lean`): the copy is in the state
of the rest, which reads it nowhere. The sides of an `enumSwitch` are swapped (`flatStep`). -/
def discardAlts (f : Func) (conc : Bool) : Array String :=
  if !hasCarried f then #[] else
  let rule (name vars : String) :=
    let term := if enumSwitch f then s!"({name} fun {vars} => Eq.symm ?_).symm" else s!"{name} fun {vars} => ?_"
    s!"    | (with_reducible refine {term}; try dsimp only)"
  if conc then #[rule "discard_congrC" "_"] else #[rule "discard_congr" "_ _", rule "discard_congr_map" "_ _"]

/-- The proof that an argument passes the test of its errors, from the hypotheses before it. -/
def errHyp : String := s!"(by first | assumption | simp only [*, {errRules}, and_self])"

/-- The tactics that prove that a value is defined, from the hypotheses before it. `set`: the simp set of the step, whose
hypotheses go before the rules that unfold an encoding (`↓`). -/
def definedTacs (set : String := "") : String :=
  s!"first | assumption{if set.isEmpty then "" else s!" | (simp only [{set}]; done)"} | simp only [*, air_sem]"

/-- The proof that a value is defined (`definedTacs`). -/
def definedHyp (set : String := "") : String := s!"(by {definedTacs set})"

/-- `definedHyp` in a proof with the hypotheses of `s`: an argument, or a part of one (`<S>.defined_<i>`). -/
def Sig.definedHyp (s : Sig) : String :=
  _root_.Air2Lean.Certificate.definedHyp (if s.unionNames.isEmpty then "" else ", ".intercalate (s.unionNames.map ("↓" ++ ·) ++ ["air_sem"]))

/-- The steps of `f` that load a tagged union or take one out of a defined value, and those that take an error of a
declared set out of a tagged union. `air`: the name of its AIR. -/
def definedSteps (f : Func) (air : String) : Array DefinedStep := Id.run do
  let definedHyp := (sig f).definedHyp
  let mut out := (loadedUnions f).map fun t => { run := .mem, wraps := wrapsOf f t, rule := s!"{air}_loaded{t}" }
  for t in structTys f do
    let some (.union n _ _ fields) := f.types[t]? | continue
    for ((_, p), k) in fields.zipIdx do
      let errs := if hasDeclaredErr f p then some s!"{unionName n}.gotErrs_{k} {errHyp}" else none
      let step : DefinedStep := { run := .pure, wraps := wrapsOf f p, rule := s!"{unionName n}.got_{k} {definedHyp}" }
      if hasUnion f p then out := (if errs.isSome then out.push { step with also := errs } else out).push step
      else if let some rule := errs then out := out.push { step with rule, errs := true }
  for (_, t) in reprCasts f do
    if hasUnion f t then out := out.push { run := .pure, wraps := wrapsOf f t, rule := s!"reprCast_range {air}_range{t}" }
  for i in allInsts f.body do
    unless hasUnion f i.ty do continue
    let some sc := scalar? f i.ty | continue
    let rule (name : String) : DefinedStep := { run := .pure, wraps := wrapsOf f i.ty, rule := s!"{name} (g := {sc.encF}) (d := {sc.decF}) {definedHyp}" }
    match i.op with
    | .optPayload _ => out := out.push (rule "optPayload_ok")
    | .errPayload _ => out := out.push (rule "unwrapPayload_ok_of")
    | .arrayElemVal .. => out := out.push { rule "" with rule := s!"vindex_undo (enc := {sc.encF}) (dec := {sc.decF}) {definedHyp}" }
    | _ => pure ()
  for v in (viewParams f).toOption.getD #[] do
    if v.unions then out := out.push { run := .pure, wraps := [], rule := s!"index_ok ho{v.idx}" }
  return out

/-- After a step whose result `r` is defined, by `h`: each case of the optionals and error unions around the union is a
goal of its own, and that of the union rewrites by `h`. `simp`: the call with these lemmas before the simp set. -/
def DefinedStep.finish (s : DefinedStep) (simp : String → String) : String :=
  if s.errs then
    -- At a case without an error the test goes away.
    let known := s!"(try simp only [{errRules}] at h); (first | {simp "h, "} | {simp ""})"
    if s.wraps.isEmpty then known else s!"rcases r with {s.wraps.foldr (fun _ p => s!"(_ | {p})") "_"} <;> ({known})"
  else
  -- At a case without an error `he` goes away.
  let (test, close) := if s.also.isNone then ("", simp) else
    (s!"(try simp only [{errRules}] at he); ", fun hyps => s!"(first | {simp s!"{hyps}he, "} | {simp hyps})")
  let known (h : String) := s!"replace h := {h}; (try dsimp only at h); {test}{close "↓h, "}"
  if s.wraps.isEmpty then known "h" else
    let pat := s.wraps.foldr (fun _ p => s!"(_ | {p})") "_"
    let h := s.wraps.foldl (fun h w => s!"({if w then "Option.some" else "Except.ok"}.inj {h})") "h"
    -- The other cases have no union: `replace` fails there.
    s!"rcases r with {pat} <;> first | ({known h}) | ({test}{close ""})"

/-- `h`, the equation of a run whose result is `r`, says that `r` is defined. Reducible: a rule of another call would
unfold both functions. -/
def DefinedStep.known (s : DefinedStep) : String :=
  let have_ (h rule : String) := s!"(with_reducible_and_instances {h} := {if s.run == .conc then s!"h _ ({rule})" else s!"{rule} h"})"
  (s.also.map fun rule => s!"(try {have_ "have he" rule}); ").getD "" ++ have_ "replace h" s.rule

/-- The alternatives of `closeAlts` at the step `s`. `same`: also where the step is the last one of an equation
`f <$> x = x` or `f <$> x = g <$> x` (`resultCert`). -/
def DefinedStep.alts (s : DefinedStep) (set opt : String) (conc same : Bool) : Array String :=
  let simp (hyp : String) := s!"simp (config := \{ failIfUnchanged := false }){stepOpt opt} only [{hyp}{set}]"
  let (kind, intro) := match s.run, conc with
    | .pure, false => ("result", "intro r h")
    | .mem, false => ("result", "rintro ⟨r, _⟩ h")
    | .pure, true => ("pureC", "intro r h")
    | .mem, true => ("memC", "rintro r ⟨_, _, h⟩")
    | .conc, _ => ("treeC", "intro r h")
  let alt (start : String) := s!"    | ({start}; {intro}; {s.known}; {s.finish simp})"
  let bind := #[alt s!"refine bind_congr_{kind} ?_"]
  -- `flatStep` swaps the sides of an `enumSwitch`.
  let last (by_ : String) := if same then
    #[alt s!"({by_}first | refine map_self_{kind} ?_ | refine Eq.symm (map_self_{kind} ?_) | refine map_congr_{kind} ?_)"] else #[]
  -- In `Zig.ConcM` the rule of a bind also applies to `f <$> x = g <$> x`, a map unfolded to a bind, which `simp` does not close.
  (if conc then last "with_reducible_and_instances " else #[]) ++ bind ++ last ""

/-- The last alternatives of the `repeat (first …)` that closes a normalized step (`set`: its simp
set): equal binds, equal branches (a loop after an early return is in one), at a `try` the two
cases of its error union, a called function's answer, and the cases of an `enumSwitch`. The value and memory
of a bind are two variables at a `try`: `split` then puts the case of the value into both sides. The first alternative before these is a
syntactic `rfl`: unfolding two sides that differ is slow, so the unrestricted one is the last. -/
def closeAlts (f : Func) (set : String) (opt : String := "") (air : String := "") (conc : Bool := false)
    (calls : Array DefinedStep := #[]) (same : Bool := false) (tasks : List String := []) (loops : Array String := #[]) :
    Array String :=
  -- As in `boundsStep`.
  let refine := if conc && checksBounds f then "with_reducible refine" else "refine"
  let branch := s!"    | ({refine} ite_congr rfl (fun _ => ?_) fun _ => ?_)"
  let bind := s!"    | ({refine} bind_congr fun _ => ?_)"
  -- A `try` on a carried error union, which `Sem.carryProgram` writes as an `is_err`.
  let isErr := !conc && (partReads f).any (·.1.op matches .isErr _)
  loops ++ boundsStep f conc ++
  (shiftRules f).map (fun rules =>
    s!"    | (refine ite_congr rfl (fun h => ?_) fun _ => ?_; simp{stepOpt opt} only [{rules}, {set}])") ++
  discardAlts f conc ++
  -- The store of a future needs that the result of its task has a declared error (`<fn>_errs_ok`).
  (tasks.toArray.map fun t => s!"    | (with_reducible refine bind_congr_returns (returns_async ({t})) fun _ h => ?_; simp (config := \{ failIfUnchanged := false }){stepOpt opt} only [{set}] at h; simp (config := \{ failIfUnchanged := false }){stepOpt opt} only [h, {set}])") ++
  (if isErr then #[s!"    | (with_reducible refine errUnionAt_congr (fun _ h => ?_) (fun _ h => ?_) <;> simp (config := \{ failIfUnchanged := false }){stepOpt opt} only [h, {set}])"] else #[]) ++
  (calls ++ definedSteps f air).flatMap (·.alts set opt conc same) ++
  -- The check that the tag of a constant union has a name: the case without one goes away.
  (let insts := allInsts f.body
    if insts.any (·.op matches .isNamedEnum _) && insts.any (hasUnion f ·.ty) then
      #["    | (split <;> first | with_reducible rfl | (rename_i h; exact absurd (by decide +kernel) h))"] else #[]) ++
  (if hasTry f then #["    | (refine bind_congr (Prod.forall.2 fun _ _ => ?_); try dsimp only)"] else #[]) ++ #[bind, branch] ++
    -- A `try` on a parameter with a tagged union: the case of the error union is in the hypothesis, too, and without the
    -- union the hypothesis goes away.
    (if paramTry f then
      let simp (set : String) := s!"simp (config := \{ failIfUnchanged := false }){stepOpt opt} only [{set}]"
      (sig f).unionNames.toArray.map fun u => s!"    | (split <;> ((try simp only [Value.ofExcept, Value.toExcept, Except.ok.injEq] at {u}); " ++
        s!"(first | {simp set} | {simp ((set.replace s!", ↓{u}" "").replace s!"↓{u}, " "")})))"
    else #[]) ++
    (if hasTry f || enumSwitch f then
      -- `*`: the case of an enum is a hypothesis.
      #[s!"    | (split <;> simp (config := \{ failIfUnchanged := false }){stepOpt opt} only [{if enumSwitch f then "*, " else ""}{set}])"]
    else #[]) ++ #["    | rfl)"]

/-- The proof of a normalized step without loops: `simp` with `set` closes it, except the two sides
of a `try` and the cases of an `enumSwitch`. -/
def flatStep (f : Func) (set : String) (opt : String := "") (air : String := "") (conc : Bool := false)
    (calls : Array DefinedStep := #[]) (same : Bool := false) (tasks : List String := []) (loops : Array String := #[]) :
    Array String :=
  #[s!"  simp{stepOpt opt} only [{set}]"] ++
    (if enumSwitch f then #["  all_goals refine Eq.symm ?_"] else #[]) ++
    if enumSwitch f || hasTry f || checksBounds f || checksShift f || hasCarried f || !(calls ++ definedSteps f air).isEmpty || !tasks.isEmpty || !loops.isEmpty then
      #["  all_goals repeat (first", "    | with_reducible rfl"] ++ closeAlts f set opt air conc calls same tasks loops
    else #[]

/-- What the lemmas of the loops of a function say of the values with a tagged union in its generated state and in the
exits: that they are defined (`Air2Lean/SemHeld.lean`). `held_<d>` says it of a state, `heldExit_<d>` of an exit. -/
structure Held where
  d : String
  locals : String
  exit : String
  /-- The fields of the state with a union. -/
  cells : Array (String × Scalar)
  /-- The constructors of the exits: with a value or not, and its type if that has a union. -/
  exits : Array (String × Bool × Option Scalar)

/-- A term of the conjunction that `proofs` prove, `True` without any. -/
def conjunction (proofs : Array String) : String := match proofs.toList with
  | [] => "True.intro"
  | [p] => s!"({p})"
  | ps => s!"⟨{", ".intercalate ps}⟩"

/-- `Held` of a function whose loops have such a value. -/
def held? (f : Func) (sh : CertShape) (ns d : String) : Option Held := do
  guard (hasLoop f)
  let (tys, selectors) := (loopTypes f, selectorTys f)
  let union (t : TyId) := if hasUnion f t then scalar? f t else none
  let typeOf (a : InstId) := (tys[a]?.bind (Sem.pointee? f)) <|> ((selectors.find? (·.1 == a)).map (·.2))
  let cells := (frameCells f).filterMap fun a => (typeOf a).bind fun t => (union t).map (loopField sh a, ·)
  let exit (name : String) (t : TyId) := (name, !(f.types[t]? matches some .void), union t)
  let exits := #[("ret", !((sig f).ret.ignoresValue && (retScalar? f f.ret).isSome), union f.ret)] ++
    sh.brT.map (fun k => exit s!"br{k}" (((sh.blockTys.find? (·.1 == k)).map (·.2)).getD 0)) ++
    sh.repT.map (fun k => (s!"rep{k}", false, none)) ++
    sh.dispatches.map fun k => exit s!"dispatch{k}" ((typeOf k).getD 0)
  guard (!cells.isEmpty || exits.any (·.2.2.isSome))
  some { d, locals := s!"{ns}.{sh.localsName}", exit := s!"{ns}.{sh.exitName}", cells, exits }

/-- The property of the results `(e, s)` of a loop and of its rounds. -/
def Held.holds (h : Held) : String := s!"(fun r => heldExit_{h.d} r.1 ∧ held_{h.d} r.2)"

/-- The binder of the hypothesis about the state `s`, after a space. -/
def Held.binder (h : Held) : String := s!" (hs : held_{h.d} s)"

/-- The definitions of `Held`, and the map `keep_<d>` which changes no result with the property (`held_of_<d>`). -/
def Held.decls (h : Held) : Array String :=
  let defined (sc : Scalar) (v : String) := s!"{sc.decT (sc.enc v)} = {v}"
  let state (at_ : String × Scalar → String) := if h.cells.isEmpty then "True" else " ∧ ".intercalate (h.cells.map at_).toList
  let arg (value : Bool) (v : String) := if value then " " ++ v else ""
  #[s!"/-- The tagged unions in the state are defined. -/",
    s!"def held_{h.d} ({if h.cells.isEmpty then "_" else "s"} : {h.locals}) : Prop := {state fun (x, sc) => defined sc s!"s.{x}"}",
    s!"def heldExit_{h.d} : {h.exit} → Prop"] ++
    h.exits.map (fun (c, value, sc?) => match sc? with
      | some sc => s!"  | .{c} v => {defined sc "v"}"
      | none => s!"  | .{c}{arg value "_"} => True") ++ #[
    s!"def keep_{h.d} (r : {h.exit} × {h.locals}) : {h.exit} × {h.locals} :=",
    "  (match r.1 with"] ++
    h.exits.map (fun (c, value, sc?) => s!"    | .{c}{arg value "v"} => .{c}{arg value ((sc?.map fun sc => s!"({sc.decT (sc.enc "v")})").getD "v")}") ++ #[
    (if h.cells.isEmpty then "  , r.2)" else
      s!"  , \{ r.2 with {", ".intercalate (h.cells.map fun (x, sc) => s!"{x} := {sc.decT (sc.enc s!"r.2.{x}")}").toList} })"),
    s!"theorem held_of_{h.d} : ∀ r, keep_{h.d} r = r → heldExit_{h.d} r.1 ∧ held_{h.d} r.2"] ++
    h.exits.map (fun (c, value, sc?) =>
      let exit := if sc?.isSome then s!"{h.exit}.{c}.inj (congrArg Prod.fst h)" else "True.intro"
      let cells := conjunction <| h.cells.map fun (x, _) => s!"congrArg (fun r : {h.exit} × {h.locals} => r.2.{x}) h"
      s!"  | (.{c}{arg value "_"}, _), h => ⟨{exit}, {cells}⟩") ++ #[""]

/-- The proof of `held_<d>` of a state, from what is known of its values. `set` as in `definedTacs`. -/
def Held.proof (h : Held) (set : String) : String := if h.cells.isEmpty then "True.intro" else
  s!"(by first | assumption | (dsimp only [held_{h.d}]; (repeat' apply And.intro) <;> first | rfl | {(definedTacs set).dropPrefix "first | "}))"

/-- The hypotheses of a loop's lemmas about the values `x<k>` that it captures, as `Sig` has them of parameters: a tagged
union is defined (`u<k>`), and a parameter passes the test of its errors (`e<k>`). -/
structure CapHyp where
  name : String
  cap : InstId
  /-- That of a tagged union. -/
  union : Bool
  says : String → String

def CapHyp.binders (hs : Array CapHyp) (val : CapHyp → String := (s!"x{·.cap}")) : String :=
  String.join (hs.toList.map fun h => s!" ({h.name} : {h.says (val h)})")

def capHyps (f : Func) (views : Array ViewParam) (info : LoopCertData) : Array CapHyp :=
  let tys := loopTypes f
  info.caps.flatMap fun (k, _) => Id.run do
    if views.any (·.arg == k) then return #[]
    let some t := tys[k]? | return #[]
    let some sc := scalar? f t | return #[]
    let param := (allInsts f.body).any fun i => i.id == k && i.op matches .arg _
    (if param && hasDeclaredErr f t then #[{ name := s!"e{k}", cap := k, union := false, says := fun x => s!"{errTest f t} {x} = true" }] else #[]) ++
      if hasUnion f t then #[{ name := s!"u{k}", cap := k, union := true, says := fun x => s!"{sc.decT (sc.enc x)} = {x}" }] else #[]

/-- These hypotheses as rewrites. -/
def CapHyp.rules (hs : Array CapHyp) : List String := hs.toList.map fun h => if h.union then "↓" ++ h.name else h.name

/-- The arguments of `<d>_loop<n>_round` and `<d>_loop<n>_has` before the state: the items of the captured slices, the
other captures as `own` has them, and `hyps` for the hypotheses. -/
def heldArgs (views : Array ViewParam) (info : LoopCertData) (own : InstId → String) (hyps : List String) : String :=
  let args := info.caps.toList.map fun (k, _) => match views.find? (·.arg == k) with
    | some v => s!"a{v.idx}" ++ if v.unions then s!" ho{v.idx}" else ""
    | none => own k
  String.join ((args ++ hyps).map (" " ++ ·))

/-- The alternative of `closeAlts` after the loop `info`: a case for each exit, restricted to those that `exits` says the
loop has, with what is known of the values of the exit and the state (`held`). `hyps`: the proofs of the hypotheses.
`mode`: what comes before the `refine` (`loopAlts`). -/
def loopAlt (info : LoopCertData) (d : String) (views : Array ViewParam) (held : Option Held) (mem conc : Bool)
    (exits : Option String) (hyps : List String) (set opt : String) (mode : String) : String :=
  let pat := if mem && !conc then "⟨⟨e, s⟩, m⟩" else "⟨e, s⟩"
  let has := held.map fun h => s!"({d}_loop{info.inst.id}_has{heldArgs views info (fun _ => "_") hyps} _ {h.proof set})"
  let (left, right) := if conc then (exits, has.map (· ++ ".tree")) else
    (exits.map (s!"{·} r hr"), has.map (· ++ s!".{if mem then "mem" else "ok"} hr"))
  let both := match left, right with
    | some l, some r => if conc then s!"returns_and ({l}) {r}" else s!"And.intro ({l}) ({r})"
    | some x, none | none, some x => x
    | none, none => "?"
  let start := if conc then s!"refine bind_congr_returns ({both}) ?_" else s!"refine bind_congr_ok _ _ (fun r hr => {both}) ?_"
  let exact_ := if exits.isSome then ["⟨ha, hk⟩"] else []
  let names := ", ".intercalate (exact_ ++ if held.isSome then ["hj", "hi"] else [])
  let simp (rules at_ : String) := s!"simp (config := \{ failIfUnchanged := false }){stepOpt opt} only [{rules}{set}]{at_}"
  s!"    | ({mode}{start}\n       rintro {pat} {if exits.isSome && held.isNone then "⟨ha, hk⟩" else s!"⟨{names}⟩"}\n       cases e <;>" ++
    match held with
    | none => s!" {simp "" " at ha hk ⊢"})"
    | some h =>
      (if exits.isSome then s!" {simp "" " at ha hk"} <;>" else "") ++
        s!"\n       ((try dsimp only [heldExit_{h.d}] at hj); (try dsimp only [held_{h.d}] at hi);\n        first\n          | {simp "↓hj, ↓hi, " ""}\n          | {simp "↓hi, " ""}\n          | {simp "↓hj, " ""}\n          | {simp "" ""}))"

/-- The alternatives of the loops `infos`, each by `alt` (`loopAlt`). With several loops, the lemma of the one that runs
next: without `with_reducible`, `refine` unfolds two loops to compare them. -/
def loopAlts (infos : Array LoopCertData) (mem conc : Bool) (alt : LoopCertData → String → String) : Array String :=
  if infos.size ≤ 1 then infos.map (alt · "") else
    let here := if mem && !conc then "of_loop_mem" else "of_loop"
    infos.map (alt · "with_reducible ") ++
      infos.map (alt · s!"fail_if_success (fail_if_success with_reducible refine {here} ?_); ")

/-- What a certificate says of every result of a called function (`resultCert`), beside the Lean type. -/
inductive ResultLaw where
  /-- A tagged union in it has a defined payload. -/
  | defined
  /-- An error in it is one of its declared set (`errTest`). -/
  | errs
  deriving BEq

/-- The theorem about a single result. -/
def ResultLaw.rule (law : ResultLaw) (d : String) : String := match law with | .defined => s!"{d}_ok" | .errs => s!"{d}_errs_ok"

/-- The slices whose items `g` gets, for a function without memory (`isView`). -/
def itemViews (g : Func) (mem : Bool) : Array ViewParam := if mem then #[] else (viewParams g).toOption.getD #[]

/-- The hypotheses of the theorems about the results of `g`, as its step has them: those about tagged unions in both. -/
def ResultLaw.hyps (law : ResultLaw) (g : Func) (mem : Bool) : List String :=
  (if law == .errs then (sig g).errNames else []) ++ (sig g).unionNames ++
    ((itemViews g mem).filter (·.unions)).toList.map (s!"ho{·.idx}")

/-- Every result of the generated definition `gen` of `f` has `law` (`Air2Lean/SemDefined.lean`): an equation,
`<d>_defined` or `<d>_errs`, and `<d>_ok` or `<d>_errs_ok` of a single result, which the certificate of a caller uses
(`resultCall`). `tgt`: the spawn targets of a concurrent function's program. -/
def resultCert (law : ResultLaw) (f : Func) (gen air d : String) (mem : Bool) (tgt : Option String)
    (calls : Array DefinedStep) (loops : String → String → Array String := fun _ _ => #[]) : Array String :=
  let s := sig f
  -- The result as a value that has a decoding (`retScalar?` has none of an optional or error union).
  let ret := (scalar? f f.ret).getD s.ret
  -- The two maps that give the same of every result `r`; no second one: `r` itself.
  let (name, doc, map, to?) := match law with
    | .defined => ("defined", "is defined", fun r => ret.decT (ret.enc r), none)
    | .errs => ("errs", "has only errors of its declared sets", fun r => s!"({errTest f f.ret} {r})", some "true")
  let hyps := law.hyps f mem
  let views := itemViews f mem
  -- A function without memory gets the items `a<i>` of a slice.
  let ps := s.ps.toList.map fun (i, sc) => match views.find? (fun (v : ViewParam) => v.idx == i) with
    | some v => (s!"a{i}", s!"Array ({v.sc.lean})")
    | none => (s!"p{i}", sc.lean)
  let params (l r : String) := " ".intercalate (ps.map fun (x, ty) => s!"{l}{x} : {ty}{r}") ++
    (if law == .errs then s.errBinders else "") ++ s.unionBinders ++ String.join ((views.filter (·.unions)).toList.map (" " ++ ·.defined))
  let argNames := " ".intercalate (ps.map (·.1))
  let args := argNames ++ String.join (hyps.map (" " ++ ·))
  let app := s!"{gen} {argNames}"
  let set := ", ".intercalate (openAir f air ++ ["air_sem"] ++ (if law == .errs then s.hypRules else s.unionNames.map ("↓" ++ ·)))
  let runs := tgt.isNone && mem
  let (run, lam) := if runs then (s!"({app}).run m", fun (v : String → String) => s!"(fun r => ({v "r.1"}, r.2))")
    else (s!"{app}", fun v => s!"(fun r => {v "r"})")
  let arg := if runs then run else s!"({run})"
  let (rhs, to, holds, maps) := match to? with
    | none => (run, "r", s!"(f := fun r => {map "r"})", ["map_ok", "map_run_ok", "returns_of_map_eq"])
    | some c => (s!"{lam fun _ => c} <$> {arg}", c, s!"(F := fun r => {map "r"}) (G := fun _ => {c})",
        ["map_eq_ok", "map_run_eq_ok", "returns_of_maps_eq"])
  let holds (k : Nat) := s!"{maps.getD k ""} {holds} ({d}_{name} {args}{if runs then " m" else ""})"
  stepBudget f ++ #[
    s!"/-- Every value that `{f.name}` gives {doc}. -/",
    s!"theorem {d}_{name} {params "(" ")"}{if runs then " (m : Zig.Mem)" else ""} :",
    s!"    {lam map} <$> {arg} = {rhs} := by",
    s!"  rw [{unfoldName f gen}]"] ++ (if law == .errs then errNormal f else #[]) ++
    (let opt := if tgt.isSome then explicitProofs else ""
     flatStep f set opt air tgt.isSome calls (same := true) (loops := loops set opt)) ++ #["",
    s!"theorem {law.rule d} {params "{" "}"}" ++ match tgt, mem with
      | some T, _ => s!" :\n    Returns (M := Zig.ConcM {T}) (fun r => {map "r"} = {to}) ({app}) := {holds 2}"
      | none, true => s!" \{m m' : Zig.Mem} \{r : {ret.lean}} (h : (({app}).run m).run = some (.ok (r, m'))) :\n    {map "r"} = {to} := {holds 1} h"
      | none, false => s!" \{r : {ret.lean}} (h : ({app}).run = some (.ok r)) : {map "r"} = {to} :=\n  {holds 0} h", ""]

/-- A call of `g` in `f` for a tagged union or a declared error, as a step by its theorem (`resultCert`). -/
def resultCall (law : ResultLaw) (stem : Func → String) (isMem isConc : Func → Bool) (f g : Func) : DefinedStep :=
  { run := if isConc g then .conc else if isMem g then .mem else .pure, wraps := wrapsOf g g.ret, errs := law == .errs, callee := g.name
    rule := law.rule (stem g) ++ String.join ((law.hyps g (isMem g || isConc g)).map fun h => " " ++ if h.startsWith "e" then errHyp else (sig f).definedHyp) }

/-- The proofs of the hypotheses `hs` from what a step knows. `set` as in `definedTacs`. -/
def CapHyp.proofs (hs : Array CapHyp) (set : String) : List String :=
  hs.toList.map fun h => if h.union then definedHyp set else errHyp

/-- The alternatives of `closeAlts` after the loops `infos` of `f`, in an equation of its generated definition alone. -/
def heldAlts (f : Func) (d : String) (views : Array ViewParam) (held : Held) (mem conc : Bool) (infos : Array LoopCertData)
    (set opt : String) : Array String := loopAlts infos mem conc fun info =>
  loopAlt info d views (some held) mem conc none (CapHyp.proofs (capHyps f views info) set) set opt

/-- That the loops of `f` keep the property `Held` (`Air2Lean/SemHeld.lean`), innermost first: `<d>_loop<n>_keep` is the
equation of a round, in the form of `resultCert`, `<d>_loop<n>_round` and `<d>_loop<n>_has` say it of the results of a
round and of the loop. The arguments are those of `resultCert`. -/
def heldCert (f : Func) (held : Held) (infos : Array LoopCertData) (gen air : String) (mem : Bool)
    (tgt : Option String) (views : Array ViewParam) (calls : Array DefinedStep) : Array String := Id.run do
  let d := held.d
  let (tys, blank, conc) := (loopTypes f, (sig f).ret, tgt.isSome)
  let opt := if conc then explicitProofs else ""
  let runs := mem && !conc
  let (monad, adm) := match tgt with
    | some T => (s!"(Zig.ConcM {T})", "LoopMonad.map_adm")
    | none => if mem then ("Zig.MemM", "LoopMonad.map_adm") else ("(ExceptT Zig.Error Option)", "adm_app0")
  let mut out := held.decls
  for info in infos do
    let n := info.inst.id
    let hyps := capHyps f views info
    let binders := String.join (info.caps.toList.map fun (k, _) => match views.find? (·.arg == k) with
      | some v => s!"(a{v.idx} : Array ({v.sc.lean})) {if v.unions then v.defined ++ " " else ""}"
      | none => s!"(x{k} : {(loopScalar f tys blank k).lean}) ") ++ CapHyp.binders hyps
    let args := heldArgs views info (s!"x{·}") (hyps.toList.map (·.name))
    let app := s!"{gen}.loop{n}" ++ String.join (info.caps.toList.map fun (k, _) =>
      match views.find? (·.arg == k) with | some v => s!" a{v.idx}" | none => s!" x{k}")
    let bodyIds := (allInsts info.body).map (·.id)
    let inner := infos.filter fun i => i.inst.id != n && bodyIds.contains i.inst.id
    let set := ", ".intercalate (openAir f air ++ ["air_sem", s!"keep_{d}"] ++ CapHyp.rules hyps ++
      if held.cells.isEmpty then [] else ["↓hs"])
    let run := if runs then s!"(({app}).run s).run m" else s!"({app}).run s"
    let map := if runs then s!"(fun r => (keep_{d} r.1, r.2))" else s!"keep_{d}"
    let of_ := if conc then "has_tree" else if mem then "has_mem" else "has_result"
    out := out ++ stepBudget f (allInsts info.body) ++ #[
      s!"theorem {d}_loop{n}_keep {binders} (s : {held.locals}){held.binder}{if runs then " (m : Zig.Mem)" else ""} :",
      s!"    {map} <$> ({run}) = {run} := by"] ++ info.openState f (!inner.isEmpty) ++
      (if held.cells.isEmpty then #[] else #[s!"  dsimp only [held_{d}] at hs"]) ++
      #[s!"  rw [{unfoldName f s!"{gen}.loop{n}"}]"] ++
      -- The round of a labelled `switch` ends with a step on the exit of its cases, which is in general no exit that the
      -- round keeps: the cases come first, and then that step is the one of a known exit.
      flatStep f set opt air conc calls (same := true) (loops :=
        (if info.labelled then #[
          s!"    | (split <;> simp (config := \{ failIfUnchanged := false }){stepOpt opt} only [*, {set}])",
          -- An exit that leaves the state: its selector is now the constant of the case.
          "    | (cases s; dsimp only at *; subst_vars; with_reducible rfl)"] else #[]) ++
        heldAlts f d views held mem conc inner set opt) ++ #["",
      s!"theorem {d}_loop{n}_round {binders} (s : {held.locals}){held.binder} :",
      s!"    Has (M := {monad}) {held.holds} (({app}).run s) :=",
      s!"  {of_} (N := keep_{d}) ({if runs then "fun m => " else ""}{d}_loop{n}_keep{args} s hs{if runs then " m" else ""}) held_of_{d}", "",
      s!"theorem {d}_loop{n}_has {binders} (s : {held.locals}){held.binder} :",
      s!"    Has (M := {monad}) {held.holds} ((Zig.loop ({app}) {gen}.again{n}).run s) :=",
      s!"  has_loop (M := {monad}) {adm} _ ({d}_loop{n}_round{args}) s hs", ""]
  return out

/-- The steps of `f` but its calls after which its errors are known to be of their declared sets, by `facts` (`errPlan`).
`air`: the name of its AIR. -/
def errSteps (f : Func) (air : String) (facts : Array ErrFact) : Array DefinedStep := facts.filterMap fun
  | .load t =>
    let step : DefinedStep := { run := .mem, wraps := wrapsOf f t, rule := s!"{air}_loadErrs{t}", errs := true }
    some <| if hasUnion f t then { step with rule := s!"{air}_loaded{t}", errs := false, also := some step.rule } else step
  | .cancel => some { run := .conc, wraps := [false], rule := "returns_checkCancel", errs := true }
  | .call _ | .task _ | .within .. => none

/-- The steps after which a certificate knows more of a value than its Lean type says, beside `definedSteps`. -/
structure ResultSteps where
  /-- The call of the second function in the first one, if it is one (`resultCall`). -/
  call : Func → Func → Option DefinedStep
  /-- All of a function: its calls and the other ones (`errSteps`). -/
  all : Func → Array DefinedStep
  /-- What a caller of a function and the function itself use of its tagged unions: what its loops keep (`heldCert`), and
  that its results are defined (`resultCert`, `cliqueResultCert`). The other argument: the spawn targets of a concurrent
  function. -/
  facts : Func → Option String → Except String (Array String) := fun _ _ => pure #[]

/-- The theorems `<fn>_errs` that the certificates of `frag` use, a callee before its callers, and for each function what
its proofs use (`StructCtx.errFacts`). `fragment` refused the functions with a store that nothing describes. -/
def errPlan (frag : Array Func) (isView : Func → Bool) : Except String (Array Func × Array (String × Array ErrFact)) := do
  let src := errLaws (frag.filter (!isView ·)) valueLocals
  let uses ← frag.mapM fun f => do
    let facts ← (declaredErrStores f src).mapM fun (i, r) =>
      r.mapError (s!"`{f.name}`, inst {i}: no law of the fragment for an error of a declared set {·}")
    pure (f.name, facts.flatMap id)
  let called (facts : Array ErrFact) : Array String := facts.filterMap fun
    | .call n | .task n => some n
    | _ => none
  -- From the last function to the first: a caller comes before its callees.
  let (_, laws) := src.laws.foldr (init := (uses.flatMap (called ·.2), [])) fun law (wanted, out) =>
    if wanted.contains law.func.name then (wanted ++ called law.facts, law :: out) else (wanted, out)
  pure (laws.toArray.map (·.func), uses.map fun (n, facts) =>
    (n, (facts ++ ((laws.find? (·.func.name == n)).map (·.facts)).getD #[]).toList.eraseDups.toArray))

/-- The functions of `funcs` that one of `callers` calls for a tagged union, directly or through others of them: a
callee first, but in a cycle. `path`: the functions that lead to `callers`. -/
partial def definedOrder (funcs callers : Array Func) (done : Array Func := #[]) (path : List String := []) : Array Func :=
  callers.foldl (init := done) fun done f => (unionCalls f).foldl (init := done) fun done n =>
    match funcs.find? (·.name == n) with
    | some g => if path.contains n || done.any (·.name == n) then done else
        let done := definedOrder funcs #[g] done (n :: path)
        if done.any (·.name == n) then done else done.push g
    | none => done

/-- Does `f` call itself for a tagged union, directly or through others? -/
def selfUnion (funcs : Array Func) (f : Func) : Bool := unionCallsReach funcs f.name (unionCalls f).toList

/-- `f`'s `--io-model`, which selects the bound concurrent calls (`Sem.boundFn?`). -/
def ioModelT (f : Func) : String := match f.ioModel with | .std => ".std" | .translated => ".translated"

/-- The globals of `f` with a block, by index, and their blocks. -/
def globalBlocks (f : Func) : List (Nat × Nat) :=
  f.globals.toList.zipIdx.filterMap fun (g, j) => g.block.map (j, ·)

/-- The rewrites of a function's fields (`airFields`): they keep the function folded, in a loop's contexts
and in a concurrent function's step. `{air}_name`: the step policy (`program.ticked {air}.name`) reads the
name, which the `policy_`/`entry_` lemmas state for the name's literal. -/
def fieldLemmas (f : Func) (air : String) : List String :=
  (["name", "dialect", "body", "types", "layouts", "params", "abiCalls", "ioModel"] ++
    (globalBlocks f).map (s!"global{·.1}")).map (s!"{air}_{·}")

/-- Has `f` a cast between an error and its code, or a check of a code (`Sem.errCast?`, `errors_len`)? -/
def readsErrCodes (f : Func) : Bool :=
  let tys := instTys f
  (allInsts f.body).any fun i => match i.op with
    | .errorsLenLe _ => true
    | .bitcast _ a => (valTy? tys a).any fun t => (Sem.errCast? f t i.ty matches some (.toInt ..) | some (.ofInt ..))
    | _ => false

/-- The theorems `fieldLemmas` of `f`'s AIR `air`: its fields but for the globals, of which a step reads the
blocks only (`Sem.operand`). The one of the conversions is no `rfl` lemma, which `simp` cannot use to discharge
`Sem.abiCall_empty`'s hypothesis about the folded AIR. -/
def airFields (f : Func) (air : String) : Except String (Array String) := do
  return #[
    s!"theorem {air}_name : {air}.name = {str f.name} := rfl",
    s!"theorem {air}_dialect : {air}.dialect = {printDialect f.dialect} := rfl",
    s!"{itemsOption (longestConst (allInsts f.body))}theorem {air}_body : {air}.body =\n  {← printBodyOrThrow f.name f.body} := rfl",
    s!"theorem {air}_types : {air}.types = {arr printTy f.types} := rfl",
    s!"theorem {air}_layouts : {air}.layouts = {arr printLayout f.layouts} := rfl",
    s!"theorem {air}_params : {air}.params = {arr toString f.params} := rfl",
    s!"theorem {air}_abiCalls : {air}.abiCalls = {arr (fun c => (repr c).pretty (width := 1000000)) f.abiCalls} := (rfl)",
    s!"theorem {air}_ioModel : {air}.ioModel = {ioModelT f} := rfl"] ++
    ((globalBlocks f).toArray.map fun ((g, b) : Nat × Nat) =>
      s!"theorem {air}_global{g} : ({air}.globals[{g}]?).bind Global.block = some {b} := rfl") ++
    -- The program's name blocks, in the simp set of the functions that read them only: the table is long.
    (if (allInsts f.body).any (·.op matches .tagName _ | .errorName _) then
      let table (bs : Array (String × Nat)) := arr (fun (n, b) => s!"({str n}, {b})") bs
      #[s!"theorem {air}_nameBlocks : {air}.nameBlocks = \{ tags := {table f.nameBlocks.tags}, errors := {table f.nameBlocks.errors} } := rfl",
        s!"attribute [local air_sem] {air}_nameBlocks"]
    else #[]) ++
    -- The numbering of the errors, where the function reads a code.
    match f.errorTable.filter fun _ => readsErrCodes f with
    | some table => #[s!"theorem {air}_errorBits : {air}.errorSetBits = {f.errorSetBits} := rfl",
        s!"theorem {air}_errorTable : {air}.errorTable = some {arr str table} := rfl",
        s!"attribute [local air_sem] {air}_errorBits {air}_errorTable"]
    | none => #[]

/-- `airFields` where a proof needs them: a `folded` function has them for all its proofs
(`openFacts`). -/
def fieldFacts (f : Func) (air : String) : Except String (Array String) :=
  if folded f then pure #[] else airFields f air

/-- The alignment cap of a target that has one (`Dialect.intAlignCap`; `Sem.intAlignCap_none` is the rule of the
others), of the AIR's dialect and of the dialect itself: `simp` rewrites the one to the other first or last. -/
def capFacts (f : Func) (air : String) : Array String :=
  match f.dialect.intAlignCap with
  | none => #[]
  | some c => #[
      s!"theorem {air}_cap : {air}.dialect.intAlignCap = some {c} := by decide +kernel",
      s!"theorem {air}_cap' : Dialect.intAlignCap {printDialect f.dialect} = some {c} := {air}_cap",
      s!"attribute [local air_sem ↓] {air}_cap",
      s!"attribute [local air_sem] {air}_cap'", ""]

/-- The pointers to functions among the types of `f`, if a cast reads the alignment of one (`fnPtrAlign?_table`):
of the AIR's types and of the table itself, as `capFacts`. -/
def fnAlignFacts (f : Func) (air : String) : Array String :=
  if !castsFnPtr f then #[] else
    let ts := (List.range f.types.size).filter fun t => (fnPtrTyName? f.types t).isSome
    let rhs := s!"alignIn (fnAlign? arch) {ts} t"
    #[s!"theorem {air}_fnAlign (arch : String) (t : Nat) : fnPtrAlign? {air}.types arch t = {rhs} :=",
      "  fnPtrAlign?_table (by decide +kernel) arch t",
      s!"theorem {air}_fnAlign' (arch : String) (t : Nat) : fnPtrAlign? {arr printTy f.types} arch t = {rhs} :=",
      s!"  {air}_fnAlign arch t",
      s!"attribute [local air_sem ↓] {air}_fnAlign", s!"attribute [local air_sem] {air}_fnAlign'", ""]

/-- What the float operations of `f` read from its dialect (`Air2Lean/SemFloat.lean`): the build's float
semantics, the target's rules, the version's compiler_rt, and per format which operations have several
routes. `↓`: a fact applies to the test as it stands, before `simp` rewrites the dialect in it. -/
def floatFacts (f : Func) (air : String) : Array String := Id.run do
  let fmts := floatFmts f
  if fmts.isEmpty then return #[]
  let d := f.dialect
  let mut names := []
  let mut out := #[]
  let ops := (allInsts f.body).map (·.op)
  let facts : Array (String × String × String) := #[
      ("rt", s!"floatRt {air}", bool (Sem.floatRt f)),
      ("aarch64", s!"({air}.dialect.floatRules == .aarch64)", bool (d.floatRules == .aarch64)),
      ("legacyRt", s!"({air}.dialect.version.compilerRt == .legacy)", bool (d.version.compilerRt == .legacy)),
      ("rt017", s!"({air}.dialect.version.compilerRt == .v017)", bool (d.version.compilerRt == .v017))] ++
    (if ops.any (· matches .mulAdd ..) then
        #[("f16Fused", s!"({air}.dialect.f16MulAdd == .fused)", bool (d.f16MulAdd == .fused))]
      else #[]) ++
    (if ops.any (· matches .libm ..) then
        #[("libm", s!"libmImpl? {air}", match Sem.libmImpl? f with
          | none => "none"
          | some impl => s!"some \{ key := {str impl.key}, folds := {bool impl.folds} }")]
      else #[]) ++
    (if ops.any (· matches .div .mod ..) then
        #[("modAddOnce", s!"({air}.dialect.floatModLowering? == some .addOnce)", bool (d.floatModLowering? == some .addOnce))]
      else #[]) ++
    fmts.flatMap fun fmt =>
      let several (op : HelperOp) (name : String) (used : Bool) := if used then
        #[(s!"{name}_{fmt.width}", s!"floatSeveral {air} .{name} {floatFmt fmt}", bool (Sem.floatSeveral f op fmt))]
        else #[]
      several .mul "mul" (ops.any (· matches .arith .mul ..)) ++
      several .div "div" (ops.any (· matches .div .. | .divFloat ..)) ++
      several .rem "rem" (ops.any (· matches .div .rem .. | .div .mod ..)) ++
      several .sqrt "sqrt" (ops.any (· matches .sqrt _)) ++
      several .floor "floor" (ops.any (· matches .floatRound .floor _)) ++
      several .ceil "ceil" (ops.any (· matches .floatRound .ceil _)) ++
      several .conv16 "conv16" (ops.any (· matches .floatConv _))
  for (name, lhs, rhs) in facts do
    names := names ++ [s!"{air}_{name}"]
    out := out.push s!"theorem {air}_{name} : {lhs} = {rhs} := by decide +kernel"
  if ops.any (· matches .mulAdd ..) then
    for fmt in fmts do
      let routes := match d.mulAddRoutes? fmt.width with
        | none => "none"
        | some (r, rs) => s!"(some ({mulAddRoute r}, {list mulAddRoute rs.toArray}))"
      names := names ++ [s!"{air}_routes_{fmt.width}"]
      out := out.push <| s!"theorem {air}_routes_{fmt.width} (a b c : Zig.Float {floatFmt fmt}) :\n" ++
        s!"    floatMulAdd {air} a b c = floatMulAddBy {air} {routes} a b c := floatMulAdd_by (by decide +kernel) a b c"
  return out ++ #[s!"attribute [local air_sem ↓] {" ".intercalate names}", ""]

/-- The laws of the vectors of `f` (`Air2Lean/SemVec.lean`): its parameters' types, and per lane-wise
operation `<id>` on vectors its scalar arm `<air>_k<id>`, the operation as a `laneStep` of it, and the step
as the generated operation of that arm. `simp` opens `<air>_k<id>` only at the lanes that the last fact
gives it. -/
def vecFacts (f : Func) (air : String) : Array String := Id.run do
  if (vecTys f).isEmpty then return #[]
  let mut out := #[]
  let mut pre := []
  let mut post := []
  let tys := (allInsts f.body).foldl (fun m i => m.insert i.id i.ty) ({} : Std.HashMap InstId TyId)
  let lane (t : TyId) : Scalar := ((scalar? f t).getD { lean := "", enc := id, dec := fun _ => "", decVar := fun _ => "" })
  for t in vecTys f do
    unless f.params.contains t do continue
    let some (n, c) := Sem.vecTy? f t | continue
    let d := typeDepth f t
    let law := typedTerm { ns := "", structNames := #[] } f air (d - 1) c
    let (enc, dec) := (s!"(Value.ofVec {(lane c).encF})", s!"(Value.toVec {n} {(lane c).decF})")
    -- `structFacts` states the law of a type that `f` stores.
    unless (writtenTys f ++ memsetTys f).contains t do
      out := out ++ #[
        s!"theorem {air}_typed{t} (n : Nat) :",
        s!"    Typed {air} (n + {d}) {t} ({enc} : Zig.Vec ({(lane c).lean}) {n} → Value) {dec} :=",
        s!"  (Typed.vec (f := {air}) (m := n + {d - 1}) (t := {t}) rfl rfl {law} : _)"]
    out := out ++ #[
      s!"theorem {air}_ok{t} (w : Value) (h : Encodes {enc} {dec} w) : {argTest air t "w"} :=",
      s!"  ({air}_typed{t} {argFuel f t}).ok_of h"]
    pre := pre ++ [s!"{air}_ok{t}"]
  let read := (allInsts f.body).filterMap fun i => match i.op with
    | .arrayElemVal a _ => (valTy? (instTys f) a).filter fun t => (Sem.vecTy? f t).isSome
    | _ => none
  for t in read.toList.eraseDups do
    let some (n, c) := Sem.vecTy? f t | continue
    let (hyps, v) := laneItems (lane c) n
    out := out.push s!"theorem {air}_items{t} (k : BitVec 64) {hyps} :\n    w.item k = {(lane c).encF} <$> Zig.vindex {v} k := Cert.item_items k hc h hn"
    post := post ++ [s!"{air}_items{t}"]
  for i in allInsts f.body do
    let some (vs, op) := Sem.laneOf? i.op | continue
    let some (n, c) := Sem.vecTy? f i.ty | continue
    let some opT := printOp op | continue
    let some opV := printOp i.op | continue
    let cs := vs.map fun | .inst x => ((tys[x]?).bind (Sem.vecTy? f)).elim 0 (·.2) | _ => 0
    let names := ["a", "b", "d"].take vs.length
    let k := s!"{air}_k{i.id}"
    let envOf := s!"(laneEnv [{", ".intercalate ((cs.zip names).map fun (c, v) => s!"({c}, [{(lane c).encF} {v}])")}] 0)"
    let vecs := " ".intercalate (names.map (s!"v{·}"))
    let (map, law) := match vs.length with
      | 1 => ("va.mapM", "laneStep_map")
      | 2 => ("Zig.Vec.map2M", "laneStep_map2")
      | _ => ("Zig.Vec.map3M", "laneStep_map3")
    let lam := s!"(fun {" ".intercalate names} => {(lane c).decF} <$> {k} {envOf})"
    out := out ++ #[
      s!"def {k} (env : Env) : Zig.Result Value := evalPure {air} env ⟨{i.id}, {c}, {opT}⟩",
      s!"theorem {air}_v{i.id} (env : Env) : evalLanes {air} env ⟨{i.id}, {i.ty}, {opV}⟩ =",
      s!"    laneStep {n} [{", ".intercalate (vs.map fun v => s!"laneOperand {air} env {n} {printVal v}")}] {k} :=",
      s!"  evalLanes_step (vs := {list printVal vs.toArray}) (op' := {opT}) (c := {c}) rfl rfl",
      s!"theorem {air}_w{i.id} {" ".intercalate ((cs.zip names).map fun (c, v) => s!"(v{v} : Zig.Vec ({(lane c).lean}) {n})")} :",
      s!"    laneStep {n} [{", ".intercalate ((cs.zip names).map fun (c, v) => s!"pure ({c}, v{v}.lanes.toList.map {(lane c).encF})")}] {k} =",
      s!"      Value.ofVec {(lane c).encF} <$> {map} {lam}{if vs.length == 1 then "" else " " ++ vecs} :=",
      s!"  {law} {(lane c).decF} fun {" ".intercalate names} => by simp only [{k}, air_sem]"]
    post := post ++ [s!"{air}_v{i.id}", s!"{air}_w{i.id}", k]
    -- The lanes of an operand that is an array's items (`laneCasts`), or made of the bits of a cast: the same law.
    unless (laneCasts f).isEmpty && !(packedCasts f).any fun (_, t) => (Sem.vecTy? f t).isSome do
      let args := " ".intercalate (names.map fun v => s!"⟨v{v}⟩")
      out := out ++ #[
        s!"theorem {air}_x{i.id} {" ".intercalate ((cs.zip names).map fun (c, v) => s!"(v{v} : Vector ({(lane c).lean}) {n})")} :",
        s!"    laneStep {n} [{", ".intercalate ((cs.zip names).map fun (c, v) => s!"pure ({c}, v{v}.toList.map {(lane c).encF})")}] {k} =",
        s!"      Value.ofVec {(lane c).encF} <$> {if vs.length == 1 then "Zig.Vec.mapM ⟨va⟩" else map} {lam}{if vs.length == 1 then "" else " " ++ args} :=",
        s!"  {air}_w{i.id} {args}"]
      post := post ++ [s!"{air}_x{i.id}"]
  unless pre.isEmpty do out := out.push s!"attribute [local air_sem ↓] {" ".intercalate pre}"
  unless post.isEmpty do out := out.push s!"attribute [local air_sem] {" ".intercalate post}"
  return out.push ""

/-- What the semantics reads of the tagged unions of `f` (each a tagged union, and the tag of each field), and
the conversions of integers to its enums as the generated `ofInt?` (`Air2Lean/SemNames.lean`). -/
def unionFacts (c : StructCtx) (f : Func) (air : String) : Except String (Array String) := do
  let mut names := []
  let mut out := #[]
  for t in structTys f do
    let some (.union _ _ _ fields) := f.types[t]? | continue
    names := names ++ [s!"{air}_union{t}"]
    out := out.push s!"theorem {air}_union{t} : unionTy {air} {t} = true := rfl"
    for k in [:fields.size] do
      let some (s, w, v) := Sem.unionTagOf? f t k | throw s!"function {f.name}: a union field without a tag"
      names := names ++ [s!"{air}_tag{t}_{k}"]
      out := out.push s!"theorem {air}_tag{t}_{k} : unionTagVal? {air} {t} {k} = some (.int {bool s} {w} {(Sem.litBV w v).toNat}#{w}) := (rfl)"
  for t in enumCasts f do
    let some ty@(.enum n _ exhaustive _) := f.types[t]? | continue
    let some (s, w) := Sem.enumTag? f t | continue
    let some (_, lean) := c.structNames.find? (·.1 == n) | throw s!"the enum {n} without a generated type"
    let ofInt := s!"{c.ns}.{lean}.{helperLookup ty (c.structNames.map (·.2)) "ofInt?"}"
    names := names ++ [s!"{air}_enumCast{t}"]
    out := out ++ #[
      s!"theorem {air}_enumCast{t} (safe : Bool) (v : Int) : enumCast {air} {t} safe v =",
      s!"    (fun e => Value.int {bool s} {w} ({enumName n}.bits e)) <$> Zig.enumOf ({ofInt} v) safe :=",
      if exhaustive then
        s!"  enumCast_tree (tr := {c.ns}.{lean}.{helperLookup ty (c.structNames.map (·.2)) "tags"}) rfl rfl (by decide) (by decide) safe v"
      else s!"  enumCast_open (dec := {enumName n}.ofBits) rfl rfl (fun _ => rfl) (fun _ => rfl) (by decide) safe v"]
  for t in untaggedTags f do
    names := names ++ [s!"{air}_untagged{t}"]
    out := out.push s!"theorem {air}_untagged{t} : untaggedUnion {air} {t} = true ∧ unionOffsets? {air} {t} = none := ⟨rfl, rfl⟩"
  if names.isEmpty then return #[]
  return out ++ #[s!"attribute [local air_sem ↓] {" ".intercalate names}", ""]

/-- What each payload operation of `f` is in the generated code: ZigLean's operation at the generated dictionary of the
payload, which has the size and the alignment of the interpreter's (`Stored`). -/
def payloadFacts (c : StructCtx) (f : Func) (air : String) : Array String := Id.run do
  let mut out := #[]
  let mut names := []
  -- The default width of the error integer has operations of its own names.
  let default := f.errorSetBits == 16
  let width := if default then "" else s!"W {f.errorSetBits}"
  let named (proof lemma : String) := if default then s!"({proof}).trans (Cert.{lemma}W_sixteen ..)" else proof
  let mapped (proof enc lemma : String) :=
    if default then s!"({proof}).trans (congrArg ({enc} <$> ·) (Cert.{lemma}W_sixteen ..))" else proof
  -- The premise of the rules of an optional error (`optErrIn?`).
  let declared (d : String) := s!"(Cert.optErrIn?_declared (dom := {d}) rfl rfl (by decide) (by decide) rfl rfl rfl rfl)"
  let domain (e : TyId) : Option String := match f.types[e]? with
    | some (.errorSet (some ns)) => some (emitErrorDomain ns)
    | _ => none
  for (op, u) in (payloadPtrs f).toList.eraseDups do
    let some child := payloadOf? f u | continue
    let X := s!"({((fieldScalar? f child).map (·.lean)).getD "Unit"})"
    let dict := c.dict f child X
    let stored := s!"((fun n : Nat => {storedTerm c f air (typeDepth f child) child}) {argFuel f child})"
    let (stmt, proof) := match op, f.types[u]? with
      | "isSomeAt", some (.optional p) =>
        let at_ := s!"(q : Zig.Ptr) (a : Nat) : optIsSomeAt {air} {u} q a ="
        (if let some d := domain p then
          (s!"{at_} Zig.optionalErrorIsSome{width} {d} a q",
            named s!"Cert.optIsSomeAt_err {declared d} q a" "optionalErrorIsSome")
        else if Sem.ptrOpt f u then
          (s!"{at_} (do let v ← loadEnc {air} {u} q a; StateT.lift (v.optIsSome true))", "Cert.optIsSomeAt_ptr rfl rfl rfl q a")
        else (s!"{at_} @Zig.optIsSome {X} {dict} q", s!"Cert.optIsSomeAt_of rfl rfl rfl {stored} q a"))
      | "setSomeAt", some (.optional p) =>
        let at_ := s!"(q : Zig.Ptr) (same : Zig.MemM Zig.Ptr) : optSetSomeAt {air} {u} q same ="
        (if let some d := domain p then (s!"{at_} same", s!"Cert.optSetSomeAt_err {declared d} q same")
        else if Sem.ptrOpt f u then (s!"{at_} same", "Cert.optSetSomeAt_ptr rfl rfl rfl q same")
        else (s!"{at_} @Zig.optSetSome {X} {dict} q", s!"Cert.optSetSomeAt_of rfl rfl rfl {stored} q same"))
      | op, some (.errorUnion e _) =>
        let codes := match domain e with
          | some d => s!"(errCodes?_declared (d := {d}) rfl (by decide) (by decide))"
          | none => "(errCodes?_any rfl (by decide))"
        let at_ := s!"(Cert.errUnionAt?_of rfl rfl {codes} {stored}) q a"
        let args := "(q : Zig.Ptr) (a : Nat)"
        -- An operation that checks the declared errors, if the set has them.
        let checked (any finite : String) := match domain e with
          | some d => (finite, s!"@Zig.{finite}{width} {d} {X} {dict} a q")
          | none => (any, s!"@Zig.{any}{width} {X} {dict} a q")
        match op with
        | "isErrAt" =>
          let (l, g) := checked "errIsErrAt" "finiteErrIsErrAt"
          (s!"{args} : Sem.errIsErrAt {air} {u} q a = {g}", named s!"Cert.errIsErrAt_of {at_}" l)
        | "errCodeAt" =>
          let (l, g) := checked "errCodeAt" "finiteErrCodeAt"
          (s!"{args} : Sem.errCodeAt {air} {u} q a = Value.errName <$> {g}",
            mapped s!"Cert.errCodeAt_of {at_}" "Value.errName" l)
        | "tryAt" =>
          let (l, g) := checked "tryPayloadPtr" "finiteTryPayloadPtr"
          (s!"{args} : Sem.tryPayloadAt {air} {u} q a = Value.ofExcept Value.ptr <$> {g}",
            mapped s!"Cert.tryPayloadAt_of {at_}" "Value.ofExcept Value.ptr" l)
        | "setOkAt" =>
          (s!"{args} (t rt : TyId) : Sem.errPayloadAt {air} t rt {u} true q a = @Zig.errSetOk{width} {X} {dict} a q",
            named s!"(Cert.errPayloadAt_of {at_} t rt true).trans (ite_eq_left rfl)" "errSetOk")
        | _ =>
          let proof := s!"(Cert.errPayloadAt_of {at_} t rt false).trans (ite_eq_right Bool.false_ne_true)"
          (s!"{args} (t rt : TyId) : Sem.errPayloadAt {air} t rt {u} false q a =\n    projectTo {air} t rt q (@Zig.errPayloadPtr{width} {X} {dict})",
            if default then s!"({proof}).trans (congrArg (projectTo {air} t rt q) Cert.errPayloadPtrW_sixteen)" else proof)
      | _, _ => ("", "")
    let name := s!"{air}_{op}{u}"
    out := out.push s!"theorem {name} {stmt} :=\n  {proof}"
    names := names ++ [name]
  for (name, lhs, rhs) in (pointerFacts f).toList.eraseDups do
    out := out.push s!"theorem {air}_{name} : {lhs.replace "·" air} = {rhs} := rfl"
    names := names ++ [s!"{air}_{name}"]
  -- A `bitcast` tries the cast through logical bits first.
  if !(laneCasts f).isEmpty && !Sem.logicalCast f then
    out := out.push s!"theorem {air}_logicalCast : Sem.logicalCast {air} = false := rfl"
    names := names ++ [s!"{air}_logicalCast"]
  for (s, t) in laneCasts f do
    let (rule, items, value, result) := match f.types[s]? with
      | some (.array n _ true) => ("sentinel", s!"Vector α {n + 1}", "ofArr enc v", "ofVec enc ⟨v.pop⟩")
      | some (.array n _ false) => ("arr", s!"Vector α {n}", "ofArr enc v", "ofVec enc ⟨v⟩")
      | some (.vector n _) => ("vec", s!"Zig.Vec α {n}", "ofVec enc v", "ofArr enc v.lanes")
      | _ => ("", "", "", "")
    out := out.push s!"theorem {air}_laneCast{s}_{t} \{α : Type} (enc : α → Value) (v : {items}) :
    Sem.laneCast {air} {s} {t} (.{value}) = pure (.{result}) :=
  Cert.laneCast_{rule} enc rfl rfl rfl v"
    out := out.push s!"theorem {air}_laneCastTys{s}_{t} : Sem.laneCastTys {air} {s} {t} = true := rfl"
    names := names ++ [s!"{air}_laneCast{s}_{t}", s!"{air}_laneCastTys{s}_{t}"]
    -- A vector given lane by lane is the aggregate of its lanes (`Cert.ofVec_lit`).
    if let (true, some (n, c)) := (hasVecLanes f, Sem.vecTy? f s) then
      if let some sc := scalar? f c then
        let (hyps, v) := laneItems sc n
        out := out.push <| s!"theorem {air}_laneItems{s}_{t} {hyps} :\n    Sem.laneCast {air} {s} {t} w = pure (Value.ofArr {sc.encF} {v}) :=\n" ++
          s!"  Cert.laneCast_items rfl rfl rfl hc h hn\nattribute [local air_sem] {air}_laneItems{s}_{t}"
    -- `simp` opens `Sem.coerces` before a fact about it applies, so the fact is about what is left of it.
    if f.types[s]? matches some (.array ..) then
      out := out ++ #[s!"theorem {air}_coercesIn{s}_{t} : Sem.coercesIn {air}.noBody {f.types.size + 1} {s} {t} = false :=",
        "  Cert.coercesIn_arr rfl rfl _", s!"attribute [local air_sem high] {air}_coercesIn{s}_{t}"]
  unless names.isEmpty do out := out.push s!"attribute [local air_sem ↓] {" ".intercalate names}"
  return out

/-- The arrays that `f` makes, each as the encoding of a generated `Vector`: its constants, and per
`aggregate_init` the items and the sentinel after them (`Air2Lean/SemArray.lean`). A vector made of its lanes is the
encoding of a `Zig.Vec` (`Air2Lean/SemVecLane.lean`). -/
def arrayFacts (c : StructCtx) (f : Func) (air : String) : Except String (Array String) := do
  let mut out := #[]
  let mut names := []
  for (v, k) in (arrayConsts f).toArray.zipIdx do
    let some sc := v.constTy?.bind (scalar? f) | continue
    let some term := constTerm c f v | throw s!"function {f.name}: an array constant without a generated term"
    names := names ++ [s!"{air}_array{k}"]
    -- That an error is one of its declared set compares names, which `rfl` unfolds only so.
    let proof := if v.constTy?.any (hasDeclaredErr f) then "by with_unfolding_all rfl" else "rfl"
    out := out.push s!"{itemsOption (constItems v)}theorem {air}_array{k} : constAgg {air}.noBody {printVal v} =\n    pure {sc.enc term} := {proof}"
  for i in allInsts f.body do
    let .aggregateInit elems := i.op | continue
    let some (item, of, rule) := (match f.types[i.ty]? with
      | some (.array _ item _) => some (item, "arrOf", "evalPure_arrayInit")
      | some (.vector _ item) => some (item, "vecOf", "Cert.evalPure_vectorInit")
      | _ => none) | continue
    let some sc := fieldScalar? f item | continue
    let sentinel ← match (arraySentinel? f.types f.layouts i.ty).join with
      | none => pure ""
      | some s => match constTerm c f s with
        | some term => pure (sc.enc term)
        | none => throw s!"function {f.name}: a sentinel without a generated term"
    let n := elems.size + if sentinel.isEmpty then 0 else 1
    names := names ++ [s!"{air}_init{i.id}"]
    out := out.push <| s!"theorem {air}_init{i.id} (env : Env) : evalPure {air} env ⟨{i.id}, {i.ty}, .aggregateInit {arr printVal elems}⟩ =\n" ++
      s!"    (do pure (.{of} {n} {sc.encF} {sc.decF} ((← List.mapM (operand {air} env) {list printVal elems}) ++ [{sentinel}]))) :=\n" ++
      s!"  {rule} {n} {sc.encF} {sc.decF} [{sentinel}] rfl rfl"
  if names.isEmpty then return #[]
  -- `simp` may first see the operation at the function as a projection of the context (`c.func`), where no fact
  -- about `{air}` applies; `high`: after the arguments the fact goes before the unfolding.
  let all := " ".intercalate names
  return out ++ #[s!"attribute [local air_sem ↓] {all}", s!"attribute [local air_sem high] {all}", ""]

/-- The dictionary over `Value`s of the bits of the type `t` (`Sem.packable?`) as a term. -/
partial def packedDict? (f : Func) (t : TyId) : Option String := do
  match ← f.types[t]? with
  | .int s w => some s!"(intPacked {bool s} {w})"
  | .bool => some "boolPacked"
  | .float _ => (Sem.floatTy? f t).map fun fmt => s!"(floatPacked {floatFmt fmt})"
  | .enum _ _ exhaustive fields =>
    let (s, w) ← Sem.enumTag? f t
    some s!"(enumPacked {bool s} {w} {bool exhaustive} {arr (fun (a, v) => s!"({str a}, {v})") fields})"
  | .struct _ "packed" fields => some s!"(structPacked [{", ".intercalate (← fields.toList.mapM fun (_, c) => packedDict? f c)}])"
  | .array n c false | .vector n c => some s!"(structPacked (List.replicate {n} {← packedDict? f c}))"
  | _ => none

/-- The proof that no bit of a value of the type `t` is undetermined in the generated instance, where the interpreter's
dictionary says so (`PackedDict.det`). -/
partial def packedMask (f : Func) (t : TyId) : String :=
  let rec all (t : TyId) : String := match f.types[t]? with
    | some (.array _ c _) => s!"(Cert.mask_arr {all c})"
    | some (.vector _ c) => s!"(Cert.mask_vec {all c})"
    | _ => "(fun _ => rfl)"
  if packedHasMask f.types t then "(fun h => nomatch h)" else s!"(fun _ => {all t})"

/-- The proof that the generated instance of the bits of `t` is `packedDict?`'s (`Sem.Cert.PackedLaw`): one rule per
kind of type, a packed struct from the theorems of its fields. -/
def packedLaw (c : StructCtx) (f : Func) (air : String) (t : TyId) : Option String := do
  match ← f.types[t]? with
  | .int s w => some s!"Cert.PackedLaw.int {bool s} {w}"
  | .bool => some "Cert.PackedLaw.bool"
  | .float _ => (Sem.floatTy? f t).map fun fmt => s!"Cert.PackedLaw.float {floatFmt fmt}"
  | ty@(.enum n _ exhaustive _) =>
    let (_, lean) ← c.structNames.find? (·.1 == n)
    let (e, E) := (enumName n, s!"{c.ns}.{lean}")
    let hn := helperLookup ty (c.structNames.map (·.2))
    let via := if exhaustive then
        s!"(Cert.PackedVia.enum (name := {str n}) (tag := 0) (bits := {e}.bits) (dec := {e}.ofBits) (ofInt := {E}.{hn "ofInt?"}) (dflt := default)\n" ++
          s!"    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun e => {e}.named e) (fun b => named_tree {E}.{hn "tags"} (by decide +kernel) (by decide +kernel) b) (fun _ => rfl) (fun _ h => {e}.inv h))"
      else s!"(Cert.PackedVia.openEnum (bits := {e}.bits) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))"
    some s!"Cert.PackedLaw.enum (name := {str n}) (tag := 0) (dec := {e}.ofBits) {via} (fun _ h => {e}.inv h)"
  | ty@(.struct n "packed" fields) =>
    let (to, of) := c.maps f n ty fields
    let rec go : List TyId → String
      | [] => "?"
      | p :: ps =>
        -- The generated instance tests the bits of a field that can hold none of its values.
        let chk := if packedHasEnum f.types p then "true" else "false"
        let sure := if packedHasEnum f.types p then "nofun" else "(fun _ _ => rfl)"
        if ps.isEmpty then s!"(.last {chk} {air}_packed{p} {sure})" else s!"(.cons {chk} {air}_packed{p} {sure} {go ps})"
    some s!"Cert.PackedLaw.struct (toFields := {to}) (ofFields := {of})\n    {go (fields.toList.map (·.2))}\n    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)"
  | .array _ c false => some s!"Cert.PackedLaw.arr {air}_packed{c} {packedMask f c} rfl"
  | .vector _ c => some s!"Cert.PackedLaw.vec {air}_packed{c} {packedMask f c} rfl"
  | _ => none

/-- The types with bits among the types `ts` and the types of their fields and items, a type after those of its parts. -/
partial def packedIn (f : Func) (ts : Array TyId) : Array TyId := Id.run do
  let mut out : Array TyId := #[]
  for t in ts do
    if castTy f t then
      let inner : Array TyId := match f.types[t]? with
        | some (.struct _ _ fields) => packedIn f (fields.map fun (p : String × TyId) => p.2)
        | some (.array _ c _) | some (.vector _ c) => packedIn f #[c]
        | _ => #[]
      for c in inner.push t do unless out.contains c do out := out.push c
  return out

/-- The packed structs that `f` compares: by `==` or `!=`, or as the selector of a `switch`. -/
def packedEqTys (f : Func) : Array TyId :=
  let tys := instTys f
  ((allInsts f.body).filterMap fun i => match i.op with
    | .cmp _ a _ | .switchBr a .. | .loopSwitchBr a .. => (valTy? tys a).filter (isPackedStruct f)
    | _ => none).toList.eraseDups.toArray

/-- The types of the flags of `f`'s calls of OS rows. -/
def osFlagTys (f : Func) : Array TyId := ((osFlagVals f).filterMap (valTy? (instTys f))).toList.eraseDups.toArray

/-- The types whose bits `f` reads, writes or casts, and its packed structs (`packedIn`). -/
def packedTys (f : Func) : Array TyId :=
  packedIn f (bitsTys f ++ osFlagTys f ++ (atomicTys f).filter (atomicBits f) ++ (packedCasts f).flatMap (fun (s, t) => #[s, t]) ++ packedEqTys f ++
    (structTys f ++ readTys f ++ writtenTys f).filter (isPackedStruct f))

/-- The packed structs in the constant `v` that are written as their backing integers. -/
partial def packedConsts (f : Func) (v : Val) : Array (TyId × Int) := match v with
  | .int t n => if isPackedStruct f t then #[(t, n)] else #[]
  | .agg _ elems => elems.flatMap (packedConsts f)
  | .optSome _ v | .errUnionOk _ v | .unionVal _ _ v => packedConsts f v
  | _ => #[]

/-- The theorems `{air}_packed{t}` of `packedLaw`, and as facts of `f` the dictionary of each packed struct and the
value of each constant that is a backing integer. -/
def packedFacts (c : StructCtx) (f : Func) (air : String) : Array String :=
  let laws := (packedTys f).filterMap fun t => do
    let (D, law, sc) := (← packedDict? f t, ← packedLaw c f air t, ← scalar? f t)
    some s!"theorem {air}_packed{t} : Cert.PackedLaw {D} (inferInstance : Zig.Packed ({sc.lean}) ({D}).bits) {sc.encF} {sc.decF} :=\n  {law}"
  -- Also without the body, as a constant reads the type (`Sem.constAgg`).
  let dicts := ((packedTys f).filter (isPackedStruct f)).flatMap fun t => match packedDict? f t with
    | some D => #[("packable", air), ("packableRaw", s!"{air}.noBody")].map fun (n, a) =>
      (s!"{air}_{n}{t}", s!"theorem {air}_{n}{t} : packable? {a} {t} = some {D} := rfl")
    | none => #[]
  let consts := (allInsts f.body).flatMap fun i => (i.op.effects.values ++ i.op.effects.places).flatMap (packedConsts f)
  let made := consts.toList.eraseDups.toArray.zipIdx.filterMap fun ((t, n), k) => do
    let (sc, term) := (← scalar? f t, ← constTerm c f (.int t n))
    some (s!"{air}_packedConst{k}", s!"theorem {air}_packedConst{k} : packedConst {air} {t} {int n} = pure ({sc.encF} {term}) :=\n" ++
      s!"  {air}_packed{t}.const rfl rfl")
  let facts := dicts ++ made
  laws ++ facts.map (·.2) ++ if facts.isEmpty then #[] else
    #[s!"attribute [local air_sem ↓] {" ".intercalate (facts.toList.map (·.1))}", ""]

/-- An array or a vector. -/
def lanedTy (f : Func) (t : TyId) : Bool := f.types[t]? matches some (.array ..) | some (.vector ..)

/-- The bits of a value `x` of the type `t` in a cast from or to an array or a vector, as the translator writes them
(`FCtx.logicalBitCastExpr?`), and the proof that they are those of the generated instance. -/
def castBits (f : Func) (t : TyId) : String × String :=
  let det := "Cert.toBits?_det (fun _ => rfl)"
  let lanes (n : Nat) (c : TyId) (x v : String) : String × String := match f.types[c]? with
    | some (.int _ w) => (s!"pure (Zig.BitCast.ofLanes {x})", s!"Cert.bits_{v}lanes (n := {n}) (w := {w})")
    | some .bool => (s!"pure (Zig.BitCast.ofBools {x})", s!"Cert.bits_{v}bools (n := {n})")
    | _ => ("Zig.Packed.toBits? x", "fun _ => rfl")
  match f.types[t]? with
  | some .bool => ("pure (if x then 1#1 else 0#1)", det)
  | some (.float w) => ("Zig.Float.toBits? x", s!"Cert.bits_float (fmt := .f{w})")
  | some (.enum n ..) => (s!"pure ({enumName n}.bits x)", det)
  | some (.struct ..) =>
    if packedHasMask f.types t then ("Zig.Packed.toBits? x", "fun _ => rfl") else ("pure (Zig.Packed.toBits x)", det)
  | some (.array n c _) => lanes n c "x" ""
  | some (.vector n c) => lanes n c "x.lanes" "v"
  | _ => ("pure x", det)

/-- The value of the type `t`, `lean` in the generated code, that the bits `b` make in such a cast, and its proof. -/
def castMake (f : Func) (t : TyId) (lean b : String) : String × String :=
  let other := (s!"Zig.Packed.ofBits? (α := {lean}) {b}", "fun _ => rfl")
  let width (c : TyId) : Option Nat := match f.types[c]? with | some (.int _ w) => some w | _ => none
  match f.types[t]? with
  | some (.int ..) => (s!"pure {b}", "fun _ => rfl")
  | some .bool => (s!"pure ({b} == 1#1)", "fun _ => rfl")
  | some (.float _) => (s!"pure (Zig.Float.ofBits {b})", "fun _ => rfl")
  | some (.array n c _) => match width c, f.types[c]? with
    | some w, _ => (s!"pure (Zig.BitCast.toLanes (n := {n}) (w := {w}) {b})", s!"Cert.make_lanes (n := {n}) (w := {w})")
    | _, some .bool => (s!"pure (Zig.BitCast.toBools {b})", "Cert.make_bools")
    | _, _ => other
  | some (.vector n c) => match width c, f.types[c]? with
    | some w, _ => (s!"pure ⟨Zig.BitCast.toLanes (n := {n}) (w := {w}) {b}⟩", s!"Cert.make_vlanes (n := {n}) (w := {w})")
    | _, some .bool => (s!"pure ⟨Zig.BitCast.toBools {b}⟩", "Cert.make_vbools")
    | _, _ => other
  | _ => other

/-- That each coercion in memory of `f` is one (`Air2Lean/CertCoerce.lean`), which its step then takes for the operand.
`simp` opens `Sem.coerces` before a fact about it applies, so the facts are about what is left of it. -/
def coerceFacts (f : Func) (air : String) : Array String := Id.run do
  let pairs := coercions f
  if pairs.isEmpty then return #[]
  let tys := (pairs.flatMap fun (s, t) => #[s, t]).toList.eraseDups
  let decided := tys.map fun t => (s!"{air}_decided{t}",
    s!"theorem {air}_decided{t} : decidedValueTy {arr printTy f.types} {arr printLayout f.layouts} {t} = true :=\n  Cert.decided_at (f := {air}) (by decide +kernel) _ _ rfl rfl")
  let same := pairs.toList.map fun (s, t) => (s!"{air}_coercesIn{s}_{t}",
    s!"theorem {air}_coercesIn{s}_{t} : Sem.coercesIn {air}.noBody {f.types.size + 1} {s} {t} = true := by decide +kernel")
  let facts := decided ++ same
  return (facts.map (·.2)).toArray ++ #[s!"attribute [local air_sem high] {" ".intercalate (facts.map (·.1))}", ""]

/-- What a `bitcast` of `f` from the type `s` to the type `t` asks before its rule: `Sem.coerces` of an array. `simp`
opens that before a fact about it applies, so the fact is about what is left of it. -/
def noCoercion (f : Func) (air : String) (s t : TyId) : Array String :=
  if !(f.types[s]? matches some (.array ..)) then #[] else
    #[s!"theorem {air}_noCoercion{s}_{t} : Sem.coercesIn {air}.noBody {f.types.size + 1} {s} {t} = false := by decide +kernel",
      s!"attribute [local air_sem high] {air}_noCoercion{s}_{t}"]

/-- The meaning of a `@bitCast` of an array, a vector or an `extern` struct at the version of `f`: by the bits or the
bytes. `simp` opens the tests of a `bitcast` (`Sem.reprApplies`, `Sem.packedCast?`) before their arguments are known, and
this is what is left of them. -/
def castMeaning (f : Func) (air : String) : Array String :=
  let bits := (packedCasts f).any fun (s, t) => lanedTy f s || lanedTy f t
  if (reprCasts f).isEmpty && !bits then #[] else
    #[s!"theorem {air}_castMeaning : Sem.logicalCast {air} = {bool (Sem.logicalCast f)} := rfl",
      s!"attribute [local air_sem high] {air}_castMeaning{if bits then " Cert.run_lift" else ""}", ""]

/-- What a step of `f` rewrites its `@bitCast`s through the bytes in memory by (`Air2Lean/CertReprCast.lean`):
`Zig.reprCast` at the generated dictionaries of the two types. -/
def reprCastFacts (c : StructCtx) (f : Func) (air : String) : Array String := Id.run do
  let mut out := #[]
  let mut names : List String := []
  for (s, t) in reprCasts f do
    let (some a, some b) := (scalar? f s, scalar? f t) | continue
    let stored (u : TyId) := s!"((fun n : Nat => {storedTerm c f air (typeDepth f u) u}) {argFuel f u})"
    let named (u : TyId) (e : String) := withStorageEnc c.structNames f.types f.errorSetBits u e f.layouts
      (ptrBits := f.dialect.ptrBytes * 8) (intExt := f.dialect.intExtOrder?) (reprOpt := true) (order := f.dialect.orderTerm)
    let cast := named s (named t s!"Zig.reprCast ({b.lean}) ({a.decF} w : {a.lean})")
    let same (u : TyId) := s!"(Cert.reprEncOf_same _ {u} (by decide +kernel))"
    names := names ++ [s!"{air}_noLaneCast{s}_{t}", s!"{air}_reprCast{s}_{t}"]
    out := out ++ noCoercion f air s t ++ #[
      s!"theorem {air}_noLaneCast{s}_{t} : Sem.laneCastTys {air} {s} {t} = false := rfl",
      s!"theorem {air}_reprCast{s}_{t} (w : Value) (hw : Encodes {a.encF} {a.decF} w) :",
      s!"    Sem.reprCast {air} {s} {t} w = {b.encF} <$> {cast} :=",
      s!"  Cert.reprCast_via rfl {stored s} {stored t} {same s} {same t} ((fun n : Nat => {typedTerm c f air (typeDepth f s) s}) {argFuel f s}) hw"]
  if names.isEmpty then return #[]
  return out ++ #[s!"attribute [local air_sem high] {" ".intercalate names}", ""]

/-- What a step of `f` rewrites its `@bitCast`s through the bits by (`Air2Lean/CertPackedCast.lean`): the two
dictionaries of each (`Sem.packedCast?`), and the cast as the text that the translator writes for the two types
(`Emit.lean`'s `.bitcast`): `Zig.Packed.bitCast`, `Zig.Packed.toBits?` or `toBits`, or `Zig.Packed.ofBits?`. To an
enum (Zig 0.17) it is the bits and then the check of the tag, `enumCast` (`unionFacts`). -/
def packedCastFacts (c : StructCtx) (f : Func) (air : String) : Array String := Id.run do
  let mut names : List String := []
  let mut checks : List String := []
  let mut out := #[]
  let mut dicts : List TyId := []
  for (s, t) in packedCasts f do
    let (some dict, some dict') := (packedDict? f s, packedDict? f t) | continue
    let (some a, some b) := (scalar? f s, scalar? f t) | continue
    -- A name per function and type: two packed structs with the same fields have the same dictionary, and a law that
    -- has the dictionary itself applies to the casts of the other type too, also in the functions after `f`.
    let (D, D') := (s!"{air}_dict{s}", s!"{air}_dict{t}")
    for (u, d) in [(s, dict), (t, dict')] do
      unless dicts.contains u do
        dicts := u :: dicts
        out := out.push s!"def {air}_dict{u} : PackedDict := {d}"
    let laned := lanedTy f s || lanedTy f t
    if laned then out := out ++ noCoercion f air s t
    let det := !packedHasMask f.types s
    let (law, law') := (s!"{air}_packed{s}.via", s!"{air}_packed{t}.via")
    -- The bits as the generated code reads them: an enum's by its own function (`enumDecls`).
    let bits := match f.types[s]? with
      | some (.int ..) => "x"
      | some (.enum n ..) => s!"({enumName n}.bits x)"
      | _ => "(Zig.Packed.toBits x)"
    let args := s!"(w : Value) (hw : Encodes {a.encF} {a.decF} w)"
    let at_ (g : String) := s!"(fun x : {a.lean} => {g}) ({a.decF} w)"
    names := names ++ [s!"{air}_castDicts{s}_{t}", s!"{air}_cast{s}_{t}"]
    out := out.push s!"theorem {air}_castDicts{s}_{t} : packedCast? {air} {s} {t} = some ({D}, {D'}) := rfl"
    if let (some ty@(.enum n ..), some (sgn, width)) := (f.types[t]?, Sem.enumTag? f t) then
      let some (_, lean) := c.structNames.find? (·.1 == n) | continue
      let ofInt := s!"{c.ns}.{lean}.{helperLookup ty (c.structNames.map (·.2)) "ofInt?"}"
      let (g, proof) := if laned then castBits f s else if det then (s!"pure {bits}", "Cert.toBits?_det (fun _ => rfl)")
        else ("Zig.Packed.toBits? x", "fun _ => rfl")
      -- With the check (as `unionFacts` states it), since the two sides write the width of the bits in two ways.
      let check := s!"{b.encF} <$> Zig.enumOf ({ofInt} (Zig.val {bool sgn} b)) safe"
      out := out.push s!"theorem {air}_cast{s}_{t} (safe : Bool) {args} :\n    (packedBits? {D} w >>= fun b => {check}) =\n      (({at_ g} : Zig.Result (BitVec {width})) >>= fun b => {check}) :=\n  congrArg (· >>= _) (Cert.packedBits?_via {law} ({proof}) hw)"
      checks := checks ++ [s!"{air}_cast{s}_{t}"]
    else
      let (g, proof) := if laned then
          let ((g, hg), (m, hm)) := (castBits f s, castMake f t b.lean "bits")
          match f.types[s]?, f.types[t]? with
          | _, some (.int ..) => (g, s!"Cert.cast_bits ({hg}) rfl")
          | some (.int ..), _ => ((castMake f t b.lean "x").1, s!"Cert.cast_make ({hm}) rfl")
          | _, _ =>
            let bits := ((Sem.packable? f s).map (·.bits)).getD 0
            (s!"(({g} : Zig.Result (BitVec {bits})) >>= fun bits => {m})", s!"Cert.cast_both (n := {bits}) ({hg}) ({hm}) rfl")
        else match f.types[s]?, f.types[t]? with
        | _, some (.int ..) =>
          if det then (s!"pure {bits}", "Cert.cast_toInt_det (fun _ => rfl) rfl") else ("Zig.Packed.toBits? x", "Cert.cast_toInt rfl")
        | some (.int ..), _ | some (.enum ..), _ =>
          (s!"Zig.Packed.ofBits? (α := {b.lean}) {bits}", "Cert.cast_ofDet (fun _ => rfl) rfl")
        | _, _ => (s!"Zig.Packed.bitCast ({b.lean}) x", "fun _ => rfl")
      out := out.push s!"theorem {air}_cast{s}_{t} {args} :\n    packedBitCast {D} {D'} w = {b.encF} <$> {at_ g} :=\n  Cert.packedBitCast_via (g := fun x : {a.lean} => {g}) {law} {law'} rfl ({proof}) hw"
  if names.isEmpty then return #[]
  -- After the arguments, as the operand's type and value are known then.
  return out ++ #[s!"attribute [local air_sem high] {" ".intercalate names}"] ++
    (if checks.isEmpty then #[] else #[s!"attribute [local air_sem ↓] {" ".intercalate checks}"]) ++ #[""]

/-- That the decoding of a vector undoes its encoding, for the vectors that `f` casts. -/
def laneDecFacts (f : Func) (air : String) : Array String := Id.run do
  let mut out := #[]
  for t in ((packedCasts f ++ reprCasts f).map (·.1)).toList.eraseDups do
    unless (Sem.vecTy? f t).isSome do continue
    let some sc := scalar? f t | continue
    out := out ++ #[s!"theorem {air}_decLanes{t} (v : {sc.lean}) : {sc.decT (sc.enc "v")} = v :=\n  toVec_ofVec (fun _ => by first | rfl | simp only [air_sem]) v",
      s!"attribute [local air_sem ↓] {air}_decLanes{t}"]
  return out

/-- The proof that the bits of `packedDict? f t` give a value back (`Sem.PackedDict.Reads`), for a type without
undetermined bits. -/
partial def packedReads (f : Func) (t : TyId) : String := match f.types[t]? with
  | some (.int s w) => s!"(Cert.reads_int {bool s} {w})"
  | some .bool => "Cert.reads_bool"
  | some (.struct _ _ fields) =>
    s!"(Cert.reads_struct {fields.toList.foldr (fun (_, p) rest => s!"(.cons {packedReads f p} {rest})") ".nil"})"
  | _ => "(Cert.reads_enum _ _ _ _)"

/-- The law of `==` on the payloads of the type `t` in optionals (`Sem.Cert.PayloadEq`). -/
partial def payloadEqLaw (f : Func) (t : TyId) : String := match f.types[t]? with
  | some .bool => "Cert.payload_bool"
  | some .void => "Cert.payload_void"
  | some (.errorSet _) => "Cert.payload_err"
  | some (.enum n ..) => s!"(Cert.payload_int {enumName n}.ofBits_bits)"
  | some (.optional c) => s!"(Cert.payload_opt {payloadEqLaw f c})"
  | _ => "(Cert.payload_int (bits := id) (of := id) fun _ => rfl)"

/-- The optional types whose values `f` compares. -/
def optEqTys (f : Func) : Array TyId :=
  let tys := instTys f
  ((allInsts f.body).filterMap fun i => match i.op with
    | .cmp _ a _ => (valTy? tys a).filter (plainOptEq f)
    | _ => none).toList.eraseDups.toArray

/-- What a step of `f` rewrites its comparisons of optionals by (`Air2Lean/CertOptEq.lean`). -/
def optEqFacts (f : Func) (air : String) : Array String :=
  (optEqTys f).flatMap fun (t : TyId) => Option.getD (dflt := #[]) do
    let some (Ty.optional c) := f.types[t]? | none
    let sc ← scalar? f t
    some #[
      s!"theorem {air}_unpacked{t} : packedVal? {air} {t} = none := rfl",
      s!"theorem {air}_optEq{t} (w w' : Value) (hw : Encodes {sc.encF} {sc.decF} w) (hw' : Encodes {sc.encF} {sc.decF} w') :\n    plainEq w w' = pure ({sc.decF} w == {sc.decF} w') :=\n  Cert.plainEq_via (Cert.plain_opt {payloadEqLaw f c}) hw hw'",
      s!"attribute [local air_sem] Cert.not_beq {air}_unpacked{t} {air}_optEq{t}", ""]

/-- The error sets whose values `f` compares: they have no bits (`Sem.packedVal?`), so the names decide
(`Air2Lean/SemCompare.lean`). -/
def errEqTys (f : Func) : Array TyId :=
  let tys := instTys f
  (allInsts f.body).foldl (init := #[]) fun out i => match i.op with
    | .cmp _ a _ => match valTy? tys a with
      | some t => if f.types[t]? matches some (.errorSet _) && !out.contains t then out.push t else out
      | none => out
    | _ => out

/-- That the types of `errEqTys` have no bits. -/
def errEqFacts (f : Func) (air : String) : Array String := (errEqTys f).flatMap fun t =>
  #[s!"theorem {air}_unpacked{t} : packedVal? {air} {t} = none := rfl", s!"attribute [local air_sem] {air}_unpacked{t}", ""]

/-- What a step of `f` rewrites its comparisons of packed structs by (`Air2Lean/CertPackedEq.lean`): `Zig.Packed.eq?`
where a bit can be undetermined, else the equality of the structure, as `FCtx.packedEq?` chooses. -/
def packedEqFacts (f : Func) (air : String) : Array String := Id.run do
  let mut names := ""
  let mut out := #[]
  for t in packedEqTys f do
    let (some D, some sc) := (packedDict? f t, scalar? f t) | continue
    let (g, proof) := if packedHasMask f.types t
      then (s!"Zig.Packed.eq? ({sc.decF} w) ({sc.decF} w')", s!"Cert.packedEq_via {air}_packed{t}.via hw hw'")
      else (s!"pure ({sc.decF} w == {sc.decF} w')",
        s!"Cert.packedEq_det {air}_packed{t}.via {packedReads f t} (fun _ => rfl) hw hw'")
    names := s!"{names} {air}_packedEq{t}"
    out := out.push s!"theorem {air}_packedEq{t} (w w' : Value) (hw : Encodes {sc.encF} {sc.decF} w) (hw' : Encodes {sc.encF} {sc.decF} w') :\n    packedEq {D} w w' = {g} :=\n  {proof}"
  if names.isEmpty then return #[]
  -- `List.isEmpty_nil`: such a `switch` has no ranges (`Sem.caseHit`).
  return out ++ #[s!"attribute [local air_sem] itemEq List.isEmpty_nil Cert.not_beq{names}", ""]

/-- What a step of `f` rewrites its accesses through places by (`Air2Lean/CertPlace.lean`): the place that each
pointer type names (`Sem.place?`), which the kernel evaluates; a load from it and a store to it as the generated
operation, at the target's byte order (`Zig.loadBits`, `Zig.loadBitsOf .big`, `Zig.loadBitsExt`, `Zig.loadLane`, …),
or as a load and a store of the lane's own cell; and the lane or the field that a pointer to one is made for. -/
def bitPlaceFacts (c : StructCtx) (f : Func) (air : String) : Array String := Id.run do
  unless hasPlaces f do return #[]
  let mut out := #[]
  let mut names : List String := []
  let tys := instTys f
  let order := if f.dialect.bigEndian then ".big" else ".little"
  for t in placeTys f do
    let (some place, some a, some ct) := (Sem.place? f t, Sem.ptrAlignOf f t, Sem.pointee? f t) | continue
    let some sc := scalar? f ct | continue
    match place with
    | .bits rule host off _ =>
      let some D := packedDict? f ct | continue
      let x := s!"({sc.lean})"
      let (R, size) := match rule with
        | .field => (".field", host)
        | .padded size => (s!"(.padded {size})", size)
        | .lane => (".lane", host)
      -- The generated operation (`Emit.lean`'s `FCtx.hostAccess`).
      let op (name : String) := match rule with
        | .padded _ => s!"Zig.{name}Bits" ++ s!"Ext {order} {host}"
        | .field => s!"Zig.{name}Bits" ++ if f.dialect.bigEndian then "Of .big" else ""
        | .lane => s!"Zig.{name}Lane" ++ if f.dialect.bigEndian then "Of .big" else ""
      -- That it is the rule's, by name: `rfl` alone would open both down to the bits. At a little-endian target the
      -- operation without a byte order is a definition of its own.
      let same (name : String) := "by exact " ++ match rule with
        | .padded _ => s!"Cert.{name}Bits_padded .."
        | .field => if f.dialect.bigEndian then s!"Cert.{name}Bits_field .." else s!"Zig.{name}BitsOf_little .."
        | .lane => if f.dialect.bigEndian then s!"Cert.{name}Bits_lane .." else s!"Zig.{name}LaneOf_little .."
      let at_ := s!"{size} {a} {off}"
      out := out ++ #[
        s!"def {air}_place{t} : Place := .bits {R} {host} {off} {D}",
        s!"theorem {air}_placeOf{t} : place? {air} {t} = some {air}_place{t} := rfl",
        s!"theorem {air}_loadPlace{t} (q : Zig.Ptr) : loadPlace {air} {air}_place{t} {a} q = {sc.encF} <$> {op "load"} {x} {at_} q :=\n  Cert.loadPlace_via {air}_packed{ct}.via (fun _ => {same "load"}) q",
        s!"theorem {air}_putPlace{t} (q : Zig.Ptr) (w : Value) (hw : Encodes {sc.encF} {sc.decF} w) :\n    Cert.putPlace {air} {air}_place{t} {a} q w = {op "store"} (α := {x}) {at_} q ({sc.decF} w) :=\n  Cert.putPlace_via {air}_packed{ct}.via (fun _ _ => {same "store"}) q hw"]
      names := names ++ ["placeOf", "loadPlace", "putPlace"].map (s!"{air}_{·}{t}")
      -- Each operand that `f` stores there.
      let stored := (allInsts f.body).filterMap fun i => match i.op with
        | .store p v => if valTy? tys p == some t && !v.isUndef then some (printVal v) else none
        | _ => none
      for (v, k) in stored.toList.eraseDups.zipIdx do
        out := out.push s!"theorem {air}_storePlace{t}_{k} (env : Env) (q : Zig.Ptr) :\n    storePlace {air} env {air}_place{t} {a} q {v} = (do Cert.putPlace {air} {air}_place{t} {a} q (← StateT.lift (operand {air} env {v}))) :=\n  Cert.storePlace_put {air} env rfl {a} q rfl"
        names := names ++ [s!"{air}_storePlace{t}_{k}"]
      -- The generated code has no store of `undefined` to a lane (`Check.lean`).
      unless rule matches .lane do
        let undef := match rule with
          | .padded _ => s!"Zig.storeUndefBitsExt {order} {host}"
          | _ => if f.dialect.bigEndian then "Zig.storeUndefBitsOf .big" else "Zig.storeUndefBits"
        out := out.push s!"theorem {air}_undefPlace{t} (env : Env) (q : Zig.Ptr) (u : TyId) :\n    storePlace {air} env {air}_place{t} {a} q (.undef u) = {undef} ({D}).bits {at_} q := rfl"
        names := names ++ [s!"{air}_undefPlace{t}"]
    | .cell ct off =>
      -- The lane's address: the vector's own at offset 0, as the generated code writes it (`FCtx.accessAt`).
      let al := Nat.gcd a off
      let (q, load, store) := if off == 0 then
          ("q", s!"congrArg (loadAs {air} {ct} · {al}) q.add_zero", s!"congrArg (storeAs {air} env · {al} v) q.add_zero")
        else (s!"(q.add {off})", "rfl", "rfl")
      out := out ++ #[
        s!"def {air}_place{t} : Place := .cell {ct} {off}",
        s!"theorem {air}_placeOf{t} : place? {air} {t} = some {air}_place{t} := rfl",
        s!"theorem {air}_loadPlace{t} (q : Zig.Ptr) : loadPlace {air} {air}_place{t} {a} q = loadAs {air} {ct} {q} {al} := {load}",
        s!"theorem {air}_storePlace{t} (env : Env) (q : Zig.Ptr) (v : Val) :\n    storePlace {air} env {air}_place{t} {a} q v = storeAs {air} env {q} {al} v := {store}"]
      names := names ++ ["placeOf", "loadPlace", "storePlace"].map (s!"{air}_{·}{t}")
  let made := (allInsts f.body).flatMap fun i => match i.op with
    | .elemPtr p _ | .bitcast _ p => match (valTy? tys p).bind fun t => (Sem.lanePtr? f t i.ty).join.map (t, ·) with
      | some (t, k) => #[(s!"lane{t}_{i.ty}", s!"lanePtr? {air} {t} {i.ty} = some (some {k})")]
      | none => #[]
    | .fieldPtr p idx => match (valTy? tys p).bind fun t => (Sem.fieldPtrOffset? f t idx i.ty).map (t, ·) with
      | some (t, off) => if !(f.placeTy t || f.placeTy i.ty) then #[] else
        -- Also as `fieldPtrOffset?` opens for a packed struct, whose fields have no offsets of their own
        -- (`Func.fieldOffset?`): `simp` can open it before it knows the base's type.
        #[(s!"bitField{t}_{idx}_{i.ty}", s!"fieldPtrOffset? {air} {t} {idx} {i.ty} = some {off}"),
          (s!"bitFieldAt{t}_{idx}_{i.ty}",
            s!"(unionFieldOffset? {air} {t} {idx} {i.ty}).or (packedFieldOffset? {air} {t} {idx} {i.ty}) = some {off}")]
      | none => #[]
    | _ => #[]
  for (n, fact) in made.toList.eraseDups do
    names := names ++ [s!"{air}_{n}"]
    out := out.push s!"theorem {air}_{n} : {fact} := by decide +kernel"
  if names.isEmpty then return out
  -- `↓`: before the simp set unfolds `place?`, `lanePtr?` and `fieldPtrOffset?`.
  return out ++ #[s!"attribute [local air_sem ↓] {" ".intercalate names}", ""]

/-- What a step of `f` rewrites its calls of OS rows by (`Air2Lean/CertOs.lean`): the target's OS and its futex ABI,
and the bits of the flags as the generated call has them, per constant and per type. -/
def osFacts (c : StructCtx) (f : Func) (air : String) : Array String := Id.run do
  let calls := (osCalls f).map (·.1)
  if calls.isEmpty then return #[]
  let mut early : List String := []  -- before `simp` opens what the fact is about
  let mut late : List String := []
  let mut out := #[]
  if calls.any (· matches .mmap | .munmap | .mremap) then if let some os := Sem.osTarget? f then
    early := early ++ [s!"{air}_osTarget"]
    out := out.push s!"theorem {air}_osTarget : osTarget? {air} = some {match os with | .linux => ".linux" | .macos => ".macos"} := rfl"
  if calls.any (· matches .futex4 | .futexWaitRaw | .futex3 | .futexWakeRaw) then
    let abi := Sem.linuxAbi f
    let order := if f.dialect.bigEndian then ".big" else ".little"
    let errnos := match abi.errnos with | .generic => ".generic" | .mips => ".mips"
    early := early ++ [s!"{air}_linuxAbi"]
    out := out.push s!"theorem {air}_linuxAbi :\n    linuxAbi {air} = \{ order := {order}, errnos := {errnos}, kernelHigh := {bool abi.kernelHigh} } := by decide +kernel"
  for (v, k) in (osFlagConsts f).zipIdx do
    let (some t, some bits) := (v.constTy?, osConstBits c f v) | continue
    let (some g, some sc, some term) := (osBitsTerm c f t false "x", scalar? f t, constTerm c f v) | continue
    early := early ++ [s!"{air}_osConst{k}"]
    -- A backing integer has its value by the law of its type, as in `packedFacts`.
    let value := match v with
      | .int _ n => if isPackedStruct f t then
          s!"\n    (show packedConst {air} {t} {int n} = pure ({sc.encF} {term}) from {air}_packed{t}.const rfl rfl)" else "rfl"
      | _ => "rfl"
    out := out.push s!"theorem {air}_osConst{k} (env : Env) : bits32 {air} env {printVal v} = pure {bits} :=\n  Cert.bits32_of {air}_packed{t}.via rfl (fun x => {g}) (fun _ => rfl) rfl {value}"
  for t in osFlagTys f do
    let (some D, some sc, some bits) := (packedDict? f t, scalar? f t, osBitsTerm c f t true "x") | continue
    -- `packedFacts` states the dictionary of a packed struct.
    unless isPackedStruct f t do
      early := early ++ [s!"{air}_osDict{t}"]
      out := out.push s!"theorem {air}_osDict{t} : packable? {air} {t} = some {D} := rfl"
    late := late ++ [s!"{air}_osFlags{t}"]
    out := out.push <| s!"theorem {air}_osFlags{t} (w : Value) (hw : Encodes {sc.encF} {sc.decF} w) :\n" ++
      s!"    Cert.flagBits (some {D}) (pure w) = pure ((fun x : {sc.lean} => {bits}) ({sc.decF} w)) :=\n" ++
      s!"  Cert.flagBits_via {air}_packed{t}.via rfl (fun _ => rfl) hw"
  let attr (how : String) (names : List String) : Array String :=
    if names.isEmpty then #[] else #[s!"attribute [local air_sem{how}] {" ".intercalate names}"]
  -- `high`: also after the arguments, as an operand's type is known then.
  return out ++ attr " ↓" early ++ attr " high" (early ++ late) ++ #[""]

/-- The widenings of `f` (`ErrFact.within`): an error of a declared set is one of a larger set. Also for a
function without a type in memory, whose own results widen the errors of a call. -/
def withinFacts (c : StructCtx) (f : Func) (air : String) : Array String := Id.run do
  let mut out := #[]
  for (fact, k) in (c.errs f).zipIdx do
    let .within small large := fact | continue
    let rec nest : List String → String
      | [] => "false"
      | [e] => s!"(e == {str e})"
      | e :: es => s!"(e == {str e} || {nest es})"
    let norm := "simpa only [List.contains_cons, List.contains_nil, Bool.or_false] using"
    out := out ++ #[
      s!"theorem {air}_within{k} (e : Zig.ErrName) (h : {nest small.toList} = true) :\n    {nest large.toList} = true := by\n  {norm} contains_sub (l := {list str small}) (m := {list str large}) (e := e) (by {norm} h) (by decide +kernel)",
      s!"attribute [local air_sem] {air}_within{k}"]
  return out

/-- What every proof about the AIR `air` of a `folded` function `f` rewrites by: its fields, and the facts
of its structs, arrays, floats and vectors. For another function only the facts of its packed structs and
the widenings of its errors. -/
def openFacts (c : StructCtx) (f : Func) (air : String) : Except String (Array String) := do
  let always := packedFacts c f air ++ withinFacts c f air
  unless folded f do return always
  return always ++ (← airFields f air) ++ #[s!"attribute [local air_sem] {" ".intercalate (fieldLemmas f air)}", ""] ++
    structFacts c f air ++ payloadFacts c f air ++ (← unionFacts c f air) ++ (← arrayFacts c f air) ++ capFacts f air ++ fnAlignFacts f air ++ floatFacts f air ++ vecFacts f air ++
    bitPlaceFacts c f air ++ coerceFacts f air ++ castMeaning f air ++ packedCastFacts c f air ++ reprCastFacts c f air ++ laneDecFacts f air ++ packedEqFacts f air ++ errEqFacts f air ++ optEqFacts f air ++
    osFacts c f air ++ constStoreFacts c f air ++ madeFacts c f air

/-- The stack blocks of `f` and the class of each of its `alloc`s (`Sem.slotsOf`, `Sem.regAlloc`,
`Sem.copyAlloc`). `Sem` reads them off the whole body, which costs `simp` a walk of the body for each: here
the kernel evaluates them (`Air2Lean/SemLocals.lean`), and a step rewrites by the results. `↓`: a fact
applies before `simp` opens the function in it. The class of an `alloc` is also a rule for after its
arguments are simplified: the instruction's id and type are projections until then. -/
def localFacts (f : Func) (air : String) : Except String (Array String) := do
  let some depth := (List.range 256).find? fun n => (Sem.flat n f.body.toList).isSome
    | throw s!"function {f.name}: bodies nested deeper than 255"
  let slot (s : InstId × Nat × Nat) := s!"({s.1}, {s.2.1}, {s.2.2})"
  let mut facts := #[("slots", "slotsOf_flat", s!"slotsOf {air}", list slot (Sem.slotsOf f).toArray)]
  for i in allInsts f.body do
    unless i.op matches .alloc do continue
    let reg := Sem.regAlloc f i.id i.ty
    facts := facts.push (s!"reg{i.id}", "regAlloc_flat", s!"regAlloc {air} {i.id} {i.ty}", bool reg)
    unless reg do
      facts := facts.push (s!"copy{i.id}", "copyAlloc_flat", s!"copyAlloc {air} {i.id} {i.ty}",
        bool (Sem.copyAlloc f i.id i.ty))
  let names := facts.toList.map fun (n, _) => s!"{air}_{n}"
  let classes := names.drop 1
  return facts.map (fun (n, law, lhs, rhs) =>
      s!"theorem {air}_{n} : {lhs} = {rhs} := {law} {depth} (by decide +kernel)") ++
    #[s!"attribute [local air_sem ↓] {" ".intercalate names}"] ++
    (if classes.isEmpty then #[] else #[s!"attribute [local air_sem] {" ".intercalate classes}"]) ++ #[""]

/-- Has `f` an atomic op on an enum, a packed struct or an optional pointer (`Air2Lean/SemPackedAtomic.lean`)? -/
def hasPackedAtomic (f : Func) : Bool := (atomicTys f).any fun t => atomicBits f t || atomicOpt f t

/-- The proof term of `StoredAll air.noBody (n + k) t _ _`, for a type that is `awaitable`. -/
partial def storedAllTerm (c : StructCtx) (f : Func) (air : String) (k : Nat) (t : TyId) : String :=
  if hasDeclaredErr f t then match f.types[t]? with
    | some (.errorUnion _ p) =>
      let w16 := if f.errorSetBits == 16 then "16" else ""
      s!"(StoredAll.errUnion{w16} (f := {air}.noBody) (n := n + {k - 1}) (t := {t}) rfl rfl (by decide) (by decide) (by decide) (by decide) " ++
        s!"{storedAllTerm c f air (k - 1) p})"
    | _ => "?"
  else s!"(StoredAll.of_typed {storedTerm c f air k t} {typedTerm c f s!"{air}.noBody" k t} {(leftInverse? c f t).getD "(fun _ => rfl)"})"

/-- The facts of the awaits and cancels of `f`, by the type of a future's result and of the pointer to the future
(`Air2Lean/CertFuture.lean`), and their names. -/
def futureFacts (c : StructCtx) (f : Func) (air : String) : List String × Array String := Id.run do
  let tys := instTys f
  let used (op : ThreadFn) := ((allInsts f.body).filterMap fun i => match i.op with
    | .call (.func n ..) args => if threadFn? n f.ioModel == some op then futureResultTy? f tys args[0]? else none
    | _ => none).toList.eraseDups
  let (awaits, cancels) := (used .futureAwait, used .futureCancel)
  let mut names : List String := []
  let mut out : Array String := #[]
  for r in ((awaits ++ cancels).map (·.2)).eraseDups do
    let some sc := fieldScalar? f r | continue
    let (d, x) := (typeDepth f r, s!"({sc.lean})")
    let D := c.dict f r x
    out := out.push s!"theorem {air}_result{r} : StoredAll {air}.noBody ({air}.types.size + 1) {r} {sc.encF} {D} :=\n  (fun n : Nat => {storedAllTerm c f air d r}) {argFuel f r}"
    let tree (op : String) := if (namedDict? c.structNames f r).isSome then s!"@{op} Tgt {x} {D} p" else s!"{op} {x} p"
    for (op, rule, uses) in [("awaitTree", "await", awaits), ("cancelTree", "cancel", cancels)] do
      if uses.any (·.2 == r) then
        names := names ++ [s!"{air}_{rule}{r}"]
        out := out.push s!"theorem {air}_{rule}{r} \{Tgt : Type} (p : Zig.Ptr) :\n    (StateT.lift (@{op} Tgt Value (resultDict {air} {r}) p) : Zig.CM Tgt Frame Value) =\n      {sc.encF} <$> StateT.lift ({tree op}) :=\n  {air}_result{r}.{rule} rfl p"
  for (p, r) in (awaits ++ cancels).eraseDups do
    names := names ++ [s!"{air}_future{p}"]
    out := out.push s!"theorem {air}_future{p} : futureResult? {air} (some {p}) = some (resultDict {air} {r}) :=\n  futureResult?_of rfl rfl {air}_result{r} rfl"
  return (names, out)

/-- The facts of `f`'s types that a step of a concurrent function rewrites with: the kind of each atomic
op's pointee (`Sem.atomicFor?`), the parts of each aggregate (`Sem.initCount?`, `Sem.sentinelValue?`) and the value of each constant one (`constTuple?`). -/
def concFacts (c : StructCtx) (f : Func) (air : String) : List String × Array String := Id.run do
  let tys := instTys f
  let mut uses : Array (Sem.AtomicUse × String × TyId) := #[]
  for i in allInsts f.body do
    let some (u, su, p) := (match i.op with
      | .atomicLoad p _ => some (Sem.AtomicUse.load, ".load", p)
      | .atomicStore p .. => some (.store, ".store", p)
      | .atomicRmw op _ p _ => some (.rmw op, s!"(.rmw {rmwOp op})", p)
      | .cmpxchg _ p .. => some (.cmpxchg, ".cmpxchg", p)
      | _ => none : Option (Sem.AtomicUse × String × Val)) | continue
    let some c := (valTy? tys p).bind (Sem.pointee? f) | continue
    unless uses.any (fun (_, s, t) => s == su && t == c) do uses := uses.push (u, su, c)
  let bitsDict (t : TyId) : Option String := if atomicBits f t then packedDict? f t else none
  let kind (t : TyId) : Sem.AtomicKind → String
    | .int s w cell => s!".int {bool s} {w} {cell}"
    | .bits _ cell arith => s!".bits {(bitsDict t).getD "boolPacked"} {cell} {bool arith}"  -- `atomicPtr`: or `bool`
    | .ptr opt => s!".ptr {bool opt}"
  let mut names : List String := []
  let mut out : Array String := #[]
  for h : n in [0:uses.size] do
    let (u, su, c) := uses[n]
    let some k := Sem.atomicFor? f u c | continue
    names := names ++ [s!"{air}_atomic{n}"]
    out := out.push s!"theorem {air}_atomic{n} : atomicFor? {air} {su} {c} = some ({kind c k}) := rfl"
  for t in (uses.map (·.2.2)).toList.eraseDups do
    let (some D, some sc) := (bitsDict t, scalar? f t) | continue
    let e := sc.lean
    let (o, big) := if f.dialect.bigEndian then (".big", "Of .big") else (".little", "")
    let names' := ["packedOk", "loadBits", "loadBitsU", "storeBits", "storeBitsU", "rmwBits", "casBits", "casWeakBits"].map
      fun m => s!"{air}_{m}{t}"
    let cm (x : String) := s!"Zig.CM Tgt Frame {x}"
    let (enc, dec, via) := (sc.encF, sc.decF, s!"{air}_packed{t}.via")
    let enc' (w : String) := s!"({w} : Value) (h{w} : Encodes {enc} {dec} {w})"
    out := out ++ #[
      s!"theorem {air}_packedOk{t} {enc' "w"} : PackedDict.ok {D} w = true := Cert.packed_ok {via} hw",
      s!"theorem {air}_loadBits{t} \{Tgt : Type} (r : Zig.AtomicOrder) (a : Nat) (p : Zig.Ptr) :",
      s!"    (atomicLoadBits {o} (some r) a p {D} : {cm "Value"}) = {enc} <$> Zig.atomicLoadAsC{big} {e} r a p := Cert.atomicLoadBits_via {via} {o} r a p",
      s!"theorem {air}_loadBitsU{t} \{Tgt : Type} (a : Nat) (p : Zig.Ptr) :",
      s!"    (atomicLoadBits {o} none a p {D} : {cm "Value"}) = {enc} <$> Zig.atomicLoadUnorderedAsC{big} {e} a p := Cert.atomicLoadBits_via_unordered {via} {o} a p",
      s!"theorem {air}_storeBits{t} \{Tgt : Type} (r : Zig.AtomicOrder) (a : Nat) (p : Zig.Ptr) {enc' "w"} :",
      s!"    (atomicStoreBits {o} (some r) a p {D} w : {cm "Unit"}) = Zig.atomicStoreAsC{big} r a p ({dec} w) := (Cert.atomicStoreBits_at (Tgt := Tgt) {via} {o} r a p hw :)",
      s!"theorem {air}_storeBitsU{t} \{Tgt : Type} (a : Nat) (p : Zig.Ptr) {enc' "w"} :",
      s!"    (atomicStoreBits {o} none a p {D} w : {cm "Unit"}) = Zig.atomicStoreUnorderedAsC{big} a p ({dec} w) := (Cert.atomicStoreBits_at_unordered (Tgt := Tgt) {via} {o} a p hw :)",
      s!"theorem {air}_rmwBits{t} \{Tgt : Type} (op : RmwOp) (r : Zig.AtomicOrder) (a : Nat) (p : Zig.Ptr) {enc' "w"} :",
      s!"    (atomicRmwBits {o} op r a p {D} w : {cm "Value"}) = {enc} <$> Zig.atomicRmwAsC{big} (rmwOf op) r a p ({dec} w) := (Cert.atomicRmwBits_at (Tgt := Tgt) {via} {o} r a p op hw :)"] ++
      (([("casBits", "false", ""), ("casWeakBits", "true", "Weak")]).toArray.flatMap fun (m, weak, word) => #[
      s!"theorem {air}_{m}{t} \{Tgt : Type} (s l : Zig.AtomicOrder) (a : Nat) (p : Zig.Ptr) {enc' "w"} {enc' "v"} :",
      s!"    (cmpxchgBits {o} {weak} s l a p {D} w v : {cm "Value"}) = Value.ofOpt {enc} <$> Zig.cmpxchg{word}AsC{big} s l a p ({dec} w) ({dec} v) := (Cert.cmpxchgBits_at (Tgt := Tgt) {via} {o} s l a p {weak} hw hv :)"]) ++ #[
      s!"attribute [local air_sem ↓] {" ".intercalate names'}"]
  let aggs := (allInsts f.body).filterMap fun i => match i.op with
    | .aggregateInit es => some (i.ty, arr printVal es)
    | _ => none
  for (t, es) in aggs.toList.eraseDups do
    let n := names.length
    names := names ++ [s!"{air}_init{n}"]
    out := out.push s!"theorem {air}_init{n} : (initCount? {air} {t} == some (Array.size (α := _root_.Air2Lean.Val) {es})) = true := rfl"
  for t in (aggs.map (·.1)).toList.eraseDups do
    names := names ++ [s!"{air}_sentinel{t}"]
    out := out.push s!"theorem {air}_sentinel{t} : sentinelValue? {air} {t} = none := rfl"
  let consts := (allInsts f.body).flatMap fun i => match i.op with
    | .call _ args => args.filterMap fun v => if v matches .agg .. then (constTuple? f v).map (printVal v, ·) else none
    | _ => #[]
  for (v, w) in consts.toList.eraseDups do
    let n := names.length
    names := names ++ [s!"{air}_const{n}"]
    out := out.push s!"theorem {air}_const{n} : constAgg {air}.noBody {v} = pure ({w}) := rfl"
  -- The word of each futex wait: its dictionary, and an enum's bits in the generated instance.
  let words := (allInsts f.body).filterMap fun i => match i.op with
    | .call (.func n ..) args =>
      if (threadFn? n f.ioModel).any fun fn => fn matches .futexWait | .futexWaitU then futexTy? tys args else none
    | _ => none
  for t in words.toList.eraseDups do
    let some d := futexDict? f t | continue
    names := names ++ [s!"{air}_word{t}"]
    out := out.push s!"theorem {air}_word{t} : packable? {air} {t} = some ({d}) := rfl"
    if let some (.enum n ..) := f.types[t]? then
      names := names ++ [s!"{air}_wordBits{t}"]
      out := out.push
        s!"theorem {air}_wordBits{t} (v : {enumName n}) : Zig.Packed.toBits v = {enumName n}.bits v := rfl"
  return (names, out)

/-- The lemmas of a step of a function with labelled switches: what its exits stand for (`LoopCertData.pend?`) and a
round; and those of the run from the defaults (`startSelectors`). -/
def dispatchSet (f : Func) (loops : Array LoopCertData) (d : String) : List String :=
  (if (startCells f).isEmpty then [] else ["Renumber.execFuncAt", "Renumber.execFuncVAt", "Renumber.selFrame"]) ++
  if !loops.any (·.labelled) then [] else
    ["execRound"] ++
      match (loops.filterMap (·.pend? d)).toList with | [] => [] | ps => "exitRes" :: ps

/-- The first step of a function with labelled switches, or with registers allocated in or after a loop: the run starts
from the defaults of these fields (`startCells`) of the generated locals `L` (`Renumber.execFunc_selectors`), so that
the frame is that of a generated state from the start. `cellFree`: the theorem that the oracle's answers name no cell,
for a function that calls others. -/
def startSelectors (f : Func) (sh : CertShape) (L oracle cellFree air d : String) (viewed : Bool) : Array String :=
  let sels := startCells f
  if sels.isEmpty then #[] else
  let oracle := if oracle.contains ' ' then s!"({oracle})" else oracle
  let enc (k : InstId) (t : TyId) := ((scalar? f t).getD (sig f).ret).enc s!"(default : {L}).{loopField sh k}"
  let sel := list (fun ((k, t) : InstId × TyId) => s!"({k}, {enc k t})") sels.reverse
  let depth := ((List.range 256).find? fun n => (Sem.flat n f.body.toList).isSome).getD 0
  let zero := s!"(Renumber.cntBody_zero {depth} (by decide +kernel))"
  let calls := if asksOracle f then s!"(.inl {cellFree})" else s!"(.inr {zero})"
  #[if viewed then s!"  rw [Renumber.execFuncV_selectors {sel} program {oracle} _ {air} _ {calls}\n" ++
      s!"    (by intro k items h; simp only [view_{d}] at h; (repeat' split at h) <;> cases h <;>\n" ++
      "      exact Renumber.all_noCell (by intro v; first | rfl | (cases v <;> rfl)) _)]"
    else s!"  rw [Renumber.execFunc_selectors {sel} program {oracle} {air} _ {calls}]"]

/-- The premise of a clique's completeness that the oracle `o`'s answers name no cell, for a clique with `startCells`
(`Renumber.least_of_cellFree`). -/
def cellFreeBinder : String := " (h₀ : Renumber.Oracle.CellFree o)"

/-- The theorem that the answers of the oracle `oracle` name no cell, where a function of `callers` starts from
defaults (`startSelectors`). `binders`, `args`: the parameters of the oracle. -/
def cellFreeCert (callers : Array Func) (oracle : String) (binders args : String := "") : Array String :=
  if !callers.any fun f => !(startCells f).isEmpty && asksOracle f then #[] else
  #[s!"/-- No answer of `{oracle}` names a register cell. -/",
    s!"theorem {oracle}_cellFree {binders}: Renumber.Oracle.CellFree {if args.isEmpty then oracle else s!"({oracle} {args})"} := by",
    -- `gen`, `genC` and `callGen` are lists (`answersCert`): a goal for each item and one for the other names.
    if ["gen", "genC", "callGen"].contains oracle then
      s!"  unfold {oracle}\n  refine Renumber.cellFree_of_answers ?_ ?_\n  repeat' first | exact True.intro | refine And.intro ?_ ?_\n" ++
      "  all_goals (intro name args h; dsimp only)"
    else s!"  intro name args h\n  unfold {oracle}", "  all_goals repeat' first",
    "    | exact Renumber.returns_enc_lift (by intro v; first | rfl | (cases v <;> rfl) | simp only [air_sem]) _",
    "    | exact Renumber.returns_enc (by intro v; first | rfl | (cases v <;> rfl) | simp only [air_sem]) _",
    "    | exact Renumber.modelCall_cellFree program _ _ h",
    "    | exact Renumber.returns_stuck (M := Zig.MemM)"] ++
    (if oracle == "genC" then #[
      "    | exact LoopMonad.returns_mem (gen_cellFree _ _ h)",
      "    | exact Renumber.returns_shared (Renumber.modelCall_cellFree program _ _ h)",
      "    | exact Renumber.returns_shared (gen_cellFree _ _ h)",
      "    | exact Renumber.openCall_cellFree _ program _ _ h"] else #[]) ++ #[
    "    | (refine Renumber.returns_lift_bind fun _ => ?_)",
    "    | (refine LoopMonad.returns_bind (LoopMonad.returns_true _) fun _ _ => ?_)",
    "    | split", ""]

/-- The oracle `name` of the type `oracle`, in the monad `monad`: a definition for each name of `arms`, over `args`, and
`other` for any other name (`Sem.answer`). `<name>_at_<i>` is the equation of the name at place `i`, for `simp`. -/
private def answersCert (name oracle monad doc other : String) (arms : Array (String × String)) : Array String :=
  let deep := PolicyCert.depth arms.size
  let arm (a : String × String) := s!"  ({str a.1}, fun {if (a.2.splitOn "args").length > 1 then "args" else "_"} =>\n    {a.2})"
  #[s!"{deep}def {name}Arms : List (String × (List Value → {monad} Value)) := [\n{",\n".intercalate (arms.map arm).toList}]\n",
    s!"{deep}theorem {name}_names : ({name}Arms.map (·.1)).Nodup :=\n  names_of (names := {list (str ·.1) arms}) rfl (by decide +kernel)\n",
    s!"/-- {doc} -/\ndef {name} : {oracle} := answer ({other}) {name}Arms\n"] ++
  (arms.zipIdx.map fun (a, i) =>
    s!"{deep}@[local air_sem] theorem {name}_at_{i} (args : List Value) : {name} {str a.1} args =\n    {a.2} :=\n  answer_at {name}_names {i} rfl args") ++ #[""]

/-- The loop machinery of a function with loops (`docs/air-semantics.md` §Loops): its AIR's field
lemmas, the exit encoding, and per loop (innermost first) the one-iteration lemma, the loop
commutation, the loop's exits and the rewrite used at the loop; then the step proof. -/
def loopCert (f : Func) (sh : CertShape) (ns gen air d : String) (calls : Bool)
    (calleeLemmas : List String) (rm : RunMode) : Except String (Array String × Array String) := do
  let L := s!"{ns}.{sh.localsName}"
  let E := s!"{ns}.{sh.exitName}"
  let enc := s!"enc_{d}"
  let oracleTy := match rm.conc with | some T => s!"Oracle (Zig.ConcM {T})" | none => "Oracle"
  let oracle := if rm.viewCalls then "(viewGen m₀)" else if calls then (if rm.conc.isSome then "genC" else rm.answers) else "call"
  -- The oracle's parameter. A loop's exits do not depend on the answers, except that a hypothesis
  -- `r<i>` names `m₀`.
  let callBinder := if rm.viewCalls then "(m₀ : Zig.Mem) " else if calls then "" else s!"(call : {oracleTy}) "
  let callArg := if rm.viewCalls then "m₀ " else if calls then "" else "call "
  let stuckArg := if rm.viewCalls then "m₀ " else if calls then ""
    else if rm.conc.isSome then "(fun _ _ => Zig.ConcM.liftMem (StateT.lift stuck)) " else "(fun _ _ => StateT.lift stuck) "
  let exitBinder := if rm.viewCalls then callBinder else ""
  let exitArg := if rm.viewCalls then callArg else ""
  let ctx := s!"⟨program, {air}, args, {oracle}, {rm.view}, slots⟩"
  -- The view items `a<i>` of every viewed parameter, and the slice `p<i>` with its size `h<i>` (and
  -- `ViewParam.known`) of those a loop captures (a loop's lemmas are stated for these names).
  let viewsOf (caps : Array (InstId × String)) := rm.views.filter fun v => caps.any (·.1 == v.arg)
  let known (v : ViewParam) := v.known rm.viewCalls
  let binders (cvs : Array ViewParam) : String := String.join <|
    (rm.views.toList.map fun v => s!"(a{v.idx} : Array ({v.sc.lean})) ") ++
    cvs.toList.map fun v =>
      s!"(p{v.idx} : {v.lean}) (hs{v.idx} : a{v.idx}.size = {v.slice s!"p{v.idx}"}.len.toNat){known v s!"p{v.idx}"} "
  let argsOf (cvs : Array ViewParam) : String := String.join <|
    (rm.views.toList.map fun v => s!"a{v.idx} ") ++ cvs.toList.map fun v => s!"p{v.idx} hs{v.idx}{v.knownArg rm.viewCalls} "
  let tys := loopTypes f
  let blank := (sig f).ret
  let scalarOf := loopScalar f tys blank
  let viewOf (k : InstId) : Option ViewParam := rm.views.find? (·.arg == k)
  let regs := frameCells f
  let cellScalar := loopCellScalar f tys blank
  let ctxs ← loopCertData f sh regs
  let held := held? f sh ns d
  let heldArg := if held.isSome then " hs" else ""
  let heldBinder := (held.map (·.binder)).getD ""
  -- That decoding an array of optionals undoes its encoding (`toArr_ofArr`, `toOpt_ofOpt`) is a hypothesis of a
  -- hypothesis of the lemma of a loop that captures one: one more than `simp`'s default depth.
  let nested := ctxs.any fun info => info.caps.any fun (k, _) => match tys[k]?.bind (f.types[·]?) with
    | some (.array _ c _) => (f.types[c]? matches some (.optional _) | some (.errorUnion ..))
    | _ => false
  let simpOpt := rm.simpOpt ++ if nested then " (maxDischargeDepth := 3)" else ""
  -- The frame of a generated state `t`: `st` with the cell of every register and selector, written in increasing
  -- id order (`Frame.setCell_comm`'s normal form). The escaping locals' pointers are in the
  -- environment (`localsReason`).
  let frameOf := loopFrame sh regs cellScalar
  -- The generated state of a frame and an environment.
  let stateOf := loopState sh regs cellScalar L
  let mut out : Array String := (← fieldFacts f air) ++ #["",
    s!"/-- The generated exits of `{f.name}` as AIR exits. -/",
    s!"def {enc} : {E} → Exit",
    (match retScalar? f f.ret with
      | some r => if r.ignoresValue then "  | .ret => .ret .void" else s!"  | .ret v => .ret {r.enc "v"}"
      | none => "  | .ret _ => .ret .void")]
  for k in sh.brT do
    let t := ((sh.blockTys.find? (·.1 == k)).map (·.2)).getD 0
    out := out.push (if f.types[t]? matches some Ty.void then s!"  | .br{k} => .br {k} .void"
      else s!"  | .br{k} v => .br {k} {((blockScalar? f t).getD blank).enc "v"}")
  for k in sh.repT do
    out := out.push s!"  | .rep{k} => .rep {k}"
  for k in sh.dispatches do
    out := out.push s!"  | .dispatch{k} _ => .rep {k}"
  out := out.push ""
  for info in ctxs do
    let some p := info.pend? d | continue
    -- Every constructor has its equation: `simp` then needs no proof that an exit is no other one.
    let same := ((if (sig f).ret.ignoresValue && (retScalar? f f.ret).isSome then ".ret" else ".ret _") ::
      sh.brT.toList.map (fun k =>
        let t := ((sh.blockTys.find? (·.1 == k)).map (·.2)).getD 0
        if f.types[t]? matches some Ty.void then s!".br{k}" else s!".br{k} _") ++ sh.repT.toList.map (s!".rep{·}") ++
      (sh.dispatches.filter (!info.outer.contains ·)).toList.map (s!".dispatch{·} _")).map (s!"  | {·}, s => s")
    out := out ++ #[s!"/-- An exit of the loop {info.inst.id} of `{f.name}` to an enclosing labelled switch writes its selector. -/",
      s!"def {p} : {E} → {L} → {L}"] ++ same ++
      info.outer.map (fun k => s!"  | .dispatch{k} v, s => \{ s with {loopField sh k} := v }") ++ #[""]
  let viewSet (cvs : Array ViewParam) := if rm.views.isEmpty then [] else
    [s!"view_{d}"] ++ cvs.toList.flatMap fun v =>
      v.sizeRules ++ if rm.viewCalls then [s!"r{v.idx}"] else []
  let baseSet := fieldLemmas f air ++ ["air_sem", enc, s!"policy_{d}", s!"entry_{d}", s!"frame_{d}"] ++ dispatchSet f ctxs d ++
    calleeLemmas ++ switchRules f
  -- The tactic that closes a normalized step: equal binds, and after a loop a case split on its
  -- exit, restricted to the exits the loop has (`bind_congr_ok`).
  let close (loops : List (InstId × Nat × String)) (set : List String) : Array String :=
    let text := ", ".intercalate (set ++ ["Exit.again", "exitOk"])
    let infos := loops.toArray.filterMap fun (n, _) => ctxs.find? (·.inst.id == n)
    let inner := loopAlts infos rm.mem rm.conc.isSome fun info =>
      let (n, nfree, va) := (loops.find? (·.1 == info.inst.id)).getD (info.inst.id, 0, "")
      let hyps := CapHyp.proofs (capHyps f rm.views info) text
      let args := String.join ((List.replicate nfree "_" ++ hyps).map (" " ++ ·)) ++ " _" ++
        String.join (held.toList.map fun h => " " ++ h.proof text)
      loopAlt info d rm.views held rm.mem rm.conc.isSome
        (some s!"{d}_loop{n}_exits {va}{args}{if rm.mem && rm.conc.isNone then " _" else ""}") hyps text simpOpt
    -- As in `flatStep`: `split` takes the left side's `match` first. The exits of a loop are of the left side.
    (if enumSwitch f && loops.isEmpty then #["  all_goals refine Eq.symm ?_"] else #[]) ++
      #["  all_goals repeat (first", "    | with_reducible rfl"] ++ inner ++
      -- After a loop the sides stay as they are: an enum's `match` is of the right side, and `split` must take it before
      -- the left side's comparisons of tags.
      (if enumSwitch f && !loops.isEmpty then
        #[s!"    | (refine Eq.symm ?_; split <;> refine Eq.symm ?_ <;> simp (config := \{ failIfUnchanged := false }){stepOpt simpOpt} only [*, {text}])"]
      else #[]) ++
      closeAlts f text simpOpt air rm.conc.isSome rm.results
  let items (cvs : Array ViewParam) : Array String :=
    if rm.viewCalls then (definedItems cvs air "readAt_range" (s!"r{·.idx}")).map (indent 2) else #[]
  -- The rewrite at the loop `k`: `simp` proves its hypotheses, but not that the items of a slice are defined.
  let rewriteAt (k : InstId) : String := s!"{d}_loop{k}" ++ if rm.viewCalls then "" else
    String.join <| ((ctxs.find? (·.inst.id == k)).map fun info =>
      ((viewsOf info.caps).filter (·.unions)).toList.map fun v => s!" (ho{v.idx} := ho{v.idx})").getD []
  let mut done : Array (InstId × Nat × String) := #[]
  for info in ctxs do
    let n := info.inst.id
    let body := info.body
    -- A captured view slice is its parameter's `p<i>`, and the generated loop gets its items `a<i>`.
    let caps := info.caps
    let ownCaps := caps.filter fun (k, _) => (viewOf k).isNone
    let cvs := viewsOf caps
    let vb := binders cvs
    let va := argsOf cvs
    let cells := info.cells
    let xs := caps.map fun (k, _) => match viewOf k with | some v => s!"a{v.idx}" | none => s!"x{k}"
    let hyps := capHyps f rm.views info
    let hypArgs := String.join (hyps.toList.map (" " ++ ·.name)) ++ " s" ++ heldArg
    let round := s!"({d}_loop{n}_round{heldArgs rm.views info (s!"x{·}") (hyps.toList.map (·.name))})"
    let xBinders := " ".intercalate (ownCaps.toList.map fun (k, _) => s!"(x{k} : {(scalarOf k).lean})")
    let capVal (val : InstId → String) (k : InstId) : String := match viewOf k with
      | some v => s!"(Value.slice {v.slice s!"p{v.idx}"})"
      | none => (scalarOf k).enc (val k)
    let envHyps (val : InstId → String) := " ".intercalate
      ((caps.toList.map fun (k, _) => s!"(h{k} : env {k} = some ({tys[k]?.getD 0}, {capVal val k}))") ++
        cells.toList.map fun a => s!"(h{a} : env {a} = some ({tys[a]?.getD 0}, .cell {a} {tys[a]?.getD 0} []))")
    let hNames := " ".intercalate ((caps.toList.map fun (k, _) => s!"h{k}") ++ cells.toList.map fun a => s!"h{a}")
    let app (args : Array String) := s!"{gen}.loop{n}{String.join (args.toList.map (" " ++ ·))}"
    let again := s!"{gen}.again{n}"
    let F := frameOf
    let settled (e s : String) := F "st" (info.settled d e s)
    -- Inner loops of this body: their rewrites and exits.
    let bodyIds := (allInsts body).map (·.id)
    let inner := done.filter fun (k, _) => bodyIds.contains k
    let innerSet := inner.toList.map fun (k, _) => rewriteAt k
    let bodySet := baseSet ++ viewSet cvs ++ (caps.toList.map fun (k, _) => s!"h{k}") ++
      (cells.toList.map fun a => s!"h{a}") ++ innerSet ++ ["Env.val", "Frame.cell"] ++
      CapHyp.rules hyps ++ (held.toList.filter (!·.cells.isEmpty)).map fun _ => "↓hs"
    let ownXs := ownCaps.map fun (k, _) => s!"x{k}"
    let bodyRhs := if rm.conc.isSome then s!"(fun r => ({enc} r.1, {settled "r.1" "r.2"})) <$> ({app xs}).run s"
      else if rm.mem then s!"((fun r => ({enc} r.1, {settled "r.1" "r.2"})) <$> ({app xs}).run s).run m"
      else s!"(fun r => (({enc} r.1, {settled "r.1" "r.2"}), m)) <$> ({app xs}).run s"
    out := out ++ stepBudget f (allInsts body) ++ #[
      s!"theorem {d}_loop{n}_body {callBinder}{vb}(args : List Value) (slots : List (InstId × Zig.Ptr)) (env : Env) (st : Frame) {xBinders}",
      s!"    {envHyps (s!"x{·}")}{CapHyp.binders hyps} (s : {L}){heldBinder}{if rm.conc.isSome then "" else " (m : Zig.Mem)"} :",
      (let run := s!"{info.round ctx}.run {F "st" "s"}"
       if rm.conc.isSome then s!"    {run} =" else s!"    ({run}).run m ="),
      s!"      {bodyRhs} := by"] ++ info.openState f (!inner.isEmpty) ++ items cvs ++
      ((held.toArray.filter (!·.cells.isEmpty)).map fun h => s!"  dsimp only [held_{h.d}] at hs") ++
      errNormal f ((hyps.toList.filter (!·.union)).map (·.name)) ++ #[
      s!"  conv => rhs; rw [{unfoldName f s!"{gen}.loop{n}"}]",
      s!"  simp{stepOpt simpOpt} only [{", ".intercalate bodySet}]"] ++ close inner.toList bodySet ++ #[""]
    let stateMap (st : String) := s!"(fun s : {L} => {F st "s"})"
    let bodyArgs := s!"{callArg}{va}args slots env st {" ".intercalate ownXs.toList} {hNames}{String.join (hyps.toList.map (" " ++ ·.name))}"
    -- The rule of the loop, from the round's lemma over `vars`.
    let rule (name body : String) (vars : String) (post : String) : Array String :=
      (match held with
        | none => info.rule name d again enc (stateMap "st") "" s!"(fun {vars} => {body})" post
        | some h => info.heldRule name h.d d again enc (stateMap "st") round
          s!"(fun s hs{(vars.drop 1).toString} => {body})" ((post.drop 1).toString)).toArray.map ("  " ++ ·)
    let commHead := #[
      s!"theorem {d}_loop{n}_comm {callBinder}{vb}(args : List Value) (slots : List (InstId × Zig.Ptr)) (env : Env) (st : Frame) {xBinders}",
      s!"    {envHyps (s!"x{·}")}{CapHyp.binders hyps} (s : {L}){heldBinder}{if rm.mem then "" else " (m : Zig.Mem)"} :"]
    let heldItems := if held.isSome then items cvs else #[]
    if rm.mem then
      out := out ++ commHead ++ #[
        s!"    {info.run ctx}.run {F "st" "s"} =",
        s!"      {info.resMap d enc (stateMap "st")} <$> (Zig.loop ({app xs}) {again}).run s := by"] ++ heldItems ++ #[
        s!"  {info.unfold}"] ++
        rule "loop_comm" (if rm.conc.isSome then s!"{d}_loop{n}_body {bodyArgs} s{heldArg}"
          else s!"StateT.ext fun m => {d}_loop{n}_body {bodyArgs} s{heldArg} m") "s" "s" ++ #[""]
    else
      out := out ++ commHead ++ #[
        s!"    ({info.run ctx}.run {F "st" "s"}).run m =",
        s!"      (fun r => ({info.resMap d enc (stateMap "st")} r, m)) <$> (Zig.loop ({app xs}) {again}).run s := by"] ++ heldItems ++ #[
        s!"  {info.unfold}"] ++
        rule "loop_comm_pure" s!"{d}_loop{n}_body {bodyArgs} s{heldArg} m" "s m" "s m" ++ #[""]
    let canon := (caps.toList.map fun (k, _) => (k, capVal (s!"x{·}") k)) ++
      cells.toList.map fun a => (a, s!"(.cell {a} {tys[a]?.getD 0} [])")
    let envTerm := canon.foldl (init := "(fun _ => none)") fun acc (k, v) =>
      s!"(Env.set {acc} {k} {tys[k]?.getD 0} {v})"
    let byEnv := " ".intercalate (List.replicate (caps.size + cells.size) "(by simp [env, Env.set])")
    let commArgs := s!"{stuckArg}{va}[] [] env " ++ "{} " ++ s!"{" ".intercalate ownXs.toList} {byEnv}{hypArgs}"
    let hrTy := if rm.mem then s!"(r : ({E} × {L}) × Zig.Mem)\n    (hr : (((Zig.loop ({app xs}) {again}).run s).run m).run = some (.ok r))"
      else s!"(r : {E} × {L})\n    (hr : ((Zig.loop ({app xs}) {again}).run s).run = some (.ok r))"
    let rr := if rm.mem then "r.1.1" else "r.1"
    let on (e : String) := s!"Exit.again {n} {e} = false ∧ exitOk {info.blocks} {info.parents} {e} = true"
    let empty := s!"fun s : {L} => {F "({} : Frame)" "s"}"
    if rm.conc.isSome then
      out := out ++ #[
        s!"theorem {d}_loop{n}_exits {vb}{xBinders}{CapHyp.binders hyps} (s : {L}){heldBinder} :",
        s!"    Returns (fun r => {on s!"({enc} r.1)"}) ((Zig.loop ({app xs}) {again}).run s) := by",
        s!"  let env : Env := {envTerm}"] ++
        (if (info.pend? d).isSome then #[
          s!"  refine returns_of_map (P := fun r => {on "r.1"}) (f := {info.resMap d enc s!"({empty})"}) ?_",
          s!"  rw [← {d}_loop{n}_comm {commArgs}]",
          s!"  exact {info.exitsOk} _", ""]
        else #[
          s!"  exact returns_transfer (P := fun e => {on "e"}) (F := {empty})",
          s!"    ({d}_loop{n}_comm {commArgs})",
          s!"    {info.exitsOk}", ""])
    else
      let comm := if rm.mem then s!"({d}_loop{n}_comm {commArgs})" else s!"(fun m => {d}_loop{n}_comm {commArgs} m)"
      let results := if rm.mem then "m r hr" else "r hr"
      let transfer := if rm.mem then "ok_transfer" else "ok_transfer_pure"
      out := out ++ #[
        s!"theorem {d}_loop{n}_exits {exitBinder}{vb}{xBinders}{CapHyp.binders hyps} (s : {L}){heldBinder}{if rm.mem then " (m : Zig.Mem)" else ""} {hrTy} :",
        s!"    {on s!"({enc} {rr})"} := by",
        s!"  let env : Env := {envTerm}"] ++
        (match info.pend? d with
          | some p => #[s!"  exact {transfer}_exit (enc := {enc}) (F := {empty}) (P := {p})",
              s!"    {info.exitsOk}", s!"    {comm} {results}", ""]
          | none => #[s!"  exact {transfer} (F := {empty})", s!"    {comm}", s!"    {info.exitsOk} {results}", ""])
    -- The rewrite at the loop: values decoded from the environment and the frame.
    let decOf (k : InstId) : String := match viewOf k with
      | some v => s!"a{v.idx}"
      | none => (scalarOf k).decT s!"(env.val {k})"
    let decs := caps.map fun (k, _) => decOf k
    let ownDecs := ownCaps.map fun (k, _) => (scalarOf k).decT s!"(env.val {k})"
    let sliceOf (v : ViewParam) := s!"(Value.toSlice{if v.narrow then "32" else ""} (env.val {v.arg}))"
    let useBinders := String.join <|
      rm.views.toList.map fun v => s!"(a{v.idx} : Array ({v.sc.lean})) "
    let sizeHyps := String.join <|
      cvs.toList.map fun v => s!" (hs{v.idx} : a{v.idx}.size = {v.slice (sliceOf v)}.len.toNat){known v (sliceOf v)}"
    let useViewArgs := String.join <|
      (rm.views.toList.map fun v => s!"a{v.idx} ") ++ cvs.toList.map fun v => s!"{sliceOf v} hs{v.idx}{v.knownArg rm.viewCalls} "
    let useHyps := " ".intercalate
      ((caps.toList.map fun (k, _) => match viewOf k with
        | some v => s!"(h{k} : env {k} = some ({tys[k]?.getD 0}, Value.slice {v.slice (sliceOf v)}))"
        | none => s!"(h{k} : env {k} = some ({tys[k]?.getD 0}, {(scalarOf k).enc ((scalarOf k).decT s!"(env.val {k})")}))") ++
        cells.toList.map fun a => s!"(h{a} : env {a} = some ({tys[a]?.getD 0}, .cell {a} {tys[a]?.getD 0} []))")
    let hst := regs.toList.map fun a =>
        s!"(hc{a} : st.cells {a} = some {(cellScalar a).enc ((cellScalar a).decT s!"(st.cell {a})")})"
    let eqs := regs.toList.map fun a => s!"Frame.setCell_eq _ _ _ hc{a}"
    -- Of a decoded value that is an encoding, that it is defined; of an error its test stays a hypothesis.
    let defined := String.join <| hyps.toList.map fun h =>
      if h.union then s!" (env_defined (g := {(scalarOf h.cap).encF}) (d := {(scalarOf h.cap).decF}) h{h.cap})" else s!" {h.name}"
    let heldCells := regs.filter fun a => held.any (·.cells.any (·.1 == loopField sh a))
    let heldUse := if held.isNone then "" else " " ++ conjunction (heldCells.map fun a =>
      s!"cell_defined (g := {(cellScalar a).encF}) (d := {(cellScalar a).decF}) hc{a}")
    let errHyps := CapHyp.binders (hyps.filter (!·.union)) fun h => (scalarOf h.cap).decT s!"(env.val {h.cap})"
    let useArgs := s!"{callArg}{useViewArgs}args slots env st {" ".intercalate ownDecs.toList} {hNames}{defined} {stateOf "st"}{heldUse}"
    let res := s!"{info.resMap d enc (stateMap "st")} <$>\n        (Zig.loop ({app decs}) {again}).run {stateOf "st"}"
    let rhs := if rm.mem then s!"      {res} := by" else s!"      StateT.lift ({res}) := by"
    out := out ++ #[
      s!"theorem {d}_loop{n} {callBinder}{useBinders}(args : List Value) (slots : List (InstId × Zig.Ptr)) (env : Env) (st : Frame) {info.partBinders}",
      s!"    {info.partHyps}",
      s!"    {useHyps}{sizeHyps}{errHyps}",
      s!"    {" ".intercalate hst} :",
      s!"    {info.run ctx (info.parts.map (·.1))}.run st =",
      rhs,
      s!"  {info.substParts}",
      s!"  have e : {F "st" (stateOf "st")} = st := by",
      "    dsimp only",
      s!"    rw [{", ".intercalate eqs}]",
      "  conv => lhs; rw [← e]"] ++
      (if rm.mem then #[s!"  exact {d}_loop{n}_comm {useArgs}", ""]
      else #["  apply StateT.ext; intro m",
        "  rw [lift_map_run]",
        s!"  exact {d}_loop{n}_comm {useArgs} m", ""])
    done := done.push (n, ownCaps.size, exitArg ++ va)
  let top := done.filter fun (k, _) => (ctxs.find? (·.inst.id == k)).any (·.parents.isEmpty)
  -- A loop after another one is rewritten once the first one's exit is known.
  let stepSet := baseSet ++ (sig f).hypRules ++ viewSet rm.views ++ top.toList.map (fun (k, _) => rewriteAt k) ++
    ["Env.val", "Frame.cell"]
  pure (out, startSelectors f sh L oracle (if rm.viewCalls then "(viewGen_cellFree m₀)" else s!"{oracle}_cellFree") air d (!rm.views.isEmpty) ++
    items rm.views ++ #[s!"  simp{stepOpt simpOpt} only [{", ".intercalate stepSet}]"] ++ close top.toList stepSet)

/-- How a completeness proof runs the functions of its clique. -/
private structure CompleteMode where
  /-- The oracle that answers their calls. -/
  oracle : String := "runOn program table"
  /-- The generated definitions are in `Zig.MemM`. -/
  mem : Bool := false
  /-- They are functions of slices, run with a view of the items (`execFuncV`) from the memory `m₀`. -/
  viewed : Bool := false
  /-- The names of the generated types, for a viewed one (`viewParams`). -/
  structNames : Array (String × String) := #[]

/-- One actual executable declaration, with its original AIR and the existing loop capture
and frame metadata. A loop helper is a member in its own right, rather than a source function
silently removed from the compiler's induction clique. -/
private structure CompleteDecl where
  emitted : EmittedDecl
  source : Func
  shape : CertShape
  loop : Option LoopCertData
  compiler : CompiledMember
  /-- Explicit source/capture binders mapped into the compiler's original formal positions. -/
  positions : Array Nat
  /-- A state binder already exposed in the compiler's body arity. Otherwise `StateT.run`
  supplies the state after the recorded original formals. -/
  statePosition : Option Nat
  mode : CompleteMode := {}
  /-- The slice parameters of `source` that `mode` views. -/
  views : Array ViewParam := #[]

private def completeDecl (frag : Array Func) (shapes : Array (String × CertShape))
    (ns : String) (emitted : EmittedDecl) (compiler : CompiledMember) (mode : CompleteMode := {}) :
    Except String CompleteDecl := do
  let some source := frag.find? (·.name == emitted.id.sourceName)
    | throw s!"actual proof clique contains an uncertified source: {emitted.id.sourceName}"
  let some (_, shape) := shapes.find? (·.1 == source.name)
    | throw s!"actual proof clique has no capture/frame metadata: {source.name}"
  unless compiler.name == compiledName ns emitted do throw "compiler/source declaration identity mismatch"
  let loop ← match emitted.id with
    | .function _ => pure none
    | .loop _ id => do
      let some ctx := ((loopCtx [] [] source.body).reverse).find? (fun (inst, _, _, _) => inst.id == id)
        | throw s!"actual helper has no existing loop metadata: {compiler.name}"
      let info ← loopCertDatum shape (frameCells source) ctx
      unless info.caps.map (·.2) == emitted.params.map (·.1) do
        throw s!"actual helper capture order disagrees with its emitted signature: {compiler.name}"
      pure (some info)
    -- `fragment` excludes a function with a split body.
    | .part .. | .prefix .. =>
      throw s!"actual split-off part has no certificate metadata: {compiler.name}"
  let positions ← emitted.params.mapM fun (name, _) => do
    let some index := compiler.params.findIdx? (fun (actual, binder) => actual == name && binder == "default")
      | throw s!"actual runtime/capture binder is absent from compiler formals: {compiler.name}.{name}"
    pure index
  let extras := (Array.range compiler.params.size).filter (!positions.contains ·)
  let statePosition ← match loop, extras.toList with
    | _, [] => pure none
    | some _, [index] => pure (some index)
    | _, _ => throw s!"unmapped formals in actual executable signature: {compiler.name}"
  let views ← if mode.viewed then viewParams source mode.structNames else pure #[]
  pure { emitted, source, shape, loop, compiler, positions, statePosition, mode, views }

private def CompleteDecl.stem (decl : CompleteDecl) : String :=
  let name := "_".intercalate (decl.emitted.name.splitOn "." |>.map plainName)
  let name := String.ofList (name.toList.map fun c => if c.isAlphanum then c else '_')
  (if decl.loop.isSome then "loop_" else "fn_") ++ name

private def CompleteDecl.values (decl : CompleteDecl) : Array String :=
  decl.emitted.params.mapIdx fun i _ => s!"a{i}"

private def CompleteDecl.binders (decl : CompleteDecl) : String :=
  " ".intercalate ((decl.emitted.params.mapIdx fun i (_, type) => s!"(a{i} : {type})").toList)

/-- The viewed slice whose items the declaration gets as its parameter `i`. -/
private def CompleteDecl.viewAt (decl : CompleteDecl) (i : Nat) : Option ViewParam :=
  match decl.loop with
  | none => decl.views.find? (·.idx == i)
  | some info => info.caps[i]?.bind fun (id, _) => decl.views.find? (·.arg == id)

/-- The viewed slices that the declaration gets, each with its parameter, and the others: a loop's
helper has only the ones that the loop captures. -/
private def CompleteDecl.captured (decl : CompleteDecl) : Array (ViewParam × Nat) :=
  (Array.range decl.emitted.params.size).filterMap fun i => (decl.viewAt i).map (·, i)

private def CompleteDecl.uncaptured (decl : CompleteDecl) : Array ViewParam :=
  decl.views.filter fun v => !decl.captured.any (·.1.idx == v.idx)

/-- The binders of the slices with the items `a<i>` (`p<k>`, its count `hs<k>` and its read `r<k>`, by
the source parameter `k`), and of the items `b<k>` of the slices that the declaration does not get. -/
private def CompleteDecl.viewBinders (decl : CompleteDecl) : Array (String × String) :=
  (decl.captured.flatMap fun (v, i) => #[(s!"p{v.idx}", v.lean),
    (s!"hs{v.idx}", s!"a{i}.size = {v.slice s!"p{v.idx}"}.len.toNat"), (s!"r{v.idx}", v.reads s!"p{v.idx}" s!"a{i}")]) ++
    decl.uncaptured.map fun v => (s!"b{v.idx}", s!"Array ({v.sc.lean})")

/-- The view of the run (`Ctx.view`). -/
private def CompleteDecl.view (decl : CompleteDecl) (d : String) : String :=
  if decl.views.isEmpty then "(fun _ => none)" else
    s!"(view_{d} {" ".intercalate (decl.views.toList.map fun v =>
      match decl.captured.find? (·.1.idx == v.idx) with | some (_, i) => s!"a{i}" | none => s!"b{v.idx}")})"

/-- The memory that the run starts from: a view stays at `m₀`. -/
private def CompleteDecl.memory (decl : CompleteDecl) : String := if decl.mode.viewed then "m₀" else "m"

private def CompleteDecl.context (decl : CompleteDecl) (air d : String) : String :=
  s!"⟨program, {air}, args, {decl.mode.oracle}, {decl.view d}, slots⟩"

/-- The value of the loop's captured instruction `id`, the parameter `i`. -/
private def CompleteDecl.captureValue (decl : CompleteDecl) (i : Nat) (id : InstId) : String :=
  match decl.viewAt i with
  | some v => s!"(Value.slice {v.slice s!"p{v.idx}"})"
  | none => (loopScalar decl.source (loopTypes decl.source) (sig decl.source).ret id).enc s!"a{i}"

private def CompleteDecl.formalValue (decl : CompleteDecl) (index : Nat) : Except String String := do
  if let some i := decl.positions.idxOf? index then return s!"a{i}"
  if decl.statePosition == some index then return "s"
  throw s!"unmapped original compiler formal in {decl.compiler.name}"

private def CompleteDecl.formalType (decl : CompleteDecl) (ns : String) (index : Nat) : Except String String := do
  if let some i := decl.positions.idxOf? index then return decl.emitted.params[i]!.2
  if decl.statePosition == some index then return s!"{ns}.{decl.shape.localsName}"
  throw "unknown varying compiler formal"

private def CompleteDecl.guard (decl : CompleteDecl) (fixed : Array String) : Except String String := do
  let mut tests := #[]
  for index in [:decl.compiler.fixed.size] do
    if let some k := decl.compiler.fixed[index]! then
      let some value := fixed[k]? | throw "missing common compiler fixed parameter"
      tests := tests.push s!"{← decl.formalValue index} = {value}"
  pure (if tests.isEmpty then "True" else " ∧ ".intercalate tests.toList)

/-- Apply a compiler approximation to its actual varying formals. Fixed arguments are not
reintroduced into the partial approximation's type. The guard in the motive binds them to
the caller's fixed tuple before they may justify an arbitrary call-oracle argument. -/
private def CompleteDecl.applyVarying (decl : CompleteDecl) (head : String) : Except String String := do
  let mut app := head
  for index in [:decl.compiler.fixed.size] do
    if decl.compiler.fixed[index]!.isNone then app := s!"{app} {← decl.formalValue index}"
  pure app

/-- `applyVarying`, run from the state `s` for a loop's helper. -/
private def CompleteDecl.approx (decl : CompleteDecl) (head : String) : Except String String := do
  let app ← decl.applyVarying head
  pure <| if decl.loop.isSome && decl.statePosition.isNone then s!"({app}).run s" else app

private def CompleteDecl.loopHyps (decl : CompleteDecl) : String :=
  match decl.loop with
  | none => ""
  | some info =>
    let tys := loopTypes decl.source
    " ".intercalate <|
      ((info.caps.mapIdx fun i (id, _) =>
        s!"(h{id} : env {id} = some ({tys[id]?.getD 0}, {decl.captureValue i id}))").toList ++
        info.cells.toList.map fun id => s!"(h{id} : env {id} = some ({tys[id]?.getD 0}, .cell {id} {tys[id]?.getD 0} []))")

private def CompleteDecl.loopHypNameArray (decl : CompleteDecl) : Array String :=
  match decl.loop with
  | none => #[]
  | some info => (info.caps.map (fun (id, _) => s!"h{id}")) ++ info.cells.map (fun id => s!"h{id}")

private def CompleteDecl.loopHypNames (decl : CompleteDecl) : String :=
  " ".intercalate decl.loopHypNameArray.toList

/-- The parameters of the function that no function reads: the run takes the bytes `w<i>`, whatever the definition's
argument `a<i>` is. -/
private def CompleteDecl.unread (decl : CompleteDecl) : Array Nat :=
  if decl.loop.isSome then #[] else unreadParams decl.source

private def CompleteDecl.extraBinders (decl : CompleteDecl) (ns : String) : String :=
  " ".intercalate <| (decl.viewBinders.toList.map fun (name, type) => s!"({name} : {type})") ++
    (decl.unread.toList.map (s!"(w{·} : Array Zig.Byte)")) ++
    (match decl.loop with
      | none => []
      | some _ => [s!"(args : List Value) (slots : List (InstId × Zig.Ptr)) (env : Env) (st : Frame) {decl.loopHyps} " ++
          s!"(s : {ns}.{decl.shape.localsName})"]) ++
    if decl.mode.viewed then [] else ["(m : Zig.Mem)"]

/-- The names of `extraBinders`. `bytes`: the prefix of those of `unread`. -/
private def CompleteDecl.extraNameArray (decl : CompleteDecl) (bytes := "w") : Array String :=
  decl.viewBinders.map (·.1) ++ decl.unread.map (s!"{bytes}{·}") ++
    (if decl.loop.isSome then #["args", "slots", "env", "st"] ++ decl.loopHypNameArray ++ #["s"] else #[]) ++
    if decl.mode.viewed then #[] else #["m"]

private def CompleteDecl.extraNames (decl : CompleteDecl) (bytes := "w") : String :=
  " ".intercalate (decl.extraNameArray bytes).toList

private def CompleteDecl.encodeResult (decl : CompleteDecl) (result d : String) : String :=
  let ret := (sig decl.source).ret
  let frame (e s : String) := loopFrame decl.shape (frameCells decl.source)
    (loopCellScalar decl.source (loopTypes decl.source) ret) "st" (decl.loop.elim s (·.settled d e s))
  match decl.loop, decl.mode.mem with
  | none, false => s!"(fun {ret.binder} => ({ret.enc "v"}, {decl.memory})) <$> {result}"
  | none, true => s!"(fun r => ({ret.enc "r.1"}, r.2)) <$> ({result}).run m"
  | some _, false => s!"(fun r => ((enc_{d} r.1, {frame "r.1" "r.2"}), {decl.memory})) <$> {result}"
  | some _, true => s!"(fun r => ((enc_{d} r.1.1, {frame "r.1.1" "r.1.2"}), r.2)) <$> ({result}).run m"

private def CompleteDecl.left (decl : CompleteDecl) (head d : String) : Except String String := do
  pure (decl.encodeResult (← decl.approx head) d)

private def CompleteDecl.fullLeft (decl : CompleteDecl) (head d : String) : String :=
  let app := head ++ String.join (decl.values.toList.map (" " ++ ·))
  decl.encodeResult (if decl.loop.isSome then s!"({app}).run s" else app) d

/-- The argument values of the function. -/
private def CompleteDecl.encArgs (decl : CompleteDecl) : String :=
  "[" ++ ", ".intercalate (((sig decl.source).ps.mapIdx fun i (_, scalar) => match decl.viewAt i with
    | some v => s!"Value.slice {v.slice s!"p{v.idx}"}"
    | none => scalar.enc (if decl.unread.contains i then s!"w{i}" else s!"a{i}")).toList) ++ "]"

private def CompleteDecl.right (decl : CompleteDecl) (air d : String) : String :=
  match decl.loop with
  | none => s!"(({decl.mode.oracle} {str decl.source.name} {decl.encArgs}).run {decl.memory})"
  | some info =>
    let scalar := loopCellScalar decl.source (loopTypes decl.source) (sig decl.source).ret
    let frame := loopFrame decl.shape (frameCells decl.source) scalar "st" "s"
    s!"(({info.round (decl.context air d)}.run {frame}).run {decl.memory})"

private def CompleteDecl.motive (decl : CompleteDecl) (fixed : Array String)
    (ns air d : String) : Except String String := do
  pure (s!"fun g => ∀ {decl.binders} {decl.extraBinders ns}, {← decl.guard fixed} → " ++
    s!"Lean.Order.PartialOrder.rel ({← decl.left "g" d}) {decl.right air d}")

private def CompleteDecl.fullStatement (decl : CompleteDecl) (head ns air d : String) : String :=
  s!"∀ {decl.binders} {decl.extraBinders ns}, Lean.Order.PartialOrder.rel " ++
    s!"({decl.fullLeft head d}) {decl.right air d}"

private def CompleteDecl.intros (decl : CompleteDecl) : String :=
  " ".intercalate decl.values.toList ++ " " ++ decl.extraNames

/-- Reinsert the fixed tuple into the original declaration application, retaining the exact
compiler permutation. This is the same partial declaration that the compiler theorem's
conclusion supplies, expressed with ordinary lambdas rather than another proof interface. -/
private def CompleteDecl.partialTerm (decl : CompleteDecl) (fixed : Array String)
    (ns : String) : Except String String := do
  let mut binders := #[]
  let mut values := #[]
  for index in [:decl.compiler.params.size] do
    if let some k := decl.compiler.fixed[index]! then
      let some value := fixed[k]? | throw "missing partial declaration fixed parameter"
      values := values.push value
    else
      let type ← decl.formalType ns index
      binders := binders.push s!"(v{index} : {type})"
      values := values.push s!"v{index}"
  let runtime := decl.positions.map (fun i => values[i]!)
  let app := s!"{ns}.{decl.emitted.name}" ++ String.join (runtime.toList.map (" " ++ ·))
  let app := match decl.statePosition with
    | some i => s!"({app}).run {values[i]!}"
    | none => app
  pure (if binders.isEmpty then app else s!"(fun {" ".intercalate binders.toList} => {app})")

/-- The type of the declaration's run (`approx`). -/
private def CompleteDecl.resultType (decl : CompleteDecl) (ns : String) : String :=
  let value := if decl.loop.isSome then s!"{ns}.{decl.shape.exitName} × {ns}.{decl.shape.localsName}"
    else (sig decl.source).ret.lean
  s!"{if decl.mode.mem then "Zig.MemM" else "Zig.Result"} ({value})"

private def CompleteDecl.admissibility (decl : CompleteDecl) (ns air d : String) : Except String (Array String) := do
  let names := decl.values ++ decl.extraNameArray ++ #["hfixed"]
  let mut lines := names.map fun name => s!"    apply Lean.Order.admissible_pi; intro {name}"
  let mut arguments := #[]
  for index in [:decl.compiler.params.size] do
    if decl.compiler.fixed[index]!.isNone then
      arguments := arguments.push (← decl.formalValue index, ← decl.formalType ns index)
  if decl.loop.isSome && decl.statePosition.isNone then
    arguments := arguments.push ("s", s!"{ns}.{decl.shape.localsName}")
  let resultType := decl.resultType ns
  let right := decl.right air d
  -- Supply the existing projection rule's dependent codomain and residual predicate
  -- explicitly, rather than asking unification to infer them from an applied function.
  for index in [:arguments.size] do
    let rest := arguments.extract (index + 1) arguments.size
    let type := " → ".intercalate (rest.toList.map (fun (_, type) => s!"({type})") ++ [resultType])
    let app := "r" ++ String.join (rest.toList.map (fun (name, _) => " " ++ name))
    let (value, _) := arguments[index]!
    lines := lines.push <| "    apply Lean.Order.admissible_apply " ++
      s!"(fun _ (r : {type}) => Lean.Order.PartialOrder.rel ({decl.encodeResult app d}) {right}) " ++
      s!"(x := {value})"
  pure (lines.push s!"    exact {if decl.mode.mem then "adm_run _" else "adm_app0"} _ _")

private def CompleteDecl.fixedIntro (decl : CompleteDecl) : Except String (Array String) := do
  let fixed := (Array.range decl.compiler.fixed.size).filter (fun i => decl.compiler.fixed[i]!.isSome)
  let intro := s!"    intro {decl.intros} hfixed"
  if fixed.isEmpty then return #[intro]
  let names := fixed.mapIdx (fun i _ => s!"hfixed{i}")
  let split := if names.size == 1 then s!"    have {names[0]!} := hfixed"
    else s!"    rcases hfixed with ⟨{", ".intercalate names.toList}⟩"
  let substitutions ← fixed.mapM fun index => do pure s!"    subst {← decl.formalValue index}"
  pure (#[intro, split] ++ substitutions)

/-- The proof of `guard`, where the arguments are the fixed ones. -/
private def CompleteDecl.guardProof (decl : CompleteDecl) : String :=
  match decl.compiler.fixed.countP (·.isSome) with
  | 0 => "(by simp)"
  | 1 => "rfl"
  | n => "⟨" ++ ", ".intercalate (List.replicate n "rfl") ++ "⟩"

/-- The approximation of a loop's iteration as a function of all its captures, below the interpreter's
iteration: `loopClosure` needs it for every capture, the approximation has the fixed ones only. -/
private def CompleteDecl.boundAdapter (decl : CompleteDecl) (fixed : Array String)
    (approx ih ns air d : String) : Except String (Array String) := do
  let adapter := s!"b_{decl.stem}"
  let guard ← decl.guard fixed
  let nativeTy := " → ".intercalate ((decl.emitted.params.map (·.2)).toList ++
    [s!"{if decl.mode.mem then "Zig.MM" else "Zig.M"} {ns}.{decl.shape.localsName} {ns}.{decl.shape.exitName}"])
  let args := " ".intercalate decl.values.toList
  let result ← decl.approx approx
  let bottom := if decl.mode.mem then "StateT.lift stuck" else "stuck"
  let branches := s!"if {guard} then {result} else {bottom}"
  let body := s!"fun {decl.binders} (s : {ns}.{decl.shape.localsName}) => {branches}"
  let fixedAt (i : Nat) : Option String := decl.compiler.fixed[decl.positions[i]!]!.bind (fixed[·]?)
  let atFixed := decl.values.mapIdx fun i value => (fixedAt i).getD value
  let varying := String.join <| (List.range decl.values.size).filterMap fun i =>
    if (fixedAt i).isSome then none else some s!"({decl.values[i]!} : {decl.emitted.params[i]!.2}) "
  let native ← decl.applyVarying approx
  let native := if decl.statePosition.isSome then s!"fun s => {native}" else native
  pure #[
    s!"    let {adapter} : {nativeTy} := {body}",
    s!"    have hb_{decl.stem} : {decl.fullStatement adapter ns air d} := by",
    s!"      intro {decl.intros}",
    s!"      by_cases hfixed : {guard}",
    s!"      · have h : ({adapter} {args}).run s = {result} := (ite_eq_left hfixed : ({branches}) = _)",
    s!"        rw [h]; exact {ih} {args} {decl.extraNames} hfixed",
    s!"      · have h : ({adapter} {args}).run s = {bottom} := (ite_eq_right hfixed : ({branches}) = _)",
    "        rw [h]; exact Lean.Order.FlatOrder.rel.bot",
    -- The clique's bodies call the approximation. The rewrite has this direction because the step's
    -- `split` also takes it from the context.
    s!"    have e_{decl.stem} {varying}: {native} = {adapter} {" ".intercalate atFixed.toList} :=",
    s!"      (show {adapter} {" ".intercalate atFixed.toList} = {native} from",
    s!"        funext fun s => ite_eq_left {decl.guardProof}).symm"]

/-- The existing loop-certificate producer's one-way closure, fed by a helper motive or a
previous helper completeness theorem. The same capture/frame/exit metadata used above for
exact certificates is retained here, including the arbitrary reference environment. -/
private def CompleteDecl.loopClosure (decl : CompleteDecl) (head hyp ns gen air d : String) :
    Except String (Array String) := do
  let some info := decl.loop | throw "loop closure requested for a source function"
  let n := info.inst.id
  let L := s!"{ns}.{decl.shape.localsName}"
  let E := s!"{ns}.{decl.shape.exitName}"
  let enc := s!"enc_{d}"
  let again := s!"{gen}.again{n}"
  let tys := loopTypes decl.source
  let regs := frameCells decl.source
  let scalar := loopScalar decl.source tys (sig decl.source).ret
  let cellScalar := loopCellScalar decl.source tys (sig decl.source).ret
  let frame := loopFrame decl.shape regs cellScalar
  let state := loopState decl.shape regs cellScalar L
  let ctx := decl.context air d
  let native := s!"Zig.loop ({head} {" ".intercalate decl.values.toList}) {again}"
  let loopLeft := decl.encodeResult s!"({native}).run s" d
  let mem := decl.mode.mem
  let memory := decl.memory
  -- `m` as a binder and as an argument: a view stays at `m₀`.
  let (memBinder, memArg) := if decl.mode.viewed then ("", "") else (" (m : Zig.Mem)", " m")
  let loopRight := s!"(({info.run ctx}.run {frame "st" "s"}).run {memory})"
  let comm := s!"lc_{decl.stem}"
  let exits := s!"lx_{decl.stem}"
  let use := s!"lu_{decl.stem}"
  let runtimeArgs := " ".intercalate decl.values.toList
  let viewArgs := String.join (decl.viewBinders.toList.map fun (name, _) => name ++ " ")
  let iterationArgs := s!"{runtimeArgs} {viewArgs}args slots env st {decl.loopHypNames} s{memArg}"
  let mut lines := #[
    s!"    have {comm} : ∀ {decl.binders} {decl.extraBinders ns}, Lean.Order.PartialOrder.rel ({loopLeft}) {loopRight} := by",
    s!"      intro {decl.intros}",
    s!"      {info.unfold}"] ++
    (info.rule (if mem then "loop_comm_run_le" else "loop_comm_pure_le") d again enc s!"(fun s : {L} => {frame "st" "s"})"
      (if mem then "" else s!" {memory}") s!"(fun s{if mem then " m" else ""} => {hyp} {iterationArgs})"
      s!"s{if mem then " m" else ""}").map ("      " ++ ·)
  let canon := (info.caps.mapIdx fun i (id, _) => (id, decl.captureValue i id)).toList ++
    info.cells.toList.map fun id => (id, s!"(.cell {id} {tys[id]?.getD 0} [])")
  let envTerm := canon.foldl (init := "(fun _ => none)") fun env (id, value) =>
    s!"(Env.set {env} {id} {tys[id]?.getD 0} {value})"
  let byEnv := " ".intercalate (List.replicate canon.length "(by simp [env, Env.set])")
  let bs := toString info.blocks
  let ls := toString info.parents
  -- The exits do not depend on a slice that the loop does not capture.
  let result := if mem then "r.1.1" else "r.1"
  let allViews := String.join (decl.viewBinders.toList.map fun (name, type) => s!"({name} : {type}) ")
  let capturedViews := String.join ((decl.viewBinders.extract 0 (3 * decl.captured.size)).toList.map
    fun (name, type) => s!"({name} : {type}) ")
  let canonViews := String.join <| (decl.captured.toList.map fun (v, _) => s!"p{v.idx} hs{v.idx} r{v.idx} ") ++
    decl.uncaptured.toList.map fun _ => "#[] "
  let canonComm := s!"({comm} {runtimeArgs} {canonViews}[] [] env " ++ "{} " ++
    s!"{byEnv} s{if mem then " m" else if decl.mode.viewed then "" else " default"})"
  lines := lines ++ #[
    s!"    have {exits} {decl.binders} {capturedViews}(s : {L}){if mem then " (m : Zig.Mem)" else ""} " ++
      (if mem then s!"(r : ({E} × {L}) × Zig.Mem)" else s!"(r : {E} × {L})"),
    s!"        (hr : {if mem then s!"((({native}).run s).run m).run" else s!"(({native}).run s).run"} = some (.ok r)) :",
    s!"        Exit.again {n} ({enc} {result}) = false ∧ exitOk {bs} {ls} ({enc} {result}) = true := by",
    s!"      let env : Env := {envTerm}",
    s!"      exact {if mem then "ok_transfer_le" else "ok_transfer_pure_le"}{if (info.pend? d).isSome then "_exit" else ""} (F := fun s : {L} => {frame "({} : Frame)" "s"})",
    if (info.pend? d).isSome then s!"        {info.exitsOk} {canonComm} r hr"
      else s!"        {canonComm}\n        {info.exitsOk} r hr"]
  -- A captured slice is `p<k>` with its items, any other value is read from the environment.
  let decode (i : Nat) (id : InstId) : String :=
    if (decl.viewAt i).isSome then s!"a{i}" else (scalar id).decT s!"(env.val {id})"
  let decoded := info.caps.mapIdx fun i (id, _) => decode i id
  let itemBinders := String.join <| decl.captured.toList.map fun (v, i) => s!"(a{i} : Array ({v.sc.lean})) "
  let captureHyps := (info.caps.mapIdx fun i (id, _) =>
      let value := if (decl.viewAt i).isSome then decl.captureValue i id else (scalar id).enc (decode i id)
      s!"(h{id} : env {id} = some ({tys[id]?.getD 0}, {value}))").toList ++
    info.cells.toList.map fun id => s!"(h{id} : env {id} = some ({tys[id]?.getD 0}, .cell {id} {tys[id]?.getD 0} []))"
  let cellHyps := regs.toList.map fun id =>
    s!"(hc{id} : st.cells {id} = some {(cellScalar id).enc ((cellScalar id).decT s!"(st.cell {id})")})"
  let eqs := regs.toList.map fun id => s!"Frame.setCell_eq _ _ _ hc{id}"
  let native := s!"Zig.loop ({head} {" ".intercalate decoded.toList}) {again}"
  let left := decl.encodeResult s!"({native}).run {state "st"}" d
  lines := lines ++ #[
    s!"    have {use} {itemBinders}{allViews}(args : List Value) (slots : List (InstId × Zig.Ptr)) (env : Env) (st : Frame) {info.partBinders} {info.partHyps}",
    s!"        {" ".intercalate (captureHyps ++ cellHyps)}{memBinder} :",
    s!"        Lean.Order.PartialOrder.rel ({left}) (({info.run ctx (info.parts.map (·.1))}.run st).run {memory}) := by",
    s!"      {info.substParts}",
    s!"      have e : {frame "st" (state "st")} = st := by",
    "        dsimp only"] ++
      (if eqs.isEmpty then #["        rfl"] else #[s!"        rw [{", ".intercalate eqs}]"]) ++ #[
    "      conv => rhs; rw [← e]",
    s!"      exact {comm} {" ".intercalate decoded.toList} {viewArgs}args slots env st {decl.loopHypNames} {state "st"}{memArg}"]
  pure lines

/-- What the completeness proofs of a certificate share. -/
private structure CompleteEnv where
  ns : String
  gen : Func → String
  air : Func → String
  stem : Func → String
  lemmasOf : Func → List String
  /-- The steps that open the run of a source function under the oracle. -/
  openRun : CompleteDecl → Array String
  /-- The simp lemmas of the oracle's answers. -/
  answers : CompleteDecl → List String := fun _ => []
  /-- The theorem that the oracle's answers name no cell (`startSelectors`). -/
  cellFree : String := "(Renumber.runOn_cellFree program table)"
  steps : ResultSteps
  /-- The generated term of a constant (`constTerm`). -/
  constant : Func → Val → Option String

/-- The arguments of the calls of `callee` in `f` that pass a constant aggregate or enum, itself or as the value of a
block, `_` for every other argument: unification finds a parameter from its encoding (`p.1` in `.int s w p.1`) if the
argument is a variable. Of a call with more than 64 combinations, those of its own constants only. -/
private def CompleteEnv.constArgs (e : CompleteEnv) (f : Func) (callee : CompleteDecl) : List String :=
  let insts := (allInsts f.body).toList
  let term (v : Val) : Option String := match v with
    | .agg .. | .enumTag .. => e.constant f v
    | _ => none
  let own (v : Val) : List String := [(term v).getD "_"]
  let choices (v : Val) : List String := match v with
    | .inst a => (insts.filterMap fun i => match i.op with
        | .br b w => if b == a then term w else none
        | _ => none).eraseDups ++ ["_"]
    | v => own v
  (insts.flatMap fun i => match i.op with
    | .call (.func n ..) args =>
      if n != callee.source.name then [] else
        let passed := callee.emitted.params.toList.map fun (name, _) => (name.drop 1).toNat?.bind (args[·]?)
        let of (g : Val → List String) := passed.map (·.elim ["_"] g)
        let all := of choices
        let combinations : Nat := all.foldl (fun n cs => n * cs.length) 1
        (if combinations ≤ 64 then all else of own).foldr (init := [[]]) fun cs rest => cs.flatMap fun c => rest.map (c :: ·)
    | _ => []).eraseDups.filter (·.any (· != "_")) |>.map (" ".intercalate ·)

/-- A declaration without a clique. -/
private def ordinaryMember (ns : String) (emitted : EmittedDecl) : CompiledMember :=
  { name := compiledName ns emitted, params := emitted.params.map (fun (name, _) => (name, "default")),
    fixed := Array.replicate emitted.params.size none }

/-- The body of `decl` is below its run, its calls and loops by `available`: declarations with a term and
the statement that the term is below their runs (`fullStatement`). In the step `role?` of an induction
they are the approximations of the clique's `members`, too. -/
private def CompleteEnv.step (e : CompleteEnv) (members : Array CompleteDecl) (fixed : Array String)
    (available : Array (CompleteDecl × String × String)) (decl : CompleteDecl) (role? : Option CompiledStep) :
    Except String (Array String) := do
  let sd := e.stem decl.source
  let mem := decl.mode.mem
  let mut out := #[]
  let mut available := available.filter fun (other, _, _) => decl.emitted.refs.contains other.emitted.id &&
    !members.any (·.emitted.id == other.emitted.id)
  if let some role := role? then
    let binders := (role.approxs.map (fun a => s!"g_{a.index}")).toList ++
      (role.ihs.map (fun h => s!"hg_{h.approxIndex}")).toList
    unless binders.isEmpty do out := out.push s!"    intro {" ".intercalate binders}"
    for approx in role.approxs do
      let some member := members.find? (·.compiler.name == approx.member) | throw "unknown retained approximation"
      let ih := s!"hg_{approx.index}"
      let head := s!"g_{approx.index}"
      if member.loop.isSome then
        out := out ++ (← member.boundAdapter fixed head ih e.ns (e.air member.source) (e.stem member.source))
        available := available.push (member, s!"b_{member.stem}", s!"hb_{member.stem}")
      else available := available.push (member, head, ih)
  out := out ++ (← decl.fixedIntro)
  -- The ordinary declaration can still sit beneath `partialTerm`'s eta-expanded
  -- application. Delta expansion opens that exact nonrecursive body without asking
  -- equation rewriting to match through the approximation's lambda.
  unless role?.isSome do out := out.push s!"    conv => lhs; delta {e.ns}.{decl.emitted.name}"
  if decl.loop.isNone then
    out := out ++ e.openRun decl ++ (startSelectors decl.source decl.shape s!"{e.ns}.{decl.shape.localsName}" decl.mode.oracle
      e.cellFree (e.air decl.source) sd decl.mode.viewed).map (indent 2)
  for (helper, head, hyp) in available do
    if helper.loop.isSome then
      out := out ++ (← helper.loopClosure head hyp e.ns (e.gen helper.source) (e.air helper.source) (e.stem helper.source))
  let views := if decl.views.isEmpty then [] else ["execFuncV", s!"view_{sd}"] ++
    decl.captured.toList.flatMap fun (v, _) => v.sizeRules ++ [s!"r{v.idx}"]
  -- `boundAdapter`: the body calls the approximation of a loop's helper.
  let adapters := available.toList.filterMap fun (member, head, _) =>
    if head == s!"b_{member.stem}" then some s!"e_{member.stem}" else none
  let air := e.air decl.source
  let inner := available.filterMap fun (helper, _, _) => if helper.source.name == decl.source.name then helper.loop else none
  if let some info := decl.loop then out := out ++ (info.openState decl.source (!inner.isEmpty)).map (indent 2)
  let itemsOf (v : ViewParam) := ((decl.captured.find? (·.1.idx == v.idx)).map (s!"a{·.2}")).getD ""
  out := out ++ (definedItems (decl.captured.map (·.1)) air "readAt_range" (s!"r{·.idx}") itemsOf).map (indent 4)
  -- With a loop the function stays folded, as in `loopCert`.
  let definitions := ["air_sem", "id_map'"] ++
    (if decl.shape.loops.isEmpty then openAir decl.source air else
      fieldLemmas decl.source air ++ [s!"enc_{sd}"] ++ switchRules decl.source) ++
    [s!"policy_{sd}", s!"entry_{sd}", s!"frame_{sd}"] ++
    dispatchSet decl.source (decl.loop.toArray ++ inner) sd ++ e.lemmasOf decl.source ++ e.answers decl ++ views ++
    decl.loopHypNameArray.toList ++ adapters ++ ["Env.val", "Frame.cell"]
  let simpSet := ", ".intercalate definitions
  let simplify := s!"simp (config := \{ failIfUnchanged := false }) only [{simpSet}]"
  -- In a loop the environment is a variable: the values that `hxy` decodes from it need the hypotheses.
  -- An enum in a local is decoded from its cell, which is no `rfl` for a variable.
  let known (hyp : String) := s!"simp (config := \{ failIfUnchanged := false }) only [{hyp}{simpSet}]"
  let normalize := if decl.loop.isSome || !(enumsOf #[decl.source]).isEmpty then simplify else "simp only [bind_map_left]"
  let bindPrefix (hxy q hx : String) (refine := "refine") : String :=
    let descend := s!"refine bind_le_ok _ {q} {hx} ?_"
    s!"      | ({refine} Lean.Order.PartialOrder.rel_trans ?_ (Lean.Order.MonoBind.bind_mono_left {hxy})\n" ++
    s!"         {normalize}\n" ++
    "         first\n" ++
    s!"         | {descend}\n" ++
    "         | (conv => lhs; rw [← bind_pure_comp]\n" ++
    s!"            {descend})\n"
  -- A view stays at `m₀`; any other run is stated for every memory.
  let memArg := if decl.mode.viewed then "" else " _"
  out := out ++ #[s!"    {simplify}", "    all_goals repeat (first",
    "      | with_reducible exact Lean.Order.PartialOrder.rel_refl"]
  for (helper, _, _) in available do
    if let some info := helper.loop then
      let nproofs := info.caps.size + info.cells.size + (frameCells helper.source).size
      let proofs := " ".intercalate (List.replicate nproofs s!"(by first | assumption | rfl | simp only [{simpSet}])")
      let args := " ".intercalate (List.replicate helper.emitted.params.size "_")
      -- The slices that the loop captures are the ones that this declaration has.
      let slices := String.join (helper.captured.toList.map fun (v, _) => s!"p{v.idx} hs{v.idx} r{v.idx} ")
      let views := String.join ((helper.captured.toList.map fun _ => "_ ") ++ [slices] ++
        helper.uncaptured.toList.map fun _ => "_ ")
      out := out.push <|
        bindPrefix s!"(lu_{helper.stem} {views}_ _ _ _ {" ".intercalate (info.parts.map fun _ => "_")} {" ".intercalate (info.parts.map fun _ => "rfl")} {proofs}{memArg})" "_"
          s!"(fun r hr => lx_{helper.stem} {args} {slices}_{if mem then " _" else ""} r hr)" ++
        s!"         rintro {if mem then "⟨⟨e, s⟩, m⟩" else "⟨e, s⟩"} ⟨ha, hk⟩\n" ++
        s!"         cases e <;> simp (config := \{ failIfUnchanged := false }) only [{simpSet}, Exit.again, exitOk] at ha hk ⊢)"
  for (callee, _, hyp) in available do
    if callee.loop.isNone then
      let argsOf (params : String) := params ++
        String.join (callee.captured.toList.map fun _ => " _ (by assumption) (by assumption)") ++
        -- An approximation of the clique is below the run on any bytes, at the fixed arguments. The theorem of another
        -- callee has the bytes in the place of the argument.
        if members.any (·.emitted.id == callee.emitted.id) then
          String.join (callee.unread.toList.map fun _ => " _") ++ memArg ++ s!" {callee.guardProof}"
        else memArg
      let (value, split) := match callee.source.types[callee.source.ret]? with
        | some (.optional _) | some (.errorUnion ..) => (if mem then "⟨r, m⟩" else "r", s!"cases r <;> {simplify}")
        | _ => ("r", simplify)
      for params in e.constArgs decl.source callee ++ [" ".intercalate (List.replicate callee.emitted.params.size "_")] do
        let args := argsOf params
        out := out.push s!"      | exact {hyp} {args}"
        if let some s := e.steps.call decl.source callee.source then
          -- The result of the call is the result here. An approximation of the clique has no fact that it is defined.
          out := out.push <| s!"      | exact Lean.Order.PartialOrder.rel_trans ({hyp} {args}) " ++
            "(Lean.Order.PartialOrder.rel_of_eq (bind_pure _).symm)"
          out := out.push <| bindPrefix s!"({hyp} {args})" "_" "(fun _ h => h)" ++
            s!"         rintro {if mem then "⟨r, m⟩" else "r"} h; {s.known}\n         {s.finish known})"
        else
          out := out.push <|
            -- The run does not say which argument an unread parameter has, only the generated call, which comes after.
            bindPrefix s!"({hyp} {args})" "(fun _ => True)" "(fun _ _ => True.intro)"
              (if callee.unread.isEmpty then "refine" else "refine'") ++
            s!"         rintro {value} _\n         {split})"
  -- A call of another function than the `available` ones runs its generated definition on both sides.
  for s in definedSteps decl.source air ++ e.steps.all decl.source do
    out := out.push <| s!"      | (refine bind_le_ok _ _ (fun _ h => h) ?_; " ++
      s!"rintro {if s.run == .mem then "⟨r, _⟩" else "r"} h; {s.known}; {s.finish known})"
  pure <| out ++ #[
    -- As in `closeAlts`: syntactic first, and the unrestricted alternatives last.
    "      | (with_reducible refine map_bind_le_ok _ _ Lean.Order.PartialOrder.rel_refl (fun _ => True) (fun _ _ => True.intro) ?_",
    s!"         intro r _; {simplify})"] ++
    (shiftRules decl.source).map (fun rules =>
      s!"      | (split; (rename_i h; simp only [{rules}, {simpSet}, *]); simp (config := \{ failIfUnchanged := false }) only [{simpSet}, *])") ++ #[
    s!"      | (split <;> simp (config := \{ failIfUnchanged := false }) only [{simpSet}, *])"] ++
    -- The value and memory of a bind are two variables, as in `closeAlts`.
    (if mem && hasTry decl.source then
      #["      | (with_reducible apply Lean.Order.MonoBind.bind_mono_right; refine Prod.forall.2 fun _ _ => ?_; try dsimp only)"] else #[]) ++ #[
    "      | (with_reducible apply Lean.Order.MonoBind.bind_mono_right; intro)",
    "      | (simp only [map_bind]; with_reducible apply Lean.Order.MonoBind.bind_mono_right; intro)",
    "      | exact Lean.Order.PartialOrder.rel_refl",
    "      | (apply Lean.Order.MonoBind.bind_mono_right; intro))"]

/-- The proof that the generated definition of `target` is below its run, by the induction principle of
its clique (`compiler?`), or by its one step. `targetArgs`: its parameters in the statement, `extraNames` the names of its
other binders. -/
private def CompleteEnv.proof (e : CompleteEnv) (members : Array CompleteDecl) (compiler? : Option CompiledGroup)
    (available : Array (CompleteDecl × String × String)) (target : CompleteDecl) (targetArgs : Array String)
    (extraNames := target.extraNames) : Except String (Array String) := do
  let mut fixed := Array.replicate (compiler?.map (·.numFixed) |>.getD 0) ""
  let mut lines := #[]
  for index in [:target.compiler.fixed.size] do
    if let some k := target.compiler.fixed[index]! then
      let value ← if let some i := target.positions.idxOf? index then pure targetArgs[i]!
        else if target.statePosition == some index then pure "s" else throw "unmapped target fixed parameter"
      -- `Zig.undefArg` does not say its type.
      let type ← if value == "Zig.undefArg" then (" : " ++ ·) <$> target.formalType e.ns index else pure ""
      lines := lines.push s!"  let fixed{k}{type} := {value}"
      fixed := fixed.set! k s!"fixed{k}"
  let motive (decl : CompleteDecl) := decl.motive fixed e.ns (e.air decl.source) (e.stem decl.source)
  lines := lines.push s!"  have h_complete : ({← motive target}) ({← target.partialTerm fixed e.ns}) := by"
  match compiler? with
  | none => lines := lines ++ (← e.step members fixed available target none)
  | some cg =>
    let some induction := cg.inductions.find? (·.target == target.compiler.name)
      | throw "missing actual target induction theorem"
    let motiveArgs ← induction.members.mapM fun role => do
      let some member := members.find? (·.compiler.name == role.member) | throw "unknown compiler motive member"
      pure s!"({role.motive.name} := {← motive member})"
    let fixedArgs := induction.fixed.map fun f => s!"({f.name} := {fixed[f.groupIndex]!})"
    lines := lines.push s!"    apply {induction.name} {" ".intercalate (fixedArgs ++ motiveArgs).toList}"
    let goals := ((induction.members.map fun role => (role.adm.index, role.member, false)) ++
      (induction.members.map fun role => (role.step.index, role.member, true))).qsort (fun a b => a.1 < b.1)
    for (_, memberName, isStep) in goals do
      let some member := members.find? (·.compiler.name == memberName) | throw "unknown actual induction goal"
      let some role := induction.members.find? (·.member == memberName) | throw "missing actual induction role"
      let body ← if isStep then e.step members fixed available member (some role.step)
        else member.admissibility e.ns (e.air member.source) (e.stem member.source)
      lines := lines.push "    ·"
      lines := lines ++ body.map (indent 2)
  pure (lines ++ #[s!"  exact h_complete {" ".intercalate targetArgs.toList} {extraNames} {target.guardProof}", ""])

/-- `<fn>_unread` of each function of `own`, some of the functions `funcs`, with a parameter that no function reads
(`unreadParams`), callees first: the generated definition is the same at every value `x<i>` of it. Its body has the
parameter only as such an argument of another call, whose own theorem rewrites it, so the two bodies are one term. This holds of the body of a recursive
function too, if each call in its clique passes the parameter on in its place, as the definition then has it outside
the fixpoint. For any other parameter it is an induction over the approximations of the clique. -/
private def unreadCert (funcs own : Array Func) (ns : String) (stem : Func → String) (groups : Array DeclGroup)
    (compiled : Array CompiledGroup) : Except String (Array String) := do
  let source? (id : DeclId) : Option (Func × Array Nat) := match id with
    | .function n => (funcs.find? (·.name == n)).bind fun f =>
        let unread := unreadParams f
        if unread.isEmpty then none else some (f, unread)
    | _ => none
  let app (head : String) (args : Array String) := " ".intercalate (head :: args.toList)
  let mut out := #[]
  for group in groups do
    let refs := (group.members.flatMap (·.refs)).filter fun id => !group.members.any (·.id == id)
    let outer := (refs.toList.eraseDups.filterMap source?).map fun (f, _) => s!"{stem f}_unread"
    let same (rules : List String) := "first | with_reducible rfl" ++
      if rules.isEmpty then "" else s!" | simp only [{", ".intercalate rules}]"
    for decl in group.members do
      let some (f, unread) := source? decl.id | continue
      unless own.any (·.name == f.name) do continue
      let gen := s!"{ns}.{decl.name}"
      -- The arguments with those of `at_` at `Zig.undefArg`.
      let args (d : EmittedDecl) (unread at_ : Array Nat) := d.params.mapIdx fun i _ =>
        if at_.contains i then "Zig.undefArg" else if unread.contains i then s!"x{i}" else s!"p{i}"
      let binders := " ".intercalate (decl.params.mapIdx fun i (_, type) =>
        s!"({if unread.contains i then "x" else "p"}{i} : {type})").toList
      out := out ++ #[s!"/-- `{f.name}` reads no parameter `x<i>`: the generated definition is the same at every value of it. -/",
        s!"theorem {stem f}_unread {binders} :", s!"    {app gen (args decl unread #[])} = {app gen (args decl unread unread)} := by"]
      let body := #[s!"  delta {gen}", s!"  {same outer}", ""]
      if !group.recursive then
        out := out ++ body
        continue
      let cg ← compiledGroupFor compiled ns group
      -- The place of a parameter in the compiler's definition, and the fixed parameter that it is.
      let member (d : EmittedDecl) : Except String CompiledMember := do
        let some m := cg.members.find? (·.name == compiledName ns d) | throw "a clique without one of its members"
        pure m
      let fixedAt (m : CompiledMember) (d : EmittedDecl) (i : Nat) : Option Nat :=
        (d.params[i]?).bind fun (name, _) => (m.params.findIdx? (·.1 == name)).bind (m.fixed[·]!)
      let varying (d : EmittedDecl) : Except String (Array Nat) := do
        let m ← member d
        pure <| ((source? d.id).map (·.2)).getD #[] |>.filter (fixedAt m d · |>.isNone)
      let changed ← varying decl
      if changed.isEmpty then
        out := out ++ body
        continue
      let own ← member decl
      let some induction := cg.inductions.find? (·.target == own.name) | throw "missing actual target induction theorem"
      let value (k : Nat) : String := ((List.range decl.params.size).find? (fixedAt own decl · == some k)).elim "_" fun i =>
        (args decl unread #[])[i]!
      let memberDecl (name : String) : Except String EmittedDecl := do
        let some d := group.members.find? (compiledName ns · == name) | throw "unknown compiler motive member"
        pure d
      -- The varying arguments of a member in the compiler's order, with their types.
      let formals (d : EmittedDecl) : Except String (Array (Nat × String)) := do
        let m ← member d
        pure <| (Array.range m.params.size).filterMap fun j => if m.fixed[j]!.isSome then none else
          (d.params.findIdx? (·.1 == m.params[j]!.1)).map fun i => (i, d.params[i]!.2)
      let applied (d : EmittedDecl) (head : String) (at_ : Array Nat) : Except String String := do
        let all := args d at_ at_
        let free := args d at_ #[]
        pure <| app head ((← formals d).map fun (i, _) => if at_.contains i then all[i]! else free[i]!)
      let names (d : EmittedDecl) (unread : Array Nat) : Except String (Array (String × String)) := do
        pure <| (← formals d).map fun (i, type) => ((args d unread #[])[i]!, type)
      let typed (xs : Array (String × String)) := " ".intercalate (xs.toList.map fun (x, type) => s!"({x} : {type})")
      let motive (d : EmittedDecl) : Except String String := do
        let changed ← varying d
        if changed.isEmpty then return "fun _ => True"
        let free := app "g" ((← names d changed).map (·.1))
        pure s!"fun g => ∀ {typed (← names d changed)}, {free} = {← applied d "g" changed}"
      let motives ← induction.members.mapM fun role => do
        pure s!"({role.motive.name} := {← motive (← memberDecl role.member)})"
      let fixedArgs := induction.fixed.map fun f => s!"({f.name} := {value f.groupIndex})"
      let xs ← names decl changed
      out := out ++ #[s!"  have h : ∀ {typed xs}, {app gen (args decl unread #[])} = {app gen (args decl unread changed)} := by",
        s!"    apply {induction.name} {" ".intercalate (fixedArgs ++ motives).toList}"]
      let goals := (induction.members.flatMap fun role => #[(role.adm.index, role, false), (role.step.index, role, true)]).qsort
        (·.1 < ·.1)
      for (_, role, isStep) in goals do
        let d ← memberDecl role.member
        let changed ← varying d
        let xs := (← names d changed).map (·.1)
        if !isStep then
          -- The applications of the approximation, an argument at a time.
          let cont (args : Array String) := args.foldl (fun t x => s!"(.app {t} {x})") ".id"
          let undef := (← formals d).map fun (i, _) => if changed.contains i then "Zig.undefArg" else (args d changed #[])[i]!
          out := out ++ if changed.isEmpty then #["    · exact Lean.Order.admissible_const_true"] else
            #["    · " ++ String.join (xs.toList.map fun x => s!"refine Lean.Order.admissible_pi _ fun {x} => ?_; ") ++
              s!"exact Cert.admissible_eq {cont xs} {cont undef}"]
        else
          let binders := (role.step.approxs.map (fun a => s!"g_{a.index}")) ++ role.step.ihs.map fun h => s!"hg_{h.approxIndex}"
          let rules ← role.step.ihs.filterMapM fun h => do
            pure <| if (← varying (← memberDecl h.member)).isEmpty then none else some s!"hg_{h.approxIndex}"
          out := out.push <| s!"    · intro {" ".intercalate binders.toList}" ++
            if changed.isEmpty then "; trivial" else s!" {" ".intercalate xs.toList}; {same (rules.toList ++ outer)}"
      out := out.push s!"  refine (h {" ".intercalate (xs.toList.map (·.1))}).trans ?_"
      out := out ++ if changed.size == unread.size then #["  rfl", ""] else body
  return out

/-- `<d>_ok` of `resultCert`, for the functions `own` that call each other for a tagged union: by fixpoint induction over
their compiler group, every result of each is defined if those of the calls are (`<d>_has`, `Air2Lean/SemHeld.lean`).
`lookup`: each of them with its stem and the name of its AIR, `mem`, `tgt` and `calls` as for `resultCert`. -/
private def cliqueResultCert (own : Array Func) (ns : String) (stem airName : Func → String) (isMem : Func → Bool)
    (tgt : Option String) (calls : Func → Array DefinedStep) (groups : Array DeclGroup) (compiled : Array CompiledGroup) :
    Except String (Array String) := do
  let some group := groups.find? fun g => own.all fun f => g.members.any (·.id == .function f.name)
    | throw "functions that call each other outside one emitted declaration group"
  let cg ← compiledGroupFor compiled ns group
  let owner? (d : EmittedDecl) : Option Func := own.find? fun f => d.id == .function f.name
  let memberOf (d : EmittedDecl) : Except String CompiledMember := do
    let some m := cg.members.find? (·.name == compiledName ns d) | throw "a clique without one of its members"
    pure m
  let declOf (name : String) : Except String EmittedDecl := do
    let some d := group.members.find? (compiledName ns · == name) | throw "unknown compiler motive member"
    pure d
  -- The place of each parameter in the compiler's definition: a fixed one of the clique, or its rank among the others.
  let places (d : EmittedDecl) : Except String (Array (Nat × Option Nat)) := do
    let m ← memberOf d
    let places ← d.params.mapM fun (name, _) => do
      let some j := m.params.findIdx? (·.1 == name) | throw s!"a parameter is absent from the compiler's: {name}"
      pure (j, m.fixed[j]!)
    unless places.size == m.params.size do throw s!"unmapped formals in the compiler's signature: {m.name}"
    pure places
  let opt := if tgt.isSome then explicitProofs else ""
  let mut out := #[]
  for target in own do
    let some decl := group.members.find? (·.id == .function target.name) | throw "a clique without one of its members"
    let d := stem target
    let targetPlaces ← places decl
    let fixedName (k : Nat) : String := ((List.range decl.params.size).find? fun i => targetPlaces[i]!.2 == some k).elim "_" fun i => s!"p{i}"
    -- The arguments of `f`, the varying ones as `x<i>`, and the hypotheses about them.
    let names (d : EmittedDecl) : Except String (Array String) := do
      pure ((← places d).mapIdx fun i (_, k?) => match k? with | some k => fixedName k | none => s!"x{i}")
    let hyps (f : Func) (xs : Array String) : Array (String × String) :=
      let (s, mem) := (sig f, isMem f || tgt.isSome)
      (unionParams f).filterMap (fun i => (s.ps[i]?).map fun (_, sc) => (s!"u{i}", s!"{sc.decT (sc.enc xs[i]!)} = {xs[i]!}")) ++
        ((itemViews f mem).filter (·.unions)).map fun v => (s!"ho{v.idx}", s!"∀ x ∈ {xs[v.idx]!}, {v.sc.decT (v.sc.enc "x")} = x")
    let varying (d : EmittedDecl) : Except String (Array (Nat × Nat)) := do
      pure <| ((← places d).mapIdx fun i (j, k?) => if k?.isNone then some (j, i) else none).filterMap id |>.qsort (·.1 < ·.1)
    let typed (d : EmittedDecl) (xs : Array String) : Except String String := do
      pure <| String.join ((← varying d).toList.map fun (_, i) => s!" ({xs[i]!} : {d.params[i]!.2})")
    let law (f : Func) : String × String :=
      let ret := (scalar? f f.ret).getD (sig f).ret
      (s!"(fun r => {ret.decT (ret.enc "r")} = r)", s!"(fun r => {ret.decT (ret.enc "r")})")
    let kind (f : Func) : String × String × String := match tgt with
      | some T => (s!"(Zig.ConcM {T})", "tree", "tree")
      | none => if isMem f then ("Zig.MemM", "mem", "mem") else ("(ExceptT Zig.Error Option)", "result", "ok")
    let motive (e : EmittedDecl) : Except String String := do
      let some f := owner? e | return "fun _ => True"
      let xs ← names e
      let app := " ".intercalate ("g" :: (← varying e).toList.map (xs[·.2]!))
      let all ← typed e xs
      let quantifier := if all.isEmpty then "" else s!"∀{all}, "
      pure s!"fun g => {quantifier}{String.join ((hyps f xs).toList.map fun (_, h) => s!"({h}) → ")}Has (M := {(kind f).1}) {(law f).1} ({app})"
    let some induction := cg.inductions.find? (·.target == compiledName ns decl) | throw "missing actual target induction theorem"
    let motives ← induction.members.mapM fun role => do pure s!"({role.motive.name} := {← motive (← declOf role.member)})"
    let fixedArgs := induction.fixed.map fun f => s!"({f.name} := {fixedName f.groupIndex})"
    let ps := (Array.range decl.params.size).map (s!"p{·}")
    let targetHyps := hyps target ps
    let binders (l r : String) := " ".intercalate (decl.params.mapIdx fun i (_, type) => s!"{l}p{i} : {type}{r}").toList ++
      String.join (targetHyps.toList.map fun (n, h) => s!" ({n} : {h})")
    let gen := s!"{ns}.{decl.name} {" ".intercalate ps.toList}"
    let (monad, _, field) := kind target
    let applied : Except String String := do
      let free ← varying decl
      let lam := String.join (free.toList.map fun (_, i) => s!" (x{i} : {decl.params[i]!.2})")
      let args := (← names decl)
      pure (if free.isEmpty then gen else s!"fun{lam} => {ns}.{decl.name} {" ".intercalate args.toList}")
    out := out ++ #[s!"set_option maxHeartbeats {200000 * (own.size + 1)} in", s!"/-- Every value that `{target.name}` gives is defined. -/",
      s!"theorem {d}_has {binders "(" ")"} :", s!"    Has (M := {monad}) {(law target).1} ({gen}) := by",
      s!"  have h : ({← motive decl}) ({← applied}) := by",
      s!"    apply {induction.name} {" ".intercalate (fixedArgs ++ motives).toList}"]
    let goals := (induction.members.flatMap fun role => #[(role.adm.index, role, false), (role.step.index, role, true)]).qsort
      (·.1 < ·.1)
    for (_, role, isStep) in goals do
      let e ← declOf role.member
      let binders := (role.step.approxs.map (s!"g_{·.index}")) ++ role.step.ihs.map fun h => s!"hg_{h.approxIndex}"
      match owner? e with
      | none => out := out.push (if isStep then s!"    · intro {" ".intercalate binders.toList}; trivial" else "    · exact Lean.Order.admissible_const_true")
      | some f =>
        let ys ← names e
        let free := (← varying e).map (ys[·.2]!)
        let hs := (hyps f ys).map (·.1)
        let (_, of_, _) := kind f
        if !isStep then
          let adm := free.foldr (fun x t => s!"(adm_app {t} {x})") s!"(has_adm_{of_} {(law f).1})"
          out := out.push <| "    · " ++ String.join ((free ++ hs).toList.map fun x => s!"refine Lean.Order.admissible_pi _ fun {x} => ?_; ") ++
            s!"exact ({adm} :)"
        else
          -- A call in the clique: what the induction says of its approximation.
          let steps ← (calls f).mapM fun step => do
            let some g := step.callee.bind fun n => own.find? (·.name == n) | return step
            let some ih ← role.step.ihs.findM? fun h => do pure ((← declOf h.member).id == .function g.name)
              | throw "a call in a clique without its induction hypothesis"
            let some callee := group.members.find? (·.id == .function g.name) | throw "a clique without one of its members"
            let args := (← varying callee).map (fun _ => "_") ++ (hyps g (← names callee)).map fun _ => definedHyp
            pure { step with rule := s!"(hg_{ih.approxIndex} {" ".intercalate args.toList}).{(kind g).2.2}" }
          let set := ", ".intercalate (openAir f (airName f) ++ ["air_sem"] ++ ((hyps f ys).filter (·.1.startsWith "u")).toList.map ("↓" ++ ·.1))
          out := out.push s!"    · intro {" ".intercalate (binders ++ free ++ hs).toList}"
          out := out.push s!"      refine has_{of_} (N := {(law f).2}) ({if of_ == "mem" then "fun m => " else ""}?_) fun _ h => h"
          out := out ++ (flatStep f set opt (airName f) tgt.isSome steps (same := true)).map (indent 4)
    let given := (← varying decl).map (ps[·.2]!) ++ targetHyps.map (·.1)
    let all := " ".intercalate (ps ++ targetHyps.map (·.1)).toList
    out := out ++ #[s!"  exact h {" ".intercalate given.toList}", "",
      s!"theorem {ResultLaw.rule .defined d} {binders "{" "}"}" ++ (match tgt with
        | some _ => s!" :\n    Returns (M := {monad}) {(law target).1} ({gen}) := ({d}_has {all}).tree"
        | none =>
          let ret := (scalar? target target.ret).getD (sig target).ret
          (if isMem target then s!" \{m m' : Zig.Mem} \{r : {ret.lean}} (h : (({gen}).run m).run = some (.ok (r, m')))"
            else s!" \{r : {ret.lean}} (h : ({gen}).run = some (.ok r))") ++
            s!" :\n    {ret.decT (ret.enc "r")} = r := ({d}_has {all}).{field} h"), ""]
  return out

/-- The theorem `<thm>_every`: what the final theorem `thm` of `f` says of a run on any bytes of the parameters that no
function reads holds at every value of these parameters (`unreadCert`). `stmt`: the statement at the arguments of the
generated definition; `args`: those of `thm`. -/
def everyValue (f : Func) (d thm binders : String) (stmt : String → String) (args : String) : Array String :=
  let unread := unreadParams f
  if unread.isEmpty then #[] else
  let at_ := " ".intercalate ((List.range f.params.size).map fun i => if unread.contains i then s!"x{i}" else s!"p{i}")
  #[s!"/-- `{f.name}`, for all bytes `p<i>` and every value `x<i>` of a parameter that no function reads. -/",
    s!"theorem {thm}_every {binders}{String.join (unread.toList.map (s!" (x{·})"))} :", s!"    {stmt at_} := by",
    s!"  rw [{d}_unread]", s!"  exact {thm} {args}", ""]

/-- The parameters of a function without memory in the certificate: a viewed one is its slice `p<i>`
with the items `a<i>`. -/
structure ViewSig where
  views : Array ViewParam
  /-- Only the parameters. -/
  params : String
  /-- With the items, their count `hs<i>` and `ViewParam.known`: for a function that calls, their read `r<i>`, which a
  callee's answer repeats. -/
  binders : String
  viewArgs : String
  /-- With the items and their read. -/
  readBinders : String
  readArgs : String
  /-- The caller's reads of the items, from the memory `m`. -/
  reads : String
  /-- The argument values, and the arguments of the generated definition. -/
  encArgs : String
  genArgs : String

def viewSig (c : StructCtx) (f : Func) (viewCalls : Bool) : Except String ViewSig := do
  let views ← viewParams f c.structNames
  let s := sig f
  let ps (sep : String) (viewed : ViewParam → String) (other : Nat → Scalar → String) : String :=
    sep.intercalate (s.ps.toList.map fun (i, sc) => match views.find? (·.idx == i) with
      | some v => viewed v
      | none => other i sc)
  let own (i : Nat) (sc : Scalar) := s!"(p{i} : {sc.lean})"
  let arg (i : Nat) (_ : Scalar) := s!"p{i}"
  let items (v : ViewParam) := s!"(p{v.idx} : {v.lean}) (a{v.idx} : Array ({v.sc.lean}))"
  let known := String.join (s.unionNames.map (" " ++ ·))
  pure {
    views
    params := ps " " (fun v => s!"(p{v.idx} : {v.lean})") own ++ s.unionBinders
    binders := ps " " (fun v => s!"{items v} (hs{v.idx} : a{v.idx}.size = {v.slice s!"p{v.idx}"}.len.toNat)" ++
      v.known viewCalls s!"p{v.idx}") own ++ s.unionBinders
    viewArgs := ps " " (fun v => s!"p{v.idx} a{v.idx} hs{v.idx}" ++ v.knownArg viewCalls) arg ++ known
    readBinders := ps " " (fun v => s!"{items v} {v.read s!"p{v.idx}"}") own ++ s.unionBinders
    readArgs := ps " " (fun v => s!"p{v.idx} a{v.idx} r{v.idx}") arg ++ known
    reads := " ".intercalate (views.toList.map fun v =>
      s!"(a{v.idx} : Array ({v.sc.lean})) (m{v.idx} : Zig.Mem)\n    " ++
      s!"(r{v.idx} : (({v.readSlice (v.slice s!"p{v.idx}")}).run m).run = some (.ok (a{v.idx}, m{v.idx})))")
    encArgs := ps ", " (fun v => s!"Value.slice {v.slice s!"p{v.idx}"}") fun i sc => sc.enc s!"p{i}"
    genArgs := ps " " (fun v => s!"a{v.idx}") arg }

/-- The calls as the term `S` of `Sem.roBody`, and their callees' names. -/
def viewCallList (calls : List Sem.ViewCall) : String :=
  "[" ++ ", ".intercalate (calls.map fun c => s!"⟨{str c.name}, {c.slots}⟩") ++ "]"

def calleeList (calls : List Sem.ViewCall) : String :=
  "[" ++ ", ".intercalate (calls.map (str ·.name)).eraseDups ++ "]"

/-- The statement that `run` (a function's run on its arguments) answers a view's calls of `name` as
`viewGen` does, from every memory up to reads of the outermost call's `m₀` (`hcall` of
`Sem.execFunc_viewCalls`). `le`: up to runs without a behaviour. -/
def answersAs (le name run : String) : String :=
  "∀ (m₀ : Zig.Mem) (args : List Value) (m : Zig.Mem), m₀.ClockWf →\n" ++
  s!"      viewReady m₀ {name} args → UpToReads m₀ m →\n" ++
  s!"      RelLe {le} (fun p q => p.1 = q.1 ∧ p.1.noPtr = true ∧ UpToReads m₀ p.2 ∧ q.2 = m₀)\n" ++
  s!"        (({run} args).run m) ((viewGen m₀ {name} args).run m₀)"

/-- A call whose arguments do not match the parameters (`h`) is stuck, and so is its answer. -/
def illTyped : Array String :=
  #["    split", "    · exact absurd ‹_› h", "    · exact .inr relR_stuck"]

/-- The proof parts of a view function's run at a caller (`viewCert`, `viewCliqueCert`). -/
structure ViewProof where
  /-- The items of each slice as a view (`Holds`), from the caller's read (`Zig.readSlice`), the
  hypothesis of the given name. -/
  holds : (ViewParam → String) → Array String
  /-- `Sem.roBody`, and `Sem.ArgsView`. -/
  ro : String
  argsView : Array String
  /-- The answers to the calls by a hypothesis `hcall`, whose arguments before and after the callee's are
  the two strings. -/
  hcalls : String → String → Array String

def viewProof (c : StructCtx) (f : Func) (air d : String) (calleeLemmas : List String) (calls : List Sem.ViewCall) :
    Except String ViewProof := do
  let views ← viewParams f c.structNames
  let sourceSet := ", ".intercalate (openAir f air ++ ["air_sem"] ++ calleeLemmas)
  let enc (v : ViewParam) := s!"(fun x => {v.sc.enc "x"})"
  let holds (hyp : ViewParam → String) : Array String := views.flatMap fun v => #[
    s!"obtain ⟨v{v.idx}, hs{v.idx}, -⟩ := holds_of_readSlice (f := {air}) (t := {v.item}) (a := {v.ptrAlign})",
    s!"  {enc v} {hyp v} hwf (fun q al => by simp only [{sourceSet}])",
    s!"  (fun size al h => by",
    s!"    simp only [{sourceSet}, Option.some.injEq, Prod.mk.injEq] at h",
    "    obtain ⟨rfl, rfl⟩ := h",
    "    decide)"] ++ if calls.isEmpty then definedItems #[v] air "readSlice_range" hyp else #[]
  let roProof := s!"(by simp only [roBody, Walk.everyBody, Walk.everyInst, Walk.everyCases, roInst, ViewCall.fits, argAt, {sourceSet}, view_{d}, viewTy_{d},\n" ++
    "      List.find?_cons, List.find?_nil, cond_true, cond_false, Option.isSome_some" ++
    (if !calls.isEmpty then ", List.any_cons, List.any_nil, Option.any_some])" else "])")
  let argsView : Array String :=
    #["intro k items idx t hk ha", s!"simp only [view_{d}] at hk"] ++
    (views.flatMap fun v => #[
      "split at hk",
      "· cases hk",
      "  subst_vars",
      s!"  rw [show argAt {air} {v.arg} = some ({v.idx}, {v.sliceTy}) from rfl] at ha",
      "  cases ha",
      s!"  exact ⟨{v.slice s!"p{v.idx}"}, {v.ptrAlign}, rfl, rfl, v{v.idx}, by simp [{noPtrSet f}]⟩"]) ++
    #["all_goals cases hk"]
  let sliceOf (j : Nat) := ((views.find? (·.idx == j)).map (·.slice s!"p{j}")).getD s!"p{j}"
  let slotReads (c : Sem.ViewCall) := conjIntro <| c.slots.map fun (i, j) =>
    s!"(fun s h => by\n          rw [show vs[{i}]? = some (Value.slice {sliceOf j}) from hs ({i}, {j}) (by decide)] at h\n" ++
      s!"          cases h; exact ⟨a{j}, r{j}⟩)"
  let hcalls (outer wf : String) : Array String := if calls.isEmpty then #["cases hc"] else
    #["simp only [List.mem_cons, List.not_mem_nil, or_false] at hc",
      s!"rcases hc with {" | ".intercalate (calls.map fun _ => "rfl")}"] ++
    calls.toArray.flatMap fun c => #[
      s!"· refine hcall {str c.name} (by decide) {outer}vs m {wf}?_ hm", "  simp only [viewReady]"] ++
      if c.slots.isEmpty then #[] else #[s!"  exact {slotReads c}"]
  pure { holds, ro := roProof, argsView, hcalls }

/-- The certificate of a function without memory with slice parameters (`isView`): its view
(`view_<d>`, the items of each slice parameter by its `arg` instruction), `<d>_view` (the run with
the view is the generated definition, by normalization) and `<d>_step` (from a memory in which the
caller read the items, the AIR semantics agrees with it up to read entries, `execFunc_view` and
`holds_of_readSlice`). When it calls certified functions (`calls`, `viewCallsOf`), `<d>_view` is over
their generated definitions (`viewGen`, `typedLemmas`), and `<d>_call` in place of `<d>_step`
composes it with the callees' answers (`answersAs`, `execFunc_viewCalls`). A function that a view
calls (`answered`) has a `<d>_call` too. -/
def viewCert (c : StructCtx) (f : Func) (sh : CertShape) (ns gen air d : String) (calleeLemmas : List String)
    (calls : List Sem.ViewCall) (typedLemmas : List String) (answered : Bool) (steps : ResultSteps) :
    Except String (Array String) := do
  let viewCalls := !calls.isEmpty
  let vs ← viewSig c f viewCalls
  let views := vs.views
  let s := sig f
  let items := " ".intercalate (views.toList.map fun v => s!"a{v.idx}")
  let viewTerm := s!"(view_{d} {items})"
  let enc (v : ViewParam) := s!"(fun x => {v.sc.enc "x"})"
  let sourceSet := ", ".intercalate (openAir f air ++ ["air_sem"] ++ calleeLemmas)
  let callSet := calleeLemmas ++ (if viewCalls then "viewGen" :: typedLemmas else [])
  let (callBinder, oracle) :=
    if viewCalls then ("(m₀ : Zig.Mem)", "(viewGen m₀)") else ("(call : Oracle)", "call")
  let mut out : Array String := #[
    s!"/-- The items of `{f.name}`'s slice parameters, by their `arg` instruction. -/",
    s!"def view_{d} {" ".intercalate (views.toList.map fun v => s!"(a{v.idx} : Array ({v.sc.lean}))")} : InstId → Option (Array Value) :=",
    "  fun k => " ++ String.join (views.toList.map fun v => s!"if k = {v.arg} then some (a{v.idx}.map {enc v}) else ") ++ "none", "",
    s!"/-- The item type of each viewed slice. -/",
    s!"def viewTy_{d} : InstId → TyId :=",
    "  fun k => " ++ String.join (views.toList.map fun v => s!"if k = {v.arg} then {v.item} else ") ++ "0", ""]
  let stmt := #[
    s!"/-- `{f.name}` run with the items of its slices as a view equals the generated definition. -/",
    s!"theorem {d}_view {callBinder} {vs.binders} (m : Zig.Mem) :",
    s!"    (execFuncV program {oracle} {viewTerm} {air} [{vs.encArgs}]).run m =",
    s!"      (fun {s.ret.binder} => ({s.ret.enc "v"}, m)) <$> {gen} {vs.genArgs} := by",
    s!"  conv => rhs; rw [{unfoldName f gen}]"]
  let viewLemmas := ["execFuncV", s!"view_{d}", s!"policy_{d}", s!"entry_{d}", s!"frame_{d}"] ++
    views.toList.flatMap fun v => v.sizeRules ++
      if viewCalls then [s!"r{v.idx}"] else []
  if hasLoop f then
    let (loopLines, stepProof) ← loopCert f sh ns gen air d false (callSet ++ ["execFuncV"])
      { mem := false, views, view := viewTerm, viewCalls, results := steps.all f }
    out := out ++ loopLines ++ stmt ++ stepProof ++ #[""]
  else
    let items := if viewCalls then (definedItems views air "readAt_range" (s!"r{·.idx}")).map (indent 2) else #[]
    out := out ++ stmt ++ items ++ flatStep f (", ".intercalate (openAir f air ++ ["air_sem"] ++ callSet ++ viewLemmas)) (calls := steps.all f) ++ #[""]
  let pf ← viewProof c f air d calleeLemmas calls
  unless viewCalls do
    out := out ++ #[
      s!"/-- `{f.name}`, called with the items its caller read (`Zig.readSlice`, from `m`): the AIR",
      "semantics has the generated definition's values and errors, and its memory is `m` up to read",
      "entries of the running thread (`UpToReads`). -/",
      s!"theorem {d}_step (call : Oracle) {vs.params} (m : Zig.Mem) (hwf : m.ClockWf)",
      s!"    {vs.reads} :",
      s!"    RelR (fun p q => p.1 = q.1 ∧ UpToReads m p.2 ∧ q.2 = m)",
      s!"      ((execFunc program call {air} [{vs.encArgs}]).run m)",
      s!"      ((fun {s.ret.binder} => ({s.ret.enc "v"}, m)) <$> {gen} {vs.genArgs}) := by"] ++
      (pf.holds fun v => s!"r{v.idx}").map (indent 2) ++ #[
      s!"  rw [← {d}_view call {vs.viewArgs} m]",
      s!"  refine execFunc_view program m {air} _ call {viewTerm} viewTy_{d}",
      s!"    {pf.ro}",
      s!"    ⟨by simp [{noPtrSet f}], ?_⟩ policy_{d} (GlobalsRo.of_noBlocks (by decide) m)"] ++
      pf.argsView.map (indent 2) ++ #[""]
  if viewCalls || answered then
    let typed : Array String := invertArgs f air "" ++
      generalizeArgs f "" ++
      #["intro hr hm", "simp only [viewReady] at hr"] ++
      (views.mapIdx fun j v => s!"obtain ⟨a{v.idx}, r{v.idx}⟩ := hr{conjPart views.size j} _ rfl") ++
      (views.map fun v => s!"obtain ⟨m{v.idx}, l{v.idx}⟩ := readAt_ok r{v.idx}") ++
      (pf.holds fun v => s!"l{v.idx}") ++ #[
      s!"rw [viewGen_{d} m₀ {vs.readArgs}]",
      "refine RelLe.answer ?_ (by intro v; first | rfl | (cases v <;> rfl))",
      s!"rw [← {d}_view {if viewCalls then "m₀" else "(viewGen m₀)"} {vs.viewArgs} m₀]",
      s!"refine execFunc_viewCalls le program {air} _ call (viewGen m₀) {viewTerm} viewTy_{d} {viewCallList calls}",
      s!"  {pf.ro}",
      s!"  ⟨by simp [{noPtrSet f}], ?_⟩ policy_{d} (GlobalsRo.of_noBlocks (by decide) m₀) ?_ hm",
      "·"] ++ pf.argsView.map (indent 2) ++ #["· intro c hc vs m hs hm"] ++ (pf.hcalls "m₀ " "hwf ").map (indent 2)
    out := out ++ #[
      s!"/-- `{f.name}` at a caller: when its calls answer as `viewGen`, so does the function. -/",
      s!"theorem {d}_call (le : Bool) (call : Oracle)",
      s!"    ({if viewCalls then "hcall" else "_hcall"} : ∀ n ∈ ({calleeList calls} : List String), {answersAs "le" "n" "call n"}) :",
      s!"    {answersAs "le" (str f.name) s!"execFunc program call {air}"} := by",
      "  intro m₀ args m hwf",
      s!"  by_cases h : typed_{d} args = true",
      "  ·"] ++ typed.map (indent 4) ++ #[
      "  · intro _ _",
      "    simp only [viewGen, h, Bool.false_eq_true, ite_false]",
      "    rw [execFunc]"] ++ illTyped ++ #[""]
  pure out

/-- The generated definition `head` of `f` applied to `args`, as the semantics' (value, memory) at `m`:
a function in `Zig.MemM` runs on `m`; a pure one leaves `m`. -/
def genResult (f : Func) (args head : String) (mem : Bool) : String :=
  let s := sig f
  if mem then s!"(fun r => ({s.ret.enc "r.1"}, r.2)) <$> ({head} {args}).run m"
  else s!"(fun {s.ret.binder} => ({s.ret.enc "v"}, m)) <$> {head} {args}"

/-- Do the arguments of `f` decode by computation? Not those of a type of `lawTys`, nor a vector or a slice of a 32-bit
target. -/
def computes (f : Func) : Bool :=
  (lawTys f).isEmpty && !(f.params.push f.ret).any (vecTys f).contains && !f.params.any (slice32 f)

/-- Is the type `t` of an argument an enum or a vector? Decoding one does not compute (an exhaustive enum's tag has a name
for each of its values, which no variable reduces to), and a call passes the value of a constant, not the encoding of one. -/
def byValue (f : Func) (t : TyId) : Bool := isEnumTy f t || (Sem.vecTy? f t).isSome

/-- The law of the type `t` of `f`, of the kind `sc`, below `Sem.argsOk`. -/
def typedAt (c : StructCtx) (f : Func) (air : String) (t : TyId) (sc : Scalar) : String :=
  s!"((fun n : Nat => {typedTerm c f air (typeDepth f t) t}) {argFuel f t} : Typed {air} _ {t} {sc.encF} {sc.decF})"

/-- The proof of an equation of `f`'s decoded arguments (`defs`: its definitions): `rfl` if it `computes` and no
argument is `byValue`, else by the simp set and the hypotheses `hyps`, by each of which an argument is an encoding
(`typedCert`, as every tagged union there; `↓`: before the simp set unfolds the encoding), after the tactics `first`. -/
def byDecode (f : Func) (hyps : List String) (defs : List String) (first : String := "") : String :=
  -- In `typedCert` a tagged union has the hypothesis of its encoding only.
  let known := if hyps.isEmpty then (sig f).hypRules else (sig f).errNames
  if computes f && !f.params.any (byValue f) then "rfl"
  else s!"by{first}\n  simp only [{", ".intercalate (defs ++ known ++ hyps.map ("↓" ++ ·) ++ ["air_sem"])}]"

/-- `typed_<d>`: the arguments match the parameters of `f`. An argument of a type of `lawTys` or `byValue` is any value `w<i>`
that is an encoding (`h<i>`, as `Encodes`, whose reason for a definition is a pointer in the argument): a call passes
an aggregate of values, not `enc` of a structure. A slice of a 32-bit target is any with a length of 32 bits (`h<i>`):
the one that a call passes is a `wideSlice` or, after a slicing, the pair of its parts. -/
def typedCert (c : StructCtx) (f : Func) (air d : String) (vs : ViewSig) : Array String :=
  let s := sig f
  let value (i : Nat) := (f.params[i]?).any (byValue f)
  let val (i : Nat) := (f.params[i]?).any (lawTys f).contains || value i
  let encodes (i : Nat) (sc : Scalar) := s!"{sc.enc (sc.decT s!"w{i}")} = w{i}"
  let narrow (i : Nat) := (f.params[i]?).any (slice32 f)
  let params := if !f.params.any (fun t => (lawTys f).contains t || byValue f t || slice32 f t) then vs.params else
    " ".intercalate (s.ps.toList.map fun (i, sc) =>
      if val i then s!"(w{i} : Value) (h{i} : Encodes {sc.encF} {sc.decF} w{i})"
      else if narrow i then s!"(p{i} : Zig.Slice) (h{i} : p{i}.len.toNat < 4294967296)"
      else s!"(p{i} : {sc.lean})") ++ s.errBinders
  let args := ", ".intercalate (s.ps.toList.map fun (i, sc) => if val i then s!"w{i}"
    else if narrow i then s!"Value.slice p{i}" else sc.enc s!"p{i}")
  let hyps := s.ps.toList.filter fun (i, _) => val i
  let fits := (s.ps.toList.filter fun (i, _) => narrow i).map fun (i, _) => s!"h{i}"
  let asEqs := String.join (hyps.map fun (i, sc) => s!"\n  replace h{i} : {encodes i sc} := h{i}")
  let values := s.ps.toList.filter fun (i, _) => value i
  let typed := String.join (values.map fun (i, sc) =>
    let t := f.params.getD i 0
    s!"\n  have k{i} : {argTest air t s!"w{i}"} := {typedAt c f air t sc}.ok_of h{i}")
  let proof := if computes f && !values.isEmpty then
      s!"by{typed}\n  exact show argsOk {air} {list toString f.params} [{args}] = true from " ++
        s.ps.foldr (init := "rfl") fun (i, _) rest => s!"argsOk_cons_of {if value i then s!"k{i}" else "rfl"} ({rest})"
    else byDecode f (hyps.map (fun (i, _) => s!"h{i}") ++ values.map (fun (i, _) => s!"k{i}")) (s!"typed_{d}" :: fits) (typed ++ asEqs)
  #[s!"def typed_{d} (args : List Value) : Bool := argsOk {air} {air}.params.toList args",
    s!"theorem typed_{d}_ok {params} : typed_{d} [{args}] = true := {proof}", ""]

/-- `closed`: the functions of `table` call only each other. -/
def closedCert (table : Array Func) (models : Array CertModel) (air stem : Func → String)
    (lemmasOf : Func → List String) : Array String :=
  let called := (models.map (·.func.name)).filter fun n => table.any (callsIn · |>.contains n)
  let cs := if called.isEmpty then "table" else "called"
  let set := (if called.isEmpty then [] else ["called", "List.cons_append", "List.nil_append"]) ++ [
    "table", "List.all_cons", "List.all_nil", "Option.all_some", "Walk.everyBody", "Walk.everyInst",
    "Walk.everyCases", "callsIn", "air_sem"] ++
    (table.toList.flatMap fun f => [s!"lookup_{stem f}"] ++ openAir f (air f) ++ lemmasOf f).eraseDups
  (if called.isEmpty then #[] else #["/-- `table` and the registry models that it calls. -/",
    s!"def called : Table := table ++ {list str called}", ""]) ++
  #["/-- The certified functions of `table` call only " ++ (if called.isEmpty then "each other" else "names of `called`") ++ ". -/",
    "theorem closed : (table.all fun n => (program.lookup n).all fun f =>",
    s!"    Walk.everyBody (callsIn (program.fnTargets f) {cs}) f.body.toList) = true := by",
    s!"  simp only [{", ".intercalate set}]", ""] ++
  if called.isEmpty then #[] else #[
    "theorem called_ok : ∀ c ∈ called, c ∈ table ∨ program.isModel c = true := by decide +kernel", ""]

/-- The premise of the recursive rules that no function of the clique is a model (`Sem.NoModel`): evaluated in a
program with a registry, their default else. -/
def noModel (registry : Bool) : String := if registry then " (hb := by decide +kernel)" else ""

/-- The last argument of `Sem.runOn_eq_run` and `Sem.run_le_table`, for a `table` whose functions call models. -/
def calledOk (table : Array Func) (models : Array CertModel) : String :=
  if table.any fun f => (callsIn f).any fun n => models.any (·.func.name == n) then " (hcs := called_ok)" else ""

/-- The declarations of a recursive clique of functions: its compiler group with the members in the
compiler's order, and the loops of its functions outside that group (those without a call of the
clique), inner ones first. -/
private structure Clique where
  compiler : CompiledGroup
  members : Array CompleteDecl
  loops : Array CompleteDecl

private def clique (group : Array Func) (shapes : Array (String × CertShape)) (ns : String) (mode : CompleteMode)
    (declGroups : Array DeclGroup) (compiled : Array CompiledGroup) : Except String Clique := do
  let own (d : EmittedDecl) := group.any (·.name == d.id.sourceName)
  let some decls := declGroups.find? fun g => g.members.any fun d => group.any fun f => d.id == .function f.name
    | throw "a recursive clique without an emitted declaration group"
  unless decls.members.all own && group.all fun f => decls.members.any (·.id == .function f.name) do
    throw "a recursive clique is not its emitted declaration group"
  let compiler ← compiledGroupFor compiled ns decls
  let members ← compiler.members.mapM fun member => do
    let some decl := decls.members.find? (compiledName ns · == member.name)
      | throw "a compiler member without an emitted declaration"
    completeDecl group shapes ns decl member mode
  let others := declGroups.filter fun g => g.members.any fun d => own d && !decls.members.any (·.id == d.id)
  if others.any (·.recursive) then throw "a loop of a recursive clique in another clique"
  let loops ← (others.flatMap (·.members)).mapM fun d => completeDecl group shapes ns d (ordinaryMember ns d) mode
  pure { compiler, members, loops }

def apply (head : String) (args : List String) : String := " ".intercalate (head :: args)

/-- An induction over the clique `members` proves a step for each of its functions and loops in one
declaration. It gets Lean's default budget for the induction and for each step. -/
private def inductionBudget (members : Array CompleteDecl) : Array String :=
  let steps := (members.filter (·.loop.isNone)).foldl (· + 1 + ·.shape.loops.size) 0
  if steps ≤ 1 then #[] else #[s!"set_option maxHeartbeats {200000 * (steps + 1)} in"]

/-- **The generated definitions of a clique are below every oracle that its bodies do not leave.**
`<d>_least` states it for the function `<d>` and `completeHelpers.<l>_least` for the loop `<l>`, whose
iteration is below the one of the interpreter under the oracle. The proof is the induction principle of
the compiler's group, which has the loops with a call of the clique as members: for every number and
nesting of loops and every size of the clique. `binders`: the oracle `o` with its hypotheses, the terms
`args` in the proofs. -/
private def CompleteEnv.least (e : CompleteEnv) (c : Clique) (binders : String) (args : List String) :
    Except String (Array String) := do
  let mut out := #[]
  let mut available : Array (CompleteDecl × String × String) := #[]
  for decl in c.loops ++ c.members.filter (·.loop.isNone) do
    let d := e.stem decl.source
    let name := if decl.loop.isSome then s!"completeHelpers.{decl.emitted.name}_least" else s!"{d}_least"
    let native := s!"{e.ns}.{decl.emitted.name}"
    unless decl.loop.isSome do out := out ++ inductionBudget c.members
    out := out ++ #[
      if decl.loop.isSome then "/-- One generated iteration of the loop is below the interpreter's. -/"
        else s!"/-- `{decl.source.name}`: the generated definition is below every oracle that the clique does not leave. -/",
      s!"{if decl.loop.isSome then "private " else ""}theorem {name} {binders} {decl.binders} {decl.extraBinders e.ns} :",
      s!"    Lean.Order.PartialOrder.rel ({decl.fullLeft native d}) {decl.right (e.air decl.source) d} := by",
      "  classical"] ++
      (← if decl.loop.isSome then e.proof #[decl] none available decl decl.values
        else e.proof c.members (some c.compiler) available decl decl.values)
    available := available.push (decl, native, s!"({apply name args})")
  pure out

/-- **Completeness of a recursive clique of view functions.** `<d>_closed`: the function's body does not
leave `viewAgreeing` (`Sem.viewAgreeing_closed`), so the generated definition is below it (`<d>_least`)
and answers as the program (`<d>_complete`). `outer`: the other callees with their `<d>_answer`, which are
equalities. -/
private def viewCliqueCert (structs : StructCtx) (e : CompleteEnv) (c : Clique) (typed : Func → List String)
    (calls : Func → List Sem.ViewCall) (outer : Array (String × String)) : Except String (Array String) := do
  -- `order`: the program's result is `p`, the generated one `q`.
  let rel (le order x y : String) : String :=
    s!"RelLe {le} (fun {order} => p.1 = q.1 ∧ p.1.noPtr = true ∧ UpToReads m₀ p.2 ∧ q.2 = m₀) ({x}) ({y})"
  let funcs := (c.members.filter (·.loop.isNone)).map fun decl => (decl, e.stem decl.source)
  let names := "([" ++ ", ".intercalate (funcs.toList.map (str ·.1.source.name)) ++ "] : List String)"
  let outers := "([" ++ ", ".intercalate (outer.toList.map (str ·.1)) ++ "] : List String)"
  let cells := c.members.any fun decl => !(startCells decl.source).isEmpty
  let h₀ := if cells then ["h₀"] else []
  let binders := s!"(m₀ : Zig.Mem) (o : Oracle){if cells then cellFreeBinder else ""}" ++ String.join (funcs.toList.map fun (decl, d) =>
      s!"\n    (h_{d} : ∀ {decl.binders} {" ".intercalate (decl.viewBinders.toList.map fun (n, t) => s!"({n} : {t})")}, " ++
        s!"Lean.Order.PartialOrder.rel\n      ((execFuncV program o {decl.view d} {e.air decl.source} {decl.encArgs}).run m₀) " ++
        s!"((o {str decl.source.name} {decl.encArgs}).run m₀))") ++
    s!"\n    (h₂ : ∀ c ∈ {outers}, ∀ args, o c args = viewGen m₀ c args)\n   "
  let e : CompleteEnv := { e with
    openRun := fun decl =>
      let d := e.stem decl.source
      #[s!"    refine Lean.Order.PartialOrder.rel_trans ?_ ({apply s!"h_{d}" (decl.values.toList ++ (decl.viewBinders.map (·.1)).toList)})"]
    answers := fun decl => (outer.toList.map fun (n, _) => s!"h₂ {str n} (by decide)") ++ typed decl.source ++ ["viewGen"]
    cellFree := "h₀" }
  let mut out ← e.least c binders (["m₀", "o"] ++ h₀ ++ funcs.toList.map (s!"h_{·.2}") ++ ["h₂"])
  let agreeing := s!"(viewAgreeing program {names} (viewGen m₀) m₀)"
  let enc := "(by intro v; first | rfl | (cases v <;> rfl))"
  for (decl, d) in funcs do
    let f := decl.source
    let vs ← viewSig structs f true
    let pf ← viewProof structs f (e.air f) d (e.lemmasOf f) (calls f)
    let callees := ((calls f).map (·.name)).eraseDups
    out := out ++ #[
      s!"/-- `{f.name}`: the body does not leave the answers that agree with the program. -/",
      s!"theorem {d}_closed (m₀ : Zig.Mem) (hwf : m₀.ClockWf) {vs.readBinders} :",
      "    Lean.Order.PartialOrder.rel",
      s!"      ((execFuncV program {agreeing} (view_{d} {" ".intercalate (vs.views.toList.map fun v => s!"a{v.idx}")}) {e.air f} [{vs.encArgs}]).run m₀)",
      s!"      (({agreeing} {str f.name} [{vs.encArgs}]).run m₀) := by",
      s!"  have hcall : ∀ n ∈ ({calleeList (calls f)} : List String), n ∉ {names} → ∀ args m, viewReady m₀ n args → UpToReads m₀ m →",
      s!"      {rel "false" "p q" "(run program n args).run m" "(viewGen m₀ n args).run m₀"} := by",
      "    intro n hn hns",
      "    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn",
      s!"    rcases hn with {" | ".intercalate (callees.map fun _ => "rfl")}"] ++
      (← callees.toArray.mapM fun callee => do
        if funcs.any (·.1.source.name == callee) then return "    · exact absurd (by decide) hns"
        let some (_, answer) := outer.find? (·.1 == callee) | throw s!"no answer of `{callee}`"
        return s!"    · exact fun args m hr hm => {answer} m₀ args m hwf hr hm") ++
      (vs.views.map fun v => s!"  obtain ⟨m{v.idx}, l{v.idx}⟩ := readAt_ok r{v.idx}") ++
      (pf.holds fun v => s!"l{v.idx}").map (indent 2) ++ #[
      s!"  refine viewAgreeing_closed lookup_{d} viewTy_{d} {viewCallList (calls f)}",
      s!"    {pf.ro}",
      s!"    ⟨by simp [{noPtrSet f}], ?_⟩ policy_{d} (GlobalsRo.of_noBlocks (by decide) m₀)",
      s!"    ({d}_view m₀ {vs.viewArgs} m₀) (viewGen_{d} m₀ {vs.readArgs} m₀) {enc} ?_",
      "  ·"] ++ pf.argsView.map (indent 4) ++ #["  · intro c hc hcn vs m hs hm"] ++ (pf.hcalls "hcn " "").map (indent 4) ++ #[""]
  -- `<d>_closed` for the parameters `a<i>` of `<d>_least`.
  let closed := funcs.toList.map fun (decl, d) =>
    s!"(fun {apply "" (decl.values.toList ++ (decl.viewBinders.map (·.1)).toList)} => {apply s!"{d}_closed m₀ hwf"
      ((List.range decl.values.size).map fun i => if (decl.viewAt i).isSome then s!"p{i} a{i} r{i}" else s!"a{i}")})"
  for (decl, d) in funcs do
    let f := decl.source
    let vs ← viewSig structs f true
    let s := sig f
    let pf ← viewProof structs f (e.air f) d (e.lemmasOf f) (calls f)
    let args := (List.range decl.values.size).map fun i => if (decl.viewAt i).isSome then s!"a{i}" else s!"p{i}"
    out := out ++ #[
      s!"/-- `{f.name}`: the generated definition has a behaviour only where the program does. -/",
      s!"theorem {d}_complete (m₀ : Zig.Mem) (hwf : m₀.ClockWf) {vs.readBinders} (m : Zig.Mem) (hm : UpToReads m₀ m) :",
      s!"    {rel "true" "q p" s!"(fun {s.ret.binder} => ({s.ret.enc "v"}, m₀)) <$> {e.gen f} {vs.genArgs}"
        s!"(run program {str f.name} [{vs.encArgs}]).run m"} := by"] ++
      (vs.views.map fun v => s!"  obtain ⟨m{v.idx}, l{v.idx}⟩ := readAt_ok r{v.idx}") ++
      (pf.holds fun v => s!"l{v.idx}").map (indent 2) ++ #[
      s!"  exact viewAgreeing_ge (ns := {names}) (by decide) ({apply s!"{d}_least m₀ {agreeing}"
        ((if cells then ["(Renumber.cellFree_of_le (viewAgreeing_le (p := program)) (viewGen_cellFree m₀))"] else []) ++ closed)}",
      s!"    (fun c hc args => viewAgreeing_outer ((by decide : ∀ c ∈ {outers}, c ∉ {names}) c hc) args)",
      s!"    {apply "" (args ++ (decl.viewBinders.map (·.1)).toList)}) hm", ""]
  pure out

/-- The certificates of the view functions (`viewsCert`). -/
structure ViewsCert where
  lines : Array String := #[]
  /-- The functions with a `typed_<d>` (`typedCert`). -/
  typed : Array String := #[]
  /-- `closed` is stated. -/
  closed : Bool := false
  /-- Whether a function's `<d>_answer` is an equality. -/
  exact : Std.HashMap String Bool := {}

/-- The functions that answer the calls of the view functions `views` (`viewGen`): the views that
call or are called, and the other callees. `gen`: the generated definition of a function. -/
def answerDefs (c : StructCtx) (answered : Array Func) (gen air stem : Func → String) : Except String (Array String) := do
  let mut typed := #[]
  let mut ready := #["/-- The caller of a function read each of its slices (`Zig.readSlice`) from `m₀`. -/",
    "def viewReady (m₀ : Zig.Mem) : String → List Value → Prop"]
  let mut answer := #["/-- The generated definitions as the answers to a view's calls, from the memory `m₀` of the",
    "outermost call: each gets the items that `Zig.readSlice` reads there (`readAt`). -/",
    "def viewGen (m₀ : Zig.Mem) : Oracle"]
  let mut lemmas := #[]
  for f in answered do
    let d := stem f
    let s := sig f
    let vs ← viewSig c f false
    let read (v : ViewParam) (slice : String) := s!"readAt m₀ ({v.readSlice slice})"
    let viewOf (i : Nat) := vs.views.find? (·.idx == i)
    typed := typed ++ typedCert c f (air f) d vs
    ready := ready.push <| s!"  | {str f.name}, {if vs.views.isEmpty then "_ => True" else "args =>"}" ++
      " ∧".intercalate (vs.views.toList.map fun v =>
        s!"\n    (∀ s, args[{v.idx}]? = some (Value.slice s) → ∃ a, {read v "s"} = pure a)")
    let args := " ".intercalate (s.ps.toList.map fun (i, sc) =>
      if (viewOf i).isSome then s!"a{i}" else sc.dec i)
    answer := answer ++ #[s!"  | {str f.name}, args =>", s!"    if typed_{d} args then StateT.lift (do"] ++
      (vs.views.map fun v => s!"      let a{v.idx} ← {read v s!"((args.getD {v.idx} .void).toSlice)"}") ++
      #[s!"      (fun {s.ret.binder} => {s.ret.enc "v"}) <$> {gen f} {args})", "    else StateT.lift stuck"]
    lemmas := lemmas ++ #[
      s!"theorem viewGen_{d} (m₀ : Zig.Mem) {vs.readBinders} (m : Zig.Mem) :",
      s!"    (viewGen m₀ {str f.name} [{vs.encArgs}]).run m = (fun {s.ret.binder} => ({s.ret.enc "v"}, m)) <$> {gen f} {vs.genArgs} := by",
      s!"  simp only [{", ".intercalate (["viewGen", s!"typed_{d}_ok"] ++ (vs.views.toList.map fun v => s!"r{v.idx}") ++ s.hypRules ++ ["air_sem"])}]", ""]
  pure (typed ++ ready ++ #["  | _, _ => True", ""] ++ answer ++ #["  | _, _ => StateT.lift stuck", ""] ++
    cellFreeCert answered "viewGen" "(m₀ : Zig.Mem) " "m₀" ++ lemmas)

/-- The certificates of the view functions `views`, callees first (`viewCert`), and the answers that
their calls get (`answerDefs`): `<d>_answer` states that `Sem.run` of the program answers as
`viewGen`. A callee without memory (of `table`) has it from its own theorem about the restricted
program, `theoremOf` (with whether it is an equality), as `table` is closed under calls
(`runOn_eq_run`); a view from `<d>_call`; a recursive clique of views by fixpoint induction
(`run_view_le`), then up to runs without a behaviour, as for a callee with soundness only. A view that
calls ends with `<d>_run` (or `<d>_sound`), the form of `<d>_step` for the program. `asked`: the views
that a function outside `views` calls. -/
def viewsCert (structs : StructCtx) (views table : Array Func) (models : Array CertModel) (registry : Bool)
    (shapes : Array (String × CertShape)) (ns : String)
    (gen air stem : Func → String) (lemmasOf : Func → List String)
    (theoremOf : Func → String × Bool) (asked : List String) (declGroups : Array DeclGroup)
    (compiled : Array CompiledGroup) (steps : ResultSteps) : Except String ViewsCert := do
  let funcs := table ++ views
  let callsOf : Std.HashMap String (List Sem.ViewCall) :=
    .ofList (← views.toList.mapM fun f => do pure (f.name, ← viewCallsOf funcs f))
  let calls (f : Func) := callsOf.getD f.name []
  let callees := (views.toList.flatMap (calls · |>.map (·.name)) ++ asked).eraseDups
  let answered (f : Func) := callees.contains f.name || !(calls f).isEmpty
  let mut out ← if callees.isEmpty then pure #[] else answerDefs structs (funcs.filter answered) gen air stem
  let answer (f : Func) (exact : Bool) := #[
    s!"theorem {stem f}_answer : {answersAs (bool !exact) (str f.name) s!"run program {str f.name}"} := by"]
  -- Whether a function's answer is an equality.
  let mut exact : Std.HashMap String Bool := {}
  let pure := table.filter answered
  unless pure.isEmpty do
    out := out ++ closedCert table models air stem lemmasOf
  for f in pure do
    let d := stem f
    let (thm, eq) := theoremOf f
    exact := exact.insert f.name eq
    let args := (sig f).argNames ++ (sig f).hypArgs
    out := out ++ answer f eq ++ #[
      "  intro m₀ args m _",
      s!"  by_cases h : typed_{d} args = true",
      "  ·"] ++ (invertArgs f (air f) "    ") ++ #[
      "    intro _ hm"] ++ generalizeArgs f "    " ++ #[
      s!"    rw [viewGen_{d} m₀ {args}, ← runOn_eq_run{calledOk table models} closed (by decide)]",
      s!"    exact relLe_answer _ (.{if eq then "of_eq" else "of_rel"} ({thm} {args} m)) (by intro v; first | rfl | (cases v <;> rfl)) hm",
      "  · intro _ _",
      s!"    simp only [viewGen, h, Bool.false_eq_true, ite_false]",
      s!"    rw [run_of_lookup lookup_{d}, execFunc]"] ++ illTyped ++ #[""]
  let groups := Graph.callGroupsBy views (·.name) fun f => ((calls f).map (·.name)).toArray
  for (group, recursive) in groups, k in [:groups.size] do
    let names := group.toList.map (·.name)
    let typed (f : Func) := ((calls f).filterMap fun c =>
      (funcs.find? (·.name == c.name)).map (s!"typed_{stem ·}_ok")).eraseDups
    let outer := ((group.toList.flatMap fun f => (calls f).map (·.name)).filter (!names.contains ·)).eraseDups
    let outerEq := outer.all (exact.getD · false)
    let eq := outerEq
    for f in group do
      out := out ++ (← viewCert structs f ((shapes.find? (·.1 == f.name)).map (·.2) |>.getD default) ns
        (gen f) (air f) (stem f) (lemmasOf f) (calls f) (typed f) (answered f) steps)
    -- The proof that `call` answers a callee's calls, by the callee: `ofAnswer` from its `<d>_answer`.
    let hcall (f : Func) (ofAnswer : String → String → String) : Array String :=
      let cs := ((calls f).map (·.name)).eraseDups
      if cs.isEmpty then #["intro n hn; cases hn"] else
        #["intro n hn", "simp only [List.mem_cons, List.not_mem_nil, or_false] at hn",
          s!"rcases hn with {" | ".intercalate (cs.map fun _ => "rfl")}"] ++
        cs.toArray.map fun c => s!"· exact {ofAnswer c (((funcs.find? (·.name == c)).map stem).getD c ++ "_answer")}"
    if recursive then
      let list := "[" ++ ", ".intercalate (names.map str) ++ "]"
      out := out ++ #[
        s!"theorem answers_{k} : ∀ n ∈ ({list} : List String), {answersAs "true" "n" "run program n"} := by",
        s!"  refine run_view_le{noModel registry} ?_",
        "  intro call hle ih n hn f hf m₀ args m hwf hr hm",
        "  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn",
        s!"  rcases hn with {" | ".intercalate (names.map fun _ => "rfl")}"]
      for f in group do
        out := out ++ #[
          s!"  · rw [lookup_{stem f}] at hf; cases hf",
          s!"    refine {stem f}_call true call ?_ m₀ args m hwf hr hm"] ++
          (hcall f fun c thm => if names.contains c then s!"ih {str c} (by decide)" else
            s!"fun m₀ args m hwf hr hm => ({thm} m₀ args m hwf hr hm).of_below (hle _ args m)").map (indent 4)
      out := out.push ""
    if recursive && eq then
      let c ← clique group shapes ns { oracle := "o", viewed := true, structNames := structs.structNames } declGroups compiled
      out := out ++ (← viewCliqueCert structs { ns, gen, air, stem, lemmasOf, steps, openRun := fun _ => #[], constant := constTerm structs } c typed calls
        (outer.toArray.map fun n => (n, ((funcs.find? (·.name == n)).map stem).getD n ++ "_answer")))
    for f in group do
      let d := stem f
      exact := exact.insert f.name eq
      unless answered f do continue
      let vs ← viewSig structs f true
      out := out ++ if recursive && eq then answer f true ++ #[
          "  intro m₀ args m hwf",
          s!"  by_cases h : typed_{d} args = true",
          "  ·"] ++ invertArgs f (air f) "    " ++ generalizeArgs f "    " ++ #[
          "    intro hr hm",
          s!"    have hle := answers_{k} {str f.name} (by decide) m₀ _ m hwf hr hm",
          "    simp only [viewReady] at hr"] ++
          (vs.views.mapIdx fun j v => s!"    obtain ⟨a{v.idx}, r{v.idx}⟩ := hr{conjPart vs.views.size j} _ rfl") ++ #[
          s!"    rw [viewGen_{d} m₀ {vs.readArgs}] at hle ⊢",
          s!"    exact relLe_false.2 (relR_of_relLe hle ({d}_complete m₀ hwf {vs.readArgs} m hm))",
          "  · intro _ _",
          "    simp only [viewGen, h, Bool.false_eq_true, ite_false]",
          s!"    rw [run_illTyped lookup_{d} h]", "    exact .inr relR_stuck", ""]
        else if recursive then #[
          s!"theorem {d}_answer : {answersAs "true" (str f.name) s!"run program {str f.name}"} :=",
          s!"  answers_{k} {str f.name} (by decide)", ""]
        else answer f eq ++ #[
          "  intro m₀ args m hwf hr hm",
          s!"  rw [run_of_lookup lookup_{d}]",
          s!"  refine {d}_call {bool !eq} (run program) ?_ m₀ args m hwf hr hm"] ++
          (hcall f fun c thm => if eq || !exact.getD c false then thm else
            s!"fun m₀ args m hwf hr hm => ({thm} m₀ args m hwf hr hm).weaken").map (indent 2) ++ #[""]
      if (calls f).isEmpty then continue
      let s := sig f
      let ready := conjIntro <| vs.views.toList.map fun v =>
        s!"(fun s h => by cases h; exact ⟨a{v.idx}, readAt_of_run r{v.idx}⟩)"
      let reads := " ".intercalate (s.ps.toList.map fun (i, _) =>
        if vs.views.any (·.idx == i) then s!"p{i} a{i} (readAt_of_run r{i})" else s!"p{i}")
      out := out ++ #[
        s!"/-- `{f.name}`, called with the items its caller read (`Zig.readSlice`, from `m`): " ++
          (if eq then "the program" else "every run of the program that has a behaviour"),
        "has the generated definition's values and errors, and its memory is `m` up to read entries of",
        "the running thread (`UpToReads`). -/",
        s!"theorem {d}_{if eq then "run" else "sound"} {vs.params} (m : Zig.Mem) (hwf : m.ClockWf)",
        s!"    {vs.reads} :",
        s!"    {if eq then "RelR" else "RelLe true"} (fun p q => p.1 = q.1 ∧ UpToReads m p.2 ∧ q.2 = m)",
        s!"      ((run program {str f.name} [{vs.encArgs}]).run m)",
        s!"      ((fun {s.ret.binder} => ({s.ret.enc "v"}, m)) <$> {gen f} {vs.genArgs}) := by",
        s!"  have h := {d}_answer m [{vs.encArgs}] m hwf",
        s!"    (by simp only [viewReady]; exact {ready}) (UpToReads.refl m)",
        s!"  rw [viewGen_{d} m {reads}] at h",
        s!"  exact {if eq then "relR_mono (relLe_false.1 h) fun _ _ h" else
          "h.right (P := fun _ => True) (fun _ _ => trivial) fun _ _ h _"} => ⟨h.1, h.2.2⟩", ""]
  out := out.push "/-- The functions certified through a view of their slices, by fully qualified name. -/"
  out := out.push ("def views : Table := [\n" ++
    ",\n".intercalate (views.toList.map fun f => s!"  {str f.name}") ++ "]\n")
  return { lines := out, typed := (funcs.filter answered).map (·.name), closed := !pure.isEmpty, exact }

/-- The stem of the certificate's names about the open type with this index. -/
def openStem (index : Nat) : String := s!"air2lean_open_{index}"

/-- The registry models that the certified functions call: the oracle `Sem.Models.ext` of the program from the
generated definitions, stuck for any other name, and for each model the equation `<d>_call` for all arguments
(a stuck run satisfies an inequality trivially, `Air2Lean/SemModels.lean`). -/
def modelsCert (structs : StructCtx) (program : Program) (models : Array CertModel) (gen air stem : Func → String) : Except String (Array String) := do
  if models.isEmpty then return #[
    "/-- No certified function calls a registry model, and every such call is stuck. -/",
    "def models : Oracle := fun _ _ => StateT.lift stuck", "instance : Models program := ⟨models⟩", ""]
  let mut out := #[]
  let mut arms := #[]
  let mut equations := #[]
  for { func := f, source, .. } in models do
    let typeProof := if calledDirectly program f.name then
        s!"callRet?_of (i := {source}) (by decide +kernel) rfl (by decide +kernel)" else takenType program f.name source
    let d := stem f
    let s := sig f
    let res (args : String) := s!"(fun {s.ret.binder} => {s.ret.enc "v"}) <$> {gen f} {args}"
    -- Arguments that do not compute are decoded by `simp`, over the signature: its AIR is that of a folded function.
    -- It has no body.
    let (body, fields) ← if computes f then pure ("", #[]) else do
      let facts ← airFields f (air f)
      pure (", body := #[]", facts ++ #[s!"attribute [local air_sem] {" ".intercalate (fieldLemmas f (air f))}", ""])
    out := out ++ #[s!"/-- The signature of the registry model `{f.name}`, in the types of its first caller. -/",
      s!"def {air f} : _root_.Air2Lean.Func := \{ source_{source} with name := {str f.name}, params := {arr toString f.params}, ret := {f.ret}{body} }", ""] ++
      fields ++ typedCert structs f (air f) d
        { views := #[], params := s.binders, binders := s.binders, viewArgs := s.argNames,
          readBinders := s.binders, readArgs := s.argNames, reads := "", encArgs := s.encArgs, genArgs := s.genArgs }
    arms := arms.push s!"  | {str f.name}, args =>
    if typed_{d} args then {res (" ".intercalate (s.ps.toList.map fun (i, sc) => sc.dec i))} else StateT.lift stuck"
    equations := equations ++ #[
      s!"theorem {d}_isModel : program.isModel {str f.name} = true := by decide +kernel",
      s!"theorem {d}_type : program.callRet? {str f.name} = some (source_{source}, {f.ret}) :=\n  {typeProof}",
      s!"theorem models_{d} {s.binders} : models {str f.name} [{s.encArgs}] = {res s.argNames} := {byDecode f [] ["models", s!"typed_{d}_ok"]}", "",
      s!"/-- **The equation of the registry model `{f.name}`**: a call of the AIR semantics is the call of `{gen f}`",
      "that the generated code makes, for all arguments. -/",
      s!"theorem {d}_call {s.binders} :",
      s!"    modelCall program {str f.name} [{s.encArgs}] = {res s.argNames} :=",
      s!"  modelCall_of_ext {d}_isModel {d}_type (models_{d} {s.argNames}) fun v => by first | rfl | (cases v <;> rfl)", "",
      s!"theorem {d}_answers (args : List Value) : modelCall program {str f.name} args = models {str f.name} args := by",
      s!"  by_cases h : typed_{d} args = true", "  ·"] ++ invertArgs f (air f) "    " ++ generalizeArgs f "    " ++ #[
      s!"    rw [{d}_call, models_{d}]",
      s!"  · have hx : models {str f.name} args = StateT.lift stuck := by simp only [models, h, Bool.false_eq_true, ite_false]",
      "    exact (modelCall_of_stuck hx).trans hx.symm", ""]
  return out ++ #["/-- The generated definitions of the registry models as an oracle (arguments decoded by type). -/",
    "def models : Oracle"] ++ arms ++ #["  | _, _ => StateT.lift stuck", "",
    "/-- What the registry models of the program do: the definitions that the generated code calls. -/",
    "instance : Models program := ⟨models⟩", ""] ++ equations

/-- The encoded results of the run `run` of an open type. -/
def CertModel.openWrap (o : CertModel) (run : String) : String :=
  let ret := (sig o.func).ret
  s!"(fun {ret.binder} => {ret.enc "v"}) <$> {run}"

/-- The generated definition of the environment's functions of an open type, on the encoded arguments `args`. -/
def CertModel.openAnswer (o : CertModel) (ns args : String) : String :=
  o.openWrap s!"{ns}.Ext.call{o.index} {args}"

/-- `openAnswer` of the decoded arguments `args : List Value`. -/
def CertModel.openDecoded (o : CertModel) (ns : String) : String :=
  o.openAnswer ns (" ".intercalate ((sig o.func).ps.toList.map fun (i, sc) => sc.dec i))

/-- The proof that the variable `x`, a value of the type `t` of `f` without a tagged union, is the decoding `sc` of its
encoding. With its statement, as the encoding of a `void` does not name the value. -/
def inverseOf (c : StructCtx) (f : Func) (t : TyId) (sc : Scalar) (x : String) : String :=
  s!"(show {sc.decT (sc.enc x)} = {x} from {(leftInverse? c f t).getD "(fun _ => rfl)"} {x})"

/-- The proof that the encoding of a value of the type `t` of `f` is a value of it, by the law of the type: `inv`
proves that the value is the decoding of its encoding. `none`: a type without a law. -/
def encodedOk? (c : StructCtx) (f : Func) (air : String) (t : TyId) (inv : String) : Option String :=
  (fieldScalar? f t).map fun sc =>
    s!"{typedAt c f air t sc}.ok_of\n    (congrArg {sc.encF} {inv})"

/-- The proof that every result `v` of the open type `func` is a value of its type (`openCall_of_ext`), or `none`: the
Lean type of an error has every name, and a generated union can have an undefined payload. A type without a law
(`Thread`, `std.Io`) computes. `air`: its signature, over the types of the function `source`. -/
def openResult? (c : StructCtx) (func : Func) (air source : String) : Option String :=
  let t := func.ret
  if hasDeclaredErr func t || hasUnion func t then none
  else match (fieldScalar? func t).bind fun sc => encodedOk? c func air t (inverseOf c func t sc "v") with
    | some ok => some s!"fun v => (valOkIn_sig {source} _ _ _ _ _ _).symm.trans ({ok})"
    | none => some "fun v => by first | rfl | (cases v <;> rfl)"

/-- `typed_<d>_ok`: the encoded arguments of the open type `func` match its parameters. And the equation
`environment_<d>`: the environment answers them with `res` of the arguments themselves, by the inverse law of each. An
error of a declared set and a tagged union have theirs from the hypotheses (`Sig.errNames`, `Sig.unionNames`); a type
without a law computes. -/
def openArgs (c : StructCtx) (func : Func) (air d call : String) (wrap : String → String) : Array String × String :=
  let s := sig func
  let inverse (i : Nat) (sc : Scalar) : String :=
    if s.unionNames.contains s!"u{i}" then s!"u{i}"
    else inverseOf c func (func.params.getD i 0) sc s!"p{i}"
  let ok (i : Nat) (sc : Scalar) : String :=
    let t := func.params.getD i 0
    if s.errNames.contains s!"e{i}" then
      if func.types[t]? matches some (.errorSet _) then s!"valOkIn_err rfl e{i}"
      else s!"((fun n : Nat => {typedOnTerm c func air (typeDepth func t) t}) {argFuel func t} : TypedOn {air} _ {t} {sc.encF} {sc.decF} {errTest func t}).ok_of\n    (congrArg {sc.encF} {inverse i sc}) ((congrArg {errTest func t} {inverse i sc}).trans e{i})"
    else ((func.params[i]?).bind (encodedOk? c func air · (inverse i sc))).getD "rfl"
  let ps := s.ps.toList
  let typed := ps.foldr (init := "rfl") fun (i, sc) rest => s!"(argsOk_cons_of ({ok i sc})\n    {rest})"
  let same := ps.foldl (init := none) fun done (i, sc) => some <| match done with
    | none => s!"(congrArg {call} {inverse i sc})"
    | some fn => s!"(congr {fn} {inverse i sc})"
  (#[s!"def typed_{d} (args : List Value) : Bool := argsOk {air} {air}.params.toList args",
    s!"theorem typed_{d}_ok {s.binders} : typed_{d} [{s.encArgs}] = true :=",
    s!"  show argsOk {air} {list toString func.params} [{s.encArgs}] = true from\n    {typed}", ""],
   s!"\n  openArm (typed_{d}_ok {s.argNames}{s.hypArgs})\n    (congrArg (fun r => {wrap "r"}) {same.getD "rfl"})")

/-- The environment of the program's open interfaces (`Sem.Environment`), from the parameter `Ext` of the
certificate: for each open type that the certified functions call, the equation `<d>_call` for all pointers and
arguments, and `<d>_le`, by which the oracle of the concurrent functions answers it (`Air2Lean/CertOpen.lean`). Stuck
for any other name. `T`: the program's spawn targets. -/
def environmentCert (program : Program) (c : StructCtx) (opens : Array CertModel) (T ns : String) : Array String := Id.run do
  if (openTypes program).isEmpty then return #[
    "/-- The program has no open interface (`Sem.Environment`). -/",
    s!"instance : Environment {T} program := .empty (by decide +kernel)", ""]
  let O := s!"Oracle (Zig.ConcM {T})"
  let mut out := #[]
  let mut arms := #[]
  let mut equations := #[]
  for o in opens do
    let { func := f, source, index } := o
    let d := openStem index
    let s := sig f
    let air := s!"air_{d}"
    let (typedArgs, proof) := openArgs c f air d s!"{ns}.Ext.call{index}" o.openWrap
    let res := o.openAnswer ns
    let total := openResult? c f air s!"source_{source}"
    let tested := s!"({ns}.Ext.call{index} {s.argNames} >>= fun {s.ret.binder} =>\n      " ++
      s!"if valOkIn source_{source} (source_{source}.types.size + 1) {f.ret} {s.ret.enc "v"} = true then pure {s.ret.enc "v"} else Zig.ConcM.liftMem (StateT.lift stuck))"
    let decoded := o.openDecoded ns
    out := out ++ #[s!"/-- The signature of the open type `{f.name}`, in the types of its first caller: the pointer, then the arguments. -/",
      s!"def {air} : _root_.Air2Lean.Func := \{ source_{source} with name := {str f.name}, params := {arr toString f.params}, ret := {f.ret} }", ""] ++
      packedFacts c { f with body := #[] } air ++ typedArgs
    arms := arms.push s!"  | {str f.name}, args =>
    if typed_{d} args then {decoded} else Zig.ConcM.liftMem (StateT.lift stuck)"
    equations := equations ++ #[
      s!"theorem {d}_isOpen : program.isOpen {str f.name} = true := by decide +kernel",
      s!"theorem {d}_type : program.openRet? {str f.name} = some (source_{source}, {f.ret}) :=\n  openRet?_of policies_all (by decide +kernel) {source} (by decide +kernel) rfl (by decide +kernel)",
      s!"theorem environment_{d} {s.binders} : environment {str f.name} [{s.encArgs}] = {res s.argNames} := {proof}", "",
      s!"/-- **The equation of the open type `{f.name}`**: a call of the AIR semantics at a pointer that is no",
      s!"function of the program is `Ext.call{index}`, the environment's function there, for every environment{if total.isSome then "" else ";\nstuck where its result is no value of the type"}. -/",
      s!"theorem {d}_call {s.binders} :",
      s!"    openCall {T} program {str f.name} [{s.encArgs}] = {if total.isSome then res s.argNames else tested} :=",
      match total with
        | some h => s!"  openCall_of_ext {d}_isOpen {d}_type (environment_{d} {s.argNames}{s.hypArgs}) {h}"
        | none => s!"  openCall_typed {d}_isOpen {d}_type (environment_{d} {s.argNames}{s.hypArgs})", "",
      s!"/-- The interpreter's call is below the generated one, for all arguments. -/",
      s!"theorem {d}_le (args : List Value) :",
      s!"    Lean.Order.PartialOrder.rel (openCall {T} program {str f.name} args) ({decoded}) :=",
      s!"  openCall_le (c := typed_{d} args) rfl", ""]
  return out ++ #["/-- The environment's functions as an oracle (arguments decoded by type). -/",
    s!"def environment : {O}"] ++ arms ++ #["  | _, _ => Zig.ConcM.liftMem (StateT.lift stuck)", "",
    "/-- What the environment does in the program: any `Ext`. -/",
    s!"instance : Environment {T} program := ⟨environment⟩", ""] ++ equations

/-- The certificates of the functions `callers` in `Zig.MemM` that make calls, after those of `views` and
`table`. `callGen` answers the calls by the generated definitions, as the generated caller does.
`<d>_step` normalizes a caller against its generated definition over these answers, as for a function of
`table`; `<d>_callee` states that a function of the program answers as `callGen`.

A caller that reaches no view function (not in `reaching`) equals its generated definition: by its
callees' equalities (`Sem.run_eq`), and in a recursive clique because the generated definitions are the
least answers that the clique's bodies do not leave (`Sem.run_eq_recursive`, `CompleteEnv.least`).

A caller of a view function reads a slice whole and passes the items on, where the AIR callee reads the
items that it needs: the two sides go on from memories up to reads (`Sem.Near`), and the statement is
`Sem.Agrees`. A view has it by `RelN.readSlice` from its `<d>_answer`, a callee without views by its
equality and the congruence of the program (`Sem.run_congr`), a caller by the congruence of its body
(`Sem.agrees_run`), and a recursive clique by the same fact (`Sem.agrees_eq_recursive`).

A caller has the first direction only (`<d>_sound`) where a callee does: `Sem.run_le_recursive` and
`Sem.agrees_recursive`.

A registry model answers by its equation (`modelsCert`). -/
def callersCert (structs : StructCtx) (callers views table : Array Func) (models : Array CertModel) (registry : Bool)
    (shapes : Array (String × CertShape)) (ns : String)
    (gen air stem : Func → String) (lemmasOf : Func → List String) (theoremOf : Func → String × Bool)
    (isMem : Func → Bool) (callsIn : Func → Array String)
    (viewed : ViewsCert) (reaching : Array String) (declGroups : Array DeclGroup)
    (compiled : Array CompiledGroup) (steps : ResultSteps) : Except String (Array String) := do
  let isModel (f : Func) : Bool := models.any (·.func.name == f.name)
  let funcs := table ++ views ++ callers ++ models.map (·.func)
  let callsOf (f : Func) : Array Func := (callsIn f).filterMap fun n => funcs.find? (·.name == n)
  let has (fs : Array Func) (f : Func) : Bool := fs.any (·.name == f.name)
  -- Without a view, the two sides run on one memory.
  let plain (f : Func) : Bool := !has views f && !reaching.contains f.name
  let answering := funcs.filter fun g => has callers g || callers.any fun f => has (callsOf f) g
  let mut out := #[]
  if !viewed.closed && answering.any (has table) then
    out := out ++ closedCert table models air stem lemmasOf
  let mut arms : Array (String × String) := #[]
  let at_ (f : Func) : String := s!"callGen_at_{(answering.findIdx? (·.name == f.name)).getD 0}"
  let mut lemmas := #[]
  let res (f : Func) (args : String) : String :=
    let s := sig f
    let app := s!"(fun {s.ret.binder} => {s.ret.enc "v"}) <$> {gen f} {args}"
    if isMem f then app else s!"StateT.lift ({app})"
  for f in answering do
    if isModel f then
      arms := arms.push (f.name, s!"models {str f.name} args")
      continue
    let d := stem f
    let s := sig f
    let vs ← if has views f then viewSig structs f false else
      pure { views := #[], params := s.binders, binders := s.binders, viewArgs := s.argNames,
             readBinders := s.binders, readArgs := s.argNames, reads := "", encArgs := s.encArgs, genArgs := s.genArgs }
    unless viewed.typed.contains f.name do out := out ++ typedCert structs f (air f) d vs
    let body (slice : ViewParam → String) (args : String) : String :=
      if vs.views.isEmpty then res f args else
        "do\n" ++ String.join (vs.views.toList.map fun v =>
          s!"      let a{v.idx} ← {v.readSlice (slice v)}\n") ++ s!"      {res f args}"
    let decArgs := " ".intercalate (s.ps.toList.map fun (i, sc) =>
      if vs.views.any (·.idx == i) then s!"a{i}" else sc.dec i)
    arms := arms.push (f.name, s!"if typed_{d} args then (" ++
      body (fun v => s!"((args.getD {v.idx} .void).toSlice)") decArgs ++ ")\n    else StateT.lift stuck")
    let decoded := match byDecode f [] [at_ f, s!"typed_{d}_ok"] with
      | "rfl" => s!"({at_ f} _).trans rfl"
      | proof => proof
    lemmas := lemmas ++ #[
      s!"theorem callGen_{d} {vs.params} :",
      s!"    callGen {str f.name} [{vs.encArgs}] = ({body (fun v => v.slice s!"p{v.idx}") vs.genArgs}) := {decoded}", ""]
  out := out ++ answersCert "callGen" "Oracle" "Zig.MemM" ("The generated definitions as the answers to the calls of a " ++
    "caller in `Zig.MemM`. A slice argument\nof a view function is read (`Zig.readSlice`), as the generated caller reads it.")
    "fun _ _ => StateT.lift stuck" arms ++ cellFreeCert callers "callGen" ++ lemmas
  let related (plain exact : Bool) (run gen : String) : String :=
    if !plain then s!"Agrees ReadErr {bool !exact} false {run} {gen}"
    else if exact then s!"{run} = {gen}" else s!"Lean.Order.PartialOrder.rel {run} {gen}"
  let agrees (f : Func) (exact : Bool) (n := str f.name) : String :=
    related (plain f) exact s!"(run program {n} args)" s!"(callGen {n} args)"
  let illTyped (f : Func) (exact : Bool) : Array String := #[
    s!"  · simp only [{at_ f}, h, Bool.false_eq_true, ite_false]",
    s!"    exact {if !plain f then "agrees_illTyped" else if exact then "run_illTyped" else
      "rel_of_eq <| run_illTyped"} lookup_{stem f} h", ""]
  let mut exact := viewed.exact
  for f in answering do
    if has callers f then continue
    let d := stem f
    if isModel f then
      exact := exact.insert f.name true
      out := out ++ #[
        s!"/-- The registry model `{f.name}` answers its callers as `callGen`. -/",
        s!"theorem {d}_callee : ∀ args, {agrees f true} :=",
        s!"  fun args => (run_of_model {d}_isModel args).trans ({d}_answers args)", ""]
      continue
    let s := sig f
    let eq := if has views f then exact.getD f.name false else (theoremOf f).2
    exact := exact.insert f.name eq
    let errs := (← if has views f then viewParams f structs.structNames else pure #[]).filterMap fun v => (v.readErrs? f (air f)).map (v, ·)
    for (v, proof) in errs do
      out := out.push s!"theorem {d}_readErrs{v.idx} : {v.atDict "DecodesUb"} :=\n  {proof}"
    out := out ++ #[
      s!"/-- `{f.name}` answers its callers as `callGen`. -/",
      s!"theorem {d}_callee : ∀ args, {agrees f eq} := by",
      "  intro args", s!"  by_cases h : typed_{d} args = true", "  ·"] ++ invertArgs f (air f) "    " ++
      generalizeArgs f "    "
    if has views f then
      let vs ← viewSig structs f false
      let ready := conjIntro <| vs.views.toList.map fun v => s!"(fun s h => by cases h; exact ⟨a{v.idx}, r{v.idx}⟩)"
      out := out ++ errs.map (fun (v, _) => s!"    haveI := {d}_readErrs{v.idx}") ++
        #["    intro m m' hn", s!"    rw [callGen_{d} {s.argNames}{s.hypArgs}]"] ++
        (vs.views.map fun v => s!"    refine RelN.readSlice hn fun a{v.idx} m' hn r{v.idx} => ?_") ++ #[
        s!"    have ha := {d}_answer m [{vs.encArgs}] m hn.left.entries",
        s!"      (by simp only [viewReady]; exact {ready}) (UpToReads.refl m)",
        s!"    rw [viewGen_{d} m {vs.readArgs}] at ha",
        "    rw [lift_map_run]",
        "    exact RelN.answer (run_congr ..) hn ha"]
    else if eq then
      out := out ++ #[
        -- Not `funext` and `show`: the kernel then compares the two runs as functions, and unfolds the program.
        "    refine StateT.ext fun m => ?_",
        s!"    rw [callGen_{d} {s.argNames}{s.hypArgs}, ← runOn_eq_run{calledOk table models} closed (by decide), {(theoremOf f).1} {s.argNames}{s.hypArgs} m]",
        "    simp only [air_sem]"]
    else
      out := out ++ #[
        s!"    exact run_le_table{calledOk table models} run_le_gen closed (by decide) [{s.encArgs}]"]
    out := out ++ illTyped f eq
  let groups := Graph.callGroupsBy callers (·.name) callsIn
  for (group, recursive) in groups, k in [:groups.size] do
    let names := group.toList.map (·.name)
    let outer := ((group.toList.flatMap fun f => (callsOf f).toList.map (·.name)).filter (!names.contains ·)).eraseDups
    let outerEq := outer.all (exact.getD · false)
    let eq := outerEq
    let isPlain := group.all plain
    -- By the fixpoint induction of the program: the functions of the group come first.
    let below := recursive || (isPlain && !eq)
    let own := if below then names else []
    let list (ns : List String) := "([" ++ ", ".intercalate (ns.map str) ++ "] : List String)"
    let stemOf (n : String) := ((funcs.find? (·.name == n)).map stem).getD n
    -- What `<c>_callee` says of the callee `c`, for a group with (`eq`) or without the converse.
    let answered (c : String) : String :=
      let cEq := exact.getD c false
      let thm := s!"{stemOf c}_callee"
      if isPlain then if eq || !cEq then thm else s!"fun args => rel_of_eq ({thm} args)"
      else if (funcs.find? (·.name == c)).any plain then
        if cEq then s!"Agrees.of_run_eq {thm}" else s!"Agrees.of_run_le {thm}"
      else if eq || !cEq then thm else s!"fun args => ({thm} args).weaken"
    for f in group do
      let d := stem f
      let s := sig f
      let calleeLemmas := (lemmasOf f ++ (callsOf f).toList.map fun g => s!"typed_{stem g}_ok").eraseDups
      let stmt := stepBudget f ++ #[
        s!"/-- `{f.name}`: the AIR semantics of the decoded function, with `callGen` answering its calls,",
        "equals the generated definition. -/",
        s!"theorem {d}_step {s.binders} (m : Zig.Mem) :",
        s!"    (execFunc program callGen {air f} [{s.encArgs}]).run m =",
        s!"      {genResult f s.genArgs (gen f) (isMem f)} := by",
        s!"  conv => rhs; rw [{unfoldName f (gen f)}]"]
      let sh := (shapes.find? (·.1 == f.name)).map (·.2) |>.getD default
      if hasLoop f then
        let (loopLines, stepProof) ← loopCert f sh ns (gen f) (air f) d true calleeLemmas
          { mem := isMem f, answers := "callGen", results := steps.all f }
        out := out ++ loopLines ++ stmt ++ stepProof ++ #[""]
      else
        out := out ++ stmt ++ flatStep f (", ".intercalate (openAir f (air f) ++ ["air_sem", s!"policy_{d}", s!"entry_{d}",
          s!"frame_{d}"] ++ calleeLemmas)) (air := air f) (calls := steps.all f) ++ #[""]
      out := out ++ #[
        s!"theorem {d}_fix (args : List Value) :",
        s!"    execFunc program callGen {air f} args = callGen {str f.name} args := by",
        s!"  by_cases h : typed_{d} args = true", "  ·"] ++ invertArgs f (air f) "    " ++ generalizeArgs f "    " false ++ #[
        "    refine StateT.ext fun m => ?_",
        s!"    rw [{d}_step {stepArgs f}, callGen_{d} {stepArgs f}]",
        "    simp only [air_sem]",
        s!"  · simp only [{at_ f}, h, Bool.false_eq_true, ite_false]",
        "    rw [execFunc]", "    split", "    · exact absurd ‹_› h", "    · rfl", "",
        s!"{itemsOption (longestConst (allInsts f.body))}theorem {d}_calls : Walk.everyBody (callsIn (program.fnTargets {air f}) {list (own ++ outer)}) {air f}.body.toList = true := by",
        -- Before `simp` opens the function in its targets.
        if callsIndirect f then s!"  rw [{air f}_targets]" else s!"  generalize program.fnTargets {air f} = targets",
        s!"  simp only [{", ".intercalate (["Walk.everyBody", "Walk.everyInst", "Walk.everyCases", "callsIn", "air_sem",
          air f] ++ lemmasOf f)}]", ""]
    let hcall : Array String := if outer.isEmpty then #["intro c hc", "cases hc"] else
        #["intro c hc", "simp only [List.mem_cons, List.not_mem_nil, or_false] at hc", s!"rcases hc with {" | ".intercalate (outer.map fun _ => "rfl")}"] ++ outer.toArray.map fun c =>
          s!"· exact {answered c}"
    let exactClique := recursive && eq
    let cells := group.any fun f => !(startCells f).isEmpty
    let h₀ := if cells then ["h₀"] else []
    if exactClique then
      -- The generated definitions are the least answers that the clique does not leave.
      let c ← clique group shapes ns { oracle := "o", mem := true } declGroups compiled
      let run (f : Func) := s!"(execFunc program o {air f} _).run _"
      let proofs : CompleteEnv := {
        ns, gen, air, stem, lemmasOf, steps, constant := constTerm structs
        openRun := fun decl => #[
          s!"    refine Lean.Order.PartialOrder.rel_trans (y := {run decl.source}) ?_ (h₁ {str decl.source.name} (by decide) _ lookup_{stem decl.source} _ m)"]
        answers := fun decl => (outer.map fun n => s!"h₂ {str n} (by decide)") ++
          ((callsOf decl.source).toList.map fun g => s!"typed_{stem g}_ok").eraseDups
        cellFree := "h₀" }
      let binders := s!"(o : Oracle){if cells then cellFreeBinder else ""}\n    (h₁ : ∀ n ∈ {list own}, ∀ f, program.lookup n = some f → ∀ args, " ++
        s!"Lean.Order.PartialOrder.rel (execFunc program o f args) (o n args))\n" ++
        s!"    (h₂ : ∀ c ∈ {list outer}, ∀ args, o c args = callGen c args)"
      out := out ++ (← proofs.least c (binders ++ "\n   ") (["o"] ++ h₀ ++ ["h₁", "h₂"])) ++ #[
        s!"theorem least_{k} {binders} :",
        s!"    ∀ n ∈ {list own}, ∀ args, Lean.Order.PartialOrder.rel (callGen n args) (o n args) := by",
        "  intro n hn args",
        "  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn",
        s!"  rcases hn with {" | ".intercalate (own.map fun _ => "rfl")}"] ++
        (group.flatMap fun f =>
          let s := sig f
          #[s!"  · by_cases h : typed_{stem f} args = true", "    ·"] ++ invertArgs f (air f) "      " ++
            generalizeArgs f "      " ++ #[
            s!"      rw [callGen_{stem f}]",
            s!"      exact map_le_run fun m => {apply s!"{stem f}_least o" h₀} h₁ h₂ {s.genArgs}{String.join ((unreadParams f).toList.map (s!" p{·}"))} m",
            s!"    · simp only [{at_ f}, h, Bool.false_eq_true, ite_false]", "      exact stuck_le_run"]) ++ #[""]
    if below then
      let rule := match isPlain, exactClique with
        | true, true => "run_eq_recursive" | true, false => "run_le_recursive"
        | false, true => "agrees_eq_recursive" | false, false => "agrees_recursive"
      let least := if !exactClique then "" else (if isPlain then "" else " (by decide)") ++
        if cells then s!" (Renumber.least_of_cellFree callGen_cellFree least_{k})" else s!" least_{k}"
      out := out ++ #[
        s!"theorem callees_{k} : ∀ n ∈ {list own}, ∀ args,",
        s!"    {related isPlain eq "(run program n args)" "(callGen n args)"} := by",
        s!"  refine {rule} (names := {list outer}){noModel registry} ?_ ?_{least}",
        "  · intro n hn f hf",
        "    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn",
        s!"    rcases hn with {" | ".intercalate (own.map fun _ => "rfl")}"] ++
        (group.map fun f => s!"    · rw [lookup_{stem f}] at hf; cases hf; exact ⟨{stem f}_calls, {stem f}_fix⟩") ++
        #["  ·"] ++ hcall.map (indent 4) ++ #[""]
    for f in group do
      let d := stem f
      let s := sig f
      exact := exact.insert f.name eq
      out := out ++ #[s!"/-- `{f.name}` answers its callers as `callGen`. -/",
          s!"theorem {d}_callee : ∀ args, {agrees f eq} :="] ++
        (if below then #[s!"  callees_{k} {str f.name} (by decide)", ""]
          else #[s!"  {if isPlain then "run_eq" else "agrees_run"} lookup_{d} {d}_calls {d}_fix (by"] ++
            hcall.map (indent 4) ++ #["  )", ""]) ++
        (if isPlain then #[
          s!"/-- `{f.name}`: " ++ (if eq then "the program equals the generated definition. -/" else
            "every behaviour of the program is the generated definition's. -/"),
          s!"theorem {d}_{if eq then "run" else "sound"} {s.binders} (m : Zig.Mem) :",
          s!"    {related true eq s!"((run program {str f.name} [{s.encArgs}]).run m)"
            s!"({genResult f s.genArgs (gen f) (isMem f)})"} := by",
          s!"  have h := {d}_callee [{s.encArgs}]"] ++
          (if eq then #[s!"  rw [h, callGen_{d} {s.argNames}{s.hypArgs}]", "  simp only [air_sem]", ""] else
            #["  replace h := h m", s!"  rw [callGen_{d} {s.argNames}{s.hypArgs}] at h", "  exact h", ""])
        else #[
          s!"/-- `{f.name}`, a caller of a function with a slice parameter: " ++
            (if eq then "the program" else "every run of the program that has a behaviour"),
          "has the generated definition's value or error, and a memory that is the generated one's up to reads of",
          "the running thread (`Sem.Near`); or the generated run ends in the error of a read (`Sem.ReadErr`):",
          "it reads every item of the slice, the program only those that it needs. -/",
          s!"theorem {d}_{if eq then "run" else "sound"} {s.binders} (m : Zig.Mem) (hwf : m.ReadsWf) :",
          s!"    RelN ReadErr {bool !eq} false ((run program {str f.name} [{s.encArgs}]).run m)",
          s!"      ({genResult f s.genArgs (gen f) (isMem f)}) := by",
          s!"  have h := {d}_callee [{s.encArgs}] m m (.refl hwf)",
          s!"  rw [callGen_{d} {s.argNames}{s.hypArgs}] at h",
          "  simp only [air_sem] at h", "  exact h", ""]) ++
        let thm := s!"{d}_{if eq then "run" else "sound"}"
        let run := s!"((run program {str f.name} [{s.encArgs}]).run m)"
        let gen (args : String) := s!"({genResult f args (gen f) (isMem f)})"
        if isPlain then everyValue f d thm s!"{s.binders} (m : Zig.Mem)" (related true eq run <| gen ·) s!"{s.argNames}{s.hypArgs} m"
        else everyValue f d thm s!"{s.binders} (m : Zig.Mem) (hwf : m.ReadsWf)" (s!"RelN ReadErr {bool !eq} false {run} {gen ·}")
          s!"{s.argNames}{s.hypArgs} m hwf"
  out := out.push "/-- The functions in `Zig.MemM` that are certified with their calls, by fully qualified name. -/"
  return out.push ("def callers : Table := [\n" ++
    ",\n".intercalate (callers.toList.map fun f => s!"  {str f.name}") ++ "]\n")

def spawnPolicyT (spawn : CertSpawn) : String :=
  match spawn.policy with | .available => ".available" | .fallible => ".fallible"

/-- What a spawn target runs its function as. The constructor of a task of an `Io.Group` has the group, `g`, that of a
task of `Io.async` the record of its result, `p`. -/
private inductive TaskKind where
  | thread | group | future
  deriving BEq

private def TaskKind.of : ThreadFn → TaskKind
  | .spawn => .thread
  | .futureAsync => .future
  | _ => .group

/-- Its first field: the variable. -/
private def TaskKind.var? : TaskKind → Option String
  | .thread => none
  | .group => some "g"
  | .future => some "p"

/-- Is a value of the type `t` no scalar: a step then has its parts (`CertTarget.wrapped`)? -/
private def isWrapped (f : Func) (t : TyId) : Bool :=
  match f.types[t]? with
  | some (.struct ..) | some (.union ..) | some (.optional _) | some (.errorUnion ..) | some (.array ..)
  | some (.vector ..) | some (.tuple _) | some (.future _) => true
  | _ => isCarried f t

/-- A spawn target that the certificates cover: its function `f` is certified. -/
private structure CertTarget where
  f : Func
  ctor : String
  /-- The captured fields, `c<i>` each. One whose `Value` does not depend on it (a `std.Io`) has no variable: a
  rewrite with the target's equation could not find it. -/
  fields : Array Scalar
  kind : TaskKind
  /-- The fields whose values are aggregates, optionals or error unions. A spawn passes such a value as it is, not as the
  encoding of a structure, so the target's equation is over any value `w<i>` that is an encoding (`h<i>`), as
  `typedCert` is. -/
  wrapped : Array Bool
  /-- The fields that hold a tagged union. The generated type has values with an undefined payload, which no value
  captures: the target of one has no task (`Sem.definedTask`), and its child is stuck. -/
  unions : Array Bool

private def CertTarget.hasUnion (t : CertTarget) : Bool := t.unions.any id

private def CertTarget.binders (t : CertTarget) : String :=
  (t.kind.var?.map (s!" ({·} : Zig.Ptr)")).getD "" ++
    String.join (t.fields.mapIdx (fun i sc => if sc.ignoresValue then "" else s!" (c{i} : {sc.lean})")).toList

/-- The target with the captured fields `vs`, and `g` for the group or the record. -/
private def CertTarget.term (t : CertTarget) (vs : Array String) (g : Option String := none) : String :=
  s!"(.{t.ctor} {(t.kind.var?.map fun v => g.getD v ++ " ").getD ""}{if vs.size == 1 then vs[0]! else s!"({", ".intercalate vs.toList})"})"

/-- The names of the target's facts end with it. -/
private def CertTarget.stem (t : CertTarget) (declOf : Func → String) : String :=
  declOf t.f ++ match t.kind with | .thread => "" | .group => "_task" | .future => "_future"

private def CertTarget.vars (t : CertTarget) : Array String :=
  t.fields.mapIdx fun i sc => if sc.ignoresValue then sc.dec i else s!"c{i}"

private def CertTarget.args (t : CertTarget) : String :=
  s!"[{", ".intercalate (t.fields.mapIdx fun i sc => sc.enc s!"c{i}").toList}]"

/-- That no captured field has a tagged union with an undefined payload. -/
private def CertTarget.defined (t : CertTarget) : String :=
  " ∧ ".intercalate ((t.fields.zip t.unions).toList.zipIdx.filterMap fun ((sc, union), i) =>
    if union then some s!"{sc.decT (sc.enc s!"c{i}")} = c{i}" else none)

/-- The names of the parts of `defined`. -/
private def CertTarget.definedNames (t : CertTarget) : List String :=
  t.unions.toList.zipIdx.filterMap fun (union, i) => if union then some s!"u{i}" else none

/-- The name and the encoded arguments of the task, as `SpawnTargets.task` gives them. -/
private def CertTarget.task (t : CertTarget) : String :=
  if t.hasUnion then s!"definedTask ({t.defined}) ({str t.f.name}, {t.args})" else s!"some ({str t.f.name}, {t.args})"

/-- The parameters of the target's equation, the arguments of the spawn, the captured fields of the target, and the
proof that its task is of these arguments. -/
private def CertTarget.spawned (t : CertTarget) : String × String × Array String × String :=
  if !t.wrapped.any id then (t.binders, t.args, t.vars, "rfl") else
  let parts := (t.fields.zip t.wrapped).mapIdx fun i (sc, wrapped) => (i, sc, wrapped)
  let binders := String.join (parts.toList.map fun (i, sc, wrapped) =>
    if wrapped then s!" (w{i} : Value) (h{i} : Encodes {sc.encF} {sc.decF} w{i})"
    else if sc.ignoresValue then "" else s!" (c{i} : {sc.lean})")
  let args := parts.map fun (i, sc, wrapped) => if wrapped then s!"w{i}" else sc.enc s!"c{i}"
  let vars := parts.map fun (i, sc, wrapped) => if wrapped then sc.decT s!"w{i}" else if sc.ignoresValue then sc.dec i else s!"c{i}"
  let same := parts.foldr (fun (i, _, wrapped) rest =>
    if wrapped then s!"(captured_cons h{i} {rest})" else s!"(congrArg (List.cons _) {rest})") "rfl"
  let task := s!"(congrArg (fun vs => some ({str t.f.name}, vs)) {same})"
  ((t.kind.var?.map (s!" ({·} : Zig.Ptr)")).getD "" ++ binders, s!"[{", ".intercalate args.toList}]", vars,
    if !t.hasUnion then task else
      let defined := parts.toList.filterMap fun (i, sc, _) => if t.unions[i]! then some s!"congrArg {sc.decF} h{i}" else none
      s!"((definedTask_of {if defined.length == 1 then s!"({defined[0]!})" else s!"⟨{", ".intercalate defined}⟩"}).trans {task})")

/-- The covered targets of the program and the constructors of the others. -/
private def certTargets (spawn : CertSpawn) (certified : Array Func) : Array CertTarget × Array String := Id.run do
  let mut covered := #[]
  let mut others := #[]
  for ((w, ctor, g, fields), kind) in spawn.targets.map (·, TaskKind.thread) ++ spawn.groups.map (·, .group) ++
      spawn.futures.map fun (w, ctor, g, fields, _) => ((w, ctor, g, fields), .future) do
    -- A captured field is a value, and `fragment` refuses a spawn of a function that takes its bytes instead.
    match certified.find? fun f => f.name == w && (unreadParams f).isEmpty, fields.mapM (scalar? g) with
    | some f, some scalars =>
      let t : CertTarget :=
        { f, ctor, fields := scalars, kind, wrapped := fields.map (isWrapped g), unions := fields.map (hasUnion g) }
      covered := covered.push t
    | _, _ => others := others.push ctor
  return (covered, others)

/-- The spawn targets as functions of the program (`Sem.SpawnTargets`), before the steps, and the
rewrites of a spawn. `osEnv`: the generated definitions take the OS environment, which the run then has too. -/
private def targetsCert (c : StructCtx) (spawn : CertSpawn) (T : String) (covered : Array CertTarget)
    (others : Array String) (airName declOf : Func → String) (osEnv : Bool) : Array String := Id.run do
  let stuck := others.map fun c => s!"    | .{c} .. => none"
  let task := covered.map fun t =>
    s!"    | {t.term t.vars (some "_")} => {t.task}"
  let arms := task ++ stuck
  let of (k : TaskKind) := covered.filter (·.kind == k)
  let (groups, futures) := (of .group, of .future)
  let args (t : CertTarget) := if t.fields.isEmpty then "_" else "args"
  let decoded (t : CertTarget) := t.term (t.fields.mapIdx fun i sc => sc.dec i)
  -- The first field of the targets `ts`, and the target of a function with it.
  let first (ts : Array CertTarget) : Array String :=
    ts.map (fun t => s!"    | .{t.ctor} g _ => some g") ++
      ((covered.filter fun t => !ts.any (·.ctor == t.ctor)).map (·.ctor) ++ others).map fun c => s!"    | .{c} .. => none"
  let make (ts : Array CertTarget) : Array String :=
    ts.map (fun t => s!"    | {t.kind.var?.getD "_"}, {str t.f.name}, {args t} => some {decoded t}") ++ #["    | _, _, _ => none)"]
  let mut out := #["/-- The spawn targets as functions of the program on their captured arguments, and the spawn policy.",
    "A target without a task is no certified function: its child is stuck. -/",
    s!"instance targets : SpawnTargets {T} := .ofTask {spawnPolicyT spawn}",
    if arms.isEmpty then "  nofun" else "  (fun\n" ++ "\n".intercalate arms.toList ++ ")",
    "  (fun"] ++
    (of .thread).map (fun t => s!"    | {str t.f.name}, {args t} => some {decoded t}") ++
    #["    | _, _ => none)"] ++
    -- The tasks of an `Io.Group`: the group of a target, and the target of a task in it.
    (if groups.isEmpty then #[] else #["  (fun"] ++ first groups ++ #["  )", "  (fun"] ++ make groups) ++
    (if osEnv then #["  (osEnv := some Zig.Os.HasEnv.env)"] else #[]) ++
    -- The tasks of `Io.async`: the record of a target, the target of a task with it, and the type of its result.
    (if futures.isEmpty then #[] else
      #["  (slot := fun"] ++ first futures ++ #["  )", "  (futureDec := fun"] ++ make futures ++
      #["  (worker := fun"] ++ futures.map (fun t => s!"    | {str t.f.name} => some (Func.resultTy {airName t.f})") ++
      #["    | _ => none)"]) ++ #["",
    s!"theorem spawn_policy : SpawnTargets.policy {T} = {spawnPolicyT spawn} := rfl", ""]
  if osEnv then
    out := out ++ #["/-- The clocks of a run read the environment of the generated definitions. -/",
      s!"theorem os_env : SpawnTargets.osEnv {T} = some Zig.Os.HasEnv.env := rfl", "attribute [local air_sem] os_env", ""]
  for t in covered do
    let (of, rule) := match t.kind with
      | .thread => ("target? none", "target_ofTask")
      | .group => ("target? (some g)", "group_ofTask")
      | .future => ("future? p", "future_ofTask")
    let (binders, args, vars, task) := t.spawned
    out := out ++ #[s!"theorem target_{t.stem declOf}{binders} :",
      s!"    SpawnTargets.{of} {str t.f.name} {args} = some ({t.term vars} : {T}) :=",
      s!"  {rule}{if futures.isEmpty then "" else "s"} (by simp only [List.getD_cons_zero, List.getD_cons_succ, air_sem]) {task} rfl" ++
        (if futures.isEmpty then "" else " rfl"), ""]
    if t.kind == .group then
      out := out ++ #[s!"theorem eager_{t.stem declOf} (call : Oracle (Zig.ConcM {T})){t.binders}{if t.hasUnion then s!" (h : {t.defined})" else ""} :",
        s!"    eagerTask call ({t.term t.vars} : {T}) = discard (call {str t.f.name} {t.args}) := " ++
          if t.hasUnion then "eagerTask_of (definedTask_of h)" else "rfl", ""]
    if t.kind == .future then
      let g := t.f
      let some sc := fieldScalar? g g.ret | continue
      let (d, w, x) := (declOf g, s!"(Func.resultTy {airName g})", s!"({sc.lean})")
      let D := c.dict g g.ret x
      let tree := if (namedDict? c.structNames g g.ret).isSome then s!"@asyncTree {T} {x} {D}" else "asyncTree"
      let names := String.join ((t.fields.zip t.wrapped).toList.zipIdx.map fun ((sc, wrapped), i) =>
        if wrapped then s!" w{i} h{i}" else if sc.ignoresValue then "" else s!" c{i}")
      out := out ++ #[s!"theorem worker_{d} : SpawnTargets.worker {T} {str g.name} = some {w} := rfl",
        s!"theorem result_{d} : Stored {w}.func.noBody ({w}.func.types.size + 1) {w}.ret {sc.encF} {D} :=",
        s!"  (fun n : Nat => {storedTerm c g s!"{w}.func" (typeDepth g g.ret) g.ret}) {argFuel g g.ret}",
        s!"theorem async_{d}{(binders.replace " (p : Zig.Ptr)" "")} (x : Zig.ConcM {T} {x}) :",
        s!"    futureTask {str g.name} {args} ({sc.encF} <$> x) =",
        s!"      Value.ofFuture {sc.encF} <$> StateT.lift ({tree} (fun p => {t.term vars}) x) := by",
        s!"  obtain ⟨d, hd, hs, ha⟩ := result_{d}.resultEnc rfl",
        s!"  exact futureTask_via (by rw [worker_{d}]; exact hd) hs ha (fun p => target_{t.stem declOf} p{names}) x", ""]
  return out

/-- The dispatch equations and the statement about whole runs, after `runConc_le_gen`. `tls`: the program has
`threadlocal` globals, and a child makes its own instances around its function (`Sem.threadStorage`). -/
private def dispatchCert (T ns : String) (covered : Array CertTarget) (others : Array String)
    (declOf : Func → String) (tls : Bool) : Array String := Id.run do
  let child (t : String) := if tls then s!"threadStorage (tlsOf program) (runTask genC {t})" else s!"runTask genC {t}"
  let mut out := if tls then #["/-- The `threadlocal` globals of the program, with their initial bytes, are those of the generated dispatcher. -/",
    s!"theorem tls_init : tlsOf program = {ns}.tlsInit := rfl", ""] else #[]
  -- The thread's instances are the same on both sides of `⊑`.
  let enter := if tls then "  rw [tls_init]\n  refine threadStorage_mono _ ?_\n" else ""
  for t in covered do
    let d := t.stem declOf
    if t.hasUnion then
      let names := t.definedNames
      let rules := String.join (names.map (s!"↓{·}, "))
      let task := s!"(definedTask_of {if names.length == 1 then names[0]! else s!"⟨{", ".intercalate names}⟩"})"
      let run := match t.kind with | .thread => "runTask_thread" | .group => "runTask_group" | .future => "runTask_future"
      out := out ++ #[
        s!"/-- A child that runs `{t.f.name}`: the generated dispatcher runs the same definition. The semantics has no run of a",
        "captured tagged union whose payload is undefined. -/",
        s!"theorem dispatch_{d}{t.binders} :",
        s!"    Lean.Order.PartialOrder.rel ({child s!"({t.term t.vars} : {T})"}) ({ns}.dispatch {t.term t.vars}) := by",
        s!"{enter}  by_cases h : {t.defined}",
        s!"  · {if names.length == 1 then s!"have {names[0]!}" else s!"obtain ⟨{", ".intercalate names}⟩"} := h",
        s!"    rw [{run} (t := ({t.term t.vars} : {T})) {task} rfl rfl]"] ++
        (if t.kind == .future then #[s!"    rw [worker_{declOf t.f}]", s!"    simp only [{ns}.dispatch, {rules}air_sem]",
            s!"    exact futureChild_le fun a => completeTask_le result_{declOf t.f} rfl p a"]
          else #[s!"    refine rel_of_eq ?_", s!"    simp only [{ns}.dispatch, {rules}Cert.discard_map, air_sem]"]) ++
        #["  · rw [runTask_none (definedTask_not h)]", "    exact liftMem_stuck_le _", ""]
      continue
    if t.kind == .future then
      out := out ++ #[
        s!"/-- A task of `Io.async` that runs `{t.f.name}`: the generated dispatcher runs the same definition and writes the",
        "same result, which is stuck in the semantics if it is no value of the type. -/",
        s!"theorem dispatch_{d}{t.binders} :",
        s!"    Lean.Order.PartialOrder.rel ({child s!"({t.term t.vars} : {T})"}) ({ns}.dispatch {t.term t.vars}) := by",
        s!"{enter}  show Lean.Order.PartialOrder.rel (genC {str t.f.name} {t.args} >>= fun r =>",
        s!"    Zig.ConcM.liftMem (completeTask p (SpawnTargets.worker {T} {str t.f.name}) r)) _",
        s!"  rw [worker_{declOf t.f}]",
        s!"  simp only [{ns}.dispatch, air_sem]",
        s!"  exact futureChild_le fun a => completeTask_le result_{declOf t.f} rfl p a", ""]
      continue
    let run := s!"discard (genC {str t.f.name} {t.args})"
    let run := if t.kind == .group then s!"Zig.ConcM.groupTask g ({run})" else run
    out := out ++ #[
      s!"/-- A {if t.kind == .group then "task" else "thread"} spawned for `{t.f.name}` runs it on the captured arguments: the generated dispatcher runs",
      "the same definition. -/",
      s!"theorem dispatch_{d}{t.binders} :",
      s!"    {child s!"({t.term t.vars} : {T})"} = {ns}.dispatch {t.term t.vars} := by",
      if tls then s!"  rw [tls_init]\n  show Zig.ConcM.tlsThread {ns}.tlsInit ({run} : Zig.ConcM {T} Unit) = _"
        else s!"  show ({run} : Zig.ConcM {T} Unit) = _",
      s!"  simp only [{ns}.dispatch, Cert.discard_map, air_sem]", ""]
  let arms := covered.map (fun t =>
      s!"  | {t.term t.vars} => exact {if t.kind == .future || t.hasUnion then "" else "rel_of_eq "}({" ".intercalate
        (s!"dispatch_{t.stem declOf}" :: t.kind.var?.toList ++
          (t.vars.zip t.fields).toList.filterMap fun (v, sc) => if sc.ignoresValue then none else some v)})") ++
    others.map fun c => s!"  | .{c} .. => exact " ++
      if tls then "(by rw [tls_init]; exact threadStorage_mono _ (liftMem_stuck_le _))" else "liftMem_stuck_le _"
  out := out ++ #[s!"theorem dispatch_le (t : {T}) : Lean.Order.PartialOrder.rel ({child "t"}) ({ns}.dispatch t) := by"] ++
    (if arms.isEmpty then #["  cases t"] else #["  match t with"] ++ arms) ++ #[""] ++
    (if tls then #[] else #["/-- No global is `threadlocal`: a child starts with its function. -/",
      "theorem tls_none : tlsOf program = [] := rfl", ""]) ++ #[
    "/-- Whole runs, children included: each run of the AIR semantics of the certified functions that has a",
    "result, with every child run by the semantics too, has that result in the generated program. -/",
    "theorem whole_sound (env : Zig.Env) (fuel : Nat) (o : Nat → Nat) (m₀ : Zig.Mem) (name : String)",
    "    (args : List Value) {r : Except Zig.Error (Value × Zig.Mem)}",
    "    (h : (Zig.Sched.run env (Sem.dispatch program table concTable) fuel o",
    s!"      (runConc {T} program table concTable name args) m₀).run = some r) :",
    s!"    (Zig.Sched.run env {ns}.dispatch fuel o (genC name args) m₀).run = some r :=",
    s!"  program_le runConc_le_gen {if tls then "dispatch_le" else "(fun t => by rw [tls_none]; exact dispatch_le t)"} env fuel o m₀ name args h", ""]
  return out

/-- The registry models that `gen` names. -/
private def calledModels (program : Program) (frag conc : Array Func) (models : Array CertModel) : Array CertModel :=
  models.filter fun m => frag.any (calleesIn program · |>.contains m.func.name) || conc.any (usesIn program · |>.contains m.func.name)

/-- The certificates of the concurrent functions `conc` (`Air2Lean/SemConc.lean`): for every depth,
start memory and answer of the scheduler, the tree of sync ops of the AIR run is the generated
definition's, its results encoded. `frag`: the certified functions of `table`, which a concurrent
function calls with no stop. `models`: the registry models, before which it stops (`registry`: the program
has some, called or not). `unread`: the theorems of `unreadCert` about `conc`. `errLaws`: `errPlan`. -/
def concCert (program : Program) (c : StructCtx) (conc frag : Array Func) (models : Array CertModel) (registry : Bool)
    (spawn : CertSpawn) (shapes : Array (String × CertShape)) (ns : String)
    (genName airName declOf : Func → String) (lemmasOf : Func → List String)
    (steps : ResultSteps) (errLaws : Array Func) (unread : Array String) : Except String (Array String) := do
  if conc.isEmpty then return #[]
  let callsIn := calleesIn program
  let names := conc.map (·.name)
  let T := s!"{ns}.Tgt"
  let O := s!"Oracle (Zig.ConcM {T})"
  let encMap (s : Sig) := s!"(fun {s.ret.binder} => {s.ret.enc "v"})"
  -- The open types that a certified function calls; `fragment` admits only those with a `certOpen`.
  let opens := ((openTypes program).filter fun tn => conc.any (callsIn · |>.contains tn)).filterMap fun tn =>
    (certOpen program tn).toOption
  let answered (callees : Array String) : Bool :=
    callees.any fun n => names.contains n || opens.any (·.func.name == n) || frag.any (·.name == n) || models.any (·.func.name == n)
  let (covered, others) := certTargets spawn (conc ++ frag)
  -- A program with open interfaces: the generated concurrent definitions take the environment (`Emit.emitExt`),
  -- and every theorem of this section is for each one.
  let open_ := !(openTypes program).isEmpty
  -- So do those of a program with a clock, the OS environment (`Emit`'s `[Zig.Os.HasEnv]`).
  let osEnv := !(envFunctions program.funcs).isEmpty
  -- The results of a task, as the caller of `Io.async` runs it (`returns_async`).
  let taskRule (g : Func) : String :=
    let (rule, test) := (ResultLaw.errs.rule (declOf g), s!"(P := fun r => {errTest g g.ret} r = true)")
    if names.contains g.name then rule
    else if (genMemFuncs program).contains g.name then s!"returns_memC {test} fun _ _ h => {rule} h"
    else s!"returns_pureC {test} fun _ h => {rule} h"
  let vars := (if open_ then #[s!"variable [{ns}.Ext]"] else #[]) ++ (if osEnv then #["variable [Zig.Os.HasEnv]"] else #[])
  let mut out := (if vars.isEmpty then #[] else #["section"] ++ vars ++ #[""]) ++ unread ++ targetsCert c spawn T covered others airName declOf osEnv ++
    environmentCert program c opens T ns
  if frag.isEmpty then
    out := out ++ #["/-- No certified function without a sync op. -/", "def table : Table := []",
      s!"def gen : Oracle := {if registry then "models" else "fun _ _ => StateT.lift stuck"}",
      "theorem run_le_gen : Lean.Order.PartialOrder.rel (runOn program table) gen :=",
      "  run_le_of_table trivial" ++ (if registry then " (.of_ext fun _ _ _ => rfl)" else ""), ""]
  out := out ++ #["/-- The certified concurrent functions, by fully qualified name. -/",
    "def concTable : Table := [\n" ++
      ",\n".intercalate (conc.toList.map fun f => s!"  {str f.name}") ++ "]\n"]
  -- The callees by name: `simp` then needs no proof that a name is none of `concTable`.
  let shared := frag.filter fun f => conc.any (usesIn program · |>.contains f.name) || covered.any (·.f.name == f.name)
  let called := models.filter fun m => conc.any (usesIn program · |>.contains m.func.name)
  out := out ++ answersCert "genC" O s!"Zig.ConcM {T}" ("The generated definitions as a call oracle of the concurrent functions; " ++
      "a function without a\nsync op runs with no stop.")
    ("fun name args => " ++ (if registry || open_ then "if program.isModel name then Zig.ConcM.shared (gen name args) else " else "") ++
      (if open_ then s!"if program.isOpen name then openCall {T} program name args else " else "") ++
      "Zig.ConcM.liftMem (gen name args)")
    (conc.map (fun f =>
        let s := sig f
        (f.name, s!"{encMap s} <$> {genName f} {" ".intercalate (s.ps.map fun (i, sc) => sc.dec i).toList}")) ++
      shared.map (fun f => (f.name, s!"Zig.ConcM.liftMem (gen {str f.name} args)")) ++
      called.map (fun m => (m.func.name, s!"Zig.ConcM.shared (models {str m.func.name} args)")) ++
      opens.map fun o => (o.func.name, o.openDecoded ns))
  out := out ++ cellFreeCert conc "gen" ++ cellFreeCert conc "genC"
  for g in errLaws do
    if names.contains g.name then
      out := out ++ resultCert .errs g (genName g) (airName g) (declOf g) true (some T) (steps.all g)
  let ordered := definedOrder (conc ++ frag) conc
  for g in ordered ++ conc.filter fun f => !ordered.any (·.name == f.name) do
    if names.contains g.name then out := out ++ (← steps.facts g (some T))
  let mut fixes : Array String := #[]
  for f in conc do
    let d := declOf f
    let s := sig f
    let callees := callsIn f
    -- The answers of an arbitrary oracle can name a cell (`startSelectors`).
    let calls := answered callees || !(startCells f).isEmpty && asksOracle f
    let oracle := if calls then "genC" else "call"
    -- The AIR stays opaque: a step rewrites its fields and the facts of `concFacts` only.
    let (factNames, facts) := concFacts c f (airName f)
    let (futureNames, awaits) := futureFacts c f (airName f)
    let (factNames, facts) := (factNames ++ futureNames, facts ++ awaits)
    let factNames := factNames ++
      if (spawnsIn f).isEmpty then [] else
      ["spawn_policy", "Option.toList_none", "Value.items?_ofList"] ++
        (covered.toList.filter fun t => (tasksIn f).any fun (w, fn) => w == t.f.name && t.kind == .of fn).flatMap fun t =>
          match t.kind with
          | .thread => [s!"target_{t.stem declOf}"]
          | .group => [s!"target_{t.stem declOf}", s!"eager_{t.stem declOf}"]
          -- The full name: a function of the program can be called `captured`.
          | .future => [s!"async_{declOf t.f}", "_root_.Air2Lean.Sem.captured"]
    let rhs := s!"{encMap s} <$> {genName f} {s.genArgs}"
    let stmt := stepBudget f ++ #[
      s!"/-- `{f.name}`: the tree of the AIR semantics{if calls then ", with the generated program answering its calls," else " (under any call oracle)"} equals the generated definition's. -/",
      s!"theorem {d}_step {if calls then "" else s!"(call : {O}) "}{s.binders} :",
      s!"    execFunc program {oracle} {airName f} [{s.encArgs}] =", s!"      {rhs} := by",
      s!"  conv => rhs; rw [{unfoldName f (genName f)}]"] ++
      errNormal f
    let (loops, proof) ← if hasLoop f then
        loopCert f ((shapes.find? (·.1 == f.name)).map (·.2) |>.getD default) ns (genName f) (airName f) d calls
          (factNames ++ lemmasOf f) { mem := true, conc := some T, results := steps.all f }
      else do
        pure ((← fieldFacts f (airName f)).push "", flatStep f (", ".intercalate (fieldLemmas f (airName f) ++ switchRules f ++ ["air_sem", s!"policy_{d}",
          s!"entry_{d}", s!"frame_{d}"] ++ factNames ++ lemmasOf f ++ s.hypRules)) explicitProofs (airName f) (conc := true) (calls := steps.all f)
          (tasks := (errLaws.filter fun g => (c.errs f).contains (.task g.name)).toList.map taskRule))
    out := out ++ facts ++ loops ++ stmt ++ proof ++ #["",
      s!"theorem {d}_fix (args : List Value)",
      s!"    (h : argsOk {airName f} {airName f}.params.toList args = true) :",
      s!"    execFunc program genC {airName f} args = genC {str f.name} args := by"] ++
      invertArgs f (airName f) "  " ++ generalizeArgs f "  " false ++ #[
      s!"  rw [{d}_step {if calls then "" else "genC "}{stepArgs f}]",
      s!"  simp only [{", ".intercalate (s.hypRules ++ ["air_sem"])}]", ""]
    fixes := fixes.push s!"(by intro f args hp ha; rw [lookup_{d}] at hp; cases hp; exact {d}_fix args ha)"
  let inGen := calledModels program frag conc models
  let armProofs : Array String :=
    (conc.mapIdx fun i _ => s!"fun h => absurd (List.mem_of_getElem? (i := {i}) rfl) h") ++
    shared.map (s!"fun _ _ => others_of_lookup lookup_{declOf ·}") ++
    called.map (fun m => s!"fun _ args => .inl <| others_of_isModel air2lean_model_{m.index}_isModel " ++
      match inGen.findIdx? (·.index == m.index) with
      | some i => if frag.isEmpty then "rfl" else s!"(gen_at_{frag.size + i} args).symm"
      | none => "rfl") ++
    opens.map (fun o => s!"fun _ args => .inr ⟨{openStem o.index}_isOpen, {openStem o.index}_le args⟩") ++ #["trivial"]
  out := out ++ #[
    "/-- The generated program satisfies every certified concurrent function's AIR equation. -/",
    "theorem genC_fixpoint : FixpointC program genC concTable :=",
    s!"  ⟨{", ".intercalate (fixes.toList ++ ["trivial"])}⟩", "",
    PolicyCert.depth program.funcs.size ++ "/-- Every tree of the AIR semantics of the certified names is below the generated program's: each",
    "result, panic and stop at a sync op that it has is the generated definition's. -/",
    s!"theorem runConc_le_gen : Lean.Order.PartialOrder.rel (runConc {T} program table concTable) genC :=",
    "  runConc_le_of_table run_le_gen genC_fixpoint (.of_answers (arms := genCArms)",
    s!"    ⟨{", ".intercalate (conc.toList.map (s!"⟨_, lookup_{declOf ·}⟩") ++ ["trivial"])}⟩",
    -- A proof for each item of `genCArms`, in their order.
    s!"    ⟨{",\n      ".intercalate armProofs.toList}⟩",
    s!"    fun _ _ => {if open_ then "rfl" else if registry then "others_of_empty (by decide +kernel)" else "others_of_plain rfl (by decide +kernel)"})", ""]
  out := out ++ dispatchCert T ns covered others declOf (program.funcs.any (·.globals.any (·.threadlocal)))
  for f in conc do
    let d := declOf f
    let s := sig f
    let calls := answered (callsIn f)
    let run := s!"runConc {T} program table concTable {str f.name} [{s.encArgs}]"
    let rhsAt (args : String) := s!"{encMap s} <$> {genName f} {args}"
    let rhs := rhsAt s.genArgs
    out := out ++ if calls then #[
        s!"/-- `{f.name}`: every behaviour of its AIR run is the generated definition's. -/",
        s!"theorem {d}_sound {" ".intercalate (s.ps.toList.map fun (i, sc) => s!"(p{i} : {sc.lean})")}{s.unionBinders} :",
        s!"    Lean.Order.PartialOrder.rel ({run})", s!"      ({rhs}) := by",
        s!"  have h := runConc_le_gen {str f.name} [{s.encArgs}]",
        s!"  simp only [{", ".intercalate (s.unionNames.map ("↓" ++ ·) ++ ["air_sem"])}] at h", "  exact h", ""]
      else #[
        s!"/-- `{f.name}` makes no certified call: its AIR semantics equals the generated definition. -/",
        s!"theorem {d}_run {s.binders} :", s!"    {run} =", s!"      {rhs} := by",
        s!"  rw [runConc_of_lookup (by decide) lookup_{d}]", s!"  exact {d}_step _ {s.argNames}{s.hypArgs}", ""]
    out := out ++ if calls then
        everyValue f d s!"{d}_sound" s.binders (s!"Lean.Order.PartialOrder.rel ({run}) ({rhsAt ·})")
          s!"{s.argNames}{String.join (s.unionNames.map (" " ++ ·))}"
      else everyValue f d s!"{d}_run" s.binders (s!"{run} = {rhsAt ·}") s!"{s.argNames}{s.hypArgs}"
  return if vars.isEmpty then out else out ++ #["end", ""]

def tickValue (p : TickPolicy) : String := s!"⟨{bool p.loop}, {bool p.entry}, {bool p.frame}⟩"

/-- The certificate file for the complete original `program` and the actual emitted
declaration plan. Native effects/costs remain derived from `program`; declaration names,
capture shapes and executable proof cliques come from the same emitter's `parts`.
`genModule` defines these declarations in namespace `ns`. `canonFired` names each function's
fired Canon rewrites on their two report lines (`CanonCertificate.reportLines`: those without a
binding, and those bound only up to `≼`); the report lists them as trusted-Canon and
ub-refined-Canon, and a function without an entry fails the certificate closed. -/
def emit (program : Program) (ns : String) (parts : EmitParts)
    (genModule : String) (metadata : Lean.Json)
    (canonFired : Array (String × Array String × Array String)) : Except String String := do
  let compiled ← (compiledGroups metadata).mapError ("compiler fixpoint metadata: " ++ ·)
  unless compiled.size == parts.declGroups.countP (·.recursive) do
    throw "compiler fixpoint metadata has missing or unexpected executable cliques"
  for group in parts.declGroups do
    if group.recursive then discard <| compiledGroupFor compiled ns group
  let canonical := withBlocks program parts.globalIds
  let (program, shapes) := carriedInput canonical parts.shapes
  let funcs := program.funcs
  let concFuncs := program.concFuncs
  let memFuncs := genMemFuncs program ++ concFuncs
  let declNames := parts.declNames
  let structs := StructCtx.of ns parts.structNames shapes
  let (frag, out) := fragment program structs parts.spawn parts.device shapes canonFired
  let (errLaws, errFacts) ← errPlan frag (isView · memFuncs)
  let leanDecl (n : String) : String := (declNames.find? (·.1 == n)).map (·.2) |>.getD n
  -- The stem of every certificate name derived from a function (`air_<d>`, `<d>_step`, …): the
  -- generated name without `«»` quoting, other characters as `_`, so a suffix keeps it valid.
  let declOf (n : String) : String :=
    String.ofList ((plainName (leanDecl n)).toList.map fun c => if c.isAlphanum then c else '_')
  let callsIn := calleesIn program
  let usesIn := usesIn program
  -- The registry models that the certified functions call; `fragment` admits only those with a `certModel`.
  let models := ((frag.flatMap callsIn).toList.eraseDups.toArray.filter program.isModel).filterMap fun n =>
    (certModel program n).toOption
  let model? (f : Func) := models.find? (·.func.name == f.name)
  let registry := !program.models.isEmpty
  let names := frag.map (·.name) ++ models.map (·.func.name)
  let reaching := viewCallers callsIn frag memFuncs
  let calling (f : Func) := (callsIn f).any names.contains
  let stem (f : Func) : String := match model? f with
    | some m => s!"air2lean_model_{m.index}"
    | none => declOf f.name
  let airName (f : Func) := s!"air_{stem f}"
  let genName (f : Func) := s!"{ns}.{if (model? f).isSome then stem f else leanDecl f.name}"
  let isMem (f : Func) := memFuncs.contains f.name || (model? f).isSome
  -- The functions of `callersCert`: `callGen` answers a call with arguments of the parameters' types
  -- only, which the Lean type of a declared error set does not say. A function in `Zig.MemM` with such
  -- a call stays in `table`, and so do all its callees (`table` is closed under calls). So do the callees
  -- of a concurrent function, whose oracle answers them by `gen` (`concCert`).
  let calleesOf (f : Func) := frag.filter fun g => (usesIn f).contains g.name
  let isCaller (f : Func) := reaching.contains f.name || (isMem f && calling f)
  let mut kept := frag.filter fun f => concFuncs.contains f.name ||
    isMem f && calling f && !reaching.contains f.name &&
      (#[f] ++ calleesOf f).any fun g => (restricted? g).isSome
  for _ in frag do
    kept := frag.filter fun g => kept.any fun f => f.name == g.name || (usesIn f).contains g.name
  let callers := frag.filter fun f => isCaller f && !kept.any (·.name == f.name)
  -- The signatures of the open types that they call: a constant argument's type is at none of their instructions.
  let opened := ((openTypes program).filter fun tn => frag.any (callsIn · |>.contains tn)).filterMap fun tn =>
    (certOpen program tn).toOption.map (·.func)
  let valued := frag ++ opened
  let enums := enumsOf valued
  let errorNames := frag.any (allInsts ·.body |>.any (·.op.isErrorName))
  -- `head`: the function term (default: the generated definition).
  let genRes (f : Func) (args : String) (head := genName f) : String := genResult f args head (isMem f)
  -- A type table is past the default depth at about 250 types (a function with a `std.Io`).
  let types := funcs.foldl (fun n f => max n f.types.size) 0
  let entries := max (nameLevels (funcs.map (·.name))) <| max (if types ≤ 200 then 0 else types) <| max ((errorTableOf funcs).elim 0 (·.size)) <| match funcs[0]? with
    | some f => max f.nameBlocks.errors.size ((tagNameEnums funcs).foldl (fun n (_, fields, _) => max n fields.size) 0)
    | none => 0
  let mut lines : Array String := #[
    "-- air2lean AIR semantics certificate (docs/air-semantics.md). Generated; do not edit.",
    (if !callers.isEmpty then "import Air2Lean.SemCallers"
      else if frag.any (isView · memFuncs) then "import Air2Lean.SemView" else "import Air2Lean.Sem") ++
      "\nimport Air2Lean.SemRun\nimport Air2Lean.PolicyTable\nimport Air2Lean.CertCallees\nimport Air2Lean.CertAnswers" ++
      (if frag.any (fun f => !(startCells f).isEmpty) then "\nimport Air2Lean.SemDispatch\nimport Air2Lean.SemSelector" else "") ++
      (if frag.any fun f => callsIndirect f || castsFnPtr f then "\nimport Air2Lean.CertIndirect" else "") ++
      (if frag.any fun f => concFuncs.contains f.name && !f.openFnTys.isEmpty then "\nimport Air2Lean.CertOpen" else "") ++
      (if frag.any (!·.abiCalls.isEmpty) then "\nimport Air2Lean.CertAbi" else "") ++
      (if frag.any AsmCert.hasBlocks then "\nimport Air2Lean.CertAsm" else "") ++
      (if frag.any (concFuncs.contains ·.name) then "\nimport Air2Lean.SemSched" else "") ++
      (if frag.any (fun f => concFuncs.contains f.name && hasPackedAtomic f) then "\nimport Air2Lean.SemPackedAtomic" else "") ++
      (if frag.any hasPlaces then "\nimport Air2Lean.CertPlace" else "") ++
      (if frag.any (fun f => !(osCalls f).isEmpty) then "\nimport Air2Lean.CertOs" else "") ++
      (if registry then "\nimport Air2Lean.SemModels" else "") ++
      (if !callers.isEmpty && frag.any fun f => isView f memFuncs && readsNeedErrs parts.structNames f then
        "\nimport Air2Lean.SemReadErrs" else "") ++
      (if frag.any checksShift then "\nimport Air2Lean.SemShift" else "") ++
      (if models.any (!calledDirectly program ·.func.name) then "\nimport Air2Lean.CertTaken" else "") ++
      (if (certTargets parts.spawn frag).1.any (·.wrapped.any id) then "\nimport Air2Lean.CertSpawn" else "") ++
      (if frag.any hasFuture || !parts.spawn.futures.isEmpty then "\nimport Air2Lean.CertFuture" else "") ++
      (if valued.any fun f => !(packedTys f).isEmpty then "\nimport Air2Lean.CertPacked" else "") ++
      (if frag.any fun f => !(packedCasts f).isEmpty then "\nimport Air2Lean.CertPackedCast" else "") ++
      (if frag.any fun f => (packedCasts f).any fun (s, t) => lanedTy f s || lanedTy f t then "\nimport Air2Lean.CertLogicalCast" else "") ++
      (if frag.any fun f => !(reprCasts f).isEmpty then "\nimport Air2Lean.CertReprCast" else "") ++
      (if frag.any fun f => !(coercions f).isEmpty then "\nimport Air2Lean.CertCoerce" else "") ++
      (if frag.any fun f => !(packedEqTys f).isEmpty then "\nimport Air2Lean.CertPackedEq" else "") ++
      (if frag.any fun f => !(optEqTys f).isEmpty then "\nimport Air2Lean.CertOptEq" else "") ++
      (if enums.isEmpty && !errorNames then "" else "\nimport Air2Lean.SemNames") ++
      (if valued.any fun f => hasAggregates f || f.params.any (byValue f) then "\nimport Air2Lean.SemStruct" else "") ++
      (if valued.any hasTuples then "\nimport Air2Lean.SemTuple" else "") ++
      (if valued.any fun f => (structTys f).any (isUnion f) then "\nimport Air2Lean.SemUndo\nimport Air2Lean.SemDefined" else "") ++
      (if frag.any fun f => selfUnion frag f || (shapes.find? (·.1 == f.name)).any (assumesInLoop f ·.2) then "\nimport Air2Lean.SemHeld" else "") ++
      (if valued.any (fun f => hasArrays f || checksBounds f || !(loadedUnions f).isEmpty) then "\nimport Air2Lean.SemArray" else "") ++
      (if frag.any (Sem.ptrWidth? · != some .w64) then "\nimport Air2Lean.SemWidth" else "") ++
      (if valued.any fun f => narrowPtr f && hasAggregates f then "\nimport Air2Lean.SemSlice32" else "") ++
      (if frag.any hasStored then "\nimport Air2Lean.SemStored" else "") ++
      (if frag.any fun f => (allInsts f.body).any (storesConst f) then "\nimport Air2Lean.CertConstStore" else "") ++
      (if frag.any fun f => !(madeConsts f).isEmpty then "\nimport Air2Lean.CertMade" else "") ++
      (if frag.any fun f => !(unreadParams f).isEmpty then "\nimport Air2Lean.CertUnread" else "") ++
      (if frag.any hasStoredTuples then "\nimport Air2Lean.SemTupleStored" else "") ++
      (if frag.any fun f => (writtenTys f ++ f.params).any (hasDeclaredErr f) then "\nimport Air2Lean.SemErrStore" else "") ++
      (if errFacts.any (!·.2.isEmpty) then "\nimport Air2Lean.SemErrLoad\nimport Air2Lean.SemDefined"
        else if valued.any fun f => !(loadedUnions f).isEmpty || (reprCasts f).any (hasUnion f ·.2) then "\nimport Air2Lean.SemErrLoad" else "") ++
      (if frag.any hasCarried then "\nimport Air2Lean.SemCarried\nimport Air2Lean.SemDiscard" else "") ++
      (if frag.any (fun f => !(laneCasts f).isEmpty) then "\nimport Air2Lean.SemLaneCast" else "") ++
      (if frag.any (fun f => !(payloadPtrs f).isEmpty || !(pointerFacts f).isEmpty) then "\nimport Air2Lean.SemPayloadPtr" else "") ++
      (if valued.any (fun f => !(floatFmts f).isEmpty) then "\nimport Air2Lean.SemFloat" else "") ++
      (if valued.any (fun f => (vecTys f ++ factTys f ++ structTys f).any (hasKind f (· matches .vector ..))) then "\nimport Air2Lean.SemVec" else "") ++
      (if valued.any hasHandles then "\nimport Air2Lean.SemHandle" else "") ++
      (if frag.any fun f => !(errEqTys f).isEmpty then "\nimport Air2Lean.SemCompare" else "") ++
      (if valued.any hasVecLanes then "\nimport Air2Lean.SemVecLane" else ""),
    s!"import {genModule}", "",
    -- One simp set serves every function: an argument a function does not need is expected.
    "set_option linter.unusedSimpArgs false", ""] ++
    -- The proofs recurse over the error table, the names and the types, one level per entry (`Emit.vectorLit`),
    -- and over the characters of a name.
    (if entries ≤ 64 then #[] else #[s!"set_option maxRecDepth {512 + 8 * entries}", ""]) ++ #[
    -- The proofs reduce the quoted functions and never run them. Lean's compiler recurses once per constructor
    -- application of a term, so the quotation of a long function is past its depth.
    "noncomputable section", "", s!"namespace {ns}.AirCert", "", "open Air2Lean Air2Lean.Sem"] ++ (profileOpens funcs).toArray ++ #["",
    "/-! Certified: " ++ (if frag.isEmpty then "(none)" else ", ".intercalate (frag.toList.map (s!"`{·.name}`"))),
    "", "Outside the certificate fragment:", ""]
  for (n, r) in out do lines := lines.push s!"* `{n}`: {r}"
  if out.isEmpty then lines := lines.push "(none)"
  if frag.any (concFuncs.contains ·.name) then
    lines := lines ++ #["",
      s!"Spawn policy: `{spawnPolicyT parts.spawn}` (`--spawn-policy`). The certificates of the concurrent",
      "functions are over it, as the generated spawns are."]
  -- `Sem.carryProgram` leaves every other function as it is.
  let carried := frag.filter fun f => (canonical.funcs.find? (·.name == f.name)).any (·.types.size != f.types.size)
  unless carried.isEmpty do
    lines := lines ++ #["", "Values with undefined parts, carried as bytes: the certificates of these functions are over the",
      "AIR that `Sem.carryProgram` writes for them, so this pass is trusted (docs/air-semantics.md",
      "§Values with undefined parts):", ""] ++ carried.map (s!"* `{·.name}`")
  -- `Sem.undefPtrProgram` leaves every other function as it is.
  let words := (frag.map (·.name)).filter (wordReaders canonical).contains
  unless words.isEmpty do
    lines := lines ++ #["", "`undefined` pointers in operands: the certificates of these functions are over the AIR with an",
      "instruction that reads a word for each, which `Sem.undefPtrProgram` writes, so this pass is trusted",
      "(docs/air-semantics.md §Values with undefined parts):", ""] ++ words.map (s!"* `{·}`")
  lines := lines ++ #["", "The Canon rewrites that fired on each function (`Raw.canonicalizeTraced`); a certificate",
    "is over the canonical AIR, so they are trusted (docs/air-semantics.md §Canonicalization), but not",
    "by a theorem about an exported function (`_raw`).",
    "A rewrite is not listed where its actual input and output are natively bound (TRU-02) to a",
    "generic theorem (`CanonCertificate.bound`, whose theorems docs/air-semantics.md",
    "§Canonicalization lists); that binding is per function, and the program-level renaming",
    "stays trusted:", ""]
  let firedOf : Std.HashMap String (Array String × Array String) := .ofList canonFired.toList
  let mut ubRefined := #[]
  for f in funcs do
    let some (fired, ub) := firedOf[f.name]? | throw s!"no Canon trace for {f.name}"
    lines := lines.push s!"* `{f.name}` trusted-Canon: {if fired.isEmpty then "none" else ", ".intercalate fired.toList}"
    unless ub.isEmpty do
      ubRefined := ubRefined.push s!"* `{f.name}` ub-refined-Canon: {", ".intercalate ub.toList}"
  -- Only a report with a rewrite bound up to `≼` has these lines.
  unless ubRefined.isEmpty do
    lines := lines ++ #["", "The rewrites below are bound only up to `≼` (`CanonCertificate.boundRel`). A run that",
      "is neither stuck nor illegal before the rewrite has the same outcome after it. A claim",
      "of no illegal behaviour must still treat these rewrites as trusted.", ""] ++
      ubRefined
  lines := lines ++ #["-/", ""]
  if frag.isEmpty then
    lines := lines.push s!"end {ns}.AirCert"
    return "\n".intercalate lines.toList ++ "\n"
  -- Reify the complete original input, including unsupported functions. Its graph and
  -- effects are never recomputed from the smaller certificate fragment.
  let quoted ← (Reify.quote funcs).mapError ("source-program quotation: " ++ ·)
  for (name, type, term) in quoted.defs do
    lines := lines.push s!"{deepOption term}noncomputable def {name} : {type} :=\n{term}\n"
  -- The proof about a function that is not `folded` has its AIR open.
  unless quoted.defs.isEmpty || frag.all folded do
    lines := lines.push s!"attribute [local air_sem] {" ".intercalate quoted.names.toList}\n"
  for source in quoted.funcs, index in [:funcs.size] do
    lines := lines.push s!"{deepOption source}noncomputable def source_{index} : _root_.Air2Lean.Func :=\n{source}\n"
  let bindings ← Reify.models program.models
  let sources := (Array.range funcs.size).map fun index => s!"source_{index}"
  let blocks := frag.filter AsmCert.hasBlocks
  unless blocks.isEmpty do lines := lines ++ AsmCert.table printDialect ns blocks
  -- `asm` is before `models`, whose term has several lines: a later field must not start left of the first one.
  let asm := if blocks.isEmpty then "" else ", asm := .table asmRows"
  lines := lines.push s!"/-- The complete original translation input, before certificate selection. -/\ndef program : _root_.Air2Lean.Program := \{ funcs := {arr id sources}{asm}, models := {bindings} }\n"
  unless blocks.isEmpty do lines := lines ++ AsmCert.rowFacts printDialect ns blocks
  if registry then lines := lines ++ (← modelsCert structs program models genName airName stem)
  else lines := lines.push "/-- The program has no registry model (`Sem.Models`). -/\ninstance : Models program := .empty rfl\n"
  -- The congruence of the program (`Air2Lean/SemCallers.lean`) is for the callers of `callersCert` alone. In a program
  -- whose functions call a model, `fragment` leaves out those that need it.
  if !callers.isEmpty && models.isEmpty then
    lines := lines.push s!"instance : ModelsCongr program := {if registry then ".of_stuck fun _ _ => rfl" else ".of_empty rfl"}\n"
  lines := lines ++ (PolicyCert.write "policies" "program" "source" program).1
  let table := program.tickPolicies
  let mut sourceLemmas : Array (String × String) := #[]
  for f in frag do
    let some index := funcs.findIdx? (·.name == f.name)
      | throw s!"certificate function {f.name} is absent from its original program"
    sourceLemmas := sourceLemmas.push (f.name, s!"source_{index}")
    let d := declOf f.name
    let policy := table[index]!.2
    lines := lines ++ #[
      s!"/-- The decoded canonical AIR of `{f.name}` in the original program. -/",
      s!"def {airName f} : _root_.Air2Lean.Func := source_{index}\n",
      s!"theorem lookup_{d} : program.lookup {str f.name} = some {airName f} :=",
      s!"  _root_.Air2Lean.Eval.lookup_of_place policies_names {index} rfl rfl",
      s!"theorem tick_{d} : program.tickPolicy {str f.name} = {tickValue policy} :=",
      s!"  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies {index} rfl",
      s!"theorem policy_{d} : program.ticked {str f.name} = {bool policy.loop} := congrArg _root_.Air2Lean.TickPolicy.loop tick_{d}",
      s!"theorem entry_{d} : program.entryTicked {str f.name} = {bool policy.entry} := congrArg _root_.Air2Lean.TickPolicy.entry tick_{d}",
      s!"theorem frame_{d} : program.framed {str f.name} = {bool policy.frame} := congrArg _root_.Air2Lean.TickPolicy.frame tick_{d}\n"]
  for (n, f, t) in enums do
    let passed := valued.any fun g => g.params.any (hasKind g fun | .enum m .. => m == n | _ => false)
    lines := lines ++ (← enumDecls f t ns parts.structNames passed)
  lines := lines ++ tableFacts program frag
  let structs := { structs with errFacts }
  let mut declared : Array String := #[]
  let mut instances : Array String := #[]
  -- The dictionaries of the values in memory (a viewed slice's items) that the generated module has not. Before all
  -- declarations of `unionDecls`, whose theorem `<U>.tag` would hide the generated `<U>.tag`.
  for f in valued do
    for n in (storedTys f).flatMap (namedIn f) do
      if let some text := parts.dictionary n then
        unless instances.contains n do
          instances := instances.push n
          lines := lines ++ #[text, ""]
  for f in frag do
    for t in structTys f do
      let some (n, decls) := (match f.types[t]? with
        | some (.struct n ..) => some (n, structDecls)
        | some (.union n ..) => some (n, unionDecls)
        | _ => none : Option (String × (StructCtx → Func → TyId → Except String (Array String)))) | continue
      unless declared.contains n do
        declared := declared.push n
        lines := lines ++ (← decls structs f t)
    -- Of an open type only its values' types have facts here.
    if opened.any (·.name == f.name) then continue
    lines := lines ++ (← openFacts structs f (airName f))
    lines := lines ++ (← localFacts f (airName f))
    lines := lines ++ indirectFacts program frag f (airName f) ++ abiFacts program f (callsIn f) (airName f) ++
      AsmCert.entryFacts printVal f (airName f)
  let callStep (f g : Func) : Option DefinedStep :=
    let of (law : ResultLaw) := resultCall law stem isMem (concFuncs.contains ·.name) f g
    let errs := if (structs.errs f).contains (.call g.name) && errLaws.any (·.name == g.name) then some (of .errs) else none
    if hasUnion g g.ret then some { of .defined with also := errs.map (·.rule) } else errs
  -- The items that a function in memory reads for a function without one.
  let itemReads (f : Func) : Array DefinedStep := if !isMem f then #[] else (callsIn f).toList.eraseDups.toArray.flatMap fun n =>
    ((frag.find? (·.name == n)).map fun g => ((itemViews g (isMem g || concFuncs.contains n)).filter (·.unions)).map fun v =>
      ({ run := .mem, wraps := [], rule := s!"readSlice_range {airName g}_range{v.item}" } : DefinedStep)).getD #[]
  let steps : ResultSteps := { call := callStep, all := fun f =>
    let names := unionCalls f ++ (structs.errs f).filterMap fun | .call n => some n | _ => none
    (names.toList.eraseDups.toArray.filterMap fun n => (frag.find? (·.name == n)).bind (callStep f)) ++ itemReads f ++ errSteps f (airName f) (structs.errs f) }
  -- The called functions with a theorem about their results, and what the loops of the others keep.
  let ordered := definedOrder frag frag
  let facts (f : Func) (tgt : Option String) : Except String (Array String) := do
    let mem := isMem f || tgt.isSome
    -- The theorems about errors (`errLaws`) come after these.
    let calls (f : Func) := ((steps.all f).filter (!·.errs)).map ({ · with also := none })
    let sh := ((shapes.find? (·.1 == f.name)).map (·.2)).getD default
    let called := ordered.any (·.name == f.name)
    if called && selfUnion frag f then
      let clique := ordered.filter fun g => unionCallsReach frag g.name (unionCalls f).toList && unionCallsReach frag f.name (unionCalls g).toList
      -- After the callees of each of them.
      if (clique.back?.map (·.name)) != some f.name then return #[]
      return ← cliqueResultCert clique ns stem airName isMem tgt calls parts.declGroups compiled
    let (own, loops) ← match held? f sh ns (stem f) with
      | none => pure ((#[], fun _ _ => #[]) : Array String × (String → String → Array String))
      | some held => do
        let infos ← loopCertData f sh (frameCells f)
        let views ← if isView f memFuncs then viewParams f else pure #[]
        pure (heldCert f held infos (genName f) (airName f) mem tgt views (calls f), heldAlts f (stem f) views held mem tgt.isSome infos)
    pure <| own ++ if called then resultCert .defined f (genName f) (airName f) (stem f) mem tgt (calls f) loops else #[]
  let steps := { steps with facts }
  -- Those with sync ops are in `concCert`.
  for g in ordered ++ frag.filter fun f => !ordered.any (·.name == f.name) do
    unless concFuncs.contains g.name do lines := lines ++ (← steps.facts g none)
  for g in errLaws do
    unless concFuncs.contains g.name do
      lines := lines ++ resultCert .errs g (genName g) (airName g) (stem g) (isMem g) none (steps.all g)
  -- The semantics has the error numbering itself, the generated code its definition.
  if (errorTableOf funcs).isSome then
    lines := lines ++ #[s!"attribute [local air_sem] {ns}.errorTable", ""]
  -- What computes the transcendental calls: the semantics has it from each function's profile.
  if (libmDecl funcs).isSome then
    lines := lines ++ #[s!"attribute [local air_sem] {ns}.libmImpl", ""]
  if errorNames then if let some f := frag[0]? then lines := lines ++ errorNameDecls f ns
  -- Functions with a viewed slice parameter, the callers in memory, and the program of the others.
  let views := frag.filter (isView · memFuncs)
  -- The concurrent functions, certified as trees of sync ops after the others (`concCert`).
  let conc := frag.filter (concFuncs.contains ·.name)
  let unreadOf (own : Array Func) := unreadCert frag own ns (declOf ·.name) parts.declGroups compiled
  lines := lines ++ (← unreadOf (frag.filter (!concFuncs.contains ·.name)))
  let concUnread ← unreadOf conc
  let frag := frag.filter fun f =>
    !isView f memFuncs && !concFuncs.contains f.name && !callers.any (·.name == f.name)
  let callees := ((frag ++ views ++ callers ++ conc).flatMap callsIn).toList.eraseDups
  let mut panicLemmas : Array (String × String) := #[]
  -- The callees that are plain functions: a list for each evaluation, which keeps what it reads until its end.
  let isPlain (n : String) : Bool := (panicCallee? n).isNone && (funcs[0]?.bind (Sem.boundFn? · n)).isNone
  let plains := (callees.filter isPlain).toArray
  let perList := 32
  if let some f := funcs[0]? then
    for i in [:(plains.size + perList - 1) / perList] do
      let names := (plains.extract (i * perList) ((i + 1) * perList)).map str
      lines := lines.push s!"theorem plain_{i} : _root_.Air2Lean.Sem.plain {ioModelT f} [{", ".intercalate names.toList}] = true := by decide +kernel"
  let mut place := 0
  for (n, k) in callees.toArray.zipIdx do
    let some f := funcs[0]? | break
    -- `(rfl)`, as the evaluation in the kernel, keeps the fact out of `dsimp`: a definitional step would leave `simp`
    -- with a proof of `none = none`, which does not discharge the premise of `Sem.callValue_call`.
    if isPlain n then
      let fact := s!"plain_at plain_{place / perList} {place % perList} rfl"
      place := place + 1
      lines := lines ++ #[s!"theorem callee_{k} : panicOf? {str n} = none := ({fact}).1",
        s!"theorem bound_{k} : boundStdFn? {str n} {ioModelT f} = none := ({fact}).2"]
      panicLemmas := panicLemmas ++ #[(n, s!"callee_{k}"), (n, s!"bound_{k}")]
      continue
    let rhs := match panicCallee? n with | some e => s!"some {e}" | none => "none"
    lines := lines.push s!"theorem callee_{k} : panicOf? {str n} = {rhs} := rfl"
    panicLemmas := panicLemmas.push (n, s!"callee_{k}")
    -- A call that is no panic handler: bound to a row of the thread model, or a function's.
    if (panicCallee? n).isNone then
      let row := match Sem.boundFn? f n with
        | some (.thread fn) => s!"some (.thread .{((repr fn).pretty.splitOn ".").getLastD ""})"
        | some (.os fn) => s!"some (.os .{((repr fn).pretty.splitOn ".").getLastD ""})"
        | none => "none"
      -- Is the row active under `--io-model translated`? `rfl` does not evaluate the test on its name.
      let proof := if f.ioModel == .translated && row != "none" then "boundStdFn?_translated rfl (by decide +kernel)" else "(rfl)"
      lines := lines.push s!"theorem bound_{k} : boundStdFn? {str n} {ioModelT f} = {row} := {proof}"
      panicLemmas := panicLemmas.push (n, s!"bound_{k}")
      -- A row of the OS model asks no oracle (`Sem.callsIn`).
      if (osFn? n).isSome then
        lines := lines.push s!"theorem os_{k} : (osFn? {str n}).isSome = true := (rfl)"
        panicLemmas := panicLemmas.push (n, s!"os_{k}")
  lines := lines.push ""
  let unreadRule (f : Func) : Option String := if (unreadParams f).isEmpty then none else some s!"{declOf f.name}_unread"
  let reductionLemmasOf (f : Func) :=
    (names.toList.eraseDups.filter (callsIn f).contains).filterMap (fun n => (funcs.find? (·.name == n)).bind unreadRule) ++
    (sourceLemmas.filter fun (n, _) => n == f.name).toList.map (·.2) ++
      (panicLemmas.filter fun (n, _) => (callsIn f).contains n).toList.map (·.2) ++
      (models.toList.filter fun m => (callsIn f).contains m.func.name).flatMap fun m =>
        ["models", s!"typed_{stem m.func}_ok"]
  -- The views, after the functions that they call, and then the callers in memory.
  let viewSection (theoremOf : Func → String × Bool) : Except String (Array String) := do
    let asked := (callers.toList.flatMap fun f => (callsIn f).toList).filter fun n => views.any (·.name == n)
    let viewed ← if views.isEmpty then pure {} else
      viewsCert structs views frag models registry shapes ns genName airName stem reductionLemmasOf theoremOf asked parts.declGroups compiled steps
    if callers.isEmpty then return viewed.lines
    return viewed.lines ++ (← callersCert structs callers views frag models registry shapes ns genName airName stem
      reductionLemmasOf theoremOf isMem callsIn viewed reaching parts.declGroups compiled steps)
  let concSection ← concCert program structs conc frag models registry parts.spawn shapes ns genName airName (declOf ·.name) reductionLemmasOf steps errLaws concUnread
  if frag.isEmpty then
    lines := lines ++ (← viewSection fun _ => ("", false)) ++ concSection
    lines := lines.push s!"end {ns}.AirCert"
    return "\n".intercalate lines.toList ++ "\n"
  lines := lines.push "/-- The certified functions, by fully qualified name. -/"
  lines := lines.push ("def table : Table := [\n" ++
    ",\n".intercalate (frag.toList.map fun f => s!"  {str f.name}") ++ "]\n")
  let called := calledModels program frag conc models
  lines := lines ++ answersCert "gen" "Oracle" "Zig.MemM" "The generated definitions as a call oracle (arguments decoded by type)."
    (if registry then "models" else "fun _ _ => StateT.lift stuck")
    (frag.map (fun f =>
        let s := sig f
        let app := s!"(fun {s.ret.binder} => {s.ret.enc "v"}) <$> {genName f} {" ".intercalate (s.ps.map fun (i, sc) => sc.dec i).toList}"
        (f.name, if isMem f then app else s!"StateT.lift ({app})")) ++
      called.map fun m => (m.func.name, s!"models {str m.func.name} args"))
  if !conc.any fun f => !(startCells f).isEmpty && asksOracle f then lines := lines ++ cellFreeCert frag "gen"
  let mut fixes : Array String := #[]
  for f in frag do
    let d := declOf f.name
    let s := sig f
    let calls := calling f
    let oracle := if calls then "gen" else "call"
    let callBinder := if calls then "" else "(call : Oracle) "
    let calleeLemmas := reductionLemmasOf f
    let simpSet := ", ".intercalate
      (openAir f (airName f) ++ ["air_sem", s!"policy_{d}", s!"entry_{d}", s!"frame_{d}"] ++
        calleeLemmas ++ s.hypRules)
    let what := if calls then ", with the generated program answering its calls,"
      else " (under any call oracle)"
    let stmt := stepBudget f ++ #[
      s!"/-- `{f.name}`: the AIR semantics of the decoded function{what} equals the generated definition. -/",
      s!"theorem {d}_step {callBinder}{s.binders} (m : Zig.Mem) :",
      s!"    (execFunc program {oracle} {airName f} [{s.encArgs}]).run m =",
      s!"      {genRes f s.genArgs} := by",
      s!"  conv => rhs; rw [{unfoldName f (genName f)}]"] ++
      errNormal f
    let sh := (shapes.find? (·.1 == f.name)).map (·.2) |>.getD default
    if hasLoop f then
      let (loopLines, stepProof) ← loopCert f sh ns (genName f) (airName f) d calls calleeLemmas
        { mem := isMem f, results := steps.all f }
      lines := lines ++ loopLines ++ stmt ++ stepProof ++ #[""]
    else
      lines := lines ++ stmt ++ flatStep f simpSet (air := airName f) (calls := steps.all f) ++ #[""]
    let fix := #[
      s!"theorem {d}_fix (args : List Value)",
      s!"    (h : argsOk {airName f} {airName f}.params.toList args = true) :",
      s!"    execFunc program gen {airName f} args = gen {str f.name} args := by"] ++
      invertArgs f (airName f) "  " ++ generalizeArgs f "  " false
    -- `StateT.ext` states both sides as runs without a unification that may evaluate the decoded arguments.
    let fix := fix ++ #["  refine StateT.ext fun m => ?_",
      s!"  rw [{d}_step {if calls then "" else "gen "}{stepArgs f}]",
      s!"  simp only [{", ".intercalate (s.hypRules ++ ["air_sem"])}]", ""]
    lines := lines ++ fix
    fixes := fixes.push s!"(by intro f args hp ha; rw [lookup_{d}] at hp; cases hp; exact {d}_fix args ha)"
  lines := lines ++ #[
    "/-- The generated program satisfies every certified function's AIR equation. -/",
    "theorem gen_fixpoint : Fixpoint program gen table :=",
    s!"  ⟨{", ".intercalate (fixes.toList ++ ["trivial"])}⟩", "",
    PolicyCert.depth program.funcs.size ++ "/-- The AIR semantics restricted to the certified names, using the complete original",
    "program's lookup and cost policy, is below the",
    "generated program: every terminating AIR behaviour is the generated definition's. -/",
    s!"theorem run_le_gen : Lean.Order.PartialOrder.rel (runOn program table) gen :=",
    "  run_le_of_table gen_fixpoint" ++ if !registry then "" else
      s!" (.of_answers (arms := genArms)\n    ⟨{", ".intercalate (frag.toList.map (s!"not_model lookup_{declOf ·.name}") ++
        called.toList.map (fun _ => "fun _ _ => rfl") ++ ["trivial"])}⟩)", ""]
  -- Exact agreement without calls: one unfolding of `run`.
  for f in frag do
    if calling f then continue
    let d := declOf f.name
    let s := sig f
    lines := lines ++ #[
      s!"/-- `{f.name}` makes no certified call: its AIR semantics equals the generated definition. -/",
      s!"theorem {d}_run {s.binders} (m : Zig.Mem) :",
      s!"    (runOn program table {str f.name} [{s.encArgs}]).run m =",
      s!"      {genRes f s.genArgs} := by",
      s!"  rw [runOn_of_lookup (by decide) lookup_{d}]",
      s!"  exact {d}_step _ {s.argNames}{s.hypArgs} m", "",
      s!"theorem {d}_complete {s.binders} (m : Zig.Mem) :",
      s!"    Lean.Order.PartialOrder.rel ({genRes f s.genArgs})",
      s!"      ((runOn program table {str f.name} [{s.encArgs}]).run m) :=",
      s!"  rel_of_eq ({d}_run {s.argNames}{s.hypArgs} m).symm", ""] ++
      everyValue f d s!"{d}_run" s!"{s.binders} (m : Zig.Mem)"
        (s!"(runOn program table {str f.name} [{s.encArgs}]).run m = {genRes f ·}") s!"{s.argNames}{s.hypArgs} m"
  -- Soundness is independent of the generated induction grouping.
  for f in frag.filter calling do
    let d := declOf f.name
    let s := sig f
    lines := lines ++ #[
      s!"/-- `{f.name}`: every terminating AIR run is the generated definition's. -/",
      -- `run_le_gen` is over all argument values: only a union, which not every value encodes, has a hypothesis.
      s!"theorem {d}_sound {" ".intercalate (s.ps.toList.map fun (i, sc) => s!"(p{i} : {sc.lean})")}{s.unionBinders} (m : Zig.Mem) :",
      s!"    Lean.Order.PartialOrder.rel ((runOn program table {str f.name} [{s.encArgs}]).run m)",
      s!"      ({genRes f s.genArgs}) := by",
      s!"  have h : Lean.Order.PartialOrder.rel ((runOn program table {str f.name} [{s.encArgs}]).run m)",
      s!"      ((gen {str f.name} [{s.encArgs}]).run m) := run_le_gen {str f.name} [{s.encArgs}] m",
      s!"  simp only [{", ".intercalate (s.unionNames.map ("↓" ++ ·) ++ ["air_sem"])}] at h", "  exact h", ""]
  let completion (decl : CompleteDecl) := if decl.loop.isSome then
      s!"completeHelpers.{decl.emitted.name}_complete" else s!"{declOf decl.source.name}_complete"
  let ordinary := ordinaryMember ns
  let proofs : CompleteEnv := {
    ns, gen := genName, air := airName, stem := (declOf ·.name), lemmasOf := reductionLemmasOf, steps
    openRun := fun decl => #[s!"    rw [runOn_of_lookup (by decide) lookup_{declOf decl.source.name}]"]
    constant := constTerm structs }
  let mut complete : Array (CompleteDecl × String × String) := #[]
  let declarations := parts.declGroups.flatMap (·.members)
  -- A completeness proof uses its callees' theorems at arbitrary arguments, so a callee with
  -- hypotheses (`restricted?`) is not in `complete`.
  let assumes (f : Func) := (restricted? f).isSome || (shapes.find? (·.1 == f.name)).any (assumesInLoop f ·.2)
  for f in frag.filter fun f => !calling f && !assumes f do
    let some emitted := declarations.find? (·.id == .function f.name)
      | throw s!"certified function has no actual emitted declaration: {f.name}"
    let decl ← completeDecl frag shapes ns emitted (ordinary emitted)
    complete := complete.push (decl, s!"{ns}.{emitted.name}", completion decl)
  for group in parts.declGroups do
    -- The fragment remains source-selected and call-closed, but an admitted proof clique is
    -- consumed whole. Helpers and members with no direct source call are never filtered out.
    unless group.members.any (fun decl => frag.any (fun f => f.name == decl.id.sourceName && calling f)) do
      continue
    let compiler? ← if group.recursive then pure (some (← compiledGroupFor compiled ns group)) else pure none
    let members ← match compiler? with
      | none => group.members.mapM fun decl => completeDecl frag shapes ns decl (ordinary decl)
      | some cg => cg.members.mapM fun member => do
        let some decl := group.members.find? (fun decl => compiledName ns decl == member.name)
          | throw "actual proof clique member disappeared"
        completeDecl frag shapes ns decl member
    let ids := members.map (·.emitted.id)
    let externals := (members.flatMap (·.emitted.refs)).filter (!ids.contains ·)
    -- A function in memory is in `table` only next to a declared error set (`kept`).
    if members.any (fun m => isMem m.source || assumes m.source) ||
        !externals.all (fun id => complete.any (fun (decl, _, _) => decl.emitted.id == id)) then
      for member in members do
        if member.loop.isNone && calling member.source then
          lines := lines.push s!"-- `{member.source.name}`: no completeness theorem (memory, a parameter with a declared error set or a union, a loop over a union, or callee outside this generator's scheme)."
      continue
    for target in members do
      if target.loop.isNone && !calling target.source then continue
      let d := declOf target.source.name
      let s := sig target.source
      let targetArgs := if target.loop.isSome then target.values else
        s.ps.map fun (i, _) => if target.unread.contains i then "Zig.undefArg" else s!"p{i}"
      if group.recursive then lines := lines ++ inductionBudget members
      -- Without memory, a callee that makes a constant's bytes is a closed term: unification would evaluate them, and
      -- what reads them. The compiler has sealed a recursive one.
      let closed := complete.filter fun (decl, _, _) => externals.contains decl.emitted.id &&
        !(madeConsts decl.source).isEmpty && !program.recursive decl.source.name
      unless closed.isEmpty do lines := lines.push s!"seal Zig.Enc.decodeAt {" ".intercalate (closed.map (·.2.1)).toList} in"
      if target.loop.isSome then
        lines := lines ++ #[
          s!"/-- One generated helper iteration is below its canonical AIR iteration. -/",
          s!"private theorem {completion target} {target.binders} {target.extraBinders ns} :",
          s!"    Lean.Order.PartialOrder.rel ({target.fullLeft s!"{ns}.{target.emitted.name}" d}) {target.right (airName target.source) d} := by"]
      else
        lines := lines ++ #[
          s!"/-- `{target.source.name}`: the generated definition terminates only as the AIR does: it is below `run`. -/",
          s!"theorem {d}_complete {s.binders} (m : Zig.Mem) :",
          s!"    Lean.Order.PartialOrder.rel ({genRes target.source s.genArgs})",
          s!"      ((runOn program table {str target.source.name} [{s.encArgs}]).run m) := by"]
      lines := lines ++ (← proofs.proof members compiler? complete target targetArgs
        (target.extraNames "p"))
    for member in members do
      complete := complete.push (member, s!"{ns}.{member.emitted.name}", completion member)
      if member.loop.isNone && calling member.source then
        let f := member.source
        let d := declOf f.name
        let s := sig f
        lines := lines ++ #[
          s!"/-- `{f.name}`: its AIR semantics equals the generated definition. -/",
          s!"theorem {d}_eq {s.binders} (m : Zig.Mem) :",
          s!"    (runOn program table {str f.name} [{s.encArgs}]).run m =",
          s!"      {genRes f s.genArgs} :=",
          s!"  Lean.Order.PartialOrder.rel_antisymm ({d}_sound {s.argNames} m) ({d}_complete {s.argNames} m)", ""] ++
          everyValue f d s!"{d}_eq" s!"{s.binders} (m : Zig.Mem)"
            (s!"(runOn program table {str f.name} [{s.encArgs}]).run m = {genRes f ·}") s!"{s.argNames} m"
  let hasEq (f : Func) := complete.any fun (decl, _, _) => decl.loop.isNone && decl.source.name == f.name
  for f in frag.filter fun f => calling f && !hasEq f do
    let (d, s) := (declOf f.name, sig f)
    lines := lines ++ everyValue f d s!"{d}_sound" s!"{s.binders} (m : Zig.Mem)"
      (s!"Lean.Order.PartialOrder.rel ((runOn program table {str f.name} [{s.encArgs}]).run m) ({genRes f ·})")
      s!"{s.argNames}{String.join (s.unionNames.map (" " ++ ·))} m"
  lines := lines ++ (← viewSection fun f =>
    let d := declOf f.name
    if !calling f then (s!"{d}_run", true) else if hasEq f then (s!"{d}_eq", true) else (s!"{d}_sound", false)) ++ concSection
  lines := lines.push s!"end {ns}.AirCert"
  pure ("\n".intercalate lines.toList ++ "\n")

end Air2Lean.Certificate
