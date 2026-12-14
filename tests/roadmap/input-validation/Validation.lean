import Air2Lean.Main

/-! Compiled evaluation checks for the direct API and strict parser, run by the root guard. -/
open Air2Lean

private def require (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def accepted (r : Except String Unit) : Bool := r.toOption.isSome
private def rejected (r : Except String Unit) (fragment : String) : Bool :=
  match r with
  | .error e => (e.splitOn fragment).length > 1
  | .ok _ => false

private def exactError (r : Except String Unit) (expected : String) : Bool :=
  match r with
  | .error error => error == expected
  | .ok _ => false

private def mkFunc (name : String) (types : Array Ty) (params : Array TyId) (ret : TyId)
    (body : Array Inst := #[]) (globals : Array Global := #[]) : Func := {
  dialect := .ofVersion .v0_16_0
  name
  types
  params
  ret
  body
  globals
  layouts := Array.replicate types.size {}
}

/-- Snapshot of the previous collector, used only on bounded fixtures to check that the
streamed closure keeps the same roots (including invalid IDs without diagnosing them). -/
private def previousUsedTypes (f : Func) : Std.HashSet TyId := Id.run do
  let rec constantTypes (v : Val) : Array TyId :=
    v.constTy?.toArray ++ match v with
      | .agg _ vs => vs.flatMap constantTypes
      | .optSome _ v | .errUnionOk _ v | .unionVal _ _ v => constantTypes v
      | .sliceConst _ p n => constantTypes p ++ constantTypes n
      | _ => #[]
  let insts := f.allInsts
  let values := insts.flatMap fun i => valueOperands i.op ++ ptrOperands i.op
  let roots := f.params ++ #[f.ret] ++ insts.map (·.ty) ++ values.flatMap constantTypes ++
    f.globals.map (·.ty) ++ f.globals.flatMap (fun g => g.init.toArray.flatMap constantTypes)
  let mut todo := roots.toList
  let mut seen : Std.HashSet TyId := {}
  while !todo.isEmpty do
    let id := todo.head!
    todo := todo.tail!
    if seen.contains id then continue
    seen := seen.insert id
    todo := ((f.types[id]?.map childTys).getD #[]).toList ++ todo
  return seen

private inductive PreviousDefinitionTask where
  | global (a b : Nat)
  | value (a b : Val)
  deriving Inhabited

/-- Pre-cleanup comparator snapshot for cache success/failure equivalence tests. -/
private def previousGlobalCached (a b : Func) (x y : Nat)
    (completed : Std.HashSet (Nat × Nat) := {}) : Option (Std.HashSet (Nat × Nat)) := Id.run do
  let mut todo := [PreviousDefinitionTask.global x y]
  let mut seen : Std.HashSet (Nat × Nat) := {}
  while !todo.isEmpty do
    let task := todo.head!
    todo := todo.tail!
    match task with
    | .global i j =>
      if completed.contains (i, j) || seen.contains (i, j) then continue
      let some g := a.globals[i]? | return none
      let some h := b.globals[j]? | return none
      unless g.name == h.name && g.isConst == h.isConst && g.threadlocal == h.threadlocal &&
          g.isExtern == h.isExtern && compatibleType a b g.ty h.ty do return none
      seen := seen.insert (i, j)
      match g.init, h.init with
      | some v, some w => todo := .value v w :: todo
      | none, none => pure ()
      | _, _ => return none
    | .value v w =>
      let ty (i j : TyId) := compatibleType a b i j
      match v, w with
      | .int i v, .int j w | .enumTag i v, .enumTag j w =>
        unless v == w && ty i j do return none
      | .float i v, .float j w => unless v == w && ty i j do return none
      | .bool v, .bool w => unless v == w do return none
      | .void, .void => pure ()
      | .undef i, .undef j | .optNull i, .optNull j => unless ty i j do return none
      | .err i v, .err j w | .errUnionErr i v, .errUnionErr j w
      | .ptrOther i v, .ptrOther j w => unless v == w && ty i j do return none
      | .func v n s, .func w m t => unless v == w && n == m && s == t do return none
      | .optSome i v, .optSome j w | .errUnionOk i v, .errUnionOk j w =>
        unless ty i j do return none
        todo := .value v w :: todo
      | .unionVal i k v, .unionVal j l w =>
        unless k == l && ty i j do return none
        todo := .value v w :: todo
      | .agg i vs, .agg j ws =>
        unless vs.size == ws.size && ty i j do return none
        todo := (vs.zip ws |>.toList.map fun (v, w) => .value v w) ++ todo
      | .ptrConst i g off, .ptrConst j h off' =>
        unless off == off' && ty i j do return none
        todo := .global g h :: todo
      | .sliceConst i p n, .sliceConst j q m =>
        unless ty i j do return none
        todo := .value p q :: .value n m :: todo
      | _, _ => return none
  return some (Std.HashSet.fold (fun (cache : Std.HashSet (Nat × Nat)) pair => cache.insert pair) completed seen)


private def validationChecks : IO Unit := do
  let source := mkFunc "caller" #[.int false 32, .void] #[0] 0 #[
    { id := 0, ty := 0, op := .arg 0 },
    { id := 1, ty := 0, op := .call (.func "target" false) #[.inst 0] },
    { id := 2, ty := 1, op := .ret (.inst 1) }]
  let target := mkFunc "target" #[.void, .int false 32] #[1] 1 #[
    { id := 0, ty := 1, op := .arg 0 }, { id := 1, ty := 0, op := .ret (.inst 0) }]
  require (compatibleType source target 0 1) "reordered type IDs rejected"
  require (accepted (checkProgram #[source, target])) "cross-table direct call rejected"
  require (rejected (checkProgram #[source, { target with params := #[], body := #[] }]) "expected 0")
    "arity mutation accepted"
  require (rejected (checkProgram #[source, { target with types := #[.void, .int false 64] }])
    "incompatible result type") "result mutation accepted"
  let differentArg := { target with params := #[0], body := #[] }
  require (rejected (checkProgram #[source, differentArg]) "incompatible argument 0")
    "argument mutation accepted"
  require (rejected (checkProgram #[source, source]) "duplicate function") "duplicate name accepted"
  require (rejected (checkProgram #[{ target with ret := 99 }]) "unknown type id 99")
    "invalid direct signature accepted"
  require (rejected (checkProgram #[{ target with layouts := #[] }]) "layout table")
    "malformed parallel table accepted"
  require (rejected (checkProgram #[{ target with body := #[{ id := 0, ty := 0, op := .ret (.inst 77) }] }])
    "unknown instruction ref 77") "missing reference accepted"
  let nodeTypes := #[Ty.void, .ptr "one" false 1]
  let self : Global := {
    name := some "state", ty := 1, isConst := false, threadlocal := false,
    isExtern := false, init := some (.ptrConst 1 0 0)
  }
  let a := mkFunc "a" nodeTypes #[] 0 #[] #[self]
  let b := mkFunc "b" #[.ptr "one" false 0, .void] #[] 1 #[] #[{ self with ty := 0, init := some (.ptrConst 0 0 0) }]
  require (compatibleType a b 1 0) "recursive pointer type rejected"
  require (compatibleGlobal a b 0 0) "recursive global rejected"
  require (accepted (checkProgram #[a, b])) "recursive shared global rejected"
  require (rejected (checkProgram #[a, { b with globals := #[{ b.globals[0]! with isConst := true }] }])
    "inconsistent shared global 'state'") "global flag mutation accepted"
  require (rejected (checkProgram #[a, { b with globals := #[{ b.globals[0]! with init := some (.ptrConst 0 0 1) }] }])
    "inconsistent shared global 'state'") "recursive global value mutation accepted"
  -- O-H: globals that cannot fit in the address space are rejected (`Zig.Mem.GlobalsFit`).
  let huge : Global := { self with name := some "huge", init := some (.undef 1) }
  let big := { a with globals := #[huge], layouts := #[{}, { size := some (2 ^ 41), align := some 8 }] }
  require (rejected (checkProgram #[big]) "GLOBALS_TOO_LARGE") "globals beyond the address space accepted"
  require (accepted (checkProgram #[{ big with layouts := #[{}, { size := some 4096, align := some 8 }] }]))
    "a small global rejected"
  let badGlobal := { self with name := some "a", init := some (.undef 1) }
  require (rejected (checkProgram #[{ a with globals := #[badGlobal] }]) "collides with a function name")
    "function/global collision accepted"
  require (rejected (checkProgram #[{ a with globals := #[{ self with name := none }] }])
    "unnamed mutable global") "unnamed mutable global accepted"
  let bogusFn := { self with name := some "a", init := some (.func "a" false) }
  require (rejected (checkProgram #[{ a with globals := #[bogusFn] }]) "function initializer")
    "mistyped function initializer accepted"
  let badConstant := mkFunc "badConstant" #[.bool, .void] #[] 1
    #[{ id := 0, ty := 1, op := .ret (.int 0 1) }]
  require (rejected (checkProgram #[badConstant]) "incompatible type or value form")
    "integer-form boolean constant accepted"
  -- `std.time.Timer` is translated down to the OS row `os.linux.clock_gettime` (OSK-01), whose
  -- call must have std's `clockid_t` and `*timespec` (`checkOsCall`).
  let clock := { mkFunc "clock" #[.int false 64, .int false 32,
    .enum "os.linux.clockid_t" 1 false #[("BOOTTIME", 7)], .int true 64,
    .struct "os.linux.timespec" "extern" #[("sec", 3), ("nsec", 3)], .ptr "one" false 4] #[] 0
    with dialect := .ofVersion .v0_15_2, targetOs := "linux" }
  require (accepted (checkModelSignature clock "os.linux.clock_gettime" #[.undef 2, .undef 5] 0))
    "known clock_gettime signature rejected"
  require (rejected (checkModelSignature { clock with types := clock.types.set! 4 (.struct "Other" "extern" #[("sec", 3), ("nsec", 3)]) }
    "os.linux.clock_gettime" #[.undef 2, .undef 5] 0) "clockid_t/*timespec") "a non-std timespec accepted"
  require (rejected (checkModelSignature { clock with types := clock.types.set! 5 (.ptr "one" true 4) }
    "os.linux.clock_gettime" #[.undef 2, .undef 5] 0) "clockid_t/*timespec") "a const timespec pointer accepted"
  require (rejected (checkModelSignature { clock with targetOs := "macos" }
    "os.linux.clock_gettime" #[.undef 2, .undef 5] 0) "target OS") "os.linux.clock_gettime accepted on macOS"
  -- The OS models are little-endian: a big-endian Linux target (s390x, mips64) fails closed.
  require (rejected (checkModelSignature { clock with dialect := { clock.dialect with endian := .big } }
    "os.linux.clock_gettime" #[.undef 2, .undef 5] 0) "big-endian") "an OS row accepted on a big-endian target"
  let fnTy := "fn (u32) u32"
  let indirect := mkFunc "indirect" #[.int false 32, .other fnTy, .ptr "one" true 1, .void]
    #[2, 0] 0 #[{ id := 0, ty := 2, op := .arg 0 }, { id := 1, ty := 0, op := .arg 1 },
      { id := 2, ty := 0, op := .call (.inst 0) #[.inst 1] }, { id := 3, ty := 3, op := .ret (.inst 2) }]
    #[{
      name := some "target", ty := 1, isConst := true, threadlocal := false,
      isExtern := false, init := some (.func "target" false)
    }]
  require (accepted (checkProgram #[indirect, target])) "known indirect function-pointer target rejected"
  require (rejected (checkProgram #[indirect, { target with params := #[], body := #[] }]) "expected 0")
    "indirect signature mutation accepted"
  -- One bucket contains two ordered targets, with an unrelated missing reference
  -- between them. The unrelated bucket must not affect this call's diagnostics.
  let reference (name : String) (ty : TyId) : Global := {
    name := some name, ty, isConst := true, threadlocal := false, isExtern := false,
    init := some (.func name false)
  }
  let bucketed := { indirect with
    types := indirect.types.push (.other "fn () void")
    layouts := indirect.layouts.push {}
    globals := #[reference "targetSecond" 1, reference "unrelatedMissing" 4,
      reference "target" 1, reference "targetSecond" 1]
  }
  let second := { target with name := "targetSecond" }
  require (accepted (checkProgram #[bucketed, target, second])) "ordered indirect targets rejected"
  require (exactError (checkProgram #[bucketed, { target with params := #[], body := #[] },
      { second with params := #[], body := #[] }])
    "indirect: inst 2: callee 'targetSecond' has 1 arguments, expected 0")
    "indirect target bucket changed first signature error"
  require (exactError (checkProgram #[bucketed, { target with params := #[], body := #[] }, second])
    "indirect: inst 2: callee 'target' has 1 arguments, expected 0")
    "indirect target bucket omitted its second target"
  require (exactError (checkProgram #[bucketed, target])
    "indirect: inst 2: indirect target 'targetSecond' has no AIR file")
    "indirect target bucket changed first missing target"
  require (exactError (checkProgram #[bucketed, second])
    "indirect: inst 2: indirect target 'target' has no AIR file")
    "indirect target bucket omitted its second missing target"
  let parseOK (s : String) := (StrictJson.parse s).toOption.isSome
  let duplicate (s : String) : Bool := match StrictJson.parse s with
    | .error e => decide ((e.splitOn "duplicate JSON object key").length > 1)
    | .ok _ => false
  require (parseOK "{\"a\":1,\"b\":{\"a\":2}}") "separate object keys rejected"
  require (duplicate "{\"x\":0,\"\\u0078\":1}") "escaped duplicate accepted"
  require (duplicate "{\"😀\":0,\"\\ud83d\\ude00\":1}") "surrogate-pair duplicate accepted"
  require (duplicate "{\"�\":0,\"\\ud800\":1}") "Lean replacement-character alias accepted"
  require (!parseOK "{\"x\":\"\\uZZZZ\"}") "invalid Unicode escape accepted"
  require (!parseOK "[1,]") "trailing comma accepted"
  require (!parseOK "1e999999999") "unbounded exponent accepted"
  require (!parseOK (String.join (List.replicate 129 "[") ++ "0" ++ String.join (List.replicate 129 "]")))
    "depth limit bypassed"
  require (parseOK (String.join (List.replicate 128 "[") ++ "0" ++ String.join (List.replicate 128 "]")))
    "depth boundary rejected"
  let packed (types : Array Ty) (ty : TyId) (value : String) :=
    Raw.parsePackedLit "packed" types #[("x", ty)] (".{ .x = " ++ value ++ " }")
  for (value, encoding) in #[("0", (0 : Int)), ("255", 255)] do
    require ((packed #[.int false 8] 0 value).toOption == some encoding)
      "packed u8 boundary changed"
  for (value, encoding) in #[("-128", (128 : Int)), ("127", 127)] do
    require ((packed #[.int true 8] 0 value).toOption == some encoding)
      "packed i8 boundary encoding changed"
  for (signed, value) in #[(false, "256"), (false, "-1"), (true, "128"), (true, "-129")] do
    require (exactError ((packed #[.int signed 8] 0 value).map (fun _ => ()))
      s!"packed: packed field x value {value} does not fit its integer type")
      "packed integer field wrapped before validation"
  for (value, encoding) in #[("false", (0 : Int)), ("true", 1)] do
    require ((packed #[.bool] 0 value).toOption == some encoding) "packed Boolean literal rejected"
  require (exactError ((packed #[.bool] 0 "1").map (fun _ => ()))
    "packed: packed field x requires true or false") "packed Boolean accepted an integer form"
  let enumTypes : Array Ty := #[.int false 2, .enum "E" 0 true #[("zero", 0), ("two", 2)]]
  require ((packed enumTypes 1 "2").toOption == some 2) "declared packed enum tag rejected"
  require (exactError ((packed enumTypes 1 "1").map (fun _ => ()))
    "packed: packed field x value 1 is not a declared enum tag") "undeclared packed enum tag accepted"
  require (exactError ((packed enumTypes 1 "4").map (fun _ => ()))
    "packed: packed field x value 4 does not fit its enum tag type") "packed enum tag wrapped"
  require ((packed (enumTypes.set! 1 (.enum "E" 0 false #[("zero", 0)])) 1 "3").toOption == some 3)
    "nonexhaustive packed enum rejected an in-range tag"
  let nestedPacked : Array Ty := #[.int false 8, .struct "Inner" "packed" #[("value", 0)]]
  require ((packed nestedPacked 1 "255").toOption == some 255) "packed nested backing boundary rejected"
  for value in #["256", "-1"] do
    require (exactError ((packed nestedPacked 1 value).map (fun _ => ()))
      s!"packed: packed field x value {value} does not fit its packed backing type")
      "nested packed backing wrapped"
  -- A packed union constant as Zig 0.16+ prints it (L08): the backing integer's `w` bits.
  let union (w : Nat) (s : String) := Raw.parsePackedUnionLit "u" w s
  require ((union 16 "@bitCast(@as(u16, 291))").toOption == some 291) "unsigned union constant changed"
  require ((union 12 "@bitCast(@as(i12, -5))").toOption == some 4091) "signed union constant changed"
  require ((union 12 "@bitCast(@as(i12, 2047))").toOption == some 2047) "signed union boundary changed"
  require ((union 16 "@fromBackingInt(65534)").toOption == some 65534) "explicit union constant changed"
  require ((union 12 "@fromBackingInt(-5)").toOption == some 4091) "negative explicit union constant changed"
  require (exactError ((union 16 "@bitCast(@as(u8, 3))").map (fun _ => ()))
    "u: packed union constant @bitCast(@as(u8, 3)): backing type u8, expected u16 or i16")
    "union constant of another backing width accepted"
  for (w, s) in #[(16, "@bitCast(@as(u16, 65536))"), (12, "@bitCast(@as(i12, 2048))"),
      (16, "@bitCast(@as(u16, -1))"), (16, "@fromBackingInt(65536)"), (16, "@fromBackingInt(-32769)")] do
    require (exactError ((union w s).map (fun _ => ()))
      s!"u: packed union constant {s} does not fit {w} bits")
      s!"out-of-range union constant {s} accepted"
  for s in #["291", ".{ .i = 291 }", "@bitCast(@as(u16, 291)", "@bitCast(u16, 291))",
      "@fromBackingInt(0x10)"] do
    require ((union 16 s).toOption.isNone) s!"malformed union constant {s} accepted"
  -- A zero-bit type has one value (`undef` of it inside a constant is that value).
  let zeroTypes : Array Ty := #[.int false 0, .void, .int false 8, .array 3 0 false,
    .struct "S" "auto" #[("z", 0), ("v", 1)], .enum "E" 0 true #[("only", 0)], .array 0 2 false,
    .struct "T" "auto" #[("a", 2)], .enum "N" 0 true #[], .tuple #[0, 1]]
  require (Raw.zeroBitVal? zeroTypes 0 == some (.int 0 0)) "u0 has no one value"
  require (Raw.zeroBitVal? zeroTypes 1 == some .void) "void has no one value"
  require (Raw.zeroBitVal? zeroTypes 3 == some (.agg 3 #[.int 0 0, .int 0 0, .int 0 0])) "[3]u0 changed"
  require (Raw.zeroBitVal? zeroTypes 4 == some (.agg 4 #[.int 0 0, .void])) "zero-bit struct changed"
  require (Raw.zeroBitVal? zeroTypes 5 == some (.enumTag 5 0)) "enum(u0) changed"
  require (Raw.zeroBitVal? zeroTypes 6 == some (.agg 6 #[])) "[0]u8 changed"
  require (Raw.zeroBitVal? zeroTypes 9 == some (.agg 9 #[.int 0 0, .void])) "zero-bit tuple changed"
  for t in [2, 7, 8, 10] do
    require ((Raw.zeroBitVal? zeroTypes t).isNone) s!"type {t} with bits (or no value, or unknown) has one value"
  require ((Raw.zeroBitVal? #[.struct "Cycle" "auto" #[("self", 0)]] 0).isNone) "zero-bit cycle accepted"
  require (Raw.packedWidth #[.int false 65536] 0 == some 65536) "direct wide scalar width changed"
  require (Raw.packedWidth #[.bool] 0 == some 1) "Boolean scalar width changed"
  require (Raw.packedWidth #[.void] 0 == none && Raw.packedWidth #[] 0 == none)
    "unknown/nonpacked scalar width accepted"
  let mut dag : Array Ty := #[.int false 0]
  for _ in [:21] do
    let child := dag.size - 1
    dag := dag.push (.struct "Zero" "packed" #[("a", child), ("b", child)])
  require (Raw.packedWidth dag (dag.size - 1) == some 0) "shared zero-width DAG rejected"
  require (Raw.packedWidth #[.struct "Cycle" "packed" #[("self", 0)]] 0 == none)
    "direct packed-width cycle did not return none"
  require (Raw.packedWidth #[.enum "Missing" 99 true #[]] 0 == none)
    "direct unknown packed-width child accepted"
  let mut wide : Array Ty := #[.int false 1]
  for _ in [:16] do
    let child := wide.size - 1
    wide := wide.push (.struct "Wide" "packed" #[("a", child), ("b", child)])
  require (Raw.packedWidth wide (wide.size - 1) == some 65536) "exact shared width changed"
  require (rejected ((Raw.parsePackedLit "wide" wide #[("x", wide.size - 1)] ".{ .x = 0 }").map (fun _ => ()))
    "packed integer width exceeds") "oversized packed literal reached exponentiation"
  require (rejected ((Raw.parseHexNat "float" 1048576 "not-hex").map (fun _ => ()))
    "unsupported float width") "direct hex API did not reject unsupported width first"
  let enumGraph (signed : Bool) (bits : Nat) (fields : Array (String × Int)) :=
    validateTypeGraph "enum" #[.int signed bits, .enum "E" 0 true fields]
  require (accepted (enumGraph false 0 #[("zero", 0)])) "u0 enum zero rejected"
  require (rejected (enumGraph false 0 #[("one", 1), ("alsoOne", 1)]) "does not fit")
    "enum duplicate reported before fit"
  require (rejected (enumGraph false 0 #[("zero", 0), ("alsoZero", 0)]) "duplicate tag")
    "u0 duplicate accepted"
  require (accepted (enumGraph true 2 #[("min", -2), ("max", 1)])) "signed enum boundaries rejected"
  require (rejected (enumGraph true 2 #[("below", -3)]) "does not fit") "signed enum underflow accepted"
  require (rejected (enumGraph true 2 #[("above", 2)]) "does not fit") "signed enum overflow accepted"
  require (accepted (enumGraph false 1 #[("min", 0), ("max", 1)])) "unsigned enum boundaries rejected"
  require (rejected (enumGraph false 1 #[("negative", -1)]) "does not fit") "unsigned enum negative accepted"
  require (rejected (enumGraph false 1 #[("above", 2)]) "does not fit") "unsigned enum overflow accepted"
  let readChunks (text : String) : IO ((USize → IO ByteArray) × IO.Ref (Array Nat)) := do
    let remaining ← IO.mkRef text.toUTF8
    let requests ← IO.mkRef (#[] : Array Nat)
    let read (n : USize) : IO ByteArray := do
      requests.modify (·.push n.toNat)
      let bytes ← remaining.get
      let count := min 2 n.toNat
      remaining.set (bytes.extract count bytes.size)
      return bytes.extract 0 count
    return (read, requests)
  let (read, requests) ← readChunks "abcd"
  let bytes ← StrictJson.readBounded read 4
  require (bytes == "abcd".toUTF8 && (← requests.get) == #[5, 3, 1])
    "short-read boundary was not read to EOF"
  let (growingRead, growthRequests) ← readChunks "abcde"
  let exceeded ← try
    let _ : ByteArray ← StrictJson.readBounded growingRead 4
    pure false
  catch e => pure (decide ((e.toString.splitOn "AIR JSON exceeds 4 UTF-8 bytes").length > 1))
  require (exceeded && (← growthRequests.get) == #[5, 3, 1])
    "growth did not stop at limit plus one byte"
  let loaded := mkFunc "loaded" #[.int false 32, .ptr "one" false 0, .void] #[1] 0
    #[{ id := 0, ty := 1, op := .arg 0 }, { id := 1, ty := 2, op := .retLoad (.inst 0) }]
  require (accepted (checkProgram #[loaded])) "compatible loaded return rejected"
  require (rejected (checkProgram #[{ loaded with ret := 2 }]) "loaded return has an incompatible result type")
    "loaded return mismatch accepted"
  let notPointer := { loaded with params := #[0], body := #[
    { id := 0, ty := 0, op := .arg 0 }, { id := 1, ty := 2, op := .retLoad (.inst 0) }] }
  require (rejected (checkProgram #[notPointer]) "loaded return operand is not a pointer")
    "non-pointer loaded return accepted"
  let indexed := mkFunc "indexed" #[.int false 32, .int false 64, .void, .bool] #[0] 0
    #[{ id := 9, ty := 0, op := .arg 0 }, { id := 9, ty := 1, op := .arg 0 }]
  let index := indexed.operandTypes
  require (index.valTy? (.inst 9) == some 0 && indexed.valTy? (.inst 9) == some 0)
    "instruction index lost first-occurrence behavior"
  require (index.valTy? (.bool true) == some 3 && index.valTy? .void == some 2)
    "literal IDs were not indexed"
  require (rejected (checkProgram #[indexed]) "duplicate instruction id 9")
    "type index concealed duplicate instruction ID"
  let tupleTypes := #[Ty.int false 32, .int false 32, .tuple #[0], .void]
  let tupleGlobal : Global := {
    name := some "tuple", ty := 2, isConst := true, threadlocal := false,
    isExtern := false, init := some (.agg 2 #[.int 1 7])
  }
  let constantFn := mkFunc "constants" tupleTypes #[] 3 #[] #[tupleGlobal]
  require (accepted (checkProgram #[constantFn])) "distinct compatible local constant IDs rejected"
  require (rejected (checkProgram #[{ constantFn with types := tupleTypes.set! 1 (.int false 64) }])
    "incompatible type or value form") "distinct incompatible local constant IDs accepted"
  let badRange := { tupleGlobal with init := some (.agg 2 #[.int 0 (-1)]) }
  require (rejected (checkProgram #[{ constantFn with globals := #[badRange] }]) "integer constant does not fit")
    "same-ID shortcut skipped nested integer range validation"
  let badShape := { tupleGlobal with init := some (.agg 2 #[.bool true]) }
  require (rejected (checkProgram #[{ constantFn with globals := #[badShape] }]) "incompatible type or value form")
    "same-ID shortcut skipped nested form validation"
  let allocTypes := #[Ty.allocator, .int false 32, .ptr "one" false 1, .errorUnion 4 2,
    .errorSet (some #["OutOfMemory"]), .void, .int false 64, .ptr "slice" false 1, .errorUnion 4 7]
  let allocLayouts : Array Layout := (Array.replicate allocTypes.size ({} : Layout)).set! 1
    { size := some 4, align := some 4 }
  let allocLayouts := (allocLayouts.set! 2 { ptrAlign := some 4 }).set! 7 { ptrAlign := some 4 }
  let allocator := { (mkFunc "allocator" allocTypes #[] 5) with layouts := allocLayouts }
  let allocCases : Array (String × Array Val × TyId) := #[
      ("mem.Allocator.create__anon_1", #[Val.undef 0], 3),
      ("mem.Allocator.alloc__anon_1", #[Val.undef 0, .int 6 2], 8),
      ("mem.Allocator.alignedAlloc__anon_1", #[Val.undef 0, .int 6 2], 8),
      ("mem.Allocator.dupe__anon_1", #[Val.undef 0, .undef 7], 8)]
  for (callee, args, result) in allocCases do
    require (accepted (checkModelSignature allocator callee args result)) "allocator OutOfMemory result rejected"
    let openSet := { allocator with types := allocTypes.set! 4 (.errorSet none) }
    require (accepted (checkModelSignature openSet callee args result)) "open allocator error set rejected"
    for errors in #[#[], #["Unrelated"]] do
      let closed := { allocator with types := allocTypes.set! 4 (.errorSet (some errors)) }
      require (rejected (checkModelSignature closed callee args result) "error set admitting OutOfMemory")
        "closed allocator error set lacking OutOfMemory accepted"
  let head := { self with name := some "head", init := some (.ptrConst 1 1 0) }
  let tail := { self with name := some "tail", init := some (.ptrConst 1 1 0) }
  let graphA := mkFunc "graphA" nodeTypes #[] 0 #[] #[head, tail]
  let graphB := mkFunc "graphB" b.types #[] 1 #[] #[
    { tail with ty := 0, init := some (.ptrConst 0 0 0) },
    { head with ty := 0, init := some (.ptrConst 0 0 0) }]
  let some completed := compatibleGlobalCached graphA graphB 0 1
    | throw (IO.userError "successful recursive global cache comparison failed")
  require (completed.contains (0, 1) && completed.contains (1, 0) && completed.size == 2)
    "successful comparison did not publish every visited global pair"
  require ((compatibleGlobalCached graphA graphB 1 0 completed).map (fun (pairs : Std.HashSet (Nat × Nat)) => pairs.size) == some 2)
    "successful pair cache did not preserve recursive equality"
  let broken := { graphB with
    globals := graphB.globals.set! 0 { graphB.globals[0]! with init := some (.ptrConst 0 0 1) }
  }
  require ((compatibleGlobalCached graphA broken 0 1).isNone) "failed comparison published provisional pairs"
  let graphC := { broken with name := "graphC" }
  require (rejected (checkProgram #[graphA, graphB, graphC]) "inconsistent shared global 'tail'")
    "global cache leaked between ordered file-table pairs or changed the first error"
  let spawnWorker := mkFunc "spawnWorker" #[.void, .int false 32] #[1] 0 #[
    { id := 0, ty := 1, op := .arg 0 }, { id := 1, ty := 0, op := .ret .void }]
  let spawn := mkFunc "spawn" #[.int false 32, .tuple #[0], .struct "Thread.SpawnConfig" "auto" #[],
    .errorSet none, .thread, .errorUnion 3 4, .void] #[] 5 #[
      { id := 0, ty := 5, op := .call (.func "Thread.spawn__anon_1" false (some "spawnWorker"))
          #[.undef 2, .agg 1 #[.int 0 7]] },
      { id := 1, ty := 6, op := .ret (.inst 0) }]
  require (accepted (checkProgram #[spawn, spawnWorker])) "indexed spawn arguments rejected"
  require (rejected (checkProgram #[spawn, { spawnWorker with params := #[], body := #[] }])
    "worker 'spawnWorker' has 0 runtime parameters") "spawn argument index changed"
  let opaqueFn := mkFunc "opaque" #[Ty.anyopaque, .ptr "one" true 0, .void] #[1] 2 #[
    { id := 0, ty := 1, op := .arg 0 }, { id := 1, ty := 2, op := .call (.inst 0) #[] },
    { id := 2, ty := 2, op := .ret .void }]
  require ((opaqueFn.calleeFnTy? 0).isNone) "opaque pointer was classified as a function pointer"
  require (rejected (checkProgram #[opaqueFn]) "inst 1: indirect callee is not a function pointer")
    "opaque indirect call accepted without targets"
  require (indirect.calleeFnTy? 0 == some fnTy) "known function pointer classification changed"
  let twice := { source with body := #[
    { id := 0, ty := 0, op := .arg 0 },
    { id := 1, ty := 0, op := .call (.func "target" false) #[.inst 0] },
    { id := 2, ty := 0, op := .call (.func "target" false) #[.inst 0] },
    { id := 3, ty := 1, op := .ret (.inst 2) }] }
  require (accepted (checkProgram #[twice, target])) "cached repeated signature rejected"
  let secondCall (args : Array Val) := { twice with
    body := twice.body.set! 2 { id := 2, ty := 0, op := .call (.func "target" false) args }
  }
  require (rejected (checkProgram #[secondCall #[], target]) "inst 2: callee 'target' has 0 arguments, expected 1")
    "cached signature concealed per-call arity"
  require (rejected (checkProgram #[secondCall #[.bool true], target]) "inst 2: callee 'target' has an incompatible argument 0")
    "cached signature concealed operand types"
  require (rejected (checkProgram #[secondCall #[.func "target" false], target]) "inst 2: callee 'target' argument 0: function values lack")
    "cached signature concealed unsupported function operands"
  let secondSource := { source with name := "secondSource", types := #[.int false 64, .void] }
  require (rejected (checkProgram #[source, secondSource, target]) "secondSource: inst 1: callee 'target' has an incompatible result")
    "signature cache leaked between source function tables"
  let boolTarget := mkFunc "boolTarget" #[.bool, .void] #[0] 1 #[
    { id := 0, ty := 0, op := .arg 0 }, { id := 1, ty := 1, op := .ret .void }]
  let boolSource := { (mkFunc "boolSource" #[.bool, .void] #[0] 1 #[
    { id := 0, ty := 0, op := .arg 0 },
    { id := 1, ty := 1, op := .call (.func "boolTarget" false) #[.bool true] },
    { id := 2, ty := 1, op := .call (.func "boolTarget" false) #[.inst 0] },
    { id := 3, ty := 1, op := .ret .void }]) with
      layouts := #[{ align := some 2 }, {}]
  }
  require (rejected (checkProgram #[boolSource, boolTarget]) "inst 2: callee 'boolTarget' has an incompatible argument 0")
    "untyped bool literal published a type/layout comparison"
  let nestedRoots := { constantFn with
    ret := 99
    body := #[{ id := 1, ty := 77, op := .ret (.undef 88) }]
    globals := #[{ tupleGlobal with init := some (.optSome 2 (.errUnionOk 2
      (.sliceConst 2 (.undef 55) (.agg 2 #[.undef 66])))) }]
  }
  for f in #[source, target, indirect, spawn, constantFn, graphA, graphB, nestedRoots] do
    let old := previousUsedTypes f
    let new := programUsedTypes f
    require (old.size == new.size && old.toArray.all new.contains) "streamed type closure changed reachable IDs"
  let roots := programUsedTypes nestedRoots
  require (#[99, 77, 88, 55, 66].all roots.contains) "streamed collector discarded unknown or nested type IDs"
  let headChanged := { graphB with
    globals := graphB.globals.set! 1 { graphB.globals[1]! with init := some (.ptrConst 0 0 1) }
  }
  for right in #[graphB, headChanged] do
    let some seed := previousGlobalCached graphA right 1 0
      | throw (IO.userError "known tail comparison did not establish a cache")
    let before := previousGlobalCached graphA right 0 1 seed
    let after := compatibleGlobalCached graphA right 0 1 seed
    require (before.isSome == after.isSome) "global cache cleanup changed success/failure"
    if let (some old, some new) := (before, after) then
      require (old.size == new.size && old.toArray.all new.contains) "global cache cleanup changed completed pairs"
    require (seed.size == 1 && seed.contains (1, 0) && !seed.contains (0, 1))
      "global comparison mutated the caller's completed cache"
  let some rejectedSeed := previousGlobalCached graphA headChanged 1 0
    | throw (IO.userError "unchanged tail comparison failed")
  require ((compatibleGlobalCached graphA headChanged 0 1 rejectedSeed).isNone)
    "cached successful type hid a changed pointer offset"
  let scalarGlobal : Global := {
    name := some "scalar", ty := 0, isConst := true, threadlocal := false,
    isExtern := false, init := some (.int 0 7)
  }
  let scalarA := mkFunc "scalarA" #[.int false 32, .void] #[] 1 #[] #[scalarGlobal]
  let scalarB := { scalarA with name := "scalarB" }
  let scalarChanged := { scalarB with globals := #[{ scalarGlobal with init := some (.int 0 8) }] }
  let layoutChanged := { scalarB with layouts := #[{ align := some 8 }, {}] }
  let tupleChanged := { constantFn with
    globals := #[{ tupleGlobal with init := some (.agg 2 #[.int 1 8]) }]
  }
  let compareCases : Array (Func × Func × Bool) := #[
      (scalarA, scalarB, true), (scalarA, scalarChanged, false),
      (scalarA, layoutChanged, false), (constantFn, constantFn, true),
      (constantFn, tupleChanged, false)]
  for (left, right, shouldAgree) in compareCases do
    let before := previousGlobalCached left right 0 0
    let after := compatibleGlobalCached left right 0 0
    require (before.isSome == shouldAgree && after.isSome == shouldAgree)
      "local successful type cache changed value/layout equality or leaked between file tables"
  let nullable := mkFunc "nullable" #[.int false 8, .ptr "c" false 0, .void] #[] 1 #[
    { id := 0, ty := 2, op := .ret (.ptrNull 1) }]
  require (accepted (checkProgram #[nullable])) "typed C-pointer null rejected"
  let nonnullable := { nullable with types := nullable.types.set! 1 (.ptr "one" false 0) }
  require (rejected (checkProgram #[nonnullable]) "incompatible type or value form")
    "typed nonnullable pointer null accepted"
  let allowzero := { nonnullable with layouts := nonnullable.layouts.set! 1 { allowzero := true } }
  require (accepted (checkProgram #[allowzero])) "typed allowzero pointer null rejected"
  let nullGlobal : Global := {
    name := some "nullValue"
    ty := 1
    isConst := true
    threadlocal := false
    isExtern := false
    init := some (.ptrNull 1)
  }
  let nullA := mkFunc "nullA" nullable.types #[] 2 #[] #[nullGlobal]
  let nullB := mkFunc "nullB" #[.void, .int false 8, .ptr "c" false 1] #[] 0 #[] #[
    { nullGlobal with ty := 2, init := some (.ptrNull 2) }]
  require (compatibleGlobal nullA nullB 0 0) "cross-table global null identity rejected"
  let nullChanged := { nullB with types := nullB.types.set! 1 (.int false 16) }
  require (!compatibleGlobal nullA nullChanged 0 0) "global null pointee mismatch accepted"
  let otherForm := { nullB with globals := #[{ nullB.globals[0]! with init := some (.undef 2) }] }
  require (!compatibleGlobal nullA otherForm 0 0) "global null compared equal to an undefined pointer"
  IO.println "whole-program direct API and strict JSON checks passed"

#eval validationChecks
