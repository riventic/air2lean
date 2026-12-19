import ZigLean.Env
import ZigLean.Mem.Lemmas
import ZigLean.External

/-!
# Linux raw-syscall primitives bound to the environment boundary (E03, ENV-03)

The only trusted part of translated std I/O. On `x86_64-linux` and `aarch64-linux` without libc,
Zig's `std.posix.system` is `std.os.linux`, whose `read`, `write`, `close`, `readv` and `writev`
are one `syscall` (`svc #0`) instruction each (rejected by the translator: an asm `memory`
clobber, M21); the syscall numbers lie below these functions, so the bindings and the models are
the same on both targets. Everything above them
in std (`posix.read`/`posix.write`/`posix.close`, `fs.File.write`/`writeAll`/`read`/`readAll`/
`close` on 0.15.2, `posix.read` and `Io.Threaded.closeFd` on 0.16.0) is translated from AIR.

These models give each primitive the Linux return convention (a `usize`; `-errno` for an error)
over the `Zig.Env.Host` installed in `Zig.Mem`. A project binds them through the external model
registry (`docs/external-models.md`, E01); each binding's evidence is proved below. That the
kernel behaves as these models over some contracted `Ops` is premise ENV-03
(`docs/premises.md#env-03`); ENV-01 is the contract itself.

Choices that are stricter than the kernel: a negative descriptor or one that is not open is
`.illegal` (the kernel returns `EBADF`, or acts on a reused descriptor); a source byte that is
undefined is `.unspecified`.
-/
namespace Zig.Env.Linux
open Zig

/-- The Linux `errno` of each modelled error. -/
def errno : IoError → Nat
  | .wouldBlock => 11       -- EAGAIN
  | .brokenPipe => 32       -- EPIPE
  | .noSpaceLeft => 28      -- ENOSPC
  | .accessDenied => 13     -- EACCES
  | .inputOutput => 5       -- EIO
  | .connectionReset => 104 -- ECONNRESET

/-- The raw return of a failed syscall: `-errno` as a `usize`. -/
def errReturn (e : IoError) : BitVec 64 := 0 - BitVec.ofNat 64 (errno e)

/-- The handle a descriptor names; a negative descriptor names none. -/
def handle? (fd : BitVec 32) : Option Handle :=
  if fd.toInt < 0 then none else some fd.toNat

/-- The open handle `fd` names, or `.illegal`. -/
def openHandle (fd : BitVec 32) (m : Mem) : Result Handle :=
  match handle? fd with
  | some h => if m.host.ops.isOpen m.host.env h then pure h else throw .illegal
  | none => throw .illegal

/-- The byte values of defined bytes; `none` if one is undefined. -/
def byteValues? : List Byte → Option (List UInt8)
  | [] => some []
  | .int b :: rest => (byteValues? rest).map (UInt8.ofNat b.toNat :: ·)
  | _ :: _ => none

/-- The host after a write request on `h` with the result `r` and state `s'`. -/
def _root_.Zig.Env.Host.afterWrite (host : Host) (h : Handle) (buf : List UInt8) : BitVec 64 × Host :=
  match host.ops.write host.env h buf with
  | (.ok n, s') => (BitVec.ofNat 64 n, { host with env := s', log := host.log ++ [.wrote h (buf.take n)] })
  | (.error e, s') => (errReturn e, { host with env := s', log := host.log ++ [.failed h e] })

def _root_.Zig.Env.Host.afterRead (host : Host) (h : Handle) (max : Nat) : Except IoError (List UInt8) × Host :=
  match host.ops.read host.env h max with
  | (.ok bytes, s') => (.ok bytes, { host with env := s', log := host.log ++ [.received h bytes] })
  | (.error e, s') => (.error e, { host with env := s', log := host.log ++ [.failed h e] })

def _root_.Zig.Env.Host.afterClose (host : Host) (h : Handle) : Host :=
  { host with env := host.ops.close host.env h, log := host.log ++ [.closed h] }

/-- `os.linux.write(fd, buf, count) usize`. A zero count returns 0 without a request; otherwise
the `count` bytes at `buf` are read (a checked, recorded access) and offered to `Ops.write`. -/
def write (args : BitVec 32 × Ptr × BitVec 64) : MemM (BitVec 64) := fun m =>
  match (openHandle args.1 m).run with
  | some (.ok h) =>
    if args.2.2.toNat = 0 then pure (0, m) else
    match ((loadBytes args.2.1 args.2.2.toNat 1).run m).run with
    | some (.ok (bytes, m1)) =>
      match byteValues? bytes.toList with
      | some buf => pure ((m1.host.afterWrite h buf).1, { m1 with host := (m1.host.afterWrite h buf).2 })
      | none => throw .unspecified
    | some (.error e) => throw e
    | none => ExceptT.mk none
  | _ => throw .illegal

/-- The bytes of a received buffer. -/
def received (bytes : List UInt8) : Array Byte := bytes.toArray.map fun b => .int (BitVec.ofNat 8 b.toNat)

/-- `os.linux.read(fd, buf, count) usize`. A zero count returns 0 without a request; otherwise
`Ops.read` is asked for at most `count` bytes, which are stored at `buf` (a checked, recorded
access). -/
def read (args : BitVec 32 × Ptr × BitVec 64) : MemM (BitVec 64) := fun m =>
  match (openHandle args.1 m).run with
  | some (.ok h) =>
    if args.2.2.toNat = 0 then pure (0, m) else
    let m1 := { m with host := (m.host.afterRead h args.2.2.toNat).2 }
    match (m.host.afterRead h args.2.2.toNat).1 with
    | .error e => pure (errReturn e, m1)
    | .ok bytes =>
      if bytes.isEmpty then pure (0, m1) else
      match ((storeBytes args.2.1 1 (received bytes)).run m1).run with
      | some (.ok ((), m2)) => pure (BitVec.ofNat 64 bytes.length, m2)
      | some (.error e) => throw e
      | none => ExceptT.mk none
  | _ => throw .illegal

/-- `os.linux.close(fd) usize`. -/
def close (fd : BitVec 32) : MemM (BitVec 64) := fun m =>
  match (openHandle fd m).run with
  | some (.ok h) => pure (0, { m with host := m.host.afterClose h })
  | _ => throw .illegal

/-! ## Run lemmas -/

theorem raceAt_illegal' {fp : Array FootprintEntry} {c : VClock} {b o len : Nat} {k : AccessKind}
    {err : Error} (h : raceAt fp c b o len k = some err) : err = .illegal := by
  obtain ⟨e, -, he⟩ := Array.exists_of_findSome?_eq_some h
  split at he
  · unfold racePair at he
    split at he
    · cases he; rfl
    · cases he
  · cases he

/-- `raceAt_illegal'` for the scan an access runs (`raceCheck`, which skips it while only the
main thread can run, MM-14). -/
theorem raceCheck_illegal' {m : Mem} {c : VClock} {b o len : Nat} {k : AccessKind}
    {err : Error} (h : raceCheck m c b o len k = some err) : err = .illegal := by
  unfold raceCheck at h
  split at h
  · cases h
  · exact raceAt_illegal' h

/-- A load either fails with `.illegal` (access or race) or performs the checked read (recorded
unless the block is a `const` global). -/
theorem loadBytes_cases (p : Ptr) (n a : Nat) (m : Mem) :
    ((loadBytes p n a).run m).run = some (.error .illegal) ∨
    ∃ b blk o, m.access p n a = pure (b, blk, o) ∧
      ((loadBytes p n a).run m).run =
        some (.ok (blk.bytes.extract o (o + n), m.readAt blk b o n .read)) := by
  rcases access_cases m p n a with h | ⟨b, blk, o, h⟩
  · left
    simp [loadBytes, h, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get,
      StateT.get, liftM, monadLift, MonadLift.monadLift, StateT.lift, throw, throwThe,
      MonadExceptOf.throw, ExceptT.mk, ExceptT.bind, ExceptT.bindCont, pure, ExceptT.pure, ExceptT.run]
  · by_cases hK : blk.kind = .constGlobal
    · right
      exact ⟨b, blk, o, h, by rw [loadBytes_const h hK, Mem.readAt_const hK]; rfl⟩
    cases hr : raceCheck m (VClock.bump (m.clocks[m.current]!) m.current) b o n .read with
    | none =>
      right
      exact ⟨b, blk, o, h, by rw [loadBytes_read h (fun _ => rfl) hr]; rfl⟩
    | some e =>
      left
      have he := raceCheck_illegal' hr
      subst he
      simp [loadBytes, recordAccessIn, hK, recordAccess, h, hr, StateT.run, bind, StateT.bind, get, getThe,
        MonadStateOf.get, StateT.get, liftM, monadLift, MonadLift.monadLift, StateT.lift, throw,
        throwThe, MonadExceptOf.throw, ExceptT.mk, ExceptT.bind, ExceptT.bindCont, pure,
        ExceptT.pure, ExceptT.run]

/-- A store either fails with `.illegal` (access, constant block or race) or performs the
checked write. -/
theorem storeBytes_cases (p : Ptr) (a : Nat) (bs : Array Byte) (m : Mem) :
    ((storeBytes p a bs).run m).run = some (.error .illegal) ∨
    ∃ b blk o, m.access p bs.size a = pure (b, blk, o) ∧
      ((storeBytes p a bs).run m).run =
        some (.ok ((), (m.recordAt b o bs.size .write).write b blk o bs)) := by
  rcases access_cases m p bs.size a with h | ⟨b, blk, o, h⟩
  · left
    simp [storeBytes, Mem.accessW, h, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get,
      StateT.get, liftM, monadLift, MonadLift.monadLift, StateT.lift, throw, throwThe,
      MonadExceptOf.throw, ExceptT.mk, ExceptT.bind, ExceptT.bindCont, pure, ExceptT.pure, ExceptT.run]
  · by_cases hK : blk.kind = .constGlobal
    · left
      simp [storeBytes, Mem.accessW, h, hK, StateT.run, bind, StateT.bind, get, getThe,
        MonadStateOf.get, StateT.get, liftM, monadLift, MonadLift.monadLift, StateT.lift, throw,
        throwThe, MonadExceptOf.throw, ExceptT.mk, ExceptT.bind, ExceptT.bindCont, pure,
        ExceptT.pure, ExceptT.run]
    · cases hr : raceCheck m (VClock.bump (m.clocks[m.current]!) m.current) b o bs.size .write with
      | none => exact .inr ⟨b, blk, o, h, by rw [storeBytes_run h hK hr]; rfl⟩
      | some e =>
        left
        have he := raceCheck_illegal' hr
        subst he
        simp [storeBytes, recordAccess, Mem.accessW, h, hK, hr, StateT.run, bind, StateT.bind, get,
          getThe, MonadStateOf.get, StateT.get, liftM, monadLift, MonadLift.monadLift, StateT.lift,
          throw, throwThe, MonadExceptOf.throw, ExceptT.mk, ExceptT.bind, ExceptT.bindCont, pure,
          ExceptT.pure, ExceptT.run]

/-- An open handle named by `fd`. -/
def OpenAt (fd : BitVec 32) (m : Mem) (h : Handle) : Prop :=
  handle? fd = some h ∧ m.host.ops.isOpen m.host.env h = true

/-- `fd` names no open handle. -/
def NotOpen (fd : BitVec 32) (m : Mem) : Prop :=
  ∀ h, handle? fd = some h → m.host.ops.isOpen m.host.env h = false

theorem openHandle_cases (fd : BitVec 32) (m : Mem) :
    (openHandle fd m).run = some (.error .illegal) ∧ NotOpen fd m ∨
    ∃ h, (openHandle fd m).run = some (.ok h) ∧ OpenAt fd m h := by
  unfold openHandle NotOpen OpenAt
  split
  · rename_i h hh
    cases ho : m.host.ops.isOpen m.host.env h
    · left
      refine ⟨by simp, fun h' hh' => ?_⟩
      rw [hh] at hh'
      cases hh'
      exact ho
    · exact .inr ⟨h, by simp, hh, ho⟩
  · rename_i hh
    left
    refine ⟨rfl, fun h' hh' => ?_⟩
    rw [hh'] at hh
    cases hh

/-! ## Registry evidence (E01 bindings)

Each primitive is bound with `termination: total` and `effects: tracked`. `close` declares no
footprint; `write` reads its buffer (`footprint.reads = [1]`); `read` writes it
(`footprint.writes = [1]`). -/

def closeContract : External.Contract (BitVec 32) (BitVec 64) where
  pre := fun _ _ => True
  post := fun fd before r after => ∃ h, OpenAt fd before h ∧ r = 0 ∧
    after = { before with host := before.host.afterClose h }
  frame := fun _ before after => after.blocks = before.blocks ∧ after.footprint = before.footprint
  access := fun _ _ _ => False
  failure := fun fd before error => error = .illegal ∧ NotOpen fd before
  divergence := fun _ _ => False

theorem closeEvidence : closeContract.Holds .total [.illegal] .tracked close := by
  intro fd before _
  show match close fd before with | _ => _
  rcases openHandle_cases fd before with ⟨e, hf⟩ | ⟨h, e, hopen⟩
  · simp only [close, e]
    exact ⟨by simp, rfl, hf⟩
  · simp only [close, e]
    exact ⟨⟨h, hopen, rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨#[], by simp, by simp⟩, fun h => nomatch h⟩

def writeContract : External.Contract (BitVec 32 × Ptr × BitVec 64) (BitVec 64) where
  pre := fun _ _ => True
  post := fun args before r after => ∃ h, OpenAt args.1 before h ∧ after.blocks = before.blocks ∧
    ((args.2.2.toNat = 0 ∧ r = 0 ∧ after = before) ∨
     (args.2.2.toNat ≠ 0 ∧ ∃ bytes m1 buf,
       ((loadBytes args.2.1 args.2.2.toNat 1).run before).run = some (.ok (bytes, m1)) ∧
       byteValues? bytes.toList = some buf ∧ r = (m1.host.afterWrite h buf).1 ∧
       after = m1.putEnv .host (m1.host.afterWrite h buf).2))
  frame := fun _ before after => after.blocks = before.blocks
  access := fun args _ entry => some entry.block = args.2.1.block ∧ entry.kind = .read
  failure := fun args before error =>
    (error = .illegal ∧ (NotOpen args.1 before ∨
      ((∃ h, OpenAt args.1 before h) ∧ args.2.2.toNat ≠ 0 ∧
        ((loadBytes args.2.1 args.2.2.toNat 1).run before).run = some (.error .illegal)))) ∨
    (error = .unspecified ∧ (∃ h, OpenAt args.1 before h) ∧ args.2.2.toNat ≠ 0 ∧
      ∃ bytes m1, ((loadBytes args.2.1 args.2.2.toNat 1).run before).run = some (.ok (bytes, m1)) ∧
        byteValues? bytes.toList = none)
  divergence := fun _ _ => False

def writeFootprint : External.Footprint (BitVec 32 × Ptr × BitVec 64) where
  reads := fun args => [External.Region.block args.2.1]
  writes := fun _ => []

theorem writeEvidence :
    writeContract.Holds .total [.illegal, .unspecified] .tracked write ∧
    writeContract.Respects writeFootprint := by
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨fd, p, n⟩ before _
    show match write (fd, p, n) before with | _ => _
    rcases openHandle_cases fd before with ⟨e, hf⟩ | ⟨h, e, hopen⟩
    · simp only [write, e]
      exact ⟨by simp, .inl ⟨rfl, .inl hf⟩⟩
    · simp only [write, e]
      by_cases hn : n.toNat = 0
      · simp only [hn, if_true]
        exact ⟨⟨h, hopen, rfl, .inl ⟨hn, rfl, rfl⟩⟩, rfl, ⟨#[], by simp, by simp⟩,
          fun h => nomatch h⟩
      · simp only [hn, if_false]
        rcases loadBytes_cases p n.toNat 1 before with hl | ⟨b, blk, o, hacc, hl⟩
        · simp only [hl]
          exact ⟨by simp, .inl ⟨rfl, .inr ⟨⟨h, hopen⟩, hn, hl⟩⟩⟩
        · obtain ⟨hb, -⟩ := access_eq hacc
          by_cases hK : blk.kind = .constGlobal
          · -- A read of a `const` global records nothing.
            rw [Mem.readAt_const hK] at hl
            simp only [hl]
            cases hv : byteValues? (blk.bytes.extract o (o + n.toNat)).toList with
            | none => exact ⟨by simp, .inr ⟨rfl, ⟨h, hopen⟩, hn, _, _, hl, hv⟩⟩
            | some buf =>
              exact ⟨⟨h, hopen, rfl, .inr ⟨hn, _, _, buf, hl, hv, rfl, rfl⟩⟩, rfl,
                ⟨#[], by simp, fun _ mem => by simp at mem⟩,
                fun h => nomatch h⟩
          rw [Mem.readAt_of_ne hK] at hl
          simp only [hl]
          cases hv : byteValues? (blk.bytes.extract o (o + n.toNat)).toList with
          | none => exact ⟨by simp, .inr ⟨rfl, ⟨h, hopen⟩, hn, _, _, hl, hv⟩⟩
          | some buf =>
            refine ⟨⟨h, hopen, rfl, .inr ⟨hn, _, _, buf, hl, hv, rfl, rfl⟩⟩, rfl,
              ⟨#[_], rfl, fun entry mem => ?_⟩,
              fun h => nomatch h⟩
            simp only [List.mem_singleton] at mem
            subst mem
            exact ⟨hb.symm, rfl⟩
  · intro args _ entry ⟨hblock, hkind⟩
    exact .inr ⟨by simp [writeFootprint, External.Region.block, hblock],
      by simp [hkind, AccessKind.isWrite]⟩
  · intro args before after _ frame b _
    rw [frame]

def readContract : External.Contract (BitVec 32 × Ptr × BitVec 64) (BitVec 64) where
  pre := fun _ _ => True
  post := fun args before r after => ∃ h, OpenAt args.1 before h ∧
    ((args.2.2.toNat = 0 ∧ r = 0 ∧ after = before) ∨
     (args.2.2.toNat ≠ 0 ∧ after.host = (before.host.afterRead h args.2.2.toNat).2 ∧
      match (before.host.afterRead h args.2.2.toNat).1 with
      | .error e => r = errReturn e ∧
        after = before.putEnv .host (before.host.afterRead h args.2.2.toNat).2
      | .ok bytes => r = BitVec.ofNat 64 bytes.length ∧
        ((bytes = [] ∧ after = before.putEnv .host (before.host.afterRead h args.2.2.toNat).2) ∨
         (bytes ≠ [] ∧ ((storeBytes args.2.1 1 (received bytes)).run
            (before.putEnv .host (before.host.afterRead h args.2.2.toNat).2)).run =
          some (.ok ((), after))))))
  frame := fun args before after =>
    ∀ b, some b ≠ args.2.1.block → after.blocks[b]? = before.blocks[b]?
  access := fun args _ entry => some entry.block = args.2.1.block ∧ entry.kind = .write
  failure := fun args before error => error = .illegal ∧ (NotOpen args.1 before ∨
    ∃ h bytes, OpenAt args.1 before h ∧ args.2.2.toNat ≠ 0 ∧
      (before.host.afterRead h args.2.2.toNat).1 = .ok bytes ∧ bytes ≠ [] ∧
      ((storeBytes args.2.1 1 (received bytes)).run
        (before.putEnv .host (before.host.afterRead h args.2.2.toNat).2)).run = some (.error .illegal))
  divergence := fun _ _ => False

def readFootprint : External.Footprint (BitVec 32 × Ptr × BitVec 64) where
  reads := fun _ => []
  writes := fun args => [External.Region.block args.2.1]

theorem readEvidence :
    readContract.Holds .total [.illegal] .tracked read ∧ readContract.Respects readFootprint := by
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨fd, p, n⟩ before _
    show match read (fd, p, n) before with | _ => _
    rcases openHandle_cases fd before with ⟨e, hf⟩ | ⟨h, e, hopen⟩
    · simp only [read, e]
      exact ⟨by simp, rfl, .inl hf⟩
    · simp only [read, e]
      by_cases hn : n.toNat = 0
      · simp only [hn, if_true]
        exact ⟨⟨h, hopen, .inl ⟨hn, rfl, rfl⟩⟩, fun _ _ => rfl, ⟨#[], by simp, by simp⟩,
          fun h => nomatch h⟩
      · simp only [hn, if_false]
        cases hr : (before.host.afterRead h n.toNat).1 with
        | error e =>
          refine ⟨⟨h, hopen, .inr ⟨hn, rfl, ?_⟩⟩, fun _ _ => rfl, ⟨#[], by simp, by simp⟩,
            fun h => nomatch h⟩
          (try simp only [hr])
          exact ⟨by trivial, by trivial⟩
        | ok bytes =>
          by_cases he : bytes.isEmpty = true
          · simp only [he, if_true]
            refine ⟨⟨h, hopen, .inr ⟨hn, rfl, ?_⟩⟩, fun _ _ => rfl, ⟨#[], by simp, by simp⟩,
              fun h => nomatch h⟩
            obtain rfl := List.isEmpty_iff.mp he
            (try simp only [hr])
            exact ⟨by trivial, .inl ⟨by trivial, by trivial⟩⟩
          · simp only [he, if_false]
            rcases storeBytes_cases p 1 (received bytes)
                { before with host := (before.host.afterRead h n.toNat).2 }
              with hs | ⟨b, blk, o, hacc, hs⟩
            · simp only [hs]
              exact ⟨by simp, rfl, .inr ⟨h, bytes, hopen, hn, hr, fun e => he (by simp [e]), hs⟩⟩
            · simp only [hs]
              obtain ⟨hb, -⟩ := access_eq hacc
              have hne : bytes ≠ [] := fun e => he (by simp [e])
              refine ⟨⟨h, hopen, .inr ⟨hn, rfl, by
                (try simp only [hr]); exact ⟨by trivial, .inr ⟨hne, hs⟩⟩⟩⟩, ?_,
                ⟨#[_], rfl, fun entry mem => ?_⟩, fun h => nomatch h⟩
              · intro b' hne
                have : b ≠ b' := fun e => hne (e ▸ hb.symm)
                simp only [Mem.write, Mem.recordAt, Array.set!_eq_setIfInBounds,
                  Array.getElem?_setIfInBounds_ne this]
              · simp only [List.mem_singleton] at mem
                subst mem
                exact ⟨hb.symm, rfl⟩
  · intro args _ entry ⟨hblock, _⟩
    exact .inl (by simp [readFootprint, External.Region.block, hblock])
  · intro args before after _ frame b outside
    exact frame b fun h => outside (by simp [readFootprint, External.Region.block, h])

/-! ## Running the primitives on a known buffer -/

/-- The memory byte of a buffer byte. -/
def enc (x : UInt8) : Byte := .int (BitVec.ofNat 8 x.toNat)

theorem received_eq (bytes : List UInt8) : received bytes = (bytes.map enc).toArray := by
  simp [received, enc]

theorem byteValues?_map (buf : List UInt8) : byteValues? (buf.map enc) = some buf := by
  induction buf with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, enc, byteValues?, ih, Option.map_some]
    congr
    apply UInt8.toNat_inj.mp
    simp

/-- `buf`'s bytes are at `p` (a live block, alignment 1, at or above an OS mapping's first live
offset). -/
def BytesAt (m : Mem) (p : Ptr) (buf : List UInt8) : Prop :=
  ∃ b blk, p.block = some b ∧ m.blocks[b]? = some blk ∧ blk.live ∧ 0 ≤ p.off ∧
    p.off.toNat + buf.length ≤ blk.bytes.size ∧
    (blk.bytes.toList.drop p.off.toNat).take buf.length = buf.map enc ∧
    blk.kind.mappedLo ≤ p.off.toNat

theorem BytesAt.blocks {m m' : Mem} {p : Ptr} {buf : List UInt8} (h : BytesAt m p buf)
    (e : m'.blocks = m.blocks) : BytesAt m' p buf := by
  obtain ⟨b, blk, hb, hblk, rest⟩ := h
  exact ⟨b, blk, hb, e ▸ hblk, rest⟩

/-- The bytes from `i` on, `k` of them. -/
theorem BytesAt.sub {m : Mem} {p : Ptr} {buf : List UInt8} (h : BytesAt m p buf) (i k : Nat)
    (hik : i + k ≤ buf.length) (hi64 : i < 2 ^ 64) :
    BytesAt m (p.elem 1 (BitVec.ofNat 64 i)) ((buf.drop i).take k) := by
  obtain ⟨b, blk, hb, hblk, hl, h0, hn, hbytes, hlo⟩ := h
  have hi : (BitVec.ofNat 64 i).toNat = i := by simp; omega
  have hoff : (p.elem 1 (BitVec.ofNat 64 i)).off = p.off + i := by simp [Ptr.elem, Ptr.add, hi]
  have hlen : ((buf.drop i).take k).length = k := by simp; omega
  refine ⟨b, blk, hb, hblk, hl, by rw [hoff]; omega, by rw [hoff, hlen]; omega, ?_,
    by rw [hoff]; omega⟩
  rw [hoff, hlen]
  have ht : (p.off + i).toNat = p.off.toNat + i := by omega
  rw [ht, ← List.drop_drop, List.map_take, List.map_drop, ← hbytes, List.drop_take]
  rw [List.take_take]
  congr 1
  omega

theorem BytesAt.take {m : Mem} {p : Ptr} {buf : List UInt8} (h : BytesAt m p buf) (k : Nat) :
    BytesAt m p (buf.take k) := by
  obtain ⟨b, blk, hb, hblk, hl, h0, hn, hbytes, hlo⟩ := h
  refine ⟨b, blk, hb, hblk, hl, h0, by simp; omega, ?_, hlo⟩
  rw [List.map_take, ← hbytes]
  simp [List.take_take, Nat.min_comm]

theorem BytesAt.drop {m : Mem} {p : Ptr} {buf : List UInt8} (h : BytesAt m p buf) (i : Nat)
    (hi : i ≤ buf.length) (hi64 : i < 2 ^ 64) :
    BytesAt m (p.elem 1 (BitVec.ofNat 64 i)) (buf.drop i) := by
  have := h.sub i (buf.length - i) (by omega) hi64
  rwa [List.take_of_length_le (by simp)] at this

/-- Forming the pointer to byte `i ≤ buf.length` of `buf` (`ptr_add`, `slice_elem_ptr`; one past
the end included) succeeds and leaves memory as it is (`ptrProject`, MM-3). -/
theorem BytesAt.ptrProject_run {m : Mem} {p : Ptr} {buf : List UInt8} (h : BytesAt m p buf) (i : Nat)
    (hi : i ≤ buf.length) (hi64 : i < 2 ^ 64) :
    (ptrProject p (·.elem 1 (BitVec.ofNat 64 i))).run m = pure (p.elem 1 (BitVec.ofNat 64 i), m) := by
  obtain ⟨b, blk, hb, hblk, -, h0, hn, -, -⟩ := h
  have hi' : (BitVec.ofNat 64 i).toNat = i := by simp; omega
  have hoff : (p.elem 1 (BitVec.ofNat 64 i)).off = p.off + i := by simp [Ptr.elem, Ptr.add, hi']
  have hblock : (p.elem 1 (BitVec.ofNat 64 i)).block = p.block := rfl
  exact Zig.ptrProject_run (·.elem 1 (BitVec.ofNat 64 i)) hblock (inBounds_of hb hblk h0 (by omega))
    (inBounds_of (hblock.trans hb) hblk (by rw [hoff]; omega) (by rw [hoff]; omega))

theorem BytesAt.access {m : Mem} {p : Ptr} {buf : List UInt8} (h : BytesAt m p buf) :
    ∃ b blk, m.access p buf.length 1 = pure (b, blk, p.off.toNat) ∧
      blk.bytes.extract p.off.toNat (p.off.toNat + buf.length) = received buf := by
  obtain ⟨b, blk, hb, hblk, hl, h0, hn, hbytes, hlo⟩ := h
  refine ⟨b, blk, access_of hb hblk hl h0 (by omega) (Nat.mod_one _) hlo, ?_⟩
  rw [received_eq]
  apply Array.ext'
  simp [Array.toList_extract, ← hbytes]

/-- `write` of a whole buffer on an open handle, single-threaded. -/
theorem write_run {m : Mem} {fd : BitVec 32} {h : Handle} {p : Ptr} {buf : List UInt8}
    (ho : OpenAt fd m h) (hb : BytesAt m p buf) (hne : buf ≠ []) (hlen : buf.length < 2 ^ 64)
    (hst : m.SingleThread) :
    ∃ m1 : Mem, write (fd, p, BitVec.ofNat 64 buf.length) m =
        pure ((m.host.afterWrite h buf).1, { m1 with host := (m.host.afterWrite h buf).2 }) ∧
      m1.blocks = m.blocks ∧ m1.host = m.host ∧ m1.SingleThread := by
  obtain ⟨b, blk, hacc, hext⟩ := hb.access
  have hn : (BitVec.ofNat 64 buf.length).toNat = buf.length := by simp; omega
  have hpos : buf.length ≠ 0 := by simpa using hne
  have hoh : (openHandle fd m).run = some (.ok h) := by
    simp [openHandle, ho.1, ho.2]
  have hl := loadBytes_read (kind := .read) hacc (fun _ => rfl) (noRace_of_singleThread hst _ _ _ _)
  refine ⟨m.readAt blk b p.off.toNat buf.length .read, ?_, Mem.readAt_blocks, Mem.readAt_host,
    singleThread_readAt hst _ _ _ _ _⟩
  simp only [write, hoh, hn, hpos, if_false]
  rw [hl]
  simp [ExceptT.run, pure, ExceptT.pure, ExceptT.mk, hext, received_eq, byteValues?_map]
  try rfl

/-- The buffer at `p` has room for `k` bytes and may be written. -/
def WritableAt (m : Mem) (p : Ptr) (k : Nat) : Prop :=
  ∃ b blk, p.block = some b ∧ m.blocks[b]? = some blk ∧ blk.live ∧ 0 ≤ p.off ∧
    p.off.toNat + k ≤ blk.bytes.size ∧ blk.kind ≠ .constGlobal ∧ blk.kind.mappedLo ≤ p.off.toNat

/-- The raw return of a `read` result. -/
def readRet : Except IoError (List UInt8) → BitVec 64
  | .ok bytes => BitVec.ofNat 64 bytes.length
  | .error e => errReturn e

theorem received_size (bytes : List UInt8) : (received bytes).size = bytes.length := by
  simp [received]

/-- `read` of at most `k > 0` bytes into a writable buffer on an open handle, single-threaded:
the raw result, the new host, and on success the received bytes are in the buffer. -/
theorem read_run {m : Mem} {fd : BitVec 32} {h : Handle} {p : Ptr} {k : Nat}
    {errs : List IoError} (hc : Contract m.host.ops errs) (ho : OpenAt fd m h)
    (hw : WritableAt m p k) (hk0 : k ≠ 0) (hk : k < 2 ^ 64) (hst : m.SingleThread) :
    ∃ m' : Mem, read (fd, p, BitVec.ofNat 64 k) m = pure (readRet (m.host.afterRead h k).1, m') ∧
      m'.host = (m.host.afterRead h k).2 ∧ m'.SingleThread ∧
      (∀ bytes, (m.host.afterRead h k).1 = .ok bytes → BytesAt m' p bytes) := by
  obtain ⟨b, blk, hb, hblk, hl, h0, hn, hK, hlo⟩ := hw
  have hkn : (BitVec.ofNat 64 k).toNat = k := by simp; omega
  have hoh : (openHandle fd m).run = some (.ok h) := by simp [openHandle, ho.1, ho.2]
  simp only [read, hoh, hkn, hk0, if_false]
  unfold Host.afterRead
  cases hr : m.host.ops.read m.host.env h k with
  | mk r s' =>
    cases r with
    | error e => exact ⟨_, rfl, rfl, hst, fun _ h => nomatch h⟩
    | ok bytes =>
      have hbound := hc.readBound m.host.env h k bytes s' ho.2 (by rw [hr])
      by_cases he : bytes = []
      · subst he
        refine ⟨_, rfl, rfl, hst, fun bytes' hb' => ?_⟩
        cases hb'
        exact ⟨b, blk, hb, hblk, hl, h0, by simp; omega, by simp, hlo⟩
      · have hne : bytes.isEmpty = false := by simpa using he
        simp only [hne, Bool.false_eq_true, ite_false]
        let m1 : Mem := { m with host := ⟨m.host.ops, s', m.host.log ++ [.received h bytes]⟩ }
        have hsz := received_size bytes
        have hacc : m1.access p (received bytes).size 1 = pure (b, blk, p.off.toNat) :=
          access_of hb hblk hl h0 (by rw [hsz]; omega) (Nat.mod_one _) hlo
        have hst1 : m1.SingleThread := hst
        have hs := storeBytes_run (kind := .write) hacc hK (noRace_of_singleThread hst1 _ _ _ _)
        rw [hs]
        refine ⟨_, rfl, rfl,
          singleThread_write (singleThread_recordAt hst1 _ _ _ _) _ _ _ _, fun bytes' hb' => ?_⟩
        cases hb'
        have hlt : b < m.blocks.size := (Array.getElem?_eq_some_iff.mp hblk).1
        have hfit : p.off.toNat + (received bytes).size ≤ blk.bytes.size := by rw [hsz]; omega
        refine ⟨b, { blk with bytes := writeBytes blk.bytes p.off.toNat (received bytes) }, hb, ?_, hl,
          h0, ?_, ?_, hlo⟩
        · simp only [Mem.write, Mem.recordAt, Array.set!_eq_setIfInBounds]
          exact Array.getElem?_setIfInBounds_self_of_lt hlt
        · rw [writeBytes_size _ _ _ hfit]; omega
        · have hx := extract_writeBytes blk.bytes p.off.toNat (received bytes) hfit
          rw [hsz] at hx
          have := congrArg Array.toList hx
          rw [Array.toList_extract] at this
          rw [received_eq] at this ⊢
          simpa [List.extract] using this
/-- **The write contract's success post is reached** (it is not vacuous): `write` of a whole
owned, defined buffer on an open handle, single-threaded, succeeds and meets the post. -/
theorem writeContract_reached {m : Mem} {fd : BitVec 32} {h : Handle} {p : Ptr} {buf : List UInt8}
    (ho : OpenAt fd m h) (hb : BytesAt m p buf) (hne : buf ≠ []) (hlen : buf.length < 2 ^ 64)
    (hst : m.SingleThread) :
    ∃ r after, write (fd, p, BitVec.ofNat 64 buf.length) m = pure (r, after) ∧
      writeContract.post (fd, p, BitVec.ofNat 64 buf.length) m r after := by
  obtain ⟨m1, hrun, -⟩ := write_run ho hb hne hlen hst
  exact ⟨_, _, hrun, External.Contract.success writeContract writeEvidence.1 trivial hrun⟩

/-- **The read contract's success post is reached** (it is not vacuous): `read` of at most
`k > 0` bytes into a writable buffer on an open handle, single-threaded, succeeds and meets it. -/
theorem readContract_reached {m : Mem} {fd : BitVec 32} {h : Handle} {p : Ptr} {k : Nat}
    {errs : List IoError} (hc : Contract m.host.ops errs) (ho : OpenAt fd m h)
    (hw : WritableAt m p k) (hk0 : k ≠ 0) (hk : k < 2 ^ 64) (hst : m.SingleThread) :
    ∃ r after, read (fd, p, BitVec.ofNat 64 k) m = pure (r, after) ∧
      readContract.post (fd, p, BitVec.ofNat 64 k) m r after := by
  obtain ⟨m', hrun, -⟩ := read_run hc ho hw hk0 hk hst
  exact ⟨_, _, hrun, External.Contract.success readContract readEvidence.1 trivial hrun⟩

/-- `close` of an open descriptor. -/
theorem close_ok {m : Mem} {fd : BitVec 32} {h : Handle} (ho : OpenAt fd m h) :
    close fd m = pure (0, { m with host := m.host.afterClose h }) := by
  have hoh : (openHandle fd m).run = some (.ok h) := by simp [openHandle, ho.1, ho.2]
  simp only [close, hoh]

/-- **`write` of loaded, defined bytes**, read off its contract (`writeEvidence`): on an open
handle, `n ≠ 0` bytes at `p` that load to the defined bytes `buf` give the request's result and
the loaded memory with the host after the request. -/
theorem write_ok {m m1 : Mem} {fd : BitVec 32} {h : Handle} {p : Ptr} {n : Nat}
    {bytes : Array Byte} {buf : List UInt8} (ho : OpenAt fd m h) (hn : n ≠ 0) (hn64 : n < 2 ^ 64)
    (hl : ((loadBytes p n 1).run m).run = some (.ok (bytes, m1)))
    (hb : byteValues? bytes.toList = some buf) :
    write (fd, p, BitVec.ofNat 64 n) m =
      pure ((m1.host.afterWrite h buf).1, m1.putEnv .host (m1.host.afterWrite h buf).2) := by
  have hN : (BitVec.ofNat 64 n).toNat = n := by simp [Nat.mod_eq_of_lt hn64]
  have hev := writeEvidence.1 (fd, p, BitVec.ofNat 64 n) m trivial
  revert hev
  rcases hw : write (fd, p, BitVec.ofNat 64 n) m with _ | e | ⟨v, after⟩
  · rintro ⟨ht, -⟩; cases ht
  · rintro ⟨-, ⟨-, hno | ⟨-, -, hle⟩⟩ | ⟨-, -, -, bytes', m1', hl', hv'⟩⟩
    · have hc := hno h ho.1
      rw [ho.2] at hc
      cases hc
    · simp only [hN] at hle
      rw [hl] at hle
      cases hle
    · simp only [hN] at hl'
      rw [hl] at hl'
      cases hl'
      rw [hb] at hv'
      cases hv'
  · rintro ⟨⟨h', ho', -, hz | ⟨-, bytes', m1', buf', hl', hv', rfl, rfl⟩⟩, -⟩
    · exact absurd (by simpa only [hN] using hz.1) hn
    · obtain rfl : h' = h := Option.some.inj (ho'.1.symm.trans ho.1)
      simp only [hN] at hl'
      rw [hl] at hl'
      cases hl'
      rw [hb] at hv'
      cases hv'
      rfl

/-- **`read` that received bytes**, read off its contract (`readEvidence`): on an open handle,
`n ≠ 0`, received non-empty `bytes` whose store at `p` gives `m2`. -/
theorem read_ok {m m2 : Mem} {fd : BitVec 32} {h : Handle} {p : Ptr} {n : Nat}
    {bytes : List UInt8} (ho : OpenAt fd m h) (hn : n ≠ 0) (hn64 : n < 2 ^ 64)
    (hr : (m.host.afterRead h n).1 = .ok bytes) (hne : bytes ≠ [])
    (hs : ((storeBytes p 1 (received bytes)).run
      (m.putEnv .host (m.host.afterRead h n).2)).run = some (.ok ((), m2))) :
    read (fd, p, BitVec.ofNat 64 n) m = pure (BitVec.ofNat 64 bytes.length, m2) := by
  have hN : (BitVec.ofNat 64 n).toNat = n := by simp [Nat.mod_eq_of_lt hn64]
  have hev := readEvidence.1 (fd, p, BitVec.ofNat 64 n) m trivial
  revert hev
  rcases hw : read (fd, p, BitVec.ofNat 64 n) m with _ | e | ⟨v, after⟩
  · rintro ⟨ht, -⟩; cases ht
  · rintro ⟨-, -, hno | ⟨h', bytes', ho', -, hr', -, hse⟩⟩
    · have hc := hno h ho.1
      rw [ho.2] at hc
      cases hc
    · obtain rfl : h' = h := Option.some.inj (ho'.1.symm.trans ho.1)
      simp only [hN] at hr' hse
      rw [hr] at hr'
      cases hr'
      rw [hs] at hse
      cases hse
  · rintro ⟨⟨h', ho', hz | ⟨-, -, hpost⟩⟩, -⟩
    · exact absurd (by simpa only [hN] using hz.1) hn
    · obtain rfl : h' = h := Option.some.inj (ho'.1.symm.trans ho.1)
      simp only [hN, hr] at hpost
      obtain ⟨rfl, ⟨rfl, -⟩ | ⟨-, hse⟩⟩ := hpost
      · exact absurd rfl hne
      · rw [hs] at hse
        cases hse
        rfl

/-- The bytes a `read` result received (none on an error). -/
def readGot : Except IoError (List UInt8) → List UInt8
  | .ok bytes => bytes
  | .error _ => []

/-- **`read` that received nothing** (an error or no bytes): the raw return and the host after
the request; no byte is stored. -/
theorem read_ok_none {m : Mem} {fd : BitVec 32} {h : Handle} {p : Ptr} {n : Nat}
    (ho : OpenAt fd m h) (hn : n ≠ 0) (hn64 : n < 2 ^ 64)
    (hr : readGot (m.host.afterRead h n).1 = []) :
    read (fd, p, BitVec.ofNat 64 n) m =
      pure (readRet (m.host.afterRead h n).1, m.putEnv .host (m.host.afterRead h n).2) := by
  have hN : (BitVec.ofNat 64 n).toNat = n := by simp [Nat.mod_eq_of_lt hn64]
  have hoh : (openHandle fd m).run = some (.ok h) := by simp [openHandle, ho.1, ho.2]
  simp only [read, hoh, hN, hn, ↓reduceIte]
  revert hr
  cases (m.host.afterRead h n).1 with
  | error e => intro; rfl
  | ok bytes =>
    intro hr
    obtain rfl : bytes = [] := hr
    rfl

/-! ## Vectored I/O (`readv`, `writev`)

`os.linux.readv`/`writev` take an array of `count` iovecs `{ base, len }` (16 bytes each, at
alignment 8, on both 64-bit targets). The kernel reads the iovecs, then gathers (`writev`) or
scatters (`readv`) the bytes they name with one request, so the models load the iovecs and ask
`Ops.write`/`Ops.read` once. -/

/-- Linux's `IOV_MAX` (`UIO_MAXIOV`): a larger iovec count is the kernel's `EINVAL`, here
`.illegal`. -/
def iovMax : Nat := 1024

/-- Bound the entire request by a positive signed result's range. Individual iovecs
may alias, so a bound on each length or on the size of memory is insufficient. -/
def iovByteLimit : Nat := 2 ^ 63 - 1

/-- `iov[i]` of an `iovec`/`iovec_const` array (`{ base: [*]u8, len: usize }`, 16 bytes). -/
def iovAt (iov : Ptr) (i : Nat) : Ptr := iov.add (16 * i)

/-- The non-empty iovecs `iov[i..i+k]` in order, as base and length. Each length is loaded, then
the base unless the length is 0 (the kernel does not touch the base of an empty iovec). A
length exceeding the remaining signed byte budget is rejected before gathering bytes or
asking the host. This includes a negative `isize` and conservatively rejects large sums. -/
def loadIovecs (iov : Ptr) (i room : Nat) : Nat → MemM (List (Ptr × Nat))
  | 0 => pure []
  | k + 1 => do
    let len ← load (BitVec 64) 8 ((iovAt iov i).add 8)
    if room < len.toNat then throw .illegal else do
    let rest ← loadIovecs iov (i + 1) (room - len.toNat) k
    if len.toNat = 0 then pure rest else do
    let base ← load Ptr 8 (iovAt iov i)
    pure ((base, len.toNat) :: rest)

/-- The bytes of the iovecs, concatenated in order (a checked, recorded read of each). -/
def gather : List (Ptr × Nat) → MemM (List Byte)
  | [] => pure []
  | (p, n) :: rest => do
    let bs ← loadBytes p n 1
    let r ← gather rest
    pure (bs.toList ++ r)

/-- `bytes` stored across the iovecs in order, each one filled before the next (a checked,
recorded write of each part); the iovecs after the last byte are not touched. -/
def scatter : List (Ptr × Nat) → List UInt8 → MemM Unit
  | [], bytes => if bytes.isEmpty then pure () else throw .illegal
  | (p, n) :: rest, bytes =>
    if bytes.isEmpty then pure () else do
    storeBytes p 1 (received (bytes.take n))
    scatter rest (bytes.drop n)

-- Reject a response outside ENV-01 before narrowing the count to a machine word.
private def validWriteCount (buf : List UInt8) : Except IoError Nat → Bool
  | .ok n => 0 < n && n ≤ buf.length
  | .error _ => true

/-- `os.linux.writev(fd, iov, count) usize`. The bytes of the `count` iovecs at `iov`,
concatenated in order, are offered to `Ops.write` as one request (as in `write`, no bytes at all
return 0 without a request). More than `iovMax` iovecs is `.illegal`. -/
def writev (args : BitVec 32 × Ptr × BitVec 64) : MemM (BitVec 64) := fun m =>
  match (openHandle args.1 m).run with
  | some (.ok h) =>
    if iovMax < args.2.2.toNat then throw .illegal else
    match (loadIovecs args.2.1 0 iovByteLimit args.2.2.toNat >>= gather) m with
    | some (.ok (bytes, m1)) =>
      if bytes.isEmpty then pure (0, m1) else
      match byteValues? bytes with
      | some buf =>
        if validWriteCount buf (m1.host.ops.write m1.host.env h buf).1 then
          let out := m1.host.afterWrite h buf
          pure (out.1, { m1 with host := out.2 })
        else throw .illegal
      | none => throw .unspecified
    | some (.error e) => throw e
    | none => ExceptT.mk none
  | _ => throw .illegal

/-- `os.linux.readv(fd, iov, count) usize`. `Ops.read` is asked once for at most the sum of the
lengths of the `count` iovecs at `iov`, and the received bytes are stored across the iovecs in
order (`scatter`; as in `read`, a zero sum returns 0 without a request). More than `iovMax`
iovecs is `.illegal`. -/
def readv (args : BitVec 32 × Ptr × BitVec 64) : MemM (BitVec 64) := fun m =>
  match (openHandle args.1 m).run with
  | some (.ok h) =>
    if iovMax < args.2.2.toNat then throw .illegal else
    match loadIovecs args.2.1 0 iovByteLimit args.2.2.toNat m with
    | some (.ok (iovs, m1)) =>
      let total := (iovs.map (·.2)).sum
      if total = 0 then pure (0, m1) else
      let m2 := { m1 with host := (m1.host.afterRead h total).2 }
      match (m1.host.afterRead h total).1 with
      | .error e => pure (errReturn e, m2)
      | .ok bytes =>
        match scatter iovs bytes m2 with
        | some (.ok ((), m3)) => pure (BitVec.ofNat 64 bytes.length, m3)
        | some (.error e) => throw e
        | none => ExceptT.mk none
    | some (.error e) => throw e
    | none => ExceptT.mk none
  | _ => throw .illegal

/-! ### The parts as step contracts (`External.Contract.ofStep`) -/

/-- The safety errors of the vectored models. -/
abbrev iovErrors : List Error := [.illegal, .unspecified]

/-- Reads only: the blocks and the host stay, and every recorded access is a read. -/
abbrev readsOnly (α : Type) : External.Contract Unit α :=
  External.Contract.ofStep (fun m m' => m'.blocks = m.blocks ∧ m'.host = m.host)
    (·.kind = .read)

/-- A block without its bytes: what a store keeps. -/
def blockShape (blk : Block) : Block := { blk with bytes := #[] }

/-- Byte accesses only: the host and every block but its bytes stay, and every recorded access
is a read or a write. -/
abbrev bytesOnly (α : Type) : External.Contract Unit α :=
  External.Contract.ofStep
    (fun m m' => m'.host = m.host ∧
      ∀ b : BlockId, (m'.blocks[b]?).map blockShape = (m.blocks[b]?).map blockShape)
    (fun e => e.kind = .read ∨ e.kind = .write)

theorem readsOnly_trans (m1 m2 m3 : Mem) :
    (m2.blocks = m1.blocks ∧ m2.host = m1.host) → (m3.blocks = m2.blocks ∧ m3.host = m2.host) →
      m3.blocks = m1.blocks ∧ m3.host = m1.host :=
  fun ⟨b1, h1⟩ ⟨b2, h2⟩ => ⟨b2.trans b1, h2.trans h1⟩

theorem bytesOnly_trans (m1 m2 m3 : Mem) :
    (m2.host = m1.host ∧ ∀ b : BlockId,
      (m2.blocks[b]?).map blockShape = (m1.blocks[b]?).map blockShape) →
    (m3.host = m2.host ∧ ∀ b : BlockId,
      (m3.blocks[b]?).map blockShape = (m2.blocks[b]?).map blockShape) →
    m3.host = m1.host ∧ ∀ b : BlockId,
      (m3.blocks[b]?).map blockShape = (m1.blocks[b]?).map blockShape :=
  fun ⟨h1, b1⟩ ⟨h2, b2⟩ => ⟨h2.trans h1, fun b => (b2 b).trans (b1 b)⟩

theorem readsOnly_bytesOnly {α : Type} {impl : Unit → MemM α}
    (h : (readsOnly α).Holds .total iovErrors .tracked impl) :
    (bytesOnly α).Holds .total iovErrors .tracked impl :=
  External.Contract.ofStep_mono (fun _ _ ⟨hb, hh⟩ => ⟨hh, fun b => by rw [hb]⟩)
    (fun _ => .inl) (fun _ => id) h

theorem readsOnly_loadBytes (p : Ptr) (n a : Nat) :
    (readsOnly _).Holds .total iovErrors .tracked fun _ => loadBytes p n a := by
  intro _ m _
  dsimp only
  rcases loadBytes_cases p n a m with h | ⟨b, blk, o, -, h⟩
  · rw [show loadBytes p n a .read m = _ from h]; exact ⟨by simp, trivial⟩
  · rw [show loadBytes p n a .read m = _ from h]
    by_cases hK : blk.kind = .constGlobal
    · rw [Mem.readAt_const hK]
      exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨#[], by simp, by simp⟩, fun h => nomatch h⟩
    · rw [Mem.readAt_of_ne hK]
      exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨#[FootprintEntry.mk m.current
        ((m.clocks[m.current]!).bump m.current) b o n .read], by simp [Mem.recordAt],
        fun e he => by simp at he; subst he; rfl⟩, fun h => nomatch h⟩

theorem readsOnly_load {α : Type} [Enc α] (hd : DecodeErrors α) (al : Nat) (p : Ptr) :
    (readsOnly α).Holds .total iovErrors .tracked fun _ => load α al p := by
  unfold load
  refine External.Contract.ofStep_bind readsOnly_trans
    (External.Contract.ofStep_mono (fun _ _ => id) (fun _ => id) (fun _ => id)
      (readsOnly_loadBytes p (Enc.size α) al)) fun bs => ?_
  intro _ m _
  obtain ⟨hn, he⟩ := decodeLoad_errors hd m.blocks bs
  simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, liftM, monadLift,
    MonadLift.monadLift, StateT.lift, ExceptT.run, ExceptT.bind, ExceptT.mk, pure,
    ExceptT.pure] at hn he ⊢
  simp only [Option.bind_some, ExceptT.bindCont]
  revert hn he
  rcases (decodeLoad m.blocks bs : Option (Except Error α)) with _ | e | x
  · intro hn; exact absurd rfl hn
  · intro _ he; exact ⟨by rcases he e rfl with rfl | rfl <;> simp, trivial⟩
  · intro _ _; exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨#[], by simp, by simp⟩, fun h => nomatch h⟩

theorem readsOnly_loadIovecs (iov : Ptr) : ∀ k i room,
    (readsOnly _).Holds .total iovErrors .tracked fun _ => loadIovecs iov i room k
  | 0, _, _ => External.Contract.ofStep_pure (fun _ => ⟨rfl, rfl⟩) _ _
  | k + 1, i, room => by
    unfold loadIovecs
    refine External.Contract.ofStep_bind readsOnly_trans
      (readsOnly_load (decodeErrors_int 64) _ _) fun len => ?_
    refine External.Contract.ofStep_ite (External.Contract.ofStep_throw (by simp)) ?_
    refine External.Contract.ofStep_bind readsOnly_trans
      (readsOnly_loadIovecs iov k (i + 1) (room - len.toNat)) fun rest => ?_
    refine External.Contract.ofStep_ite
      (External.Contract.ofStep_pure (fun _ => ⟨rfl, rfl⟩) _ _) ?_
    exact External.Contract.ofStep_bind readsOnly_trans (readsOnly_load decodeErrors_ptr _ _)
      fun _ => External.Contract.ofStep_pure (fun _ => ⟨rfl, rfl⟩) _ _

theorem readsOnly_gather : ∀ iovs,
    (readsOnly _).Holds .total iovErrors .tracked fun _ => gather iovs
  | [] => External.Contract.ofStep_pure (fun _ => ⟨rfl, rfl⟩) _ _
  | (p, n) :: rest =>
    External.Contract.ofStep_bind readsOnly_trans (readsOnly_loadBytes p n 1) fun _ =>
      External.Contract.ofStep_bind readsOnly_trans (readsOnly_gather rest) fun _ =>
        External.Contract.ofStep_pure (fun _ => ⟨rfl, rfl⟩) _ _

theorem bytesOnly_storeBytes (p : Ptr) (a : Nat) (bs : Array Byte) :
    (bytesOnly _).Holds .total iovErrors .tracked fun _ => storeBytes p a bs := by
  intro _ m _
  dsimp only
  rcases storeBytes_cases p a bs m with h | ⟨b, blk, o, hacc, h⟩
  · rw [show storeBytes p a bs .write m = _ from h]; exact ⟨by simp, trivial⟩
  · rw [show storeBytes p a bs .write m = _ from h]
    have hblk := (access_eq hacc).2.1
    have hlt : b < m.blocks.size := (Array.getElem?_eq_some_iff.mp hblk).1
    have hshape : ∀ b' : BlockId,
        (((m.recordAt b o bs.size .write).write b blk o bs).blocks[b']?).map blockShape =
          (m.blocks[b']?).map blockShape := by
      intro b'
      simp only [Mem.write, Mem.recordAt, Array.set!_eq_setIfInBounds]
      by_cases hb : b = b'
      · subst hb
        rw [Array.getElem?_setIfInBounds_self_of_lt hlt, hblk]
        rfl
      · rw [Array.getElem?_setIfInBounds_ne hb]
    exact ⟨⟨rfl, hshape⟩, ⟨rfl, hshape⟩, ⟨#[FootprintEntry.mk m.current
      ((m.clocks[m.current]!).bump m.current) b o bs.size .write], by simp [Mem.write, Mem.recordAt],
      fun e he => by simp at he; subst he; exact .inr rfl⟩, fun h => nomatch h⟩

theorem bytesOnly_scatter : ∀ iovs bytes,
    (bytesOnly _).Holds .total iovErrors .tracked fun _ => scatter iovs bytes
  | [], bytes => by
    unfold scatter
    exact External.Contract.ofStep_ite
      (External.Contract.ofStep_pure (fun _ => ⟨rfl, fun _ => rfl⟩) _ _)
      (External.Contract.ofStep_throw (by simp))
  | (p, n) :: rest, bytes => by
    unfold scatter
    exact External.Contract.ofStep_ite
      (External.Contract.ofStep_pure (fun _ => ⟨rfl, fun _ => rfl⟩) _ _)
      (External.Contract.ofStep_bind bytesOnly_trans (bytesOnly_storeBytes p 1 _) fun _ =>
        bytesOnly_scatter rest _)

/-! ### Registry evidence of `writev` and `readv`

Both are bound like `write`/`read` (`termination: total`, `effects: tracked`), but declare no
footprint: the bytes they access are named by the iovecs in memory, not by an argument
(`docs/external-models.md`, footprints), so a concurrent program cannot call them (EXT-04). -/

def writevContract : External.Contract (BitVec 32 × Ptr × BitVec 64) (BitVec 64) where
  pre := fun _ _ => True
  post := fun args before r after => ∃ h, OpenAt args.1 before h ∧ after.blocks = before.blocks ∧
    ((r = 0 ∧ after.host = before.host) ∨ (∃ buf, (r, after.host) = before.host.afterWrite h buf))
  frame := fun _ before after => after.blocks = before.blocks
  access := fun _ _ entry => entry.kind = .read
  failure := fun args before error => (error = .illegal ∨ error = .unspecified) ∧
    (NotOpen args.1 before ∨ args.2.2.toNat ≠ 0)
  divergence := fun _ _ => False

theorem writevEvidence : writevContract.Holds .total iovErrors .tracked writev := by
  intro ⟨fd, iov, n⟩ before _
  show match writev (fd, iov, n) before with | _ => _
  rcases openHandle_cases fd before with ⟨e, hf⟩ | ⟨h, e, hopen⟩
  · simp only [writev, e]
    exact ⟨by simp, .inl rfl, .inl hf⟩
  · simp only [writev, e]
    by_cases hmax : iovMax < n.toNat
    · simp only [hmax, ↓reduceIte]
      exact ⟨by simp, .inl rfl, .inr (show n.toNat ≠ 0 by unfold iovMax at hmax; omega)⟩
    simp only [hmax, ↓reduceIte]
    by_cases hn : n.toNat = 0
    · have hrun : (loadIovecs iov 0 iovByteLimit n.toNat >>= gather) before = some (.ok ([], before)) := by
        rw [hn]; rfl
      rw [hrun]
      exact ⟨⟨h, hopen, rfl, .inl ⟨rfl, rfl⟩⟩, rfl, ⟨#[], by simp, by simp⟩, fun h => nomatch h⟩
    have hr := External.Contract.ofStep_bind readsOnly_trans (readsOnly_loadIovecs iov n.toNat 0 iovByteLimit)
      readsOnly_gather () before trivial
    dsimp only at hr
    revert hr
    rcases ((loadIovecs iov 0 iovByteLimit n.toNat >>= gather) before :
        Option (Except Error (List Byte × Mem))) with _ | e | ⟨bytes, m1⟩
    · exact fun h => nomatch h.1
    · rintro ⟨he, -⟩
      exact ⟨he, by simpa using he, .inr hn⟩
    · rintro ⟨⟨hb, hh⟩, -, ⟨d, hd, hk⟩, -⟩
      dsimp only
      by_cases hemp : bytes.isEmpty = true
      · simp only [hemp, ↓reduceIte]
        exact ⟨⟨h, hopen, hb, .inl ⟨rfl, hh⟩⟩, hb, ⟨d, hd, hk⟩, fun h => nomatch h⟩
      simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      cases hv : byteValues? bytes with
      | none => exact ⟨by simp, .inr rfl, .inr hn⟩
      | some buf =>
        by_cases hvw : validWriteCount buf (m1.host.ops.write m1.host.env h buf).1 = true <;>
          simp only [hvw, Bool.false_eq_true, ↓reduceIte]
        · exact ⟨⟨h, hopen, hb, .inr ⟨buf, by rw [hh]⟩⟩, hb, ⟨d, hd, hk⟩, fun h => nomatch h⟩
        · exact ⟨by simp, .inl rfl, .inr hn⟩

def readvContract : External.Contract (BitVec 32 × Ptr × BitVec 64) (BitVec 64) where
  pre := fun _ _ => True
  post := fun args before r after => ∃ h, OpenAt args.1 before h ∧
    ((r = 0 ∧ after.host = before.host) ∨
     (∃ max, max ≠ 0 ∧ after.host = (before.host.afterRead h max).2 ∧
       r = readRet (before.host.afterRead h max).1))
  frame := fun _ before after => ∀ b : BlockId,
    (after.blocks[b]?).map blockShape = (before.blocks[b]?).map blockShape
  access := fun _ _ entry => entry.kind = .read ∨ entry.kind = .write
  failure := fun args before error => (error = .illegal ∨ error = .unspecified) ∧
    (NotOpen args.1 before ∨ args.2.2.toNat ≠ 0)
  divergence := fun _ _ => False

theorem readvEvidence : readvContract.Holds .total iovErrors .tracked readv := by
  intro ⟨fd, iov, n⟩ before _
  show match readv (fd, iov, n) before with | _ => _
  rcases openHandle_cases fd before with ⟨e, hf⟩ | ⟨h, e, hopen⟩
  · simp only [readv, e]
    exact ⟨by simp, .inl rfl, .inl hf⟩
  · simp only [readv, e]
    by_cases hmax : iovMax < n.toNat
    · simp only [hmax, ↓reduceIte]
      exact ⟨by simp, .inl rfl, .inr (show n.toNat ≠ 0 by unfold iovMax at hmax; omega)⟩
    simp only [hmax, ↓reduceIte]
    by_cases hn : n.toNat = 0
    · have hrun : loadIovecs iov 0 iovByteLimit n.toNat before = some (.ok ([], before)) := by
        rw [hn]; rfl
      rw [hrun]
      exact ⟨⟨h, hopen, .inl ⟨rfl, rfl⟩⟩, fun _ => rfl, ⟨#[], by simp, by simp⟩,
        fun h => nomatch h⟩
    have hr := readsOnly_bytesOnly (readsOnly_loadIovecs iov n.toNat 0 iovByteLimit) () before trivial
    revert hr
    rcases (loadIovecs iov 0 iovByteLimit n.toNat before :
        Option (Except Error (List (Ptr × Nat) × Mem))) with _ | e | ⟨iovs, m1⟩
    · exact fun h => nomatch h.1
    · rintro ⟨he, -⟩
      exact ⟨he, by simpa using he, .inr hn⟩
    · rintro ⟨⟨hh, hb⟩, -, ⟨d, hd, hk⟩, -⟩
      dsimp only
      by_cases ht : (iovs.map (·.2)).sum = 0
      · simp only [ht, ↓reduceIte]
        exact ⟨⟨h, hopen, .inl ⟨rfl, hh⟩⟩, hb, ⟨d, hd, hk⟩, fun h => nomatch h⟩
      simp only [ht, ↓reduceIte]
      rw [hh]
      cases hrd : (before.host.afterRead h (iovs.map (·.2)).sum).1 with
      | error e =>
        dsimp only
        exact ⟨⟨h, hopen, .inr ⟨_, ht, rfl, by simp [readRet, hrd]⟩⟩, hb, ⟨d, hd, hk⟩,
          fun h => nomatch h⟩
      | ok bytes =>
        dsimp only
        have h2 := bytesOnly_scatter iovs bytes ()
          { m1 with host := (before.host.afterRead h (iovs.map (·.2)).sum).2 } trivial
        dsimp only at h2
        revert h2
        rcases (scatter iovs bytes
            { m1 with host := (before.host.afterRead h (iovs.map (·.2)).sum).2 } :
            Option (Except Error (Unit × Mem))) with _ | e | ⟨⟨⟩, m3⟩
        · exact fun h => nomatch h.1
        · rintro ⟨he, -⟩
          exact ⟨he, by simpa using he, .inr hn⟩
        · rintro ⟨⟨hh3, hb3⟩, -, ⟨d3, hd3, hk3⟩, -⟩
          refine ⟨⟨h, hopen, .inr ⟨_, ht, hh3, by simp [readRet, hrd]⟩⟩,
            fun b => (hb3 b).trans (hb b), ⟨d ++ d3, by rw [hd3, hd, Array.append_assoc], ?_⟩,
            fun h => nomatch h⟩
          intro e he
          simp only [Array.toList_append, List.mem_append] at he
          exact he.elim (hk e) (hk3 e)

end Zig.Env.Linux
