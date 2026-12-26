import ZigLean.Env
import ZigLean.Mem.Lemmas
import ZigLean.External.Recorded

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

/-- The memory after a call of the host, which is `H` now. The host's state is shared with every
thread and no edge of the C11 model orders its calls, so the caller leaves the SC order
(`Mem.scOff`, ORD-07). -/
def _root_.Zig.Mem.hostStep (m : Mem) (H : Host) : Mem := (m.putEnv .host H).leaveSc true

@[simp] theorem _root_.Zig.Mem.hostStep_footprint (m : Mem) (H : Host) :
    (m.hostStep H).footprint = m.footprint := rfl

@[simp] theorem _root_.Zig.Mem.hostStep_blocks (m : Mem) (H : Host) :
    (m.hostStep H).blocks = m.blocks := rfl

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
    if args.2.2.toNat = 0 then pure (0, m.leaveSc true) else
    match ((loadBytes args.2.1 args.2.2.toNat 1).run m).run with
    | some (.ok (bytes, m1)) =>
      match byteValues? bytes.toList with
      | some buf => pure ((m1.host.afterWrite h buf).1, m1.hostStep (m1.host.afterWrite h buf).2)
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
    if args.2.2.toNat = 0 then pure (0, m.leaveSc true) else
    let m1 := m.hostStep (m.host.afterRead h args.2.2.toNat).2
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
  | some (.ok h) => pure (0, m.hostStep (m.host.afterClose h))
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

theorem OpenAt.run {fd : BitVec 32} {m : Mem} {h : Handle} (ho : OpenAt fd m h) :
    (openHandle fd m).run = some (.ok h) := by
  simp [openHandle, ho.1, ho.2]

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
    after = before.hostStep (before.host.afterClose h)
  frame := fun _ before after => after.blocks = before.blocks ∧ after.footprint = before.footprint
  access := fun _ _ _ => False
  failure := fun fd before error => error = .illegal ∧ NotOpen fd before
  divergence := fun _ _ => False

/-- `close` accesses no memory: the empty footprint, which lets a concurrent program call it
(EXT-04). -/
def closeFootprint : External.Footprint (BitVec 32) where
  reads := fun _ => []
  writes := fun _ => []

theorem closeEvidence :
    closeContract.Holds .total [.illegal] .tracked close ∧ closeContract.Respects closeFootprint := by
  refine ⟨?_, fun _ _ _ h => h.elim, fun _ _ _ _ h b _ => by rw [h.1]⟩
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
    ((args.2.2.toNat = 0 ∧ r = 0 ∧ after = before.leaveSc true) ∨
     (args.2.2.toNat ≠ 0 ∧ ∃ bytes m1 buf,
       ((loadBytes args.2.1 args.2.2.toNat 1).run before).run = some (.ok (bytes, m1)) ∧
       byteValues? bytes.toList = some buf ∧ r = (m1.host.afterWrite h buf).1 ∧
       after = m1.hostStep (m1.host.afterWrite h buf).2))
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
    ((args.2.2.toNat = 0 ∧ r = 0 ∧ after = before.leaveSc true) ∨
     (args.2.2.toNat ≠ 0 ∧ after.host = (before.host.afterRead h args.2.2.toNat).2 ∧
      match (before.host.afterRead h args.2.2.toNat).1 with
      | .error e => r = errReturn e ∧
        after = before.hostStep (before.host.afterRead h args.2.2.toNat).2
      | .ok bytes => r = BitVec.ofNat 64 bytes.length ∧
        ((bytes = [] ∧ after = before.hostStep (before.host.afterRead h args.2.2.toNat).2) ∨
         (bytes ≠ [] ∧ ((storeBytes args.2.1 1 (received bytes)).run
            (before.hostStep (before.host.afterRead h args.2.2.toNat).2)).run =
          some (.ok ((), after))))))
  frame := fun args before after =>
    ∀ b, some b ≠ args.2.1.block → after.blocks[b]? = before.blocks[b]?
  access := fun args _ entry => some entry.block = args.2.1.block ∧ entry.kind = .write
  failure := fun args before error => error = .illegal ∧ (NotOpen args.1 before ∨
    ∃ h bytes, OpenAt args.1 before h ∧ args.2.2.toNat ≠ 0 ∧
      (before.host.afterRead h args.2.2.toNat).1 = .ok bytes ∧ bytes ≠ [] ∧
      ((storeBytes args.2.1 1 (received bytes)).run
        (before.hostStep (before.host.afterRead h args.2.2.toNat).2)).run = some (.error .illegal))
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
                (before.hostStep (before.host.afterRead h n.toNat).2)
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
                  Array.getElem?_setIfInBounds_ne this, Mem.hostStep_blocks]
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

/-- The raw return of a `read` result. -/
def readRet : Except IoError (List UInt8) → BitVec 64
  | .ok bytes => BitVec.ofNat 64 bytes.length
  | .error e => errReturn e

theorem received_size (bytes : List UInt8) : (received bytes).size = bytes.length := by
  simp [received]

/-- `close` of an open descriptor. -/
theorem close_ok {m : Mem} {fd : BitVec 32} {h : Handle} (ho : OpenAt fd m h) :
    close fd m = pure (0, m.hostStep (m.host.afterClose h)) := by
  simp only [close, ho.run]

/-- **`write` of loaded, defined bytes**, read off its contract (`writeEvidence`): on an open
handle, `n ≠ 0` bytes at `p` that load to the defined bytes `buf` give the request's result and
the loaded memory with the host after the request. -/
theorem write_ok {m m1 : Mem} {fd : BitVec 32} {h : Handle} {p : Ptr} {n : Nat}
    {bytes : Array Byte} {buf : List UInt8} (ho : OpenAt fd m h) (hn : n ≠ 0) (hn64 : n < 2 ^ 64)
    (hl : ((loadBytes p n 1).run m).run = some (.ok (bytes, m1)))
    (hb : byteValues? bytes.toList = some buf) :
    write (fd, p, BitVec.ofNat 64 n) m =
      pure ((m1.host.afterWrite h buf).1, m1.hostStep (m1.host.afterWrite h buf).2) := by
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
      (m.hostStep (m.host.afterRead h n).2)).run = some (.ok ((), m2))) :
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
      pure (readRet (m.host.afterRead h n).1, m.hostStep (m.host.afterRead h n).2) := by
  have hN : (BitVec.ofNat 64 n).toNat = n := by simp [Nat.mod_eq_of_lt hn64]
  simp only [read, ho.run, hN, hn, ↓reduceIte]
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

/-- A checked, recorded write access of the whole range of every iovec, which changes no byte. The
kernel may write bytes that a short or failed `readv` does not report, so an unordered access of
another thread to any byte of the ranges is a race. -/
def claimRanges : List (Ptr × Nat) → MemM Unit
  | [] => pure ()
  | (p, n) :: rest => do
    External.claimRange p n .write
    claimRanges rest

/-- The non-empty iovecs of a `readv`, loaded and claimed for writing. -/
def readRanges (iov : Ptr) (count : Nat) : MemM (List (Ptr × Nat)) := do
  let iovs ← loadIovecs iov 0 iovByteLimit count
  claimRanges iovs
  pure iovs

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
      if bytes.isEmpty then pure (0, m1.leaveSc true) else
      match byteValues? bytes with
      | some buf =>
        if validWriteCount buf (m1.host.ops.write m1.host.env h buf).1 then
          let out := m1.host.afterWrite h buf
          pure (out.1, m1.hostStep out.2)
        else throw .illegal
      | none => throw .unspecified
    | some (.error e) => throw e
    | none => ExceptT.mk none
  | _ => throw .illegal

/-- `os.linux.readv(fd, iov, count) usize`. `Ops.read` is asked once for at most the sum of the
lengths of the `count` iovecs at `iov`, and the received bytes are stored across the iovecs in
order (`scatter`; as in `read`, a zero sum returns 0 without a request). Before the request, the
write of every iovec's whole range is recorded (`claimRanges`). More than `iovMax` iovecs is
`.illegal`. -/
def readv (args : BitVec 32 × Ptr × BitVec 64) : MemM (BitVec 64) := fun m =>
  match (openHandle args.1 m).run with
  | some (.ok h) =>
    if iovMax < args.2.2.toNat then throw .illegal else
    match readRanges args.2.1 args.2.2.toNat m with
    | some (.ok (iovs, m1)) =>
      let total := (iovs.map (·.2)).sum
      if total = 0 then pure (0, m1.leaveSc true) else
      let m2 := m1.hostStep (m1.host.afterRead h total).2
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

theorem bytesOnly_recordAccessIn (b : BlockId) (blk : Block) (o n : Nat) :
    (bytesOnly _).Holds .total iovErrors .tracked fun _ => recordAccessIn b blk o n .write := by
  intro _ m _
  dsimp only
  by_cases hK : blk.kind = .constGlobal
  · rw [show recordAccessIn b blk o n .write m = some (.error .illegal) by
      simp [recordAccessIn, hK, AccessKind.isWrite, throw, throwThe, MonadExceptOf.throw,
        ExceptT.mk, liftM, monadLift, MonadLift.monadLift, StateT.lift, bind, ExceptT.bind,
        ExceptT.bindCont]]
    exact ⟨by simp, trivial⟩
  · rw [show recordAccessIn b blk o n .write = recordAccess b o n .write from if_neg hK]
    cases hr : raceCheck m (VClock.bump (m.clocks[m.current]!) m.current) b o n .write with
    | none =>
      rw [show recordAccess b o n .write m = _ from recordAccess_run hr]
      exact ⟨⟨rfl, fun _ => rfl⟩, ⟨rfl, fun _ => rfl⟩, ⟨#[FootprintEntry.mk m.current
        ((m.clocks[m.current]!).bump m.current) b o n .write], by simp,
        fun e he => by simp at he; subst he; exact .inr rfl⟩, fun h => nomatch h⟩
    | some e =>
      have hx : recordAccess b o n .write m = some (.error e) := by
        simp [recordAccess, hr, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
          throw, throwThe, MonadExceptOf.throw, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
          pure, ExceptT.pure, liftM, monadLift, MonadLift.monadLift, StateT.lift]
      rw [hx]
      exact ⟨by simp [raceCheck_illegal' hr], trivial⟩

theorem bytesOnly_claimRange (p : Ptr) (n : Nat) :
    (bytesOnly _).Holds .total iovErrors .tracked fun _ => External.claimRange p n .write := by
  intro u m _
  have hrun : External.claimRange p n .write m = match (m.access p n 1).run with
      | some (.ok (b, blk, o)) => recordAccessIn b blk o n .write m
      | some (.error e) => some (.error e)
      | none => none := by
    rcases access_cases m p n 1 with h | ⟨b, blk, o, h⟩ <;>
      simp [External.claimRange, h, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
        liftM, monadLift, MonadLift.monadLift, StateT.lift, throw, throwThe, MonadExceptOf.throw,
        ExceptT.mk, ExceptT.bind, ExceptT.bindCont, pure, ExceptT.pure, ExceptT.run]
  dsimp only
  rw [hrun]
  rcases access_cases m p n 1 with h | ⟨b, blk, o, h⟩
  · rw [h]; exact ⟨by simp, trivial⟩
  · rw [h]; exact bytesOnly_recordAccessIn b blk o n u m trivial

theorem bytesOnly_claimRanges : ∀ iovs,
    (bytesOnly _).Holds .total iovErrors .tracked fun _ => claimRanges iovs
  | [] => External.Contract.ofStep_pure (fun _ => ⟨rfl, fun _ => rfl⟩) _ _
  | (p, n) :: rest => External.Contract.ofStep_bind bytesOnly_trans (bytesOnly_claimRange p n)
      fun _ => bytesOnly_claimRanges rest

theorem bytesOnly_readRanges (iov : Ptr) (n : Nat) :
    (bytesOnly _).Holds .total iovErrors .tracked fun _ => readRanges iov n :=
  External.Contract.ofStep_bind bytesOnly_trans
    (readsOnly_bytesOnly (readsOnly_loadIovecs iov n 0 iovByteLimit)) fun _ =>
      External.Contract.ofStep_bind bytesOnly_trans (bytesOnly_claimRanges _) fun _ =>
        External.Contract.ofStep_pure (fun _ => ⟨rfl, fun _ => rfl⟩) _ _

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

Both are bound like `write`/`read` (`termination: total`, `effects: tracked`). The bytes they access
are named by the iovecs in memory, not by an argument, so their footprint is `recorded` (EXT-04,
`docs/external-models.md`): `writevBinding` and `readvBinding` also prove that the model records
every access. -/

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
        · exact ⟨⟨h, hopen, hb, .inr ⟨buf, by rw [← hh]; rfl⟩⟩, hb, ⟨d, hd, hk⟩, fun h => nomatch h⟩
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
    · have hrun : readRanges iov n.toNat before = some (.ok ([], before)) := by
        rw [hn]; rfl
      rw [hrun]
      exact ⟨⟨h, hopen, .inl ⟨rfl, rfl⟩⟩, fun _ => rfl, ⟨#[], by simp, by simp⟩,
        fun h => nomatch h⟩
    have hr := bytesOnly_readRanges iov n.toNat () before trivial
    dsimp only at hr
    revert hr
    rcases (readRanges iov n.toNat before :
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
          (m1.hostStep (before.host.afterRead h (iovs.map (·.2)).sum).2) trivial
        dsimp only at h2
        revert h2
        generalize (scatter iovs bytes
            (m1.hostStep (before.host.afterRead h (iovs.map (·.2)).sum).2) :
            Option (Except Error (Unit × Mem))) = z
        rcases z with _ | e | ⟨⟨⟩, m3⟩
        · exact fun h => nomatch h.1
        · rintro ⟨he, -⟩
          exact ⟨he, by simpa using he, .inr hn⟩
        · rintro ⟨⟨hh3, hb3⟩, -, ⟨d3, hd3, hk3⟩, -⟩
          refine ⟨⟨h, hopen, .inr ⟨_, ht, hh3, by simp [readRet, hrd]⟩⟩,
            fun b => (hb3 b).trans (hb b), ⟨d ++ d3, by rw [hd3, Mem.hostStep_footprint, hd, Array.append_assoc], ?_⟩,
            fun h => nomatch h⟩
          intro e he
          simp only [Array.toList_append, List.mem_append] at he
          exact he.elim (hk e) (hk3 e)

/-! ### `writev` and `readv` record what they access (`External.Contract.Recorded`, EXT-04) -/

open Zig.External (RecordedRun)

theorem recorded_loadIovecs (iov : Ptr) : ∀ k i room, RecordedRun (loadIovecs iov i room k)
  | 0, _, _ => .pure _
  | k + 1, i, room => by
    unfold loadIovecs
    exact .bind (.load _ _) fun _ => .ite (.throw _) (.bind (recorded_loadIovecs iov k _ _)
      fun _ => .ite (.pure _) (.bind (.load _ _) fun _ => .pure _))

theorem recorded_gather : ∀ iovs, RecordedRun (gather iovs)
  | [] => .pure _
  | (_, _) :: rest => .bind (.loadBytes _ _ _) fun _ => .bind (recorded_gather rest) fun _ => .pure _

theorem recorded_claimRanges : ∀ iovs, RecordedRun (claimRanges iovs)
  | [] => .pure _
  | (_, _) :: rest => .bind (.claimRange _ _ _) fun _ => recorded_claimRanges rest

theorem recorded_readRanges (iov : Ptr) (n : Nat) : RecordedRun (readRanges iov n) :=
  .bind (recorded_loadIovecs _ _ _ _) fun _ => .bind (recorded_claimRanges _) fun _ => .pure _

theorem recorded_scatter : ∀ iovs bytes, RecordedRun (scatter iovs bytes)
  | [], _ => by unfold scatter; exact .ite (.pure _) (.throw _)
  | (_, _) :: rest, _ => by
    unfold scatter
    exact .ite (.pure _) (.bind (.storeBytes _ _ _) fun _ => recorded_scatter rest _)

/-! The two models as a sequence of steps (`writev_eq`, `readv_eq`): the handle, the table, the bytes,
the request. The evidence here and the rules of the full-state logic
(`ZigLean/Sep/Os/EnvIovec.lean`) follow from the steps. -/

/-- The open handle that `fd` names, as a step. -/
def opened (fd : BitVec 32) : MemM Handle := fun m =>
  match (openHandle fd m).run with
  | some (.ok h) => some (.ok (h, m))
  | _ => some (.error .illegal)

private theorem recorded_opened (fd : BitVec 32) : RecordedRun (opened fd) :=
  .ofView (fun m => match (openHandle fd m).run with
      | some (.ok h) => some (.ok h)
      | _ => some (.error .illegal))
    (fun m => by unfold opened; split <;> rfl)
    fun m n h => by
      have e : openHandle fd n = openHandle fd m := by
        unfold openHandle; rw [(Mem.env_eq_iff.mp h.env).2.1]
      simp only [e]

theorem opened_run {fd : BitVec 32} {m : Mem} {h : Handle} (ho : OpenAt fd m h) :
    (opened fd).run m = pure (h, m) := by
  simp only [StateT.run, opened, ho.run]; rfl

/-- The answer to `writev`'s request for the gathered bytes, and the host after it. -/
def writevReply (h : Handle) (bytes : List Byte) (H : Host) :
    Option (Except Error (BitVec 64 × Host)) :=
  if bytes.isEmpty then some (.ok (0, H)) else
  match byteValues? bytes with
  | some buf => if validWriteCount buf (H.ops.write H.env h buf).1 then some (.ok (H.afterWrite h buf))
      else some (.error .illegal)
  | none => some (.error .unspecified)

/-- `writev`'s request for the gathered bytes. -/
def writevSend (h : Handle) (bytes : List Byte) : MemM (BitVec 64) := fun m =>
  (writevReply h bytes m.host).map (Except.map fun p => (p.1, m.hostStep p.2))

/-- No bytes: no request. -/
theorem writevSend_nil (h : Handle) (m : Mem) :
    (writevSend h []).run m = pure (0, m.hostStep m.host) := rfl

/-- Defined bytes, and a host that accepts between one byte and all of them (ENV-01). -/
theorem writevSend_run {h : Handle} {bytes : List Byte} {buf : List UInt8} {m : Mem}
    (hne : bytes ≠ []) (hb : byteValues? bytes = some buf)
    (hw : ∀ n, (m.host.ops.write m.host.env h buf).1 = .ok n → 0 < n ∧ n ≤ buf.length) :
    (writevSend h bytes).run m =
      pure ((m.host.afterWrite h buf).1, m.hostStep (m.host.afterWrite h buf).2) := by
  have hv : validWriteCount buf (m.host.ops.write m.host.env h buf).1 = true := by
    cases hr : (m.host.ops.write m.host.env h buf).1 with
    | error e => rfl
    | ok n => simp only [validWriteCount]; have := hw n hr; simp [this]
  have h0 : bytes.isEmpty = false := by cases bytes <;> simp_all
  simp only [StateT.run, writevSend, writevReply, h0, hb, hv, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem writev_eq (fd : BitVec 32) (iov : Ptr) (n : BitVec 64) :
    writev (fd, iov, n) = opened fd >>= fun h => if iovMax < n.toNat then throw .illegal else
      (loadIovecs iov 0 iovByteLimit n.toNat >>= gather) >>= writevSend h := by
    funext m
    rw [External.memM_bind_apply]
    unfold writev opened
    rcases openHandle_cases fd m with ⟨e, -⟩ | ⟨h, e, -⟩ <;> simp only [e]
    · rfl
    split
    · rfl
    generalize (loadIovecs iov 0 iovByteLimit n.toNat >>= gather) = x
    rw [External.memM_bind_apply]
    generalize x m = r
    change Option (Except Error (List Byte × Mem)) at r
    rcases r with _ | e | ⟨bytes, m1⟩
    · rfl
    · rfl
    · simp only [writevSend, writevReply]
      by_cases h0 : bytes.isEmpty = true
      · simp only [h0, ↓reduceIte] <;> rfl
      simp only [h0, Bool.false_eq_true, ↓reduceIte]
      cases byteValues? bytes with
      | none => rfl
      | some buf =>
        dsimp only
        by_cases hw : validWriteCount buf (m1.host.ops.write m1.host.env h buf).1 = true
        · simp only [hw, ↓reduceIte] <;> rfl
        · simp only [hw, Bool.false_eq_true, ↓reduceIte] <;> rfl

theorem writevRecorded : External.Contract.Recorded writev := fun (fd, iov, n) => by
  rw [writev_eq]
  exact .bind (recorded_opened fd) fun h => .ite (.throw _) (.bind (.bind (recorded_loadIovecs _ _ _ _)
    recorded_gather) fun bytes => .hostStep (writevReply h bytes) fun _ => rfl)

/-- `readv`'s request for at most `total` bytes. -/
def readvAsk (h : Handle) (total : Nat) : MemM (Except IoError (List UInt8)) := fun m =>
  some (.ok ((m.host.afterRead h total).1, m.hostStep (m.host.afterRead h total).2))

/-- `readv` of no bytes: no request. -/
def readvNone : MemM (BitVec 64) := fun m => some (.ok (0, m.hostStep m.host))

theorem readv_eq (fd : BitVec 32) (iov : Ptr) (n : BitVec 64) :
    readv (fd, iov, n) = opened fd >>= fun h => if iovMax < n.toNat then throw .illegal else
      readRanges iov n.toNat >>= fun iovs => if (iovs.map (·.2)).sum = 0 then readvNone else
        readvAsk h (iovs.map (·.2)).sum >>= fun r => match r with
          | .error e => pure (errReturn e)
          | .ok bytes => scatter iovs bytes >>= fun _ => pure (BitVec.ofNat 64 bytes.length) := by
    funext m
    rw [External.memM_bind_apply]
    unfold readv opened
    rcases openHandle_cases fd m with ⟨e, -⟩ | ⟨h, e, -⟩ <;> simp only [e]
    · rfl
    split
    · rfl
    rw [External.memM_bind_apply]
    rcases (readRanges iov n.toNat m :
        Option (Except Error (List (Ptr × Nat) × Mem))) with _ | e | ⟨iovs, m1⟩
    · rfl
    · rfl
    · dsimp only
      split
      · rfl
      · rw [External.memM_bind_apply]
        simp only [readvAsk]
        cases (m1.host.afterRead h (iovs.map (·.2)).sum).1 with
        | error e => rfl
        | ok bytes =>
          dsimp only
          rw [External.memM_bind_apply]
          generalize scatter iovs bytes (m1.hostStep (m1.host.afterRead h (iovs.map (·.2)).sum).2) = r
          change Option (Except Error (Unit × Mem)) at r
          rcases r with _ | e | ⟨⟨⟩, m3⟩ <;> rfl

theorem readvRecorded : External.Contract.Recorded readv := fun (fd, iov, n) => by
  rw [readv_eq]
  refine .bind (recorded_opened fd) fun h => .ite (.throw _) (.bind (recorded_readRanges _ _)
    fun iovs => .ite (.hostStep (fun H => some (.ok (0, H))) fun _ => rfl) (.bind
      (.hostStep (fun H => some (.ok (H.afterRead h (iovs.map (·.2)).sum))) fun _ => rfl) fun r => ?_))
  cases r with
  | error e => exact .pure _
  | ok bytes => exact .bind (recorded_scatter _ _) fun _ => .pure _

/-- The registry evidence of `writev`: its contract, and the `recorded` footprint. -/
theorem writevBinding : writevContract.Holds .total iovErrors .tracked writev ∧
    External.Contract.Recorded writev := ⟨writevEvidence, writevRecorded⟩

/-- The registry evidence of `readv`: its contract, and the `recorded` footprint. -/
theorem readvBinding : readvContract.Holds .total iovErrors .tracked readv ∧
    External.Contract.Recorded readv := ⟨readvEvidence, readvRecorded⟩

end Zig.Env.Linux
