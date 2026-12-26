import ZigLean.Env.Host
import ZigLean.Mem.Lemmas

/-!
# The bytes that a program and its host exchange (E03)

What every model of an environment operation shares: the bytes of memory as a host sees them, the
memory after a step of the host, and the outcomes of the checked load and store that a model makes.
Data and lemmas only: no premise. The models are `ZigLean/Env/Linux.lean` (ENV-03) and
`ZigLean/Env/Import.lean`; the names keep the namespace of the first one.
-/
namespace Zig.Env

/-- A pointer into the block of `q`, at or after `q`, is `q` moved by their distance. -/
theorem add_off_sub {p q : Ptr} (hpb : p.block = q.block) (hpo : q.off ≤ p.off) :
    q.add ((p.off - q.off).toNat : Nat) = p := by
  obtain ⟨pb, po⟩ := p
  obtain ⟨qb, qo⟩ := q
  simp only [Ptr.add, Ptr.mk.injEq] at hpb hpo ⊢
  exact ⟨hpb.symm, by omega⟩

namespace Linux
open Zig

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

/-- The bytes of a received buffer. -/
def received (bytes : List UInt8) : Array Byte := bytes.toArray.map fun b => .int (BitVec.ofNat 8 b.toNat)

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

theorem received_size (bytes : List UInt8) : (received bytes).size = bytes.length := by
  simp [received]

end Linux
end Zig.Env
