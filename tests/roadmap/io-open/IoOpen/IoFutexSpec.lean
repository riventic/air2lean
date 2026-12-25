import IoOpen.IoFutex
import ZigLean.Sep.Std.IoMutex
import ZigLean.Sep.Sync.IoSlots
import ZigLean.Sep.Sync.IoFutexHand

/-!
# std's `Io.Mutex` over every `std.Io` (docs/interfaces.md, "std.Io")

`mutexCounter` of `examples/sync` under `--io-model translated`: std's `Io.Mutex` calls std's
wrappers `Io.futexWaitUncancelable` and `Io.futexWake`, which call the `Io`'s vtable. `ioMutex`
is the translated `lockUncancelable` and `unlock` as a `MutexImpl`, for **every `Io` whose two futex
slots meet the contract** `IoFutexImpl`: its environment says that they do (`F.Env slots`), and a
client's protocol gives it. `lock_spec` and `unlock_spec` are the two rules for a protocol where
instead the caller's part knows the two slots of the vtable (`Known`). No implementation of the
slots is unfolded.

`hand_slots` is an environment that meets the contract (so the premise is satisfiable).
-/

namespace IoOpen.IoFutexSpec

open Zig Zig.Conc Zig.Conc.Proto IoOpen.IoFutex

section Every

variable [Ext]

/-- The environment's function of the two futex slots' type: the field of `Ext` that has the type
(`call0` in the 0.17.1 translation; `call1` in the 0.16.0 one, whose condition also has a call
through `futexWait`). -/
def futexCall (f : Ptr) (ud : Option Ptr) (p : Ptr) (x : BitVec 32) : ConcM Tgt Unit := by
  first | exact Ext.call0 f ud p x | exact Ext.call1 f ud p x

/-- The futex slots of the `Io` value `v`: `futexWaitUncancelable` at 104, `futexWake` at 112, and
the call through a pointer of their type, which only the environment serves (the program has no
function of the type). -/
def slots (v : IoFutex.Io) : IoFutexSlots Tgt where
  toIoVtable := ⟨v.userdata, v.vtable⟩
  offWait := 104
  offWake := 112
  call f a := extCall (futexCall f a.1 a.2.1 a.2.2)

/-- std's translated `Io.futexWaitUncancelable` is the slot's wait, at the word of the mutex, of the
event and of the condition's epoch. -/
theorem waits_eq (v : IoFutex.Io) (p : Ptr) :
    (∀ e : Io_Mutex_State, Io_futexWaitUncancelable__anon_66142888cd0b v p e =
      (IoFutexSlots.ops slots).wait v p (IoFutexImpl.bits32 e)) ∧
    (∀ e : Io_Event, Io_futexWaitUncancelable__anon_db8d73c2f746 v p e =
      (IoFutexSlots.ops slots).wait v p (IoFutexImpl.bits32 e)) ∧
    (∀ e : BitVec 32, Io_futexWaitUncancelable__anon_71adb1d04dcd v p e =
      (IoFutexSlots.ops slots).wait v p (IoFutexImpl.bits32 e)) := by
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩ <;>
  · simp only [Io_futexWaitUncancelable__anon_66142888cd0b,
      Io_futexWaitUncancelable__anon_db8d73c2f746, Io_futexWaitUncancelable__anon_71adb1d04dcd,
      slots, IoFutexSlots.ops, IoVtable.read, StateT.run'_eq,
      StateT.run_bind, StateT.run_pure, CNorm.run_callMC, CNorm.run_callC, CNorm.run_liftM,
      bind_assoc, pure_bind, map_bind, map_pure, bind_pure_unit, extCall]
    rfl

/-- std's translated `Io.futexWake` is the slot's wake, at the same three words. -/
theorem wakes_eq (v : IoFutex.Io) (p : Ptr) (c : BitVec 32) :
    Io_futexWake__anon_abb0e28be9a9 v p c = (IoFutexSlots.ops slots).wake v p c ∧
    Io_futexWake__anon_4452949d4fe3 v p c = (IoFutexSlots.ops slots).wake v p c ∧
    Io_futexWake__anon_61005c422fa7 v p c = (IoFutexSlots.ops slots).wake v p c := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · by_cases h : (c == 0) = true <;>
    simp only [h, Io_futexWake__anon_abb0e28be9a9, Io_futexWake__anon_4452949d4fe3,
      Io_futexWake__anon_61005c422fa7, slots, IoFutexSlots.ops, IoVtable.read,
      Bool.false_eq_true, ↓reduceIte, StateT.run'_eq,
      StateT.run_bind, StateT.run_pure, CNorm.run_callMC, CNorm.run_callC, CNorm.run_liftM,
      bind_assoc, pure_bind, map_bind, map_pure, bind_pure_unit, extCall]
    rfl

/-- std's translated `Io.futexWaitUncancelable` is the slot's wait. -/
theorem wait_eq (v : IoFutex.Io) (p : Ptr) (e : Io_Mutex_State) :
    Io_futexWaitUncancelable__anon_66142888cd0b v p e =
      (IoFutexSlots.ops slots).wait v p (IoFutexImpl.bits32 e) := (waits_eq v p).1 e

/-- std's translated `Io.futexWake` is the slot's wake. -/
theorem wake_eq (v : IoFutex.Io) (p : Ptr) (c : BitVec 32) :
    Io_futexWake__anon_abb0e28be9a9 v p c = (IoFutexSlots.ops slots).wake v p c :=
  (wakes_eq v p c).1

/-- The states of `Io.Mutex`. -/
def ioMutexS : LockWord.States Io_Mutex_State where
  unl := .unlocked
  one := .locked_once
  two := .contended
  c := 2
  bits0 := rfl
  bits1 := rfl
  bits2 := rfl
  dec0 := rfl
  dec1 := rfl
  dec2 := rfl
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

/-- `Io.Mutex`'s code in this program, over the futex slots of its `Io` values. -/
def ioMutexCode : IoMutexCode Tgt (IoFutexSlots.ops slots) where
  S := Io_Mutex_State
  st := ioMutexS
  σ := Io_Mutex_lockUncancelableLocals
  E := Io_Mutex_lockUncancelableExit
  ret := .ret
  stop := .br22
  rep := .rep23
  again := Io_Mutex_lockUncancelable.again23
  again_rep := rfl
  again_stop := rfl
  body := Io_Mutex_lockUncancelable.loop23
  body_eq _ _ := by
    simp only [Io_Mutex_lockUncancelable.loop23, wait_eq, bind_assoc, pure_bind, Norm.ite_bind]
    rfl
  lock := Io_Mutex_lockUncancelable
  lock_eq := ⟨_, _, fun _ _ => by
    simp only [Io_Mutex_lockUncancelable, wait_eq, IoMutexCode.lockOf, bind_assoc, pure_bind,
      Norm.ite_bind]
    rfl, rfl, rfl⟩
  μ := Io_Mutex_unlockLocals
  ν := Io_Mutex_unlockExit
  umid := .br7
  uret := .ret
  unlock := Io_Mutex_unlock
  unlock_eq := ⟨_, _, _, fun _ _ => by
    simp only [Io_Mutex_unlock, wake_eq, IoMutexCode.unlockOf, bind_assoc, pure_bind]; rfl,
    fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩

/-- **std's translated `Io.Mutex` is a mutex** (`MutexImpl`), over every implementation `F` of the
futex contract behind the vtable. Its environment for the `Io` value `v` is `F.Env slots v`: the
two futex slots of `v`'s vtable hold functions that meet `F`. -/
def ioMutex (F : IoFutexImpl Tgt) : MutexImpl Tgt IoFutex.Io :=
  ioMutexCode.implOf F (F.Env slots) (F.env_persistent slots) fun _ _ => F.env_agreesAt

variable (v : IoFutex.Io) {F : IoFutexImpl Tgt} {fw fk : Ptr} {V : FAssn}
  (hF : F.Slots (slots v) fw fk V) {γ : Type} {L : FLock γ} {K : FPrim γ} {P : Proto Tgt γ}
  {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}

include hF

/-- **std's `Io.Mutex.lockUncancelable` locks, for every `Io`** whose futex slots meet the
contract: the rule `MutexImpl.lock_wp_resource`, by a thread that knows the two slots and what their
functions need (`V`). -/
theorem lock_spec (hP : L.Fits K P U ok) (hcost : P.cost = none) (hS : L.c = 2) (t : ThreadId)
    (g : γ) (hg : L.ph g = .out) (hok : ok g) (hen : K.enter (K.pl.ph g))
    (hpre : F.tickWaitPre t (L.part g)) (hk : (L.part g).Knows (V ⋆ (slots v).Known fw fk))
    (G : ThreadId → γ) (m : Mem) (d : Nat) (hi : P.inv (upd G t g) m) :
    P.WP t (Io_Mutex_lockUncancelable L.ptr v) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧
      ∃ rL, P.inv (upd G' t (L.set g .holds rL)) m') G m d :=
  ioMutexCode.lock_wp hP hcost rfl hS t g hg hok hen hpre.1 hpre.2 v
    (fun _ _ _ hr hg hi => have h := hP.knows hk hr hg hi; hF.agreesAt h.left h.right) G m d hi

/-- **std's `Io.Mutex.unlock` unlocks, for every `Io`** whose futex slots meet the contract: the
rule `MutexImpl.unlock_wp`, by a thread that knows the two slots and what their functions need, and
whose part pays the wake (`F.wakePre`). -/
theorem unlock_spec (hP : L.Fits K P U ok) (hcost : P.cost = none) (hS : L.c = 2) (t : ThreadId)
    (g : γ) (hg : L.ph g = .holds) (hok : ok g) (hpre : F.wakePre t (L.part g))
    (hk : (L.part g).Knows (V ⋆ (slots v).Known fw fk))
    (G : ThreadId → γ) (m : Mem) (d : Nat) (hi : P.inv (upd G t g) m) :
    P.WP t (Io_Mutex_unlock L.ptr v) (fun _ G' m' d' => d' ≤ d ∧ m'.current = t ∧
      P.inv (upd G' t (L.set g .out rnil)) m') G m d :=
  ioMutexCode.unlock_wp hP hcost rfl hS t g hg hok hpre v
    (fun _ _ _ hr hg hi => have h := hP.knows hk hr hg hi; hF.agreesAt h.left h.right) G m d hi

end Every

/-! ## An environment that meets the contract -/

/-- The environment that serves the futex slots' type with `c` (`futexCall`) and no other type. -/
@[reducible] def futexExt (c : Ptr → Option Ptr → Ptr → BitVec 32 → ConcM Tgt Unit) : Ext := by
  first | exact { call0 := c } | exact { call0 := fun _ _ _ _ _ => throw .illegal, call1 := c }

/-- The environment whose function at `fw` is the hand model's wait and at `fk` its wake
(`IoFutexImpl.hand`, transitional). -/
@[reducible] def handExt (fw fk : Ptr) : Ext :=
  futexExt fun f _ p x => if f == fw then IoFutexImpl.hand.wait ⟨⟩ p x
    else if f == fk then IoFutexImpl.hand.wake ⟨⟩ p x else throw .illegal

theorem hand_slots (fw fk : Ptr) (hne : fk ≠ fw) (v : IoFutex.Io) :
    letI := handExt fw fk
    IoFutexImpl.hand.Slots (slots v) fw fk := by
  letI := handExt fw fk
  have hw : ∀ (p : Ptr) (e : BitVec 32),
      (slots v).call fw ((slots v).ud, p, e) = IoFutexImpl.hand.wait ⟨⟩ p e := fun p e => by
    show extCall (if fw == fw then _ else _) = _
    rw [ite_eq_left (beq_self_eq_true _)]; rfl
  have hk : ∀ (p : Ptr) (c : BitVec 32),
      (slots v).call fk ((slots v).ud, p, c) = IoFutexImpl.hand.wake ⟨⟩ p c := fun p c => by
    show extCall (if fk == fw then _ else if fk == fk then _ else _) = _
    rw [ite_eq_right (by simpa using hne), ite_eq_left (beq_self_eq_true _)]; rfl
  exact { wait := fun m _ p e n => congrFun (congrFun (hw p e) n) m
          wake := fun m _ p c n => congrFun (congrFun (hk p c) n) m }

end IoOpen.IoFutexSpec
