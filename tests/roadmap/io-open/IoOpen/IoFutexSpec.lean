import IoOpen.IoFutex
import ZigLean.Sep.Std.IoMutex
import ZigLean.Sep.Sync.IoSlots
import ZigLean.Sep.Sync.IoFutexHand

/-!
# std's `Io.Mutex` over every `std.Io` (docs/interfaces.md, "std.Io")

`mutexCounter` of `examples/sync` under `--io-model translated`: std's `Io.Mutex` calls std's
wrappers `Io.futexWaitUncancelable` and `Io.futexWake`, which call the `Io`'s vtable. `lock_spec`
and `unlock_spec` prove the translated `lockUncancelable` and `unlock` for every protocol that has
the lock and for **every `Io` whose two futex slots meet the contract** `IoFutexImpl`
(`F.Slots`): they are the rules of `MutexImpl`, with one more premise, that the caller's part
knows the two slots of the vtable (`Known`). No implementation of the slots is unfolded.

`hand_slots` is an environment that meets the contract (so the premise is satisfiable).
-/

namespace IoOpen.IoFutexSpec

open Zig Zig.Conc Zig.Conc.Proto IoOpen.IoFutex

section Every

variable [Ext]

/-- The futex slots of the `Io` value `v`: `futexWaitUncancelable` at 104, `futexWake` at 112, and
the call through a pointer of their type, which only the environment serves (the program has no
function of the type). -/
def slots (v : IoFutex.Io) (hv : 0 ≤ v.vtable.off) : IoFutexSlots Tgt where
  ud := v.userdata
  vt := v.vtable
  vt_nonneg := hv
  offWait := 104
  offWake := 112
  call f a := extCall (Ext.call0 f a.1 a.2.1 a.2.2)

variable (v : IoFutex.Io) (hv : 0 ≤ v.vtable.off)

/-- std's translated `Io.futexWaitUncancelable` is the slot's wait. -/
theorem wait_eq (p : Ptr) (e : Io_Mutex_State) :
    Io_futexWaitUncancelable__anon_66142888cd0b v p e =
      (slots v hv).ops.wait ⟨⟩ p (IoFutexImpl.bits32 e) := by
  simp only [Io_futexWaitUncancelable__anon_66142888cd0b, slots, IoFutexSlots.ops,
    IoFutexSlots.read, StateT.run'_eq,
    StateT.run_bind, StateT.run_pure, CNorm.run_callMC, CNorm.run_callC, CNorm.run_liftM,
    bind_assoc, pure_bind, map_bind, map_pure, bind_pure_unit, extCall]
  rfl

/-- std's translated `Io.futexWake` is the slot's wake. -/
theorem wake_eq (p : Ptr) (c : BitVec 32) :
    Io_futexWake__anon_abb0e28be9a9 v p c = (slots v hv).ops.wake ⟨⟩ p c := by
  by_cases h : (c == 0) = true <;>
  simp only [h, Io_futexWake__anon_abb0e28be9a9, slots, IoFutexSlots.ops, IoFutexSlots.read,
    Bool.false_eq_true, ↓reduceIte, StateT.run'_eq,
    StateT.run_bind, StateT.run_pure, CNorm.run_callMC, CNorm.run_callC, CNorm.run_liftM,
    bind_assoc, pure_bind, map_bind, map_pure, bind_pure_unit, extCall]
  rfl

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

/-- `Io.Mutex`'s code in this program, called with the `Io` value `v`. -/
def ioMutexCode : IoMutexCode Tgt (slots v hv).ops where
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
  body p _ := Io_Mutex_lockUncancelable.loop23 p v
  body_eq _ _ := by
    simp only [Io_Mutex_lockUncancelable.loop23, wait_eq v hv, bind_assoc, pure_bind,
      Norm.ite_bind]
    rfl
  lock p _ := Io_Mutex_lockUncancelable p v
  lock_eq := ⟨_, _, fun _ _ => by
    simp only [Io_Mutex_lockUncancelable, wait_eq v hv, IoMutexCode.lockOf, bind_assoc, pure_bind,
      Norm.ite_bind]
    rfl, rfl, rfl⟩
  μ := Io_Mutex_unlockLocals
  ν := Io_Mutex_unlockExit
  umid := .br7
  uret := .ret
  unlock p _ := Io_Mutex_unlock p v
  unlock_eq := ⟨_, _, _, fun _ _ => by
    simp only [Io_Mutex_unlock, wake_eq v hv, IoMutexCode.unlockOf, bind_assoc, pure_bind]; rfl,
    fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩

variable {F : IoFutexImpl Tgt} {fw fk : Ptr} (hF : F.Slots (slots v hv) fw fk)
  {γ : Type} {L : FLock γ} {K : FPrim γ} {P : Proto Tgt γ}
  {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}

include hF

/-- **std's `Io.Mutex.lockUncancelable` locks, for every `Io`** whose futex slots meet the
contract: the rule `MutexImpl.lock_wp_resource`, by a thread that knows the two slots. -/
theorem lock_spec (hP : L.Fits K P U ok) (hcost : P.cost = none) (hS : L.c = 2) (t : ThreadId)
    (g : γ) (hg : L.ph g = .out) (hok : ok g) (hen : K.enter (K.pl.ph g))
    (hpre : F.tickWaitPre t (L.part g)) (hk : (L.part g).Knows ((slots v hv).Known fw fk))
    (G : ThreadId → γ) (m : Mem) (d : Nat) (hi : P.inv (upd G t g) m) :
    P.WP t (Io_Mutex_lockUncancelable L.ptr v) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧
      ∃ rL, P.inv (upd G' t (L.set g .holds rL)) m') G m d :=
  (ioMutexCode v hv).lock_wp hP hcost rfl hS t g hg hok hen hpre.1
    (IoFutexSlots.waitsLock hF hP hcost (by rw [hS]; decide) hpre.2 hk) ⟨⟩ G m d hi

/-- **std's `Io.Mutex.unlock` unlocks, for every `Io`** whose futex slots meet the contract: the
rule `MutexImpl.unlock_wp`, by a thread that knows the two slots. -/
theorem unlock_spec (hP : L.Fits K P U ok) (hcost : P.cost = none) (hS : L.c = 2) (t : ThreadId)
    (g : γ) (hg : L.ph g = .holds) (hok : ok g)
    (hk : (L.part g).Knows ((slots v hv).Known fw fk))
    (G : ThreadId → γ) (m : Mem) (d : Nat) (hi : P.inv (upd G t g) m) :
    P.WP t (Io_Mutex_unlock L.ptr v) (fun _ G' m' d' => d' ≤ d ∧ m'.current = t ∧
      P.inv (upd G' t (L.set g .out rnil)) m') G m d :=
  (ioMutexCode v hv).unlock_wp_ops hP hcost rfl hS t g hg hok
    (IoFutexSlots.wakesLock hF hP hcost hk) ⟨⟩ G m d hi

end Every

/-! ## An environment that meets the contract -/

/-- The environment whose function at `fw` is the hand model's wait and at `fk` its wake
(`IoFutexImpl.hand`, transitional). -/
@[reducible] def handExt (fw fk : Ptr) : Ext where
  call0 f _ p x := if f == fw then IoFutexImpl.hand.wait ⟨⟩ p x
    else if f == fk then IoFutexImpl.hand.wake ⟨⟩ p x else throw .illegal

theorem hand_slots (fw fk : Ptr) (hne : fk ≠ fw) (v : IoFutex.Io) (hv : 0 ≤ v.vtable.off) :
    letI := handExt fw fk
    IoFutexImpl.hand.Slots (slots v hv) fw fk := by
  refine ⟨fun p e => ?_, fun p c => ?_⟩
  · show extCall (if fw == fw then _ else _) = _
    rw [ite_eq_left (beq_self_eq_true _)]; rfl
  · show extCall (if fk == fw then _ else if fk == fk then _ else _) = _
    rw [ite_eq_right (by simpa using hne), ite_eq_left (beq_self_eq_true _)]; rfl

end IoOpen.IoFutexSpec
