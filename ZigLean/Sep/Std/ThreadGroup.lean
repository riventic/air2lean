import ZigLean.Sep.Sync.WaitGroup
import ZigLean.Sep.Std.ThreadMutex
import ZigLean.Sep.Fsym.AutoWP

/-!
# `Thread.WaitGroup` as code, once for every program and Zig version

`Thread.WaitGroup` (Zig 0.14.1 and 0.15.2; 0.16.0 and 0.17.1 have no such type) is the same code in
every program that uses it, up to names. `ThreadGroupCode Tgt` is that code passed as parameters,
as `ThreadEventCode` (`ZigLean/Sep/Std/ThreadEvent.lean`) is for `Thread.ResetEvent`: a program's
`startMany`, `finish` and `wait` with their equations over the code's normal form, its event (any
`EventImpl`) and its `debug.assert` (`ThreadFutexCode`). `ThreadGroupCode.impl` proves the
contract (`WaitGroupImpl`) once from them, for every event and every number of threads and
finishes. The calls pass no `Io` (the event's `Io` argument is `⟨⟩`).
-/

namespace Zig

open Conc Proto

namespace ThreadGroupCode

variable {Tgt σ E : Type}

/-- `WaitGroup.startMany(p, n)` in normal form: the group's state `+= 2n` (relaxed) and std's
assertion `prev / one_pending < maxInt(usize) / one_pending`: the pending count before the add
stays below `2^63 - 1`. `fin` is the generated match on the function's exit. -/
def startManyOf [Inhabited σ] (dassert : Bool → Result Unit) (ret : E) (fin : E → ConcM Tgt Unit)
    (p : Ptr) (n : BitVec 64) : ConcM Tgt Unit := do
  let e ← StateT.run' ((do
      let k ← Zig.mul false (2 : BitVec 64) n
      let v ← atomicRmwC Zig.RmwOp.add false Zig.AtomicOrder.relaxed 8 p k
      let h ← Zig.divTrunc false v (2 : BitVec 64)
      let _ ← callRC (dassert (Zig.lt false h (9223372036854775807 : BitVec 64)))
      pure ret) : CM Tgt σ E) default
  fin e

/-- `WaitGroup.finish(p)` in normal form: the group's state `-= 2` (acq-rel), the assertion that a
task was pending; at 3 (the last task, with a waiter) the event's `set` (at `p + 8`). -/
def finishOf [Inhabited σ] (dassert : Bool → Result Unit) (set : Ptr → Io → ConcM Tgt Unit)
    (ret : E) (fin : E → ConcM Tgt Unit) (p : Ptr) : ConcM Tgt Unit := do
  let e ← StateT.run' ((do
      let v ← atomicRmwC Zig.RmwOp.sub false Zig.AtomicOrder.acqRel 8 p (2 : BitVec 64)
      let h ← Zig.divTrunc false v (2 : BitVec 64)
      let _ ← callRC (dassert (Zig.gt false h (0 : BitVec 64)))
      if v == (3 : BitVec 64) then do
        let pe ← callMC (ptrProject p (·.add 8))
        let _ ← callC (set pe ⟨⟩)
        pure ret
      else pure ret) : CM Tgt σ E) default
  fin e

/-- `WaitGroup.wait(p)` in normal form: the group's state `+= 1` (acquire), the assertion that no
other thread waits; with a task pending the event's wait (`ewait`, at `p + 8`). -/
def waitOf [Inhabited σ] (dassert : Bool → Result Unit) (ewait : Ptr → Io → ConcM Tgt Unit)
    (ret : E) (fin : E → ConcM Tgt Unit) (p : Ptr) : ConcM Tgt Unit := do
  let e ← StateT.run' ((do
      let v ← atomicRmwC Zig.RmwOp.add false Zig.AtomicOrder.acquire 8 p (1 : BitVec 64)
      let _ ← callRC (dassert ((v &&& (1 : BitVec 64)) == (0 : BitVec 64)))
      let h ← Zig.divTrunc false v (2 : BitVec 64)
      if Zig.gt false h (0 : BitVec 64) then do
        let pe ← callMC (ptrProject p (·.add 8))
        let _ ← callC (ewait pe ⟨⟩)
        pure ret
      else pure ret) : CM Tgt σ E) default
  fin e

/-- `WaitGroup.reset(p)` in normal form: a relaxed store of 0 to the group's state in the inlined
atomic's block (its exit `mid`), then the generated match on that exit (`k`). -/
def resetOf [Inhabited σ] (mid : E) (k : Ptr → E → CM Tgt σ E) (fin : E → ConcM Tgt Unit)
    (p : Ptr) : ConcM Tgt Unit := do
  let e ← StateT.run' ((do
      let y ← (do
        let _ ← atomicStoreC AtomicOrder.relaxed 8 p (0 : BitVec 64)
        pure mid : CM Tgt σ E)
      k p y) : CM Tgt σ E) default
  fin e

/-- `WaitGroup.reset(p)` after its store: the event's `reset` (`rst`, at `p + 8`). -/
def resetTailOf (rst : Ptr → ConcM Tgt Unit) (ret : E) (p : Ptr) : CM Tgt σ E := do
  let pe ← callMC (ptrProject p (·.add 8))
  let _ ← callC (rst pe)
  pure ret

/-- `WaitGroup.isDone(p)` in normal form: an acquire load of the group's state in the inlined
atomic's block (its exit `mid`), then the generated match on that exit (`k`). -/
def isDoneOf [Inhabited σ] (mid : BitVec 64 → E) (k : E → CM Tgt σ E) (fin : E → ConcM Tgt Bool)
    (p : Ptr) : ConcM Tgt Bool := do
  let e ← StateT.run' ((do
      let y ← (do
        let v ← atomicLoadC (n := 64) AtomicOrder.acquire 8 p
        pure (mid v) : CM Tgt σ E)
      k y) : CM Tgt σ E) default
  fin e

/-- `WaitGroup.isDone` after its load: the assertion that no thread waits, and whether the count is
0. -/
def isDoneTailOf (dassert : Bool → Result Unit) (ret : Bool → E) (v : BitVec 64) :
    CM Tgt σ E := do
  let _ ← callRC (dassert ((v &&& (1 : BitVec 64)) == (0 : BitVec 64)))
  let h ← Zig.divTrunc false v (2 : BitVec 64)
  pure (ret (h == (0 : BitVec 64)))

end ThreadGroupCode

/-- `Thread.WaitGroup`'s code in a program's generated code (module doc). -/
structure ThreadGroupCode (Tgt : Type) where
  /-- The program's `Thread.ResetEvent`. -/
  Ev : EventImpl Tgt
  /-- The program's `debug.assert` (`F.dassert`). -/
  F : ThreadFutexCode Tgt
  FS : UnitFrame Tgt
  startMany : Ptr → BitVec 64 → ConcM Tgt Unit
  startMany_eq : ∀ p n, startMany p n =
    ThreadGroupCode.startManyOf (σ := FS.σ) F.dassert FS.ret FS.fin p n
  FF : UnitFrame Tgt
  finish : Ptr → ConcM Tgt Unit
  finish_eq : ∀ p, finish p =
    ThreadGroupCode.finishOf (σ := FF.σ) F.dassert Ev.set FF.ret FF.fin p
  FW : UnitFrame Tgt
  wait : Ptr → ConcM Tgt Unit
  wait_eq : ∀ p, wait p =
    ThreadGroupCode.waitOf (σ := FW.σ) F.dassert Ev.wait FW.ret FW.fin p
  /-- `reset` and `isDone`. A program that never calls one has none in its generated code: its
  instance takes the normal form (the default). -/
  reset : Ptr → ConcM Tgt Unit :=
    ThreadGroupCode.resetOf (σ := Unit) () (fun p _ => ThreadGroupCode.resetTailOf Ev.reset () p)
      pure
  reset_eq : ∃ (σ E : Type) (_ : Inhabited σ) (mid ret : E) (k : Ptr → E → CM Tgt σ E)
      (fin : E → ConcM Tgt Unit),
    (∀ p, reset p = ThreadGroupCode.resetOf mid k fin p) ∧
      (∀ p, k p mid = ThreadGroupCode.resetTailOf Ev.reset ret p) ∧ fin ret = pure () := by
    exact ⟨Unit, Unit, inferInstance, (), (), _, pure, fun _ => rfl, fun _ => rfl, rfl⟩
  isDone : Ptr → ConcM Tgt Bool :=
    ThreadGroupCode.isDoneOf (σ := Unit) Sum.inl
      (fun y => ThreadGroupCode.isDoneTailOf F.dassert Sum.inr (y.elim id fun _ => 0))
      (fun y => pure (y.elim (fun _ => false) id))
  isDone_eq : ∃ (σ E : Type) (_ : Inhabited σ) (mid : BitVec 64 → E) (ret : Bool → E)
      (k : E → CM Tgt σ E) (fin : E → ConcM Tgt Bool),
    (∀ p, isDone p = ThreadGroupCode.isDoneOf mid k fin p) ∧
      (∀ v, k (mid v) = ThreadGroupCode.isDoneTailOf F.dassert ret v) ∧
      ∀ b, fin (ret b) = pure b := by
    exact ⟨Unit, BitVec 64 ⊕ Bool, inferInstance, Sum.inl, Sum.inr, _, _, fun _ => rfl,
      fun _ => rfl, fun _ => rfl⟩

namespace ThreadGroupCode

variable {Tgt : Type} (X : ThreadGroupCode Tgt) {γ : Type} {L : FLock γ} {E : FEvent γ}
  {W : FGroup E} {P : Proto Tgt γ} {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}
  {t : ThreadId} {g : γ}

/-- std's division of the state by `one_pending` (2). -/
theorem div2 (v : BitVec 64) : Zig.divTrunc false v (2 : BitVec 64) = pure (v / 2) := by
  simp only [Zig.divTrunc, Bool.false_eq_true, ↓reduceIte]; rfl

/-- `startMany`: std's `2n` does not wrap, and the count before it is in range. -/
theorem startMany_wp (hW : W.Fits L P U ok) (hcost : P.cost = none) {p : Ptr} (hp : p = W.S.ptr)
    (t : ThreadId) (g gx : γ) (n : BitVec 64) (hlv : W.Lv g)
    (hroom : ∀ G m, P.inv (upd G t g) m → W.pn (upd G t g) + n.toNat < 2 ^ 63 - 1)
    (hstep : ∀ G rY m m' old, G t = g → U G (rsum (W.S.cellsR m) rY) m →
      W.Rmw L t .add .relaxed (2 * n) old G rY m m' → P.inv (upd G t gx) m')
    (G : ThreadId → γ) (m : Mem) (d : Nat) (hi : P.inv (upd G t g) m) :
    P.WP t (X.startMany p n) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧
      P.inv (upd G' t gx) m') G m d := by
  have hn := hroom G m hi
  have hmul : Zig.mul false (2 : BitVec 64) n = pure (2 * n) :=
    mul_unsigned_of_lt (by rw [show (2 : BitVec 64).toNat = 2 from rfl]; omega)
  subst hp
  rw [X.startMany_eq, startManyOf, hmul]
  simp only [div2]
  fsym [hW.wp_start hcost hlv hroom hstep, X.F.wp_dassert, X.FS.fin_ret]

/-- `finish`: the count before it is positive, and at 3 the event is set. -/
theorem finish_wp (hW : W.Fits L P U ok) (hcost : P.cost = none) {p : Ptr} (hp : p = W.S.ptr)
    (t : ThreadId) (g : γ) (gx : VClock → Bool → γ) (hlv : W.Lv g)
    (hpart : ∀ c b, L.part (gx c b) = L.part g) (hph : ∀ c, E.ph (gx c true) = .out)
    (hlp : ∀ c, L.ph (gx c true) = .out ∨ L.ph (gx c true) = .gone) (hsx : ∀ c, E.sx (gx c true))
    (hj : ∀ c, E.GoneUnjoined L P t (gx c true))
    (hpn : ∀ G m, P.inv (upd G t g) m → 0 < W.pn (upd G t g))
    (hstep : ∀ G rY m m' old b, G t = g → U G (rsum (W.S.cellsR m) rY) m →
      W.Rmw L t .sub .acqRel 2 old G rY m m' → (b = true ↔ old = 3) →
      P.inv (upd G t (gx (m'.clocks[t]!) b)) m')
    (hgv : P.Gives (X.Ev.env ⟨⟩)) (G : ThreadId → γ) (m : Mem) (d : Nat)
    (hpre : X.Ev.set_pre t (L.part g)) (hi : P.inv (upd G t g) m) :
    P.WP t (X.finish p) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧
      ∃ c r', (r' = L.part g ∨ X.Ev.set_post t (L.part g) r') ∧
        (P.inv (upd G' t (L.setPart (gx c false) r')) m' ∨
          (E.OneShot → E.IsSet m') ∧
            P.inv (upd G' t (L.setPart (E.set (gx c true) .sd) r')) m')) G m d := by
  subst hp
  have hset : ∀ (c : VClock) (io : Io) (G : ThreadId → γ) (m : Mem) (d : Nat),
      P.inv (upd G t (gx c true)) m →
      P.WP t (X.Ev.set (W.S.ptr.add 8) io) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧
        (E.OneShot → E.IsSet m') ∧ ∃ r', X.Ev.set_post t (L.part g) r' ∧
          P.inv (upd G' t (L.setPart (E.set (gx c true) .sd) r')) m') G m d :=
    fun c io G m d hi => by
      have := X.Ev.set_wp_resource hW.toFits hcost W.ptr_e.symm t (gx c true) (hph c) (hlp c)
        (hsx c) (hj c) io hgv G m d (by rw [hpart]; exact hpre) hi
      rwa [hpart] at this
  rw [X.finish_eq, finishOf]
  simp only [div2]
  fsym [hW.wp_fin hcost hlv hpn hstep, X.F.wp_dassert, WP.liftMem_pure (hW.proj _) rfl,
    hset, X.FF.fin_ret]
  -- a finish that did not read 3 keeps its part
  have hkeep : ∀ c, L.setPart (gx c false) (L.part g) = gx c false := fun c => by
    rw [← hpart c false, L.setPart_self]
  exact .inl (by rw [hkeep]; assumption)

/-- `wait`: no thread waited, and with a finish pending the event's wait. -/
theorem wait_wp (hW : W.Fits L P U ok) (hcost : P.cost = none) {p : Ptr} (hp : p = W.S.ptr)
    (t : ThreadId) (g : γ) (gx : Bool → γ) (hlv : W.Lv g) (hrs : ¬ W.rs g)
    (hpart : ∀ b, L.part (gx b) = L.part g)
    (hph : E.ph (gx true) = .out) (hlp : L.ph (gx true) = .out) (hwx : E.wx (gx true))
    (hnw : ¬ E.wx (gx false)) (hfc : ∀ c, W.fc (gx false) c → W.fc g c)
    (hwa : ∀ G m, P.inv (upd G t g) m → W.wa (upd G t g) = false)
    (hstep : ∀ G rY m m' old b, G t = g → U G (rsum (W.S.cellsR m) rY) m →
      W.Rmw L t .add .acquire 1 old G rY m m' → (b = true ↔ 0 < W.pn G) →
      P.inv (upd G t (gx b)) m')
    (hlive : ∀ G m, E.ph (G t) = .w1 → L.ph (G t) = .away → P.inv G m → ¬ E.IsSet m →
      0 < W.pn G → P.Live t G m)
    (hgv : P.Gives (X.Ev.env ⟨⟩)) (G : ThreadId → γ) (m : Mem) (d : Nat)
    (hpre : X.Ev.wait_pre t (L.part g)) (hi : P.inv (upd G t g) m) :
    P.WP t (X.wait p) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧
      ∃ b r', (r' = L.part g ∨ X.Ev.wait_post t (L.part g) r') ∧
        W.Done t (upd G' t (L.setPart (gx b) r')) m' ∧
        P.inv (upd G' t (L.setPart (gx b) r')) m') G m d := by
  subst hp
  have hwait : ∀ (io : Io) (G : ThreadId → γ) (m : Mem) (d : Nat),
      P.inv (upd G t (gx true)) m →
      P.WP t (X.Ev.wait (W.S.ptr.add 8) io) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧
        ∃ r', X.Ev.wait_post t (L.part g) r' ∧
          W.Done t (upd G' t (L.setPart (gx true) r')) m' ∧
          P.inv (upd G' t (L.setPart (gx true) r')) m') G m d := fun io G m d hi => by
    obtain ⟨hone, hhb⟩ := hW.entry hwx hi
    refine WP.mono ?_ (X.Ev.wait_wp_resource hW.toFits hcost W.ptr_e.symm t (gx true) hph hlp hwx
      io hgv G m d hone hhb (fun G₁ m₁ h1 h2 h3 h4 => hW.live h1 h3 h4 (hlive G₁ m₁ h1 h2 h3 h4))
      (by rw [hpart]; exact hpre) hi)
    rintro _ G' m' d' ⟨hd, hc, hs, hy, r', hr, hi'⟩
    exact ⟨hd, hc, r', by rwa [hpart] at hr, hW.done_set hi' hs hy, hi'⟩
  rw [X.wait_eq, waitOf]
  simp only [div2]
  fsym [hW.wp_waitAdd hcost hlv hrs hnw hfc hwa hstep, X.F.wp_dassert,
    WP.liftMem_pure (hW.proj _) rfl, hwait, X.FW.fin_ret]
  -- a wait with nothing pending keeps its part
  all_goals rw [show ∀ b, L.setPart (gx b) (L.part g) = gx b from fun b => by
    rw [← hpart b, L.setPart_self]]; assumption

/-- `reset`: the store of 0, then the event's `reset`. -/
theorem reset_wp (hW : W.Fits L P U ok) (hcost : P.cost = none) {p : Ptr} (hp : p = W.S.ptr)
    (t : ThreadId) (g gr : γ) (hlv : W.Lv g) (hsole : W.MayClear P t g)
    (hstep : ∀ G rY m m', G t = g → U G (rsum (W.S.cellsR m) rY) m →
      W.Clear L t .relaxed G rY m m' → P.inv (upd G t gr) m')
    (hph : E.ph gr = .out) (hlp : L.ph gr = .out ∨ L.ph gr = .gone) (hres : E.MayReset P t gr)
    (G : ThreadId → γ) (m : Mem) (d : Nat) (hi : P.inv (upd G t g) m) :
    P.WP t (X.reset p) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧ E.ResetBy t m' ∧
      P.inv (upd G' t gr) m') G m d := by
  subst hp
  obtain ⟨_, _, _, mid, ret, k, fin, heq, hk, hfin⟩ := X.reset_eq
  rw [heq, resetOf]
  fsym [hW.wp_clear hcost rfl hlv hsole hstep, hk, resetTailOf, WP.liftMem_pure (hW.proj _) rfl,
    X.Ev.reset_wp hW.toFits hcost W.ptr_e.symm t gr hph hlp hres, hfin]

/-- `isDone`: no thread waits as far as the thread can see, and the count that it read. -/
theorem isDone_wp (hW : W.Fits L P U ok) (hcost : P.cost = none) {p : Ptr} (hp : p = W.S.ptr)
    (t : ThreadId) (g : γ) (gx : Bool → γ) (hlv : W.Lv g) (heven : W.Unwaited P t g)
    (hstep : ∀ G rY m m' v b, G t = g → U G (rsum (W.S.cellsR m) rY) m →
      W.Load L t .acquire v G rY m m' → (b = true ↔ v = 0) → P.inv (upd G t (gx b)) m')
    (G : ThreadId → γ) (m : Mem) (d : Nat) (hi : P.inv (upd G t g) m) :
    P.WP t (X.isDone p) (fun b G' m' d' => d' < d ∧ m'.current = t ∧
      P.inv (upd G' t (gx b)) m') G m d := by
  subst hp
  obtain ⟨_, _, _, mid, ret, k, fin, heq, hk, hfin⟩ := X.isDone_eq
  rw [heq, isDoneOf]
  fsym [hW.wp_poll hcost hlv heven hstep, hk, isDoneTailOf, div2, X.F.wp_dassert, hfin]

/-- **`Thread.WaitGroup` is a wait group** (`WaitGroupImpl`), over any event. The caller part is
the event's: a `finish` that sets it, a `wait` that waits at it, or unchanged. -/
def impl : WaitGroupImpl Tgt where
  startMany := X.startMany
  finish := X.finish
  wait := X.wait
  env := X.Ev.env ⟨⟩
  env_persistent := X.Ev.env_persistent _
  finish_pre := X.Ev.set_pre
  finish_post t r r' := r' = r ∨ X.Ev.set_post t r r'
  finish_unmetered_pre := X.Ev.set_unmetered_pre
  finish_unmetered_post t r r' h := (·.elim id (X.Ev.set_unmetered_post t r r' h))
  wait_pre := X.Ev.wait_pre
  wait_post t r r' := r' = r ∨ X.Ev.wait_post t r r'
  wait_plain_pre := X.Ev.wait_plain_pre
  wait_plain_post t r r' h := (·.elim id (X.Ev.wait_plain_post t r r' h))
  startMany_wp hW hcost _ hp t g gx n hlv hroom hstep _ :=
    X.startMany_wp hW hcost hp t g gx n hlv hroom hstep
  finish_wp_resource hW hcost _ hp := X.finish_wp hW hcost hp
  wait_wp_resource hW hcost _ hp := X.wait_wp hW hcost hp
  reset := X.reset
  isDone := X.isDone
  reset_wp hW hcost _ hp := X.reset_wp hW hcost hp
  isDone_wp hW hcost _ hp := X.isDone_wp hW hcost hp

end ThreadGroupCode

end Zig
