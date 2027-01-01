import ZigLean.Sep.Core.Tick
import ZigLean.Sep.Core.Loop
import ZigLean.Sep.Core.Witness
import ZigLean.Sep.Core.ConcLoop
import ZigLean.Sep.Core.Deadline

/-!
# Step counts: cost bounds over step ticks (`docs/sep-full-state.md` §Step ticks)

The translator is to put a step (`Zig.tick`) at every run of a loop body and at the entry of every
function of a recursive call group (L8b). A step needs a credit or the plain mode
(`ZigLean/Sep/Core/Tick.lean`). This module turns that into cost statements:

* **Credits under the plain mode.** Where `unmetered` is held no meter runs (`TickAuth.plain`), so
  credits bound nothing and any number can be added (`Holds.mintCredits`, `EUpd.credits_mint`). A
  proof that pays its steps with credits therefore gives the plain-mode statement of the same
  program without a second proof (`FTotalTriple.of_credits_unmetered`, `of_credits_plain`).
* **Exact step counts.** A run proved with `N` credits makes at most `N` steps
  (`FTotalTriple.ticks_le`), and a run that returns `N` receipts makes at least `N`
  (`FTotalTriple.ticks_ge`), from a start whose resources hold no credit, meter, receipt or
  `unmetered` fragment (`CreditFree`; the adequacy steps `Holds.addCredits` and `Holds.addSpent` put the meter and
  the receipts of the steps run so far in the frame). A statement with both counts its steps
  exactly (`FTotalTriple.ticks_eq`; `ticks_eq_post` also gives the final memory: its live bytes
  are the frame's and a part that holds the postcondition), and no proof pays the same run with
  fewer credits: `FTotalTriple.not_fewer_credits` makes a bound tight. The partial forms
  (`FTriple.ticks_le`, `ticks_ge`, `ticks_eq_post`) count the steps of a run that returns; a
  call of a concurrent function is read through `CTriple.toSolo`.
* **Counted loops.** `loop_exact_of`: a loop whose measure drops by exactly one per body
  run and is zero at the exit runs its body `n + 1` times from the measure `n`; it spends `n + 1`
  credits and returns `n + 1` receipts. It is stated once, over the rules that a logic provides; the instances are
  `FLogic.loop_exact` (every logic of a sequential program, a variable `L : FLogic` too, so `FTriple` and
  `FTotalTriple`) and `CTriple.loop_exact` (partial correctness: a run that exits has run its body `n + 1`
  times). The client proves one body run with `fsym` (`tick_credit` pays the step). With a deadline for one body
  run, `CTriple.deadline_loop_exact` is total.
* **Admissible inputs** with the plain mode or with credits (`FAdmit.of_mem_plain`,
  `FAdmit.up_plain`, `FAdmit.of_mem_credits`).

The unit is the step of the model, not CPU time: straight-line code outside a loop body or a
recursive entry takes none, and pure code (`Zig.M`, `Result`) takes none (plan decision D5).

The counts are read off sequential runs (`FTotalTriple.runs`); a thread's steps pay with the same
rules, and their counts are not read off yet.

Proof-only: not reachable from `ZigLean.lean`.
-/

namespace Zig
section

open FAssn

/-! ## Credits under the plain mode -/

/-- **Credits next to the plain mode**: a memory whose resources or frame hold `unmetered` holds the
resources with `n` more credits. -/
theorem Holds.mintCredits {m : Mem} {r rF : Res} (n : Nat) (hh : Holds m r rF)
    (hu : 0 < (r.gh.add rF.gh).ac.frag .unmetered) :
    Holds m ⟨r.heap, r.know, r.gh.add (Ghost.cred n)⟩ rF := by
  obtain ⟨hd, hm, hk, hkF, hg⟩ := hh
  have hM := hg.2.2.2
  have hV : (r.gh.add rF.gh).ac.Valid := hg.1.1.2.2.2
  have ha := hM.tick.plain hu
  have ho := hM.onlyAuth
  generalize hcg : (r.gh.add rF.gh).ac = c at hu hM hV ha ho
  have e : ((r.gh.add (Ghost.cred n)).add rF.gh).ac = (ACell.fragAt .cred n).add c := by
    rw [← hcg]; ext <;> simp [Ghost.cred] <;> omega
  refine ⟨hd, hm.reShare (Ghost.share_add₂ Ghost.share_add_none rfl), hk, hkF,
    hg.ac_change ?_ ?_ ?_ ?_ ?_⟩
  · funext γ; simp [Ghost.add, Ghost.ofAC, Ghost.cred, Ghost.unit]
  · funext b; simp [Ghost.add, Ghost.ofAC, Ghost.cred, Ghost.unit]
  · funext b x; simp [Ghost.add, Ghost.ofAC, Ghost.cred, Ghost.unit]
  · rw [e]; exact hV.addFrag .cred n fun L hL => by simp [ha L] at hL
  · rw [e]
    obtain ⟨hs, ⟨-, t2, -⟩, hn, -, hcur, hdev⟩ := hM
    exact ⟨hs.congr fun k v => by simp, ⟨fun L hL => by simp [ha L] at hL, by simpa using t2,
      fun _ L => by simpa using ha L⟩, fun hp => hn (by simpa using hp),
      fun k L hk => by simpa using ho k L hk, fun v hv => hcur v (by simpa using hv),
      by simpa [Ghost.cred, Ghost.ofAC] using hdev⟩

/-- A resource with `n` credits added. -/
theorem sep_credits_intro {P : FAssn} {r : Res} (hp : P r) (n : Nat) :
    (P ⋆ credits n) ⟨r.heap, r.know, r.gh.add (Ghost.cred n)⟩ :=
  ⟨r, ⟨FHeap.empty, Know.none, Ghost.cred n⟩, fun _ => .inr rfl,
    by simp [FHeap.union_empty, Know.union_none], hp, rfl, rfl, rfl⟩

/-- **Credits are free in the plain mode.** -/
theorem EUpd.credits_mint (n : Nat) : EUpd unmetered (unmetered ⋆ credits n) :=
  fun _ r _ hh hp _ => by
    obtain ⟨h0, k0, g0⟩ := hp
    exact ⟨_, hh.mintCredits n (by simp [g0, Ghost.ofAC]; omega), sep_credits_intro ⟨h0, k0, g0⟩ n⟩

/-- **A cost proof gives the unmetered proof**, in every logic: a program proved with `n` credits
runs where no meter runs, with the same postcondition. -/
theorem FLogic.of_credits_unmetered (L : FLogic) {α : Type} {P : FAssn} {c : MemM α}
    {Q : α → FAssn} {n : Nat} (h : L.T (P ⋆ credits n) c Q) :
    L.T (P ⋆ unmetered) c (fun v => Q v ⋆ unmetered) :=
  have hu : EUpd (P ⋆ unmetered) ((P ⋆ credits n) ⋆ unmetered) :=
    (EUpd.credits_mint n).frameL.trans (EUpd.of_imp fun _ h => by
      rwa [show (P ⋆ (unmetered ⋆ credits n)) = ((P ⋆ credits n) ⋆ unmetered) by ac_rfl] at h)
  L.congr (c := pure () >>= fun _ => c) (fun _ _ => rfl)
    (L.bind (Q := fun _ => (P ⋆ credits n) ⋆ unmetered)
      (L.ofTotal (FTotalTriple.eupd hu
        (FTotalTriple.ret (Q := fun _ => (P ⋆ credits n) ⋆ unmetered) ()))) fun _ => L.frame h)

/-- `FLogic.of_credits_unmetered` for total correctness. -/
theorem FTotalTriple.of_credits_unmetered {α : Type} {P : FAssn} {c : MemM α} {Q : α → FAssn}
    {n : Nat} (h : FTotalTriple (P ⋆ credits n) c Q) :
    FTotalTriple (P ⋆ unmetered) c (fun v => Q v ⋆ unmetered) :=
  FLogic.total.of_credits_unmetered h

/-- `of_credits_unmetered` in the plain mode. -/
theorem FTotalTriple.of_credits_plain {α : Type} {P : FAssn} {c : MemM α} {Q : α → FAssn}
    {n : Nat} (h : FTotalTriple (P ⋆ credits n) c Q) :
    FTotalTriple (P ⋆ plain) c (fun v => Q v ⋆ plain) := by
  have h' : FTotalTriple ((P ⋆ noStack) ⋆ credits n) c (fun v => Q v ⋆ noStack) := by
    rw [show ((P ⋆ noStack) ⋆ credits n) = ((P ⋆ credits n) ⋆ noStack) by ac_rfl]
    exact h.frame
  refine (FTotalTriple.of_credits_unmetered h').conseq (fun _ hr => ?_) fun v _ hr => ?_
  · unfold plain at hr
    rwa [show (P ⋆ (noStack ⋆ unmetered)) = ((P ⋆ noStack) ⋆ unmetered) by ac_rfl] at hr
  · unfold plain
    rwa [show (Q v ⋆ (noStack ⋆ unmetered)) = ((Q v ⋆ noStack) ⋆ unmetered) by ac_rfl]

/-- **A step-free statement is the cost statement of zero steps**: no credit and no receipt. A
contract that states each operation's step count takes a step-free operation through it. -/
theorem FTotalTriple.credits_zero_iff {α : Type} {P : FAssn} {c : MemM α} {Q : α → FAssn} :
    FTotalTriple (P ⋆ credits 0) c (fun v => Q v ⋆ spent 0) ↔ FTotalTriple P c Q := by
  rw [credits_zero]
  simp only [spent_zero]
  exact ⟨fun h => h.conseq (fun _ hp => sep_emp.mpr hp) (fun _ _ hq => sep_emp.mp hq),
    fun h => h.conseq (fun _ hp => sep_emp.mp hp) (fun _ _ hq => sep_emp.mpr hq)⟩

/-! ## Exact step counts -/

/-- **The adequacy step of receipts**: a memory whose resources hold no receipt holds them with the
receipts of every step run so far, `spent m.ticks`, in the frame. Only an adequacy theorem uses
it: no judgment can (the frame is fixed). -/
theorem Holds.addSpent {m : Mem} {r rF : Res} (hh : Holds m r rF)
    (hs : (r.gh.add rF.gh).ac.frag .spent = 0) :
    Holds m r ⟨rF.heap, rF.know, rF.gh.add (Ghost.ofAC (ACell.fragAt .spent m.ticks))⟩ := by
  obtain ⟨hd, hm, hk, hkF, hg⟩ := hh
  have hM := hg.2.2.2
  have hV : (r.gh.add rF.gh).ac.Valid := hg.1.1.2.2.2
  have ho := hM.onlyAuth
  generalize hcg : (r.gh.add rF.gh).ac = c at hs hM hV ho
  have e : (r.gh.add (rF.gh.add (Ghost.ofAC (ACell.fragAt .spent m.ticks)))).ac =
      (ACell.fragAt .spent m.ticks).add c := by
    rw [← hcg]; ext <;> simp <;> omega
  refine ⟨hd, hm.reShare (Ghost.share_add₂ rfl Ghost.share_add_none), hk, hkF,
    hg.ac_change ?_ ?_ ?_ ?_ ?_⟩
  · funext γ; simp [Ghost.add, Ghost.ofAC, Ghost.unit]
  · funext b; simp [Ghost.add, Ghost.ofAC, Ghost.unit]
  · funext b x; simp [Ghost.add, Ghost.ofAC, Ghost.unit]
  · rw [e]; exact hV.addFrag .spent _ fun L hL => by simp [ho .spent L rfl] at hL
  · rw [e]
    obtain ⟨hst, ⟨t1, -, t3⟩, hn, -, hcur, hdev⟩ := hM
    exact ⟨hst.congr fun k v => by simp, ⟨fun L hL => by simpa using t1 L (by simpa using hL),
      by simp [hs], fun hp L => by simpa using t3 (by simpa using hp) L⟩,
      fun hp => hn (by simpa using hp), fun k L hk => by simpa using ho k L hk,
      fun v hv => hcur v (by simpa using hv), by simpa [Ghost.ofAC] using hdev⟩

/-- A meter-free start: the resources and the frame hold no credit, meter or `unmetered`
fragment, so a meter can be added (`Holds.addCredits`). -/
structure MeterFree (r rF : Res) : Prop where
  cred : (r.gh.add rF.gh).ac.frag .cred = 0
  auth : ∀ L, (r.gh.add rF.gh).ac.auth .cred L = 0
  unmetered : (r.gh.add rF.gh).ac.frag .unmetered = 0

/-- A credit-free start: meter-free, and without receipts, so the receipts of the steps run so far
can be added (`Holds.addSpent`). -/
structure CreditFree (r rF : Res) : Prop extends MeterFree r rF where
  spent : (r.gh.add rF.gh).ac.frag .spent = 0

/-- **At most `N` steps, for a run that returns**: from a meter-free start, a run proved with `N`
credits (partial correctness) that returns raises the step count by at most `N`. -/
theorem FTriple.ticks_le {α : Type} {P : FAssn} {c : MemM α} {Q : α → FAssn} {N : Nat}
    (h : FTriple (P ⋆ credits N) c Q) {m : Mem} {r rF : Res} (hh : Holds m r rF) (hp : P r)
    (hs : m.FSeq) (hc : MeterFree r rF) {v : α} {m' : Mem} (hr : c.run m = pure (v, m')) :
    m'.ticks ≤ m.ticks + N := by
  have h' := h m _ _ (Holds.addCredits N hh hc.cred hc.auth hc.unmetered) (sep_credits_intro hp N) hs
  rw [hr] at h'
  obtain ⟨r', hh', -, -⟩ := h'
  have := hh'.ghost.2.2.2.tick.meter (m.ticks + N) (by simp [Ghost.credAuth]; omega)
  omega

/-- **At least `N` steps, for a run that returns**: from a start without receipts, a run that
returns `N` receipts (partial correctness) raises the step count by at least `N`. -/
theorem FTriple.ticks_ge {α : Type} {P : FAssn} {c : MemM α} {Q : α → FAssn} {N : Nat}
    (h : FTriple P c (fun v => Q v ⋆ spent N)) {m : Mem} {r rF : Res} (hh : Holds m r rF)
    (hp : P r) (hs : m.FSeq) (hsp : (r.gh.add rF.gh).ac.frag .spent = 0) {v : α} {m' : Mem}
    (hr : c.run m = pure (v, m')) : m.ticks + N ≤ m'.ticks := by
  have h' := h m _ _ (hh.addSpent hsp) hp hs
  rw [hr] at h'
  obtain ⟨r', hh', hq, -⟩ := h'
  obtain ⟨r₁, r₂, -, rfl, -, -, -, g₂⟩ := hq
  have := hh'.ghost.2.2.2.tick.spent
  simp [g₂] at this
  omega

/-- **Exactly `N` steps, and the memory, for a run that returns**: from a credit-free start, a run
proved with `N` credits and `N` receipts (partial correctness) that returns raises the step count by
exactly `N`, and its memory's live bytes are a part `r'` that holds the postcondition and the
frame's bytes (`FMatch`: the frame is untouched). -/
theorem FTriple.ticks_eq_post {α : Type} {P : FAssn} {c : MemM α} {Q : α → FAssn} {N : Nat}
    (h : FTriple (P ⋆ credits N) c (fun v => Q v ⋆ spent N)) {m : Mem} {r rF : Res}
    (hh : Holds m r rF) (hp : P r) (hs : m.FSeq) (hc : CreditFree r rF) {v : α} {m' : Mem}
    (hr : c.run m = pure (v, m')) :
    m'.ticks = m.ticks + N ∧ ∃ r', FHeap.Disjoint r'.heap rF.heap ∧
      SMatch m' (r'.heap ∪ rF.heap) (r'.gh.add rF.gh).share ∧ Q v r' ∧ m'.FSeq := by
  have hle := h.ticks_le hh hp hs hc.toMeterFree hr
  have hge := h.ticks_ge (Holds.addCredits N hh hc.cred hc.auth hc.unmetered)
    (sep_credits_intro hp N) hs (by simpa [Ghost.cred, Ghost.credAuth] using hc.spent) hr
  have h' := h m _ _ (Holds.addCredits N hh hc.cred hc.auth hc.unmetered) (sep_credits_intro hp N) hs
  rw [hr] at h'
  obtain ⟨r', hh', hq, hs'⟩ := h'
  obtain ⟨r₁, r₂, -, rfl, hq, h0, -, hg2⟩ := hq
  have hd := hh'.disj
  have hm := hh'.heap
  simp only [h0, FHeap.union_empty] at hd hm
  exact ⟨by omega, r₁, hd, hm.reShare (Ghost.share_add₂
    (Ghost.share_add_none (b := r₂.gh) (by rw [hg2]; rfl)).symm
    (Ghost.share_add_none (b := Ghost.credAuth _)).symm), hq, hs'⟩

/-- **At most `N` steps**: from a meter-free start, a run proved with `N` credits raises the step
count by at most `N`. -/
theorem FTotalTriple.ticks_le {α : Type} {P : FAssn} {c : MemM α} {Q : α → FAssn} {N : Nat}
    (h : FTotalTriple (P ⋆ credits N) c Q) {m : Mem} {r rF : Res} (hh : Holds m r rF) (hp : P r)
    (hs : m.FSeq) (hc : MeterFree r rF) :
    ∃ v m', c.run m = pure (v, m') ∧ m'.ticks ≤ m.ticks + N := by
  obtain ⟨v, m', -, hr, -⟩ :=
    h.runs (Holds.addCredits N hh hc.cred hc.auth hc.unmetered) (sep_credits_intro hp N) hs
  exact ⟨v, m', hr, h.toPartial.ticks_le hh hp hs hc hr⟩

/-- **At least `N` steps**: from a start without receipts, a run that returns `N` receipts raises
the step count by at least `N`. -/
theorem FTotalTriple.ticks_ge {α : Type} {P : FAssn} {c : MemM α} {Q : α → FAssn} {N : Nat}
    (h : FTotalTriple P c (fun v => Q v ⋆ spent N)) {m : Mem} {r rF : Res} (hh : Holds m r rF)
    (hp : P r) (hs : m.FSeq) (hsp : (r.gh.add rF.gh).ac.frag .spent = 0) :
    ∃ v m', c.run m = pure (v, m') ∧ m.ticks + N ≤ m'.ticks := by
  obtain ⟨v, m', -, hr, -⟩ := h.runs hh hp hs
  exact ⟨v, m', hr, h.toPartial.ticks_ge hh hp hs hsp hr⟩

/-- **Exactly `N` steps, and the memory**: from a credit-free start, a run proved with `N` credits
and `N` receipts returns, raises the step count by exactly `N`, and its memory's live bytes are a
part that holds the postcondition and the frame's bytes (`FTriple.ticks_eq_post`). -/
theorem FTotalTriple.ticks_eq_post {α : Type} {P : FAssn} {c : MemM α} {Q : α → FAssn} {N : Nat}
    (h : FTotalTriple (P ⋆ credits N) c (fun v => Q v ⋆ spent N)) {m : Mem} {r rF : Res}
    (hh : Holds m r rF) (hp : P r) (hs : m.FSeq) (hc : CreditFree r rF) :
    ∃ v m', c.run m = pure (v, m') ∧ m'.ticks = m.ticks + N ∧ ∃ r', FHeap.Disjoint r'.heap rF.heap ∧
      SMatch m' (r'.heap ∪ rF.heap) (r'.gh.add rF.gh).share ∧ Q v r' ∧ m'.FSeq := by
  obtain ⟨v, m', -, hr, -⟩ :=
    h.runs (Holds.addCredits N hh hc.cred hc.auth hc.unmetered) (sep_credits_intro hp N) hs
  exact ⟨v, m', hr, h.toPartial.ticks_eq_post hh hp hs hc hr⟩

/-- **Exactly `N` steps**: from a credit-free start, a run proved with `N` credits and `N` receipts
raises the step count by exactly `N`. -/
theorem FTotalTriple.ticks_eq {α : Type} {P : FAssn} {c : MemM α} {Q : α → FAssn} {N : Nat}
    (h : FTotalTriple (P ⋆ credits N) c (fun v => Q v ⋆ spent N)) {m : Mem} {r rF : Res}
    (hh : Holds m r rF) (hp : P r) (hs : m.FSeq) (hc : CreditFree r rF) :
    ∃ v m', c.run m = pure (v, m') ∧ m'.ticks = m.ticks + N := by
  obtain ⟨v, m', hr, ht, -⟩ := h.ticks_eq_post hh hp hs hc
  exact ⟨v, m', hr, ht⟩

/-- A credit-free start stays credit-free with an environment fragment added (`Holds.addEnv`). -/
theorem CreditFree.addEnv {r rF : Res} (hc : CreditFree r rF) (k : EnvKey) (p : EnvPart k.Val) :
    CreditFree ⟨r.heap, r.know, (Ghost.envAt k p).add r.gh⟩ rF := by
  have e : (((Ghost.envAt k p).add r.gh).add rF.gh).ac = (r.gh.add rF.gh).ac := by
    rw [Ghost.add_assoc, Ghost.envAt_add_eq]
  have h1 := hc.cred
  have h2 := hc.auth
  have h3 := hc.unmetered
  have h4 := hc.spent
  rw [← e] at h1 h2 h3 h4
  exact ⟨⟨h1, h2, h3⟩, h4⟩

/-- **The run of a metered triple over the device state** (`FTotalTriple.run_dev` with the step
count): from a credit-free memory that holds `P` (no device fragment in the resource or the
frame), a run proved with `N` credits and `N` receipts returns, its final device state is `D'`,
and it makes exactly `N` steps. -/
theorem FTotalTriple.run_dev_ticks {α : Type} {P : FAssn} {c : MemM α} {Q : α → FAssn}
    {D' : DevState} {N : Nat} {m : Mem} {r rF : Res}
    (ht : FTotalTriple ((devOwn m.dev ⋆ P) ⋆ credits N) c (fun x => (devOwn D' ⋆ Q x) ⋆ spent N))
    (hh : Holds m r rF) (hp : P r) (hs : m.FSeq) (hc : CreditFree r rF)
    (h0 : ∀ X, (r.gh.add rF.gh).env ⟨.dev, X⟩ = 0) :
    ∃ v m', c.run m = pure (v, m') ∧ m'.dev = D' ∧ m'.ticks = m.ticks + N := by
  have hc' := hc.addEnv .dev (.own m.dev)
  obtain ⟨v, m', r', hr, hh', hq, -⟩ :=
    ht.runs (Holds.addCredits N (hh.addEnv .dev h0) hc'.cred hc'.auth hc'.unmetered)
      (sep_credits_intro (envOwn_sep_intro (k := .dev) hp) N) hs
  exact ⟨v, m', hr, hh'.env (sep_assoc hq),
    (ht.toPartial.ticks_eq_post (hh.addEnv .dev h0) (envOwn_sep_intro (k := .dev) hp) hs hc' hr).1⟩

/-- **The run of a metered device triple**: `FTotalTriple.run_dev_ticks` for a triple over the
device state and the credits alone, from every credit-free `Mem.FSeq` memory that holds a
resource and a frame without a device fragment. -/
theorem FTotalTriple.run_dev_steps {α : Type} {c : MemM α} {D' : DevState} {N : Nat} {m : Mem}
    {r rF : Res} (ht : FTotalTriple (devOwn m.dev ⋆ credits N) c (fun _ => devOwn D' ⋆ spent N))
    (hh : Holds m r rF) (hs : m.FSeq) (hc : CreditFree r rF)
    (h0 : ∀ X, (r.gh.add rF.gh).env ⟨.dev, X⟩ = 0) :
    ∃ v m', c.run m = pure (v, m') ∧ m'.dev = D' ∧ m'.ticks = m.ticks + N := by
  have key : ∀ A B C : FAssn, ((A ⋆ B) ⋆ C) = ((A ⋆ C) ⋆ B) := fun _ _ _ => by ac_rfl
  exact FTotalTriple.run_dev_ticks (P := fun y => y = r) (Q := fun _ y => y = r)
    ((ht.frame (R := fun y => y = r)).conseq (fun _ h => by rwa [key])
      fun _ _ h => by rwa [key]) hh rfl hs hc h0

/-- **The step count is tight**: a run proved with `N` credits and `N` receipts cannot be paid
with fewer credits: a credit-free start that holds the precondition refutes it. -/
theorem FTotalTriple.not_fewer_credits {α : Type} {P : FAssn} {c : MemM α} {Q Q' : α → FAssn}
    {N M : Nat} (h : FTotalTriple (P ⋆ credits N) c (fun v => Q v ⋆ spent N)) (hM : M < N)
    {m : Mem} {r rF : Res} (hh : Holds m r rF) (hp : P r) (hs : m.FSeq) (hc : CreditFree r rF) :
    ¬ FTotalTriple (P ⋆ credits M) c Q' := fun h' => by
  obtain ⟨v₁, m₁, hr₁, hle⟩ := h'.ticks_le hh hp hs hc.toMeterFree
  obtain ⟨v₂, m₂, hr₂, heq⟩ := h.ticks_eq hh hp hs hc
  rw [hr₁] at hr₂
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.pure_inj hr₂)
  omega

/-! ## Loops that count their body runs -/

section LoopExact

variable {σ ε : Type} {body : MM σ ε} {again : ε → Bool} {inv : σ → Nat → FAssn}
  {post : ε × σ → FAssn}

/-- The assertion after one counted body run: repeat with the invariant at the measure lowered by
exactly one, or exit at zero (`floopNext` with an exact measure). -/
def floopExact (again : ε → Bool) (inv : σ → Nat → FAssn) (post : ε × σ → FAssn) (n : Nat)
    (r : ε × σ) : FAssn :=
  if again r.1 then FAssn.ex fun n' => ⟪n = n' + 1⟫ ⋆ inv r.2 n' else ⟪n = 0⟫ ⋆ post r

theorem floopExact_repeat {n : Nat} {e : ε} {s : σ} {r : Res} (ha : again e = true)
    (hi : inv s n r) : floopExact again inv post (n + 1) (e, s) r := by
  simp only [floopExact, ha, ↓reduceIte]
  exact ⟨n, sep_lift.mpr ⟨rfl, hi⟩⟩

theorem floopExact_exit {e : ε} {s : σ} {r : Res} (ha : again e = false) (hp : post (e, s) r) :
    floopExact again inv post 0 (e, s) r := by
  simp only [floopExact, ha, Bool.false_eq_true, ↓reduceIte]
  exact sep_lift.mpr ⟨by trivial, hp⟩

/-- **A loop that counts its body runs**, stated once over what a logic has to provide: `T` is the logic's
triple of a program of the monad `m`, `ret`, `bind`, `frame`, `conseq`, `ex` and `lift` its rules, and
`loop` unfolds to a run of the body `run` and the loop again (`hloop`). The count makes the number of runs
finite, so no rule of recursion is needed. Instances: `FLogic.loop_exact` (every logic of a sequential
program, `FTriple` and `FTotalTriple` among them) and `CTriple.loop_exact`. -/
theorem loop_exact_of {m : Type → Type} [Monad m]
    {T : FAssn → m (ε × σ) → (ε × σ → FAssn) → Prop} {run loop : σ → m (ε × σ)}
    (hloop : ∀ s, loop s = run s >>= fun r => if again r.1 then loop r.2 else pure r)
    (ret : ∀ {Q : ε × σ → FAssn} (v), T (Q v) (pure v) Q)
    (bind : ∀ {P Q R} {c : m (ε × σ)} {f : ε × σ → m (ε × σ)}, T P c Q → (∀ v, T (Q v) (f v) R) →
      T P (c >>= f) R)
    (frame : ∀ {P R Q} {c : m (ε × σ)}, T P c Q → T (P ⋆ R) c (fun v => Q v ⋆ R))
    (conseq : ∀ {P P' Q Q'} {c : m (ε × σ)}, T P c Q → (∀ r, P' r → P r) → (∀ v r, Q v r → Q' v r) →
      T P' c Q')
    (ex : ∀ {P : Nat → FAssn} {Q} {c : m (ε × σ)}, (∀ n, T (P n) c Q) → T (FAssn.ex P) c Q)
    (lift : ∀ {φ : Prop} {P Q} {c : m (ε × σ)}, (φ → T P c Q) → T (⟪φ⟫ ⋆ P) c Q)
    (step : ∀ s n, T (inv s n ⋆ credits 1) (run s) (fun r => floopExact again inv post n r ⋆ spent 1))
    (s : σ) (n : Nat) :
    T (inv s n ⋆ credits (n + 1)) (loop s) (fun r => post r ⋆ spent (n + 1)) := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    rw [hloop]
    refine bind (conseq (frame (R := credits n) (step s n)) (fun _ h => ?_) fun _ _ h => h)
      fun ⟨e, s'⟩ => ?_
    · rw [credits_add n 1] at h
      rwa [show (inv s n ⋆ (credits n ⋆ credits 1)) = ((inv s n ⋆ credits 1) ⋆ credits n) by ac_rfl] at h
    cases ha : again e
    · simp only [floopExact, ha, Bool.false_eq_true, ↓reduceIte]
      refine conseq (ret (Q := fun r => post r ⋆ spent (n + 1)) (e, s')) (fun _ h => ?_) fun _ _ h => h
      rw [show (((⟪n = 0⟫ ⋆ post (e, s')) ⋆ spent 1) ⋆ credits n) =
        (⟪n = 0⟫ ⋆ ((post (e, s') ⋆ spent 1) ⋆ credits n)) by ac_rfl] at h
      obtain ⟨rfl, h⟩ := sep_lift.mp h
      rw [credits_zero] at h
      exact sep_emp.mp h
    · simp only [floopExact, ha, ↓reduceIte]
      refine conseq (P := FAssn.ex fun n' => ⟪n = n' + 1⟫ ⋆ ((inv s' n' ⋆ credits n) ⋆ spent 1)) ?_
        (fun _ h => ?_) fun _ _ h => h
      · refine ex fun n' => lift fun hn => ?_
        subst hn
        refine conseq (frame (R := spent 1) (ih n' (Nat.lt_succ_self _) s')) (fun _ h => h) fun _ _ h => ?_
        rw [spent_add]
        exact sep_assoc h
      · obtain ⟨n', h⟩ := sep_ex.mp (sep_assoc h)
        refine ⟨n', ?_⟩
        rwa [show ((⟪n = n' + 1⟫ ⋆ inv s' n') ⋆ (spent 1 ⋆ credits n)) =
          (⟪n = n' + 1⟫ ⋆ ((inv s' n' ⋆ credits n) ⋆ spent 1)) by ac_rfl] at h

/-- **A loop that counts its body runs, in every logic** (an exact step count): one run of
the body pays one credit and returns its receipt, and either repeats with the measure lowered by
exactly one or exits at zero. From the measure `n` and `n + 1` credits the loop runs its body
`n + 1` times and returns `n + 1` receipts (in partial correctness: if it exits). A proof over a variable
`L : FLogic` has the rule too (`fsym` takes it, `loopRuleOf`). -/
theorem FLogic.loop_exact (L : FLogic)
    (step : ∀ s n, L.T (inv s n ⋆ credits 1) (body.run s)
      (fun r => floopExact again inv post n r ⋆ spent 1)) (s : σ) (n : Nat) :
    L.T (inv s n ⋆ credits (n + 1)) ((Zig.loop body again).run s) (fun r => post r ⋆ spent (n + 1)) :=
  loop_exact_of (T := L.T) (loop_run body again) L.ret L.bind L.frame L.conseq L.ex L.lift step s n

/-- `FLogic.loop_exact` for total correctness, where `FTotalTriple.not_fewer_credits` shows that `n`
credits do not pay the loop. -/
theorem FTotalTriple.loop_exact
    (step : ∀ s n, FTotalTriple (inv s n ⋆ credits 1) (body.run s)
      (fun r => floopExact again inv post n r ⋆ spent 1)) :
    ∀ s n, FTotalTriple (inv s n ⋆ credits (n + 1)) ((Zig.loop body again).run s)
      (fun r => post r ⋆ spent (n + 1)) :=
  FLogic.total.loop_exact step

/-- `FLogic.loop_exact` for partial correctness. -/
theorem FTriple.loop_exact
    (step : ∀ s n, FTriple (inv s n ⋆ credits 1) (body.run s)
      (fun r => floopExact again inv post n r ⋆ spent 1)) :
    ∀ s n, FTriple (inv s n ⋆ credits (n + 1)) ((Zig.loop body again).run s)
      (fun r => post r ⋆ spent (n + 1)) :=
  FLogic.partial.loop_exact step

/-- `loop_exact_of` for a call of a concurrent function (partial correctness): from the
measure `n` and `n + 1` credits, a run of the loop that exits has run its body `n + 1` times and
returns `n + 1` receipts. -/
theorem CTriple.loop_exact {Tgt : Type} {cbody : CM Tgt σ ε}
    (step : ∀ s n, CTriple (inv s n ⋆ credits 1) (cbody.run s)
      (fun r => floopExact again inv post n r ⋆ spent 1)) (s : σ) (n : Nat) :
    CTriple (inv s n ⋆ credits (n + 1)) ((Zig.loop cbody again).run s)
      (fun r => post r ⋆ spent (n + 1)) :=
  loop_exact_of (T := CTriple) (CM.loop_run cbody again) CTriple.ret CTriple.bind CTriple.frame
    CTriple.conseq CTriple.ex CTriple.lift step s n

/-- The state of a counted loop in a goal with a deadline that started with the measure `N`: the
invariant at the measure `n`, the credits of the runs left and the receipts of the runs so far. -/
private def countedInv (inv : σ → Nat → FAssn) (N : Nat) (s : σ) (n : Nat) : FAssn :=
  ⟪n ≤ N⟫ ⋆ (inv s n ⋆ (credits (n + 1) ⋆ spent (N - n)))

private theorem countedInv_entry {s : σ} {N : Nat} {r : Res} (h : (inv s N ⋆ credits (N + 1)) r) :
    countedInv inv N s N r := by
  refine sep_lift.mpr ⟨Nat.le_refl _, ?_⟩
  rw [Nat.sub_self, spent_zero]
  exact sep_mono_right (fun _ h => sep_emp.mpr h) h

/-- One counted body run as a step of the loop rule of a deadline. -/
private theorem countedInv_step {Tgt : Type} {x : ConcM Tgt (ε × σ)} {N : Nat} {s : σ} {n : Nat}
    (step : CTriple (inv s n ⋆ credits 1) x (fun r => floopExact again inv post n r ⋆ spent 1)) :
    CTriple (countedInv inv N s n) x
      (floopNext again (countedInv inv N) (fun r => post r ⋆ spent (N + 1)) n) := by
  refine CTriple.lift fun hn => ?_
  refine (step.frame (R := credits n ⋆ spent (N - n))).conseq (fun _ h => ?_)
    fun ⟨e, s'⟩ _ h => ?_
  · rw [credits_add n 1] at h
    exact (show (inv s n ⋆ ((credits n ⋆ credits 1) ⋆ spent (N - n))) =
      ((inv s n ⋆ credits 1) ⋆ (credits n ⋆ spent (N - n))) by ac_rfl) ▸ h
  · cases ha : again e
    · refine floopNext_exit ha ?_
      simp only [floopExact, ha, Bool.false_eq_true, ↓reduceIte] at h
      have h := (show (((⟪n = 0⟫ ⋆ post (e, s')) ⋆ spent 1) ⋆ (credits n ⋆ spent (N - n))) =
        (⟪n = 0⟫ ⋆ ((post (e, s') ⋆ credits n) ⋆ (spent (N - n) ⋆ spent 1))) by ac_rfl) ▸ h
      obtain ⟨rfl, h⟩ := sep_lift.mp h
      rw [credits_zero, ← spent_add, Nat.sub_zero] at h
      exact sep_mono_left (fun _ h => sep_emp.mp h) h
    · simp only [floopExact, ha, ↓reduceIte] at h
      obtain ⟨n', h⟩ := sep_ex.mp (sep_assoc h)
      have h := (show ((⟪n = n' + 1⟫ ⋆ inv s' n') ⋆ (spent 1 ⋆ (credits n ⋆ spent (N - n)))) =
        (⟪n = n' + 1⟫ ⋆ (inv s' n' ⋆ (credits n ⋆ (spent (N - n) ⋆ spent 1)))) by ac_rfl) ▸ h
      obtain ⟨rfl, h⟩ := sep_lift.mp h
      refine floopNext_repeat ha (n' := n') (by omega) (sep_lift.mpr ⟨by omega, ?_⟩)
      rwa [← spent_add, show N - (n' + 1) + 1 = N - n' by omega] at h

/-- **The same loop in a goal with a deadline** (`Core/Deadline.lean`): when one run of the body keeps
the deadline `b`, the loop returns within `b * (n + 1)` stops, after exactly `n + 1` body runs. -/
theorem CTriple.deadline_loop_exact {Tgt : Type} {cbody : CM Tgt σ ε} {b : Nat}
    (step : ∀ s n, CTriple (inv s n ⋆ credits 1) ((cbody.run s).deadline b)
      (fun r => floopExact again inv post n r ⋆ spent 1)) (s : σ) (n : Nat) :
    CTriple (inv s n ⋆ credits (n + 1)) (((Zig.loop cbody again).run s).deadline (b * (n + 1)))
      (fun r => post r ⋆ spent (n + 1)) :=
  (CTriple.deadline_loop (countedInv inv n) (fun r => post r ⋆ spent (n + 1))
    (fun s k => countedInv_step (step s k)) s n).pre fun _ h => countedInv_entry h

end LoopExact

end

/-! ## Admissible inputs -/

namespace Witness

open Zig FAssn

/-- `holds_mem` with its frame named: the empty frame, which holds no meter. -/
theorem holds_mem_empty (m : Mem) (hns : m.NoStack := by exact Mem.noStack_of_stacks rfl) :
    Holds m ⟨m.fheap, Know.none, Ghost.unit⟩ ⟨FHeap.empty, Know.none, Ghost.unit⟩ := by
  simpa only [Ghost.exts_none] using
    (holds_exts (E := fun _ => none) (FMatch.fheap m) (fun _ h => h.elim)
      (exts_true (fun _ _ _ h => nomatch h)) hns)

/-- `FAdmit.of_mem` in the plain mode (`Holds.addPlain`). -/
theorem FAdmit.of_mem_plain {P : FAssn} {m : Mem} (hp : P ⟨m.fheap, Know.none, Ghost.unit⟩)
    (hs : m.FSeq) (hns : m.NoStack := by exact Mem.noStack_of_stacks rfl) : FAdmit (P ⋆ plain) :=
  ⟨m, _, _, (holds_mem_empty m hns).addPlain hns fun _ => by simp, sep_plain_intro hp, hs, trivial⟩

/-- `FAdmit.up` in the plain mode. -/
theorem FAdmit.up_plain {P : Assn} {m : Mem} (hp : P m.heap) (hs : m.FSeq)
    (hns : m.NoStack := by exact Mem.noStack_of_stacks rfl) : FAdmit (FAssn.up P ⋆ plain) :=
  FAdmit.of_mem_plain ⟨by simpa using hp, rfl, rfl⟩ hs hns

/-- `FAdmit.of_mem` with `n` credits (`Holds.addCredits`): the frame holds the meter `●n`. -/
theorem FAdmit.of_mem_credits {P : FAssn} {m : Mem} (n : Nat)
    (hp : P ⟨m.fheap, Know.none, Ghost.unit⟩) (hs : m.FSeq)
    (hns : m.NoStack := by exact Mem.noStack_of_stacks rfl) : FAdmit (P ⋆ credits n) :=
  ⟨m, _, _, Holds.addCredits n (holds_mem_empty m hns) (by simp) (by simp) (by simp),
    sep_credits_intro hp n, hs, trivial⟩

end Witness
end Zig
