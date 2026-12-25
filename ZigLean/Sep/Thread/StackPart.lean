import ZigLean.Sep.Mem.Local
import ZigLean.Sep.Core.Stack
import ZigLean.Sep.Core.Tick
import ZigLean.Sep.Fsym.AutoThread
import ZigLean.Sep.Fsym.AutoWP

/-!
# Stack blocks in a thread's part

A std function that keeps a local on its stack (`allocStack n a` … `free q`) runs that block in
the caller's part: a `Thread.Futex.Deadline` (48 bytes) in `Condition.wait` and
`ResetEvent.waitUntilSet`, a `timespec` (16 bytes) in the futex wait, which may run inside the
deadline's wait. This module states the block once for every size `n` and alignment `a`.

* `SPart n a P q bs`: the block `q` with bytes `bs` and its full extent, next to its
  block-indexed residual `P b`. An `fsym` atom; the rules below are its interface.
* `SPart.alloc`, `SPart.free`: a Plain part `r₀` makes the block and gets `r₀` back
  (the plain mode, `EUpd.plain_split`).
* `SPart.alloc_sp`, `SPart.free_sp`: an owned stack token `sp t S D` with room
  (`D + stackCharge n a ≤ S`) makes the block; its residual holds `sp t S (D + stackCharge n a)`,
  the block's entry token and the complete old residual, and `free` restores `sp t S D`.
* `SPart.storeBytes`, `SPart.storeBytes_all`: a store at offset 0 whose alignment divides `a`.
* `stackPre c`: the admission of a caller whose blocks are charged at most `c`: a Plain part, or
  an owned stack token with room `c` and an unmetered residual. `stackPre.elim` selects one
  residual for one block (allocation, free, unmetered) and admits the part inside the block at
  `stackPre (c - stackCharge n a)`, so a callee can allocate a nested block.
-/

namespace Zig

open FAssn

/-- **A stack block in a thread's part**: the block `q` (size `n`, alignment `a`) with bytes
`bs` and its full extent, and its actual block-indexed residual `P b`. An `fsym` atom: its rules
below are its interface, so a fact `SPart … r` stays folded and meets the next rule's
precondition as it is. -/
@[fsym_atom] def SPart (n a : Nat) (P : BlockId → FAssn) (q : Ptr) (bs : Array Byte) : FAssn :=
  FAssn.ex fun A : Nat => FAssn.ex fun b : BlockId =>
    ⟪q.block = some b ∧ q.off = 0 ∧ A % a = 0⟫ ⋆
      ((up (bytesAt q A n .stack bs) ⋆ bext b n .stack) ⋆ P b)

namespace SPart

variable {n a : Nat} {P : BlockId → FAssn} {q : Ptr} {bs : Array Byte}

theorem of {r : Res} {A : Nat} {b : BlockId} (hq : q.block = some b) (h0 : q.off = 0)
    (hA : A % a = 0) (h : ((up (bytesAt q A n .stack bs) ⋆ bext b n .stack) ⋆ P b) r) :
    SPart n a P q bs r :=
  ⟨A, b, sep_lift.mpr ⟨⟨hq, h0, hA⟩, h⟩⟩

theorem get {r : Res} (h : SPart n a P q bs r) :
    ∃ A b, q.block = some b ∧ q.off = 0 ∧ A % a = 0 ∧
      ((up (bytesAt q A n .stack bs) ⋆ bext b n .stack) ⋆ P b) r := by
  obtain ⟨A, b, h⟩ := h
  obtain ⟨⟨h1, h2, h3⟩, h⟩ := sep_lift.mp h
  exact ⟨A, b, h1, h2, h3, h⟩

/-- `allocStack n a` from a Plain part `r₀`: the block, next to the part. A stack block needs
the plain mode (`FTriple.allocStackDrop`), which the part holds (`Res.Plain`) and splits off
(`EUpd.plain_split`). -/
theorem alloc (r₀ : Res) (hpl : r₀.Plain) (ha : 0 < a) (hn : 0 < n) :
    FTTriple (· = r₀) (Zig.allocStack n a)
      (fun q => SPart n a (fun _ => (· = r₀)) q (Array.replicate n .undef)) :=
  FTTriple.eupd (EUpd.plain_split fun _ h => h ▸ hpl)
    (((FTTriple.ofSeq (FTriple.allocStackDrop n a ha hn) (ThreadLocal.allocStack n a)).frame
      (R := (· = r₀))).conseq
      (fun _ h => sep_comm h)
      fun q r h => by
        obtain ⟨A, h⟩ := sep_ex.mp h
        obtain ⟨b, h⟩ := sep_ex.mp h
        obtain ⟨⟨h1, h2, -, h3⟩, h⟩ := sep_lift.mp (sep_assoc h)
        exact of h1 h2 h3 h)

/-- The `free` of the block from a Plain part: the part is `r₀` again. -/
theorem free {r₀ : Res} (hn : 0 < n) (hbs : bs.size = n) :
    FTTriple (SPart n a (fun _ => (· = r₀)) q bs) (Zig.free q) (fun _ => (· = r₀)) := by
  intro m r rF hh hp hc ho
  obtain ⟨A, b, hq, h0, _, hp⟩ := hp.get
  have hf : FTTriple (up (bytesAt q A n .stack bs) ⋆ bext b n .stack) (Zig.free q)
      (fun _ => emp) :=
    (FTTotalTriple.ofSeq (FTotalTriple.free hq hbs h0 hn (by decide))
      (ThreadLocal.free_of (Within.refl _).sepL (Within.refl _).sepR hq hbs h0)).toPartial
  have ht := (hf.frame (R := (· = r₀))).post (Q' := fun _ => (· = r₀)) fun _ r h =>
      (sep_emp (P := (· = r₀)) (r := r)).mp (sep_comm h)
  exact ht m r rF hh hp hc ho

/-- A store of the bytes `bs'` at offset 0 of the block, at an alignment `al` that divides the
block's. -/
theorem storeBytes {al : Nat} (bs' : Array Byte) (hn : 0 < bs'.size) (hk : bs'.size ≤ bs.size)
    (hal : al ∣ a) :
    FTTriple (SPart n a P q bs) (Zig.storeBytes q al bs')
      (fun _ => SPart n a P q (writeBytes bs 0 bs')) := by
  intro m r rF hh hp hc ho
  obtain ⟨A, b, hq, h0, hA, hp⟩ := hp.get
  have hAl : A % al = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hal (Nat.dvd_of_mod_eq_zero hA))
  have ht := ((by fsym : FTTriple (up (bytesAt q A n .stack bs) ⋆ bext b n .stack)
    (Zig.storeBytes q al bs') _).frame
    (R := P b)).post (Q' := fun _ => SPart n a P q (writeBytes bs 0 bs')) fun _ r h =>
      of hq h0 hA h
  exact ht m r rF hh hp hc ho

/-- A store of a whole block's bytes `bs'` (`Deadline.init`, an undefined `timespec`). -/
theorem storeBytes_all {al : Nat} {bs' : Array Byte} (hn : 0 < n) (hbs : bs.size = n)
    (hbs' : bs'.size = n) (hal : al ∣ a) :
    FTTriple (SPart n a P q bs) (Zig.storeBytes q al bs') (fun _ => SPart n a P q bs') :=
  (storeBytes bs' (by omega) (by omega) hal).post fun _ _ h => by
    rwa [writeBytes_all (by rw [hbs, hbs'])] at h

/-- The budgeted allocation. The stack token changes in the caller part; only the residual `R`
is framed. `cur t` is returned for the local-step lift to remove. -/
theorem alloc_sp {t S D : Nat} (R : FAssn) (ha : 0 < a) (hn : 0 < n)
    (hfit : D + stackCharge n a ≤ S) :
    FTTotalTriple ((sp t S D ⋆ R) ⋆ cur t) (Zig.allocStack n a)
      (fun q => SPart n a
        (fun b => sp t S (D + stackCharge n a) ⋆ (ent t (some b) D (stackCharge n a) ⋆ R))
        q (Array.replicate n .undef) ⋆ cur t) := by
  have ht := FTTotalTriple.ofSeq
    (FTotalTriple.allocStack_sp (t := t) (S := S) (D := D) n a ha hn hfit)
    (ThreadLocal.allocStack n a)
  refine (ht.frame (R := R)).conseq ?_ ?_
  · intro r h
    have he : ((sp t S D ⋆ R) ⋆ cur t) = ((cur t ⋆ sp t S D) ⋆ R) := by ac_rfl
    rw [he] at h
    exact h
  · intro q r h
    obtain ⟨A, h⟩ := sep_ex.mp h
    obtain ⟨b, h⟩ := sep_ex.mp h
    obtain ⟨⟨hq, h0, -, hA⟩, h⟩ := sep_lift.mp (sep_assoc h)
    have he :
        (((up (bytesAt q A n .stack (Array.replicate n .undef)) ⋆ bext b n .stack) ⋆
          (cur t ⋆ (sp t S (D + stackCharge n a) ⋆ ent t (some b) D (stackCharge n a)))) ⋆ R) =
        (((up (bytesAt q A n .stack (Array.replicate n .undef)) ⋆ bext b n .stack) ⋆
          (sp t S (D + stackCharge n a) ⋆ (ent t (some b) D (stackCharge n a) ⋆ R))) ⋆
            cur t) := by ac_rfl
    rw [he] at h
    obtain ⟨rD, rC, hd, rfl, hD, hcur⟩ := h
    exact ⟨rD, rC, hd, rfl, of hq h0 hA hD, hcur⟩

/-- Free the top block and its entry token. The caller's stack depth and the complete residual
resource are restored; no framed stack token is updated. -/
theorem free_sp {t S D : Nat} (R : FAssn) (hn : 0 < n) (hbs : bs.size = n) :
    FTTotalTriple
      (SPart n a
        (fun b => sp t S (D + stackCharge n a) ⋆ (ent t (some b) D (stackCharge n a) ⋆ R))
        q bs ⋆ cur t)
      (Zig.free q) (fun _ => (sp t S D ⋆ R) ⋆ cur t) := by
  have hstep (A : Nat) (b : BlockId) (hq : q.block = some b) (h0 : q.off = 0) :
      FTTotalTriple
        (((up (bytesAt q A n .stack bs) ⋆ bext b n .stack) ⋆
          (sp t S (D + stackCharge n a) ⋆ (ent t (some b) D (stackCharge n a) ⋆ R))) ⋆ cur t)
        (Zig.free q) (fun _ => (sp t S D ⋆ R) ⋆ cur t) := by
    have ht := FTTotalTriple.ofSeq
      (FTotalTriple.free_sp (p := q) (A := A) (Sz := n) (K := .stack) (bs := bs) (b := b)
        (t := t) (S := S) (D := D + stackCharge n a) (ℓ := D) (c := stackCharge n a)
        hq hbs h0 hn (by decide) rfl)
      (ThreadLocal.free_of (Within.refl _).sepL.sepL (Within.refl _).sepR.sepL hq hbs h0)
    refine (ht.frame (R := R ⋆ cur t)).conseq ?_ ?_
    · intro r h
      have he :
          (((up (bytesAt q A n .stack bs) ⋆ bext b n .stack) ⋆
            (sp t S (D + stackCharge n a) ⋆ (ent t (some b) D (stackCharge n a) ⋆ R))) ⋆
              cur t) =
          (((up (bytesAt q A n .stack bs) ⋆ bext b n .stack) ⋆
            (ent t (some b) D (stackCharge n a) ⋆ sp t S (D + stackCharge n a))) ⋆
              (R ⋆ cur t)) := by ac_rfl
      rw [he] at h
      exact h
    · intro _ _ h
      exact sep_assoc' h
  have ht : FTTotalTriple
      (FAssn.ex fun A : Nat => FAssn.ex fun b : BlockId =>
        ⟪q.block = some b ∧ q.off = 0 ∧ A % a = 0⟫ ⋆
          (((up (bytesAt q A n .stack bs) ⋆ bext b n .stack) ⋆
            (sp t S (D + stackCharge n a) ⋆ (ent t (some b) D (stackCharge n a) ⋆ R))) ⋆ cur t))
      (Zig.free q) (fun _ => (sp t S D ⋆ R) ⋆ cur t) := by
    refine FTTotalTriple.ex fun A => FTTotalTriple.ex fun b => FTTotalTriple.lift fun hq => ?_
    exact hstep A b hq.1 hq.2.1
  refine ht.conseq ?_ (fun _ _ h => h)
  intro r h
  obtain ⟨rD, rC, hd, rfl, hD, hcur⟩ := h
  obtain ⟨A, b, hq, h0, hA, hD⟩ := hD.get
  exact ⟨A, b, sep_lift.mpr ⟨⟨hq, h0, hA⟩, ⟨rD, rC, hd, rfl, hD, hcur⟩⟩⟩

/-- The block's bytes and extent add no obligation to the residual's real tick resource. -/
theorem unmetered (hu : ∀ b r, P b r → 0 < r.gh.ac.frag .unmetered) {r : Res}
    (h : SPart n a P q bs r) : 0 < r.gh.ac.frag .unmetered := by
  obtain ⟨_, b, _, _, _, rD, rP, _, rfl, _, hp⟩ := h.get
  have := hu b rP hp
  change 0 < rD.gh.ac.frag .unmetered + rP.gh.ac.frag .unmetered
  omega

/-- The block's bytes and extent keep a Plain residual Plain: a blocking call while the block
lives (a Plain admission, e.g. `MutexImpl.lock_plain_pre`) admits the part. -/
theorem plain (hpl : ∀ b r, P b r → r.Plain) {r : Res} (h : SPart n a P q bs r) : r.Plain := by
  obtain ⟨_, b, _, _, _, rD, rP, _, rfl, _, hp⟩ := h.get
  obtain ⟨h1, h2⟩ := hpl b rP hp
  exact ⟨by change 0 < rD.gh.ac.frag .noStack + rP.gh.ac.frag .noStack; omega,
    by change 0 < rD.gh.ac.frag .unmetered + rP.gh.ac.frag .unmetered; omega⟩

end SPart

/-- **The admission of a caller whose stack blocks are charged at most `c`**: a concrete Plain
part, or an owned stack token with room `c` and a real unmetered residual. No other part
supplies stack room. -/
def stackPre (c : Nat) : ThreadId → FAssn := fun t r => r.Plain ∨ ∃ (S D : Nat) (rRest : Res),
  D + c ≤ S ∧ 0 < rRest.gh.ac.frag .unmetered ∧ (sp t S D ⋆ (· = rRest)) r

/-- Room for more is room for less. -/
theorem stackPre.mono {c c' : Nat} {t : ThreadId} {r : Res} (h : stackPre c t r) (hc : c' ≤ c) :
    stackPre c' t r :=
  h.imp_right fun ⟨S, D, rRest, hfit, h⟩ => ⟨S, D, rRest, Nat.le_trans (Nat.add_le_add_left hc D) hfit, h⟩

theorem stackPre.unmetered {c : Nat} {t : ThreadId} {r : Res}
    (h : stackPre c t r) : 0 < r.gh.ac.frag .unmetered := by
  rcases h with hp | ⟨S, D, rRest, _, hu, hpart⟩
  · exact hp.2
  · obtain ⟨rs, rr, _, he, _, hr⟩ := hpart
    subst rr
    rw [he]
    change 0 < rs.gh.ac.frag .unmetered + rRest.gh.ac.frag .unmetered
    omega

/-- **Select one actual residual for a block of size `n`, alignment `a`.** Both admissions use
the same allocation and free rules; the budgeted branch changes its owned stack token. The part
inside the block is admitted again with the remaining charge (`c - stackCharge n a`), for a
nested block: a Plain part stays Plain (its fragments only grow), and a budgeted one holds
`sp t S (D + stackCharge n a)` next to the block, its entry token and the old residual. It has the
bytes of the old part next to the block's. -/
theorem stackPre.elim {n a c : Nat} {t : ThreadId} {r₀ : Res} (ha : 0 < a) (hn : 0 < n)
    (hc : stackCharge n a ≤ c) (hp : stackPre c t r₀) :
    ∃ TR : BlockId → FAssn,
      (∀ b r, TR b r → 0 < r.gh.ac.frag .unmetered) ∧
      FTTriple ((· = r₀) ⋆ cur t) (Zig.allocStack n a)
        (fun q => SPart n a TR q (Array.replicate n .undef) ⋆ cur t) ∧
      (∀ q bs, bs.size = n → FTTriple (SPart n a TR q bs ⋆ cur t)
        (Zig.free q) (fun _ => (· = r₀) ⋆ cur t)) ∧
      (∀ q bs r, SPart n a TR q bs r → stackPre (c - stackCharge n a) t r) ∧
      (∀ q bs r, SPart n a TR q bs r →
        ∃ x : Res, FHeap.Disjoint r₀.heap x.heap ∧ r.heap = r₀.heap ∪ x.heap) := by
  rcases hp with hp | ⟨S, D, rRest, hfit, hu, hpart⟩
  · refine ⟨fun _ => (· = r₀), ?_, (SPart.alloc r₀ hp ha hn).frame,
      fun q bs hbs => (SPart.free hn hbs).frame, ?_, fun q bs r h => ?_⟩
    rotate_right
    · obtain ⟨_, _, _, _, _, rD, rP, hd, rfl, _, hP⟩ := h.get
      obtain rfl : rP = r₀ := hP
      exact ⟨rD, hd.symm, FHeap.union_comm hd⟩
    · intro _ r hr
      subst r
      exact hp.2
    · intro q bs r h
      obtain ⟨_, _, _, _, _, rD, rP, _, rfl, _, hP⟩ := h.get
      have hP : rP = r₀ := hP
      refine .inl ⟨?_, ?_⟩
      · change 0 < rD.gh.ac.frag .noStack + rP.gh.ac.frag .noStack
        have := hp.1
        rw [hP]
        omega
      · change 0 < rD.gh.ac.frag .unmetered + rP.gh.ac.frag .unmetered
        have := hp.2
        rw [hP]
        omega
  · obtain ⟨rs, rr, hd, he, hs, hr⟩ := hpart
    subst rr
    subst r₀
    have hrestore : ∀ r, (sp t S D ⋆ (· = rRest)) r →
        r = ⟨rs.heap ∪ rRest.heap, rs.know.union rRest.know, rs.gh.add rRest.gh⟩ := by
      intro r hr
      obtain ⟨rs', rr', _, he', hs', hr'⟩ := hr
      subst rr'
      rw [he', sp_gres hs', sp_gres hs]
    refine ⟨fun b => sp t S (D + stackCharge n a) ⋆
      (ent t (some b) D (stackCharge n a) ⋆ (· = rRest)), ?_, ?_, ?_, ?_, fun q bs r h => ?_⟩
    rotate_right
    · obtain ⟨_, _, _, _, _, rD, rP, hdP, rfl, _, rs', rT, _, rfl, hs', re, rq, _, rfl, he, hq⟩ := h.get
      obtain rfl : rq = rRest := hq
      have h0 : ∀ h : FHeap, FHeap.empty ∪ h = h := FHeap.empty_union
      simp only [hs.1, hs'.1, he.1, h0] at hdP ⊢
      exact ⟨rD, hdP.symm, FHeap.union_comm hdP⟩
    · intro b r hr
      obtain ⟨rsp, rt, _, hsum, _, htail⟩ := hr
      obtain ⟨re, rr, _, htailEq, _, hr⟩ := htail
      subst rr
      rw [hsum, htailEq]
      change 0 < rsp.gh.ac.frag .unmetered +
        (re.gh.ac.frag .unmetered + rRest.gh.ac.frag .unmetered)
      omega
    · exact (SPart.alloc_sp (t := t) (S := S) (D := D) (· = rRest) ha hn
          (by omega)).toPartial.pre
        fun r h => sep_mono_left (fun _ he => by
          rw [he]
          exact ⟨rs, rRest, hd, rfl, hs, rfl⟩) h
    · intro q bs hbs
      exact (SPart.free_sp (t := t) (S := S) (D := D) (· = rRest) hn hbs).toPartial.post
        fun _ _ h => sep_mono_left hrestore h
    · intro q bs r h
      obtain ⟨A, b, _, _, _, h⟩ := h.get
      have he :
          ((up (bytesAt q A n .stack bs) ⋆ bext b n .stack) ⋆
            (sp t S (D + stackCharge n a) ⋆ (ent t (some b) D (stackCharge n a) ⋆ (· = rRest)))) =
          (sp t S (D + stackCharge n a) ⋆ ((up (bytesAt q A n .stack bs) ⋆ bext b n .stack) ⋆
            (ent t (some b) D (stackCharge n a) ⋆ (· = rRest)))) := by ac_rfl
      rw [he] at h
      obtain ⟨rsp, rIn, hdIn, heIn, hsp, hIn⟩ := h
      refine .inr ⟨S, D + stackCharge n a, rIn, by omega, ?_, ⟨rsp, rIn, hdIn, heIn, hsp, rfl⟩⟩
      obtain ⟨rX, rT, _, hX, _, hT⟩ := hIn
      obtain ⟨re, rq, _, hT', _, hq⟩ := hT
      subst rq
      rw [hX, hT']
      change 0 < rX.gh.ac.frag .unmetered +
        (re.gh.ac.frag .unmetered + rRest.gh.ac.frag .unmetered)
      omega

/-- A block's residual splits off the block. -/
theorem SPart.sep {n a : Nat} {P : BlockId → FAssn} {R : FAssn} {q : Ptr} {bs : Array Byte} :
    SPart n a (fun b => P b ⋆ R) q bs = (SPart n a P q bs ⋆ R) := by
  funext r
  refine propext ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨A, b, hq, h0, hA, h⟩ := h.get
    obtain ⟨r₁, r₂, hd, he, h₁, h₂⟩ := sep_assoc' h
    exact ⟨r₁, r₂, hd, he, .of hq h0 hA h₁, h₂⟩
  · obtain ⟨r₁, r₂, hd, he, h₁, h₂⟩ := h
    obtain ⟨A, b, hq, h0, hA, h₁⟩ := h₁.get
    exact .of hq h0 hA (sep_assoc ⟨r₁, r₂, hd, he, h₁, h₂⟩)

/-- **Several blocks of size `n`, alignment `a` that live at the same time** (`stackPre.elim` is one
block): the caller's part `r₀` is `T 0`, push `i` takes `T i` to the block with its token `E i`
and `T (i + 1)`, and its `free` takes them back. No `T i` holds other bytes than `r₀`. -/
theorem stackPre.blocks {n a k : Nat} {t : ThreadId} {r₀ : Res} (ha : 0 < a) (hn : 0 < n)
    (hp : stackPre (k * stackCharge n a) t r₀) :
    ∃ (T : Nat → FAssn) (E : Nat → BlockId → FAssn), T 0 = (· = r₀) ∧
      (∀ i, i < k → FTTriple (T i ⋆ cur t) (Zig.allocStack n a)
        (fun q => (SPart n a (E i) q (Array.replicate n .undef) ⋆ T (i + 1)) ⋆ cur t)) ∧
      (∀ i q bs, bs.size = n → FTTriple ((SPart n a (E i) q bs ⋆ T (i + 1)) ⋆ cur t) (Zig.free q)
        (fun _ => T i ⋆ cur t)) ∧
      ∀ i r, T i r → r.heap = r₀.heap := by
  rcases hp with hp | ⟨S, D, rRest, hfit, hu, hpart⟩
  · have he : ∀ q bs, SPart n a (fun _ => (· = r₀)) q bs =
        (SPart n a (fun _ => emp) q bs ⋆ (· = r₀)) := fun q bs => by
      rw [← SPart.sep]; congr 1; funext _ r
      exact propext ⟨fun h => sep_comm (sep_emp.mpr h),
        fun h => (sep_emp (P := (· = r₀))).mp (sep_comm h)⟩
    refine ⟨fun _ => (· = r₀), fun _ _ => emp, rfl, fun i _ => ?_, fun i q bs hbs => ?_,
      fun _ r h => congrArg Res.heap h⟩
    · simpa only [he] using (SPart.alloc r₀ hp ha hn).frame (R := cur t)
    · simpa only [he] using (SPart.free (a := a) (q := q) (r₀ := r₀) hn hbs).frame (R := cur t)
  · obtain ⟨rs, rr, hd, he, hs, hr⟩ := hpart
    subst rr
    subst r₀
    have h0 : ∀ h : FHeap, FHeap.empty ∪ h = h := FHeap.empty_union
    have hsp : ∀ i q bs, SPart n a (fun b => sp t S (D + i * stackCharge n a + stackCharge n a) ⋆
        (ent t (some b) (D + i * stackCharge n a) (stackCharge n a) ⋆ (· = rRest))) q bs =
        (SPart n a (fun b => ent t (some b) (D + i * stackCharge n a) (stackCharge n a)) q bs ⋆
          (sp t S (D + (i + 1) * stackCharge n a) ⋆ (· = rRest))) := fun i q bs => by
      rw [← SPart.sep, show D + (i + 1) * stackCharge n a =
        D + i * stackCharge n a + stackCharge n a by rw [Nat.succ_mul, Nat.add_assoc]]
      congr 1; funext b; ac_rfl
    refine ⟨fun i => sp t S (D + i * stackCharge n a) ⋆ (· = rRest),
      fun i b => ent t (some b) (D + i * stackCharge n a) (stackCharge n a), ?_, fun i hi => ?_,
      fun i q bs hbs => ?_, fun i r h => ?_⟩
    · funext r
      refine propext ⟨fun ⟨rs', rr', _, he', hs', hr'⟩ => ?_, fun h => ?_⟩
      · subst rr'
        rw [he', sp_gres hs', sp_gres hs, Nat.zero_mul, Nat.add_zero]
      · subst h
        show (sp t S (D + 0 * stackCharge n a) ⋆ (· = rRest)) _
        rw [Nat.zero_mul]
        exact ⟨rs, rRest, hd, rfl, hs, rfl⟩
    · have hk : (i + 1) * stackCharge n a ≤ k * stackCharge n a := Nat.mul_le_mul_right _ hi
      rw [Nat.succ_mul] at hk
      simpa only [hsp] using (SPart.alloc_sp (t := t) (S := S) (D := D + i * stackCharge n a)
        (· = rRest) ha hn (by omega)).toPartial
    · simpa only [hsp] using (SPart.free_sp (a := a) (t := t) (S := S) (D := D + i * stackCharge n a)
        (q := q) (· = rRest) hn hbs).toPartial
    · obtain ⟨rs', rr', _, rfl, hs', hr'⟩ := h
      subst rr'
      simp only [hs.1, hs'.1, h0]

end Zig
