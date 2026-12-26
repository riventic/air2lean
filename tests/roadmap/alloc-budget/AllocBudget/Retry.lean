import AllocBudget.Admission
import AllocBudget.Total

/-!
# An entry that retries for ever: partially correct, not totally

`retry` is a wrong `alloc` for `Budget`: refused, it asks again. It meets the partial contract of `alloc`
(`retry_partial`): a run that returns has a grant. It meets no total one (`retry_not_total`), whatever the deadline and
the postcondition, although its child, the program's `FixedBufferAllocator`, meets the total contract: a request
above the limit is refused each time (`retry_never`). So the deadline in `cAllocSpec_total` says something that
`cAllocSpec` does not. `mutants.py` has the same fault in the generated code (`budget-alloc-retries`).
-/

namespace AllocBudget.Start

open Zig Zig.Witness Zig.FAssn Gen Gen.Budget AllocBudget

/-- `while (true) if (budget.alloc(…)) |p| return p;` -/
def retry [Ext] (ctx : Ptr) (n : BitVec 64) (k : Nat) (ra : BitVec 64) : ConcM Tgt (Option Ptr) :=
  (Zig.loop (StateT.lift (vt.alloc ctx n k ra) : CM Tgt Unit (Option Ptr)) (·.isNone)).run' ()

section

variable [Ext] (CI : ChildAlloc) (h : CAllocSpec (CVTable.dispatch tables CI.fns) CI.cctx CI.toFAllocInv)
  (ctx : Ptr) (L : BitVec 64) (γ : Nat)

/-- An invariant of the refused calls is one of the loop. -/
theorem retry_of {P : FAssn} {Q : Option Ptr → FAssn} {n ra : BitVec 64} {k : Nat}
    (ht : CTriple P (vt.alloc ctx n k ra) fun r => if r.isNone then P else Q r) : CTriple P (retry ctx n k ra) Q :=
  CTriple.bind (CTriple.loop (fun _ => P) (fun r => Q r.1) (fun s => by
    rw [StateT.run_lift]
    exact CTriple.bind ht fun r => CTriple.ret (Q := fun x : Option Ptr × Unit => if x.1.isNone then P else Q x.1)
      (r, s)) ()) fun r => CTriple.ret (Q := Q) r.1

include h

/-- **The partial contract of `alloc` holds.** -/
theorem retry_partial (n : BitVec 64) (k : Nat) (ra : BitVec 64) (φ : Frac) (hn : 0 < n.toNat) (hk : k < 64)
    (hfit : (specInv CI ctx L γ).fits n.toNat k) :
    CTriple ((specInv CI ctx L γ).own ⋆ (specInv CI ctx L γ).fee φ) (retry ctx n k ra)
      ((specInv CI ctx L γ).allocPost n.toNat k φ) :=
  retry_of ctx (((cAllocSpec CI h ctx L γ).alloc n k ra φ hn hk hfit).post fun r _ x => by cases r <;> exact x)

/-- **A request above the limit never returns.** -/
theorem retry_never (n : BitVec 64) (k : Nat) (ra : BitVec 64) (φ : Frac) (hk : k < 64) (hL : L.toNat < n.toNat) :
    CTriple ((specInv CI ctx L γ).own ⋆ (specInv CI ctx L γ).fee φ) (retry ctx n k ra) (fun _ => ⟪False⟫) := by
  refine retry_of ctx ?_
  have e : (specInv CI ctx L γ).own = ((inv CI ctx L γ).own ⋆ plain) := rfl
  rw [e, FAssn.sep_right_comm_eq]
  refine CTriple.tally_any (fun c => alloc_at CI h ctx L γ c n k ra φ (by omega) hk fun h => absurd h (by omega))
    fun c r _ x => ?_
  cases r with
  | none => exact sep_mono_left (fun _ => sep_mono_left fun _ => tallyInvAt.any) x
  | some p =>
    obtain ⟨_, _, -, rfl, h1, -⟩ := x
    obtain ⟨_, _, -, rfl, ⟨u, h2⟩, -⟩ := h1
    have ⟨h3, h4⟩ := (sep_lift.mp h2).1
    omega

end

/-- **The program's own `Budget`, with a limit of 8, does not return 9 bytes**: over the child of the program, in a
state that the program reaches, `retry` keeps no deadline. -/
theorem retry_not_total [Ext] : ∃ (c ctx : Ptr) (A γ γ' : Nat), ∀ (d : Nat) (ra : BitVec 64) (Q : Option Ptr → FAssn),
    ¬ CTriple ((specInv (fba c (buf A) γ 0) ctx 8 γ').own ⋆ (specInv (fba c (buf A) γ 0) ctx 8 γ').fee Frac.one)
      ((retry ctx 9 0 ra).deadline d) Q := by
  obtain ⟨c, ctx, A, γ, m, hs, h⟩ := setup_admits
  have h := h.eupd hs (EUpd.frame (R := plain) (tallyInv_start (hdr := mem (fba c (buf A) γ 0) ctx 8)
    (limit := (8 : BitVec 64).toNat) (CI := fba c (buf A) γ 0) (φ := Frac.one)))
  rw [sep_ex_eq] at h
  obtain ⟨γ', r, rF, hh, hp⟩ := h.ex
  refine ⟨c, ctx, A, γ, γ', fun d ra Q => CTriple.no_deadline
    (retry_never _ (fba_spec c (buf A) γ 0) ctx 8 γ' 9 0 ra Frac.one (by decide) (by decide)) hh ?_ hs⟩
  rw [fee_one]
  exact of_eq (FAssn.sep_right_comm_eq _ _ _) hp

end AllocBudget.Start
