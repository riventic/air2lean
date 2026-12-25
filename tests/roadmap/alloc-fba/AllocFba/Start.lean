import AllocFba.Client
import ZigLean.Sep.Fsym.AutoAll
import ZigLean.Sep.Iface.StartGlobals

/-!
# The strength example: the FBA client from the program's start

`client_start`: from the program's actual start memory (`Gen.mem0`, every placement and every
sequence of the oracle's words, which `@returnAddress()` reads) with a stack budget, the
client runs to a result that satisfies `Res`. The precondition of `client_spec` (`Client.lean`)
is derived from the start resources (`FTotalTriple.run_init_stack_claims_prefix`), so the
contract is not vacuous.

The proof names the globals the client uses (`gs`): the buffer, the four entry functions and the
vtable constant, blocks 0–5 in every Zig version. The others (`Gen.globals0` after them: Zig
0.15.2's and 0.14.1's empty constant that their std's `mem.sliceAsBytes` returns for an empty
slice, none in 0.16.0 and 0.17.1) stay a frame (`run_init_stack_claims_prefix`), so one proof
text holds for every version.
-/

open Zig Zig.Witness Zig.FAssn AllocFba AllocFba.Gen AllocFba.FBA

namespace AllocFba.Client

/-- The globals the client uses: the buffer, the four entry functions, the vtable. -/
def gs : List (Array Byte × Nat × BlockKind) :=
  [(Array.replicate 16 .undef, 1, .global), (#[.undef], 1, .constGlobal), (#[.undef], 1, .constGlobal),
    (#[.undef], 1, .constGlobal), (#[.undef], 1, .constGlobal), (vtableBytes fns.toList, 8, .constGlobal)]

theorem globals0_eq : globals0 = gs ++ globals0.drop gs.length := by decide +kernel

/-- The generated start memory: these globals, then the program's others. -/
theorem mem0_eq (σ : Placement) (arbitrary : Array (BitVec 64)) : mem0 σ arbitrary =
    { Mem.ofGlobals σ (gs ++ globals0.drop gs.length) with arbitrary } := by
  rw [← globals0_eq]; rfl

theorem gs_fit : Mem.GlobalsFit (gs ++ globals0.drop gs.length) := by decide +kernel

theorem gs_lo : ∀ g ∈ gs ++ globals0.drop gs.length, g.2.2.mappedLo = 0 := by decide +kernel

/-- The client from the start resources of the globals it uses. -/
theorem client_start_own (S : Nat) (hS : stackCharge 24 8 + stackCharge 24 8 ≤ S) (v : BitVec 8) :
    FTotalTriple ((globals gs ⋆ stackStart S) ⋆ gclaims gs) (fba_client v)
      (fun x => FAssn.ex fun R : FAssn => ⟪Res v x⟫ ⋆ R) := by
  simp only [globals, gclaims, stackStart, gs, List.length_cons, List.length_nil, sepN,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Nat.reduceAdd, vtableBytes_size, VTableFns.toList,
    Nat.reduceMul, Array.size_replicate, List.size_toArray, Zig.sep_emp_eq]
  -- the buffer and the vtable first; the entry functions' globals, which the client does not touch, are framed
  let V := gblock 5 (vtableBytes fns.toList) 8 .constGlobal
  let f (j : BlockId) := gblock j #[.undef] 1 .constGlobal ⋆ bclaim j 0 1
  refine FTotalTriple.pre (P := gblock 0 (Array.replicate 16 .undef) 1 .global ⋆ (V ⋆ (bclaim 0 0 16 ⋆
      (cur 0 ⋆ (sp 0 S 0 ⋆ (unmetered ⋆ (bclaim 5 0 32 ⋆ (f 1 ⋆ (f 2 ⋆ (f 3 ⋆ f 4))))))))))
    ?_ fun _ h => ac_cast h (by simp only [V, f, VTableFns.toList]; ac_rfl)
  -- the buffer as a region with a share at the allocator's bound `12`; the vtable is known
  refine FTotalTriple.eupd (EUpd.trans (EUpd.frame (gblock_region (n := 12) (by decide) (by decide)
    (Nat.dvd_refl 1) (by simp) (by simp))) (EUpd.frameL (EUpd.frame (gblock_vtR (by decide) (by decide)
      (by simp [VTableFns.toList]))))) ?_
  rw [sep_ex_eq]
  refine FTotalTriple.ex fun A => FTotalTriple.pre ?_ fun _ h => sep_assoc h
  refine FTotalTriple.lift fun ⟨_, _, hA⟩ => ?_
  simp only [Array.size_replicate] at hA ⊢
  -- the client's contract with an empty stack, framed; its claim is the allocator's part
  -- `[0,12)` of the buffer's claim
  exact FTotalTriple.pre
    (((client_spec v A S 0 Frac.one.half (Array.replicate 16 .undef) (by simp) (by omega)).frame
      (R := (known 0 A ⋆ bauth 0 16 .global Frac.one.half) ⋆ (bclaim 0 12 16 ⋆ (V ⋆ (unmetered ⋆
        (bclaim 5 0 32 ⋆ (f 1 ⋆ (f 2 ⋆ (f 3 ⋆ f 4))))))))).post
      fun _ _ h => ⟨_, sep_assoc h⟩)
    fun _ h => by
      rw [← bclaim_split (lo := 0) (m := 12) (hi := 16) (by omega) (by omega)] at h
      have h := sep_lift.mpr ⟨(by omega : 0 + stackCharge 24 8 + stackCharge 24 8 ≤ S), h⟩
      exact ac_cast h (by simp only [V]; ac_rfl)

/-- **The client from the program's start.** With a stack budget that covers its frame and the
slot of a wrapper it calls, and a placement that has room for the stack, the client run from
`Gen.mem0` returns a result that satisfies `Res`. -/
theorem client_start (σ : Placement) (arbitrary : Array (BitVec 64)) (S : Nat)
    (hS : stackCharge 24 8 + stackCharge 24 8 ≤ S)
    (hr : ((mem0 σ arbitrary).reserveAt? 0 S).isSome) (v : BitVec 8) :
    ∃ x m', (fba_client v).run ((mem0 σ arbitrary).withStack S) = pure (x, m') ∧ Res v x := by
  rw [mem0_eq] at hr ⊢
  rw [Mem.reserveAt?_oracle] at hr
  obtain ⟨x, m', r', hrun, -, hq, -⟩ :=
    FTotalTriple.run_init_stack_claims_prefix σ gs _ gs_fit gs_lo S hr arbitrary
      (client_start_own S hS v)
  simp only [sep_ex_eq] at hq
  obtain ⟨R, hq⟩ := hq
  exact ⟨x, m', hrun, (sep_lift.mp (sep_assoc hq)).1⟩

end AllocFba.Client
