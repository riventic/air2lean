import Publish.V0_17_1.Proofs
import ZigLean.Sep.Iface.AllocStrict
import ZigLean.Sep.Sync.StructRest

/-!
# The hypotheses of `publishRead`'s theorems hold together

`publishRead_spec` and `publishRead_safe` (`Publish/V0_17_1/Proofs.lean`) ask for an allocator that
meets `CAllocSpec` and for a memory in which one thread owns it (`Start`). Here both hold, under every
placement, for the library's allocator that grants nothing (`CVTable.sink`) at the start memory of a
program with that allocator's vtable as a `const` global. So neither theorem is empty. That the program
also reads the 42 which it publishes is `Publish.Run.reads`.
-/

open Zig Zig.Conc Zig.PublishClient FAssn

namespace Publish.Admission

open Publish.V0_17_1

/-- The program's external functions: the entries of the allocator that grants nothing. -/
@[reducible] def ext : Ext where
  call0 _ _ _ _ _ := pure none
  call1 _ _ _ _ _ := pure ()

/-- The allocator of `ext` meets the contract. -/
theorem contract (ctx : Ptr) : letI := ext
    CAllocSpec (CVTable.env (env ⟨fun _ _ => pure none, fun _ _ => pure false, fun _ _ => pure none,
      fun _ _ => pure ()⟩) VTableFns.sink) ctx FAllocInv.sink :=
  letI := ext
  (CAllocSpec.sink ctx).congr (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    fun _ _ _ _ => rfl

/-- The program's globals: the vtable (block 0) and one more byte. -/
def gs : List (Array Byte × Nat × BlockKind) := sinkGlobals #[.undef]

theorem vt_known (σ : Placement) :
    (Mem.ofGlobals σ gs).Knows (vtR ⟨some 0, 0⟩ VTableFns.sink.toList) := by
  obtain ⟨r, rF, hh, h⟩ := FAllocInv.sink_start (bad := fun _ _ => false) σ (k := 0) Frac.one
    (bs := #[.undef]) (by decide) (by decide) (by decide) rfl
  exact .of_holds hh (R := (FAllocInv.sink.strict fun _ _ => false).own ⋆
    ((FAllocInv.sink.strict fun _ _ => false).granted ⟨some 1, 0⟩ 0 Frac.one #[.undef] ⋆
      (FAllocInv.sink.strict fun _ _ => false).fee Frac.one) ⋆ plain) (ac_cast h (by ac_rfl))

/-- **The start**: `main` owns the allocator. -/
theorem start (σ : Placement) : ∃ r₀,
    Start FAllocInv.sink Frac.one ⟨some 0, 0⟩ VTableFns.sink r₀ (Mem.ofGlobals σ gs) := by
  obtain ⟨rX, ⟨-, rE, hE, hk⟩, ho, hp, hth, hat, -⟩ :=
    FOwned.start_globals (sinkGlobals_fit (by decide)) (vt_known σ) rfl
  have ht : 0 < ({ Mem.ofGlobals σ gs with current := 0 } : Mem).threads.size := by
    show 0 < (Mem.ofGlobals σ (sinkGlobals #[.undef])).threads.size
    rw [hth]; decide
  have hf : (Mem.ofGlobals σ gs).footprint = #[] := Mem.ofGlobals_footprint σ gs
  have hd := ho.disj_rest ht
  rw [upd_self] at hd hp
  -- the allocator's state is any resource, so it takes the rest
  have hm := ho.move (o' := rsum rX ⟨FHeap.empty, Know.none, Ghost.plain⟩) (rO' := rnil) ht
    (FHeap.disjoint_empty _) (by rw [rsum_rnil, upd_self, rsum_comm hd])
    ⟨fun e he => absurd he (hf ▸ Array.not_mem_empty e),
      fun e he => absurd he (hf ▸ Array.not_mem_empty e)⟩
  rw [Conc.Proto.upd_upd] at hm
  refine ⟨_, hm, ac_cast (P := (FAllocInv.sink.own ⋆ (FAllocInv.sink.fee Frac.one ⋆
    vtR ⟨some 0, 0⟩ VTableFns.sink.toList)) ⋆ plain) ⟨rX, _, hd.symm, rfl, ?_, hp⟩ (by ac_rfl), hth,
    by rw [show (Mem.ofGlobals σ gs).atomics = #[] from hat]; nofun⟩
  obtain ⟨hh, hg⟩ := Persistent.vtR rE hE
  refine ⟨rX, rE, by rw [hh]; exact FHeap.disjoint_empty _, by
    rw [hh, hg, FHeap.union_empty, Know.union_comm, Know.union_of_sub hk, Ghost.add_unit], trivial,
    ac_cast (sep_emp.mpr hE) (by simp only [FAllocInv.sink]; ac_rfl)⟩

/-- **The theorems apply to it**, from every placement and under every schedule. -/
theorem admitted (σ : Placement) {fuel : Nat} {o : Nat → Nat} : letI := ext
    (∀ v m, (Sched.run ⟨.any, .available⟩ dispatch fuel o (publishRead ⟨⟨some 0, 0⟩, ⟨some 0, 0⟩⟩)
      (Mem.ofGlobals σ gs)).run = some (.ok (v, m)) → v = 0 ∨ v = 42) ∧
    ∀ err, err ≠ .stackOverflow → (Sched.run ⟨.any, .available⟩ dispatch fuel o
      (publishRead ⟨⟨some 0, 0⟩, ⟨some 0, 0⟩⟩) (Mem.ofGlobals σ gs)).run ≠ some (.error err) :=
  letI := ext
  let ⟨_, hs⟩ := start σ
  ⟨fun _ _ h => (publishRead_spec trivial (contract _) hs _ rfl h).1,
    fun _ => publishRead_safe trivial (contract _) hs _ rfl⟩

end Publish.Admission
