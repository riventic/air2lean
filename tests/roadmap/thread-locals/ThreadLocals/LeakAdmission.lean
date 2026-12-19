import ThreadLocals.LeakNonvacuity

/-!
The initializer's returned memory is obtained
from its real run, and the complete initialized globals/plain resource is owned by main.
The whole initializer judgment transports that resource once; the existing logical
`Thread.fork` bookkeeping then transfers the complete output slot. These are invariant/admission constructors, not
a walk through the generated main or dispatcher.

This supplies an actual, nonempty-global input to `Leak.dispatch_spec`, at positive depth.
It does not establish physical OS thread birth, thread-ID capacity or native spawn admission.
It is not a returning-run or strict-safety claim for the deliberately invalid program.
The original all-schedules no-success statement and runtime/mutant obligations are intact.
-/

open Zig Zig.Conc Zig.Full Zig.Full.FAssn

namespace ThreadLocals.LeakAdmission

/-- The complete initialized global resource, together with the plain mode. -/
def startPart : Res :=
  ⟨(initRes .fresh Leak.startGlobals).heap, (initRes .fresh Leak.startGlobals).know,
    (initRes .fresh Leak.startGlobals).gh.add Ghost.plain⟩

/-- A genuine initial partition. No global bytes, knowledge or extent are omitted. -/
theorem start_all_owned :
    FOwned (upd (fun _ => rnil) 0 startPart) rnil (ThreadLocals.mem0 .fresh) := by
  obtain ⟨hh, _⟩ := initRes_holds_plain .fresh Leak.startGlobals (by simp [Leak.startGlobals])
  have hs := Mem.init_fseq .fresh Leak.startGlobals Leak.start_fit
  have hh' : Holds (ThreadLocals.mem0 .fresh) startPart rnil :=
    Holds.congrMem (m := Mem.ofGlobals .fresh Leak.startGlobals) rfl rfl hh
  exact FOwned.one hh' rfl rfl rfl hs.2.1 hs.2.2 (Mem.MsgCov.of_atomics rfl)
    (by
      intro v
      change ((initRes .fresh Leak.startGlobals).gh.ac.add ACell.unit).ex .cur v = 0
      rw [initRes_ac]
      rfl)
    (by intro v; rfl)

/-- Apply the existing whole-prefix thread judgment to its actual start part.
All resources survive in the post; the endpoint and its metadata come from the run. -/
theorem prepared_owned :
    ∃ m' r,
      (LeakNonvacuity.prepareSlot.run (ThreadLocals.mem0 .fresh)).run =
        some (.ok (Leak.pBlk, m')) ∧
      FOwned (upd (fun _ => rnil) 0 r) rnil m' ∧
      LeakNonvacuity.prepared Leak.pBlk r ∧
      m'.current = 0 ∧ m'.threads = (ThreadLocals.mem0 .fresh).threads := by
  obtain ⟨m', hr⟩ := LeakNonvacuity.prepareSlot_returns
  let m0 := ThreadLocals.mem0 .fresh
  have ho : FOwned (upd (fun _ => rnil) 0 startPart) rnil m0 := start_all_owned
  have ht : 0 < m0.threads.size := by decide
  obtain ⟨rR, hR, hRO, hh⟩ := ho.part ht
  have hp : (globals Leak.startGlobals ⋆ plain)
      (upd (fun _ => rnil) 0 startPart 0) := by
    rw [upd_self]
    exact (initRes_holds_plain .fresh Leak.startGlobals (by simp [Leak.startGlobals])).2
  have hcm : m0.FConc :=
    ⟨by rw [ho.csize]; exact ht, ho.conc.1, ho.conc.2.1⟩
  have hx := LeakNonvacuity.prepareSlot_spec m0 _ _
    (hh.addCurF (ho.part_noCur hR)) hp hcm (ho.owns 0 ht)
  rw [hr] at hx
  obtain ⟨r, hh', hq, hcm', how, hs⟩ := hx
  obtain ⟨hnc, hh'⟩ := hh'.dropCurF
  rw [Res.owned_addGh, Res.shared_addGh] at hs
  have ho' := ho.step rfl ht hR hRO hh' hcm' how hs.interL hnc
  rw [show m0.current = 0 from rfl, Proto.upd_upd] at ho'
  exact ⟨m', r, hr, ho', hq, hs.current, hs.threads⟩

/-- The actual prefix and logical protocol fork admit a nonempty worker part. The parent retains
the complete globals and plain mode; the child's slot includes its extent and alignment. -/
theorem protocol_inputs :
    ∃ mA mF rP rK G,
      (LeakNonvacuity.prepareSlot.run (ThreadLocals.mem0 .fresh)).run =
        some (.ok (Leak.pBlk, mA)) ∧
      (Thread.fork.run { mA with current := 0 }).run = some (.ok (1, mF)) ∧
      (globals Leak.startGlobals ⋆ plain) rP ∧ Leak.KidA none rK ∧
      FHeap.Disjoint rP.heap rK.heap ∧
      G 0 = .main true rP ∧ G 1 = .kid none rK ∧ Leak.Inv G mF := by
  obtain ⟨mA, r, hr, ho, hq, _, hth⟩ := prepared_owned
  obtain ⟨b, A, hq⟩ := hq
  obtain ⟨⟨hpb, _, hA⟩, hq⟩ := sep_lift.mp hq
  have hb : b = 1 := by simpa [Leak.pBlk] using hpb.symm
  subst b
  obtain ⟨rK, rP, hd, rfl, hK, hP⟩ := hq
  have hk : Leak.KidA none rK := ⟨A, sep_lift.mpr ⟨hA, hK⟩⟩
  have hp : ((globals Leak.startGlobals ⋆ plain) ⋆
      Leak.slot (Array.replicate 8 .undef)) (rsum rK rP) :=
    sep_comm ⟨rK, rP, hd, rfl, hk, hP⟩
  have hsz : mA.threads.size = 1 := by rw [hth]; rfl
  have hsp : ∀ rec ∈ mA.threads, rec.spawner = 0 := by
    rw [hth]
    decide
  obtain ⟨rP, rK, hd, hP, hK, hi⟩ := Leak.inv_start ho hp hsz hsp
  let G0 : ThreadId → Leak.Gh := upd (fun _ => .none) 0 (.main false (rsum rP rK))
  have h0 : G0 0 = .main false (rsum rP rK) := upd_self _ _ _
  have hfork : ∃ mF,
      (Thread.fork.run { mA with current := 0 }).run = some (.ok (1, mF)) := by
    have hf := Proto.fork_run { mA with current := 0 }
    change (Thread.fork.run { mA with current := 0 }).run =
      some (.ok (mA.threads.size, _)) at hf
    rw [hsz] at hf
    exact ⟨_, hf⟩
  obtain ⟨mF, hf⟩ := hfork
  obtain ⟨_, _, hiF⟩ := Leak.inv_spawn hi h0 hd hK hf
  refine ⟨mA, mF, rP, rK, upd (upd G0 1 (.kid none rK)) 0 (.main true rP),
    hr, hf, hP, hK, hd, upd_self _ _ _, ?_, hiF⟩
  simp [upd]

/- This command computes the original dispatcher theorem's premise telescope.
It is witnessed by the real initialized/allocated/forked state, not an assumed invariant. -/
nonvacuity_witness Leak.dispatch_spec := by
  obtain ⟨_, mF, _, rK, G, _, _, _, _, _, _, h1, hi⟩ := protocol_inputs
  refine ⟨.leak Leak.pBlk, .kid none rK, ?_, 1, G, mF, 1, by decide, h1, hi, trivial⟩
  exact ⟨rfl, rK, rfl⟩

end ThreadLocals.LeakAdmission
