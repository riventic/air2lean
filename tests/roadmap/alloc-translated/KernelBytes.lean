import AllocTranslated.PageLinux
import ZigLean.Conc.Retarget
import Proofs.Lists.Open
import ZigLean.Sep.Core.Conc
import ZigLean.Sep.Core.Init

/-! A concrete admissible page-allocator environment for the translated list
client. Its callback runs the real translated PageAllocator; the start memory
is that allocator's generated global memory and real vtable. -/

namespace AllocTranslated.KernelBytes
open Zig

instance pageEnv : Lists.Open.Ext where
  call0 f c n a ra :=
    if f = (⟨some 2, 0⟩ : Ptr) then
      (PageLinux.heap_PageAllocator_alloc c n ⟨a.bits⟩ ra).retarget nofun
    else throw .illegal
  call1 f c s a n ra :=
    if f = (⟨some 4, 0⟩ : Ptr) then
      (PageLinux.heap_PageAllocator_remap c s ⟨a.bits⟩ n ra).retarget nofun
    else throw .illegal
  call2 f c s a ra :=
    if f = (⟨some 5, 0⟩ : Ptr) then
      (PageLinux.heap_PageAllocator_free c s ⟨a.bits⟩ ra).retarget nofun
    else throw .illegal

def allocator : Lists.Open.mem_Allocator := ⟨Ptr.null, ⟨some 1, 0⟩⟩

theorem start_admissible (σ : Placement) (arbitrary : Array (BitVec 64)) :
    (PageLinux.mem0 σ arbitrary).FSeq :=
  (Mem.init_fseq σ PageLinux.globals0 (by decide +kernel)).withOracle arbitrary

theorem push_succeeds :
    (match ((Sched.soloRun 100 (Lists.Open.push allocator none 7)).run
        (PageLinux.mem0 .fresh #[])).run with
      | some (.ok (.ok _, _)) => true
      | _ => false) = true := by
  decide +kernel

end AllocTranslated.KernelBytes
