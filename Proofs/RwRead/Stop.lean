import Proofs.RwRead.Threads
import ZigLean.Sep.Full.WPSteps

/-!
# The end of `rwLockRead` and `rwLockSnapshotPair`

`main`'s end, once for both programs and for every implementation of the lock: after its join
(`done`) `main` frees the `Shared` (block 0, a stack block) and returns.

- `Thr.allJoined`: at `done` there are two threads and the writer is joined (the program's
  threads' fact, `Thr`; every thread is joined: `joinedAll_done`, `Proofs/RwRead/Threads.lean`).
- The free of the `Shared` by `main` at `done` is the library's (`WP.liftMem_free`): the block's
  facts are the base's pin (`FRw.Base.inv_blk`, in `wp_join`'s continuation), and its end races
  with no access as every clock is below `main`'s after the join (`Mem.ClocksLe.freeNoRace`).
  `main` takes nothing out of the invariant (no `RwProd.stop`): after its join it reads `n` only
  under the read lock (`readShared`), and the free is its last step. After the free every thread
  is joined (`joinedAll_of_threads`).
- `QRead.result`, `QPair.result`: the values of the posts (2, 12 or 22; 0, 11 or 22).
-/

namespace Zig

namespace RwRead

open Conc Conc.Proto Full Full.FAssn

variable {Tgt : Type} {wOf : Tgt → Option Ptr}

/-! ## The threads at the end -/

/-- After `main`'s join there are two threads, and the writer is joined. -/
theorem Thr.allJoined {Y : ThreadId → Ph} {ts : Array ThreadRec} (h : Thr Y ts)
    (h0 : Y 0 = .done) :
    ts[0]? = some { spawner := 0, joined := true } ∧ ts.size = 2 ∧
      ts[1]? = some { spawner := 0, joined := true } := by
  obtain ⟨ht0, ⟨-, h0', -⟩ | ⟨hs, -, ⟨-, h0', -⟩ | ⟨h1, -, -⟩⟩⟩ := h
  · rw [h0'] at h0; cases h0
  · rcases h0' with e | e <;> rw [e] at h0 <;> cases h0
  · exact ⟨ht0, hs, h1⟩

/-! ## The posts' values -/

/-- `rwLockRead`'s post at its return: `10 * first + last`, with `first ≤ 2` and `last = 2`. -/
theorem QRead.intro {k : Nat} {G : ThreadId → Gh} {m : Mem} {d : Nat} (hk : k ≤ 2)
    (hj : joinedAll 0 m) : QRead (.ok (BitVec.ofNat 32 (10 * k + 2))) G m d :=
  ⟨⟨k, hk, rfl⟩, hj⟩

/-- `rwLockSnapshotPair`'s post at its return: both loads read `k ≤ 2`. -/
theorem QPair.intro {k : Nat} {G : ThreadId → Gh} {m : Mem} {d : Nat} (hk : k ≤ 2)
    (hj : joinedAll 0 m) : QPair (.ok (BitVec.ofNat 32 (11 * k))) G m d :=
  ⟨⟨k, hk, rfl⟩, hj⟩

/-- `rwLockRead`'s post from the value of its result (`10 * first + last` as the walk's checked
`*` and `+` give it). -/
theorem QRead.of_toNat {r : BitVec 32} {k : Nat} {G : ThreadId → Gh} {m : Mem} {d : Nat}
    (hr : r.toNat = 10 * k + 2) (hk : k ≤ 2) (hj : joinedAll 0 m) : QRead (.ok r) G m d :=
  ⟨⟨k, hk, by rw [← hr]; simp⟩, hj⟩

/-- `rwLockSnapshotPair`'s post from the value of its result. -/
theorem QPair.of_toNat {r : BitVec 32} {k : Nat} {G : ThreadId → Gh} {m : Mem} {d : Nat}
    (hr : r.toNat = 11 * k) (hk : k ≤ 2) (hj : joinedAll 0 m) : QPair (.ok r) G m d :=
  ⟨⟨k, hk, by rw [← hr]; simp⟩, hj⟩

/-- `rwLockRead` gives 2, 12 or 22. -/
theorem QRead.result {v : Except ErrName (BitVec 32)} {G : ThreadId → Gh} {m : Mem} {d : Nat}
    (h : QRead v G m d) : v = .ok 2 ∨ v = .ok 12 ∨ v = .ok 22 := by
  obtain ⟨⟨k, hk, rfl⟩, -⟩ := h
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

/-- `rwLockSnapshotPair` gives 0, 11 or 22. -/
theorem QPair.result {v : Except ErrName (BitVec 32)} {G : ThreadId → Gh} {m : Mem} {d : Nat}
    (h : QPair v G m d) : v = .ok 0 ∨ v = .ok 11 ∨ v = .ok 22 := by
  obtain ⟨⟨k, hk, rfl⟩, -⟩ := h
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

end RwRead
end Zig
