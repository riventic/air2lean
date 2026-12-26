import Proofs.Sync.RwRead.Threads
import ZigLean.Sep.Thread.WPSteps

/-!
# The end of `rwLockRead` and `rwLockSnapshotPair`

`main`'s end, once for both programs and for every implementation of the lock: after its join
(`done`) `main` frees the `Shared` (a stack block) and returns.

- `Thr.allJoined`: at `done` there are two threads and the writer is joined (the program's
  threads' fact, `Thr`; every thread is joined: `joinedAll_done`, `Proofs/Sync/RwRead/Threads.lean`).
- `freeable_done`: the free of the `Shared` by `main` at `done` (the library's `WP.liftMem_free`)
  from the invariant alone. The model's `free` asks three things of the block (`Mem.Freeable`):
  it is live, it is no `const` global, and its end races with no access (`Mem.freeRaces`). The
  block's facts are the base's pin (`FRw.Base.inv_blk`). The end of a block races with no access
  when every other thread is a child of the current thread that it joined
  (`freeRaces_of_joined`): `Mem.freeRaces` exempts the accesses of such a thread, so the free
  needs no fact about the clocks and no ownership of the block's bytes. `main` takes nothing out
  of the invariant (no `RwProd.stop`): after its join it reads `n` only under the read lock
  (`readShared`), and the free is its last step. After the free every thread is joined
  (`joined_free`).
- `QRead.result`, `QPair.result`: the values of the posts (2, 12 or 22; 0, 11 or 22).
-/

namespace Zig

namespace RwRead

open Conc Conc.Proto Zig Zig.FAssn Counted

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

/-! ## The free of the `Shared` -/

section Free

variable [Site] {Tgt : Type} {wOf : Tgt → Option Ptr}

/-- **At `done` `main` may free the `Shared`** (module doc): the block is live and a stack block
(the base's pin), and its end races with no access: the writer is a child of `main` that `main`
joined (`freeRaces_of_joined`). The free is the library's (`WP.liftMem_free`). -/
theorem freeable_done {G : ThreadId → Gh} {m : Mem} {rp : Res}
    (hi : (proto wOf).inv (upd G 0 (gO rp .done)) m) (hc : m.current = 0) :
    m.Freeable StructSite.b := by
  obtain ⟨blk, hblk, hl, -, hk⟩ := FRw.Base.inv_blk (W := W) (E := E) hi
  have h0 : (upd G 0 (gO rp .done) 0).2.x = .done := by rw [upd_self]; rfl
  obtain ⟨-, hs2, h1⟩ := (thr_of hi).allJoined h0
  have hcs : m.clocks.size = m.threads.size := by
    obtain ⟨rX, hM, -⟩ := hi
    exact hM.w.csize
  refine ⟨blk, hblk, hl, by rw [hk]; nofun, freeRaces_of_joined hcs fun u hu => ?_⟩
  rw [hs2] at hu
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl
  · exact .inl hc.symm
  · exact .inr ⟨_, h1, hc.symm, rfl, rfl⟩

/-- After a free at `done` every thread is joined. -/
theorem joined_free {q : Ptr} {m m' : Mem} {x : Unit}
    (h : ((free q).run m).run = some (.ok (x, m'))) {G : ThreadId → Gh} {rp : Res}
    (hi : (proto wOf).inv (upd G 0 (gO rp .done)) m) : joinedAll 0 m' :=
  joinedAll_of_threads (joinedAll_done (thr_of hi) (by rw [upd_self]; rfl)) (free_runFacts h).1

end Free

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
