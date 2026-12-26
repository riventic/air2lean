import Proofs.Sync.RwRead.Protocol
import ZigLean.Sep.Sync.RwProdBytes
import ZigLean.Sep.Mem.Local

/-!
# The start of `rwLockRead`'s and `rwLockSnapshotPair`'s protocol

Both programs start the same way: `main` (thread 0, alone) allocates the `Shared` (the block after
the program's globals, a stack block of `so + 48` bytes) and stores `io` (the bytes before `so`, if
there are any), the fresh lock (40 bytes at `so`) and `n = 0` (at `so + 40`; the `Shared`'s last 4
bytes are padding).

- **The start** (`inv_start`): `main`, before its spawn, owns the `Shared`'s bytes after its
  stores, with the block's extent and the plain mode. The protocol's invariant holds with `main`
  at `pre`, its part the plain mode, and every other thread ended. The lock's 40 bytes are split
  once for every program (`RwProd.start_bytes`, at the `Shared`, offset `so`); this file says only
  what the bytes outside the lock are: `n` is the protected resource (`R` at no increment), `io`
  and the padding after `n` go to the rest (`io` is the bytes every thread reads, `IoB`). The
  memory of the globals is in the rest too, and knows the lock's environment (`Backdrop`).

A walk of `main` applies `inv_start` at the spawn from `FOwned.start_globals`
(`fsym [FTriple.allocStack', inv_start, …]`).
The walk of `main`'s stores into its own stack block needs the rules of
`ZigLean/Sep/Mem/Local.lean` (`FTotalTriple.storeBytesAt`), which this file imports for them.
-/

namespace Zig
namespace RwRead

open Conc Conc.Proto Zig Zig.FAssn Counted

/-- No thread at the start. -/
def G0 : ThreadId → Gh := fun _ => (⟨.gone, rnil, .gone, rnil, rnil⟩, { x := .none })

variable [Site] {Tgt : Type} {wOf : Tgt → Option Ptr}

/-- `n`'s pointer as the lock's library writes a pointer of the `Shared`. -/
theorem pN : RwProd.p StructSite.b (Site.so + 40) = nPtr := by
  simp [RwProd.p, nPtr, cPtr, Ptr.add]

/-- The bytes `i .. j` of the `Shared`, whose bytes are `bs`. -/
private abbrev piece (A : Nat) (bs : Array Byte) (i j : Nat) : FAssn :=
  up (bytesAt (RwProd.p StructSite.b i) A (Site.so + 48) .stack (bs.extract i j))

/-- **Before the spawn**: `main` owns the `Shared` after its stores (the bytes `bs`: `io`, the
lock's state word 0, the semaphore's count 0, its mutex 0, the condition's state and epoch 0, the
outer mutex 0, `n = 0`), with its extent, and the plain mode, next to the memory of the globals
`rG`, which has the environment (module doc). The protocol's invariant holds with `main` at `pre`,
its part the plain mode. -/
theorem inv_start {o : Nat} (hso : Site.so = o) {m : Mem} {r rG : Res} {A : Nat} {bs : Array Byte}
    (ho : FOwned (upd (fun _ => rnil) 0 r) rG m) (hrG : Backdrop StructSite.env rG)
    (hF : ((up (bytesAt cPtr A (o + 48) .stack bs) ⋆ bext StructSite.b (o + 48) .stack) ⋆ plain) r)
    (hs : bs.size = o + 48)
    (hIo : o = 16 → bs.extract 0 o = Enc.encode (⟨⟩ : Io))
    (hSt : bs.extract o (o + 8) = Enc.encode (0 : BitVec 64))
    (hCn : bs.extract (o + 8) (o + 16) = Enc.encode (0 : BitVec 64))
    (hL : bs.extract (o + 16) (o + 20) = Enc.encode (0 : BitVec 32))
    (hS : bs.extract (o + 20) (o + 24) = Enc.encode (0 : BitVec 32))
    (hE : bs.extract (o + 24) (o + 28) = Enc.encode (0 : BitVec 32))
    (hM : bs.extract (o + 32) (o + 36) = Enc.encode (0 : BitVec 32))
    (hN : bs.extract (o + 40) (o + 44) = Enc.encode (0 : BitVec 32))
    (hA : A % 8 = 0) (hth : m.threads = #[{ spawner := 0, joined := true }])
    (hat : m.atomics = #[]) (hq : m.waiters = #[]) :
    ∃ rM, rM.Plain ∧ (proto wOf).inv (upd G0 0 (gO rM .pre)) m := by
  subst hso
  have hmod := Site.so_mod
  have h1 : m.threads.size = 1 := by rw [hth]; rfl
  have ht : 0 < m.threads.size := by rw [h1]; decide
  have hjt : joinedB m 0 = false := by simp [joinedB, hth]
  have hF' : ((up (bytesAt (RwProd.p StructSite.b 0) A (Site.so + 48) .stack bs) ⋆
      bext StructSite.b (Site.so + 48) .stack) ⋆ plain) (upd (fun _ => rnil) 0 r 0) := by
    rw [upd_self]; exact hF
  obtain ⟨rM, hpM, H⟩ := RwProd.start_bytes (Xc := Ph) (b := StructSite.b) (o := Site.so) (R := R)
    (R_plain := R_plain) (R_fixed := R_fixed) (E := E) (Sz := Site.so + 48) (K := .stack)
    (Q := plain) (e0 := 0) ho hrG.2 hjt ht hF' (by omega) (by omega) (by decide)
    (by first | decide | simp [BlockKind.mappedLo]) hSt hCn hL hS hE hM
    (fun l hl => by rw [hat] at hl; simp at hl) fun _ _ _ h => .inr (allLe_of_one h1 h)
  refine ⟨rM, Res.plain_of hpM, ?_⟩
  -- the ghost values
  have hGu : ∀ u, u ≠ 0 → upd G0 0 (gO rM .pre) u = G0 u := fun u h => upd_ne _ _ h
  have hcnt : cnt (fun u => (upd G0 0 (gO rM .pre) u).2.x) = 0 := by
    show ((upd G0 0 (gO rM .pre) 1).2.x).count = 0
    rw [hGu 1 (by decide)]; rfl
  -- the bytes after the lock: `n` and the padding
  have tail_cut : ∀ r', piece A bs (Site.so + 40) (Site.so + 48) r' →
      (piece A bs (Site.so + 40) (Site.so + 44) ⋆ piece A bs (Site.so + 44) (Site.so + 48)) r' :=
    fun r' h => by
    have h0 : up (bytesAt ((RwProd.p StructSite.b 0).add ((Site.so + 40 : Nat) : Int)) A
        (Site.so + 48) .stack (bs.extract (Site.so + 40) (Site.so + 48))) r' := by
      rw [RwProd.p_add]; exact h
    have h2 := up_bytesAt_cut (b := Site.so + 44) h0 (by omega) (by omega) (by omega)
    rwa [RwProd.p_add, RwProd.p_add] at h2
  have reorder : ∀ a n q : FAssn, (a ⋆ (n ⋆ q)) = (n ⋆ (a ⋆ q)) := by intros; ac_rfl
  have hR0 : ∀ r',
      piece A bs (Site.so + 40) (Site.so + 44) r' →
      R (fun u => (upd G0 0 (gO rM .pre) u).2.x) r' := fun r' hx => by
    show up (pts nPtr 4 (BitVec.ofNat 32 (cnt fun u => (upd G0 0 (gO rM .pre) u).2.x))) r'
    rw [hcnt]
    unfold piece at hx
    rw [hN, pN] at hx
    exact ⟨⟨A, Site.so + 48, .stack, Enc.encode (0 : BitVec 32), by rw [oN]; omega,
      LawfulEnc.size_encode _, LawfulEnc.decode_encode _, hx.1, by decide⟩, hx.2.1, hx.2.2⟩
  refine H (upd G0 0 (gO rM .pre))
    (piece A bs 0 Site.so ⋆ piece A bs (Site.so + 44) (Site.so + 48))
    (by rw [upd_self]; rfl) (fun u hu => ?_) (fun r' h => ?_) ?_ (fun u => ?_) (fun u => ?_)
    (fun u => ?_) (LockWord.waiters_empty hq) ((allLe_of_one h1 (VClock.le_refl _)).on _) ?_
  · -- the other threads own nothing
    rw [upd_ne _ _ hu]
    unfold FLock.own; rw [hGu u hu]
    split <;> first
      | rfl
      | exact rnil_rsum rnil
      | simp [G0, FLock.prodA, rnil_rsum]
  · -- `n` to the lock, `io` and the padding to the rest
    rw [hs] at h
    have h1' : (piece A bs 0 Site.so ⋆
        (piece A bs (Site.so + 40) (Site.so + 44) ⋆ piece A bs (Site.so + 44) (Site.so + 48))) r' :=
      sep_mono_right tail_cut h
    rw [reorder] at h1'
    exact sep_mono_left hR0 h1'
  · -- the rest holds the bytes of `io`
    rintro _ ⟨r₁, r₂, -, rfl, h₁, -⟩
    refine ⟨r₁, (⟨A, bs.extract 0 Site.so, hA, by simp [hs],
      fun e => by rw [hIo e]; exact LawfulEnc.decode_encode _, h₁⟩ : IoB r₁), fun l fc h => ?_⟩
    show (r₁.heap l).or (r₂.heap l) = some fc
    rw [h]; rfl
  · by_cases hu : u = 0
    · subst hu; rw [upd_self]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · rw [hGu u hu]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · by_cases hu : u = 0
    · subst hu; rw [upd_self]; exact .inl ⟨.inl rfl, ht, hjt⟩
    · rw [hGu u hu]; exact .inr rfl
  · by_cases hu : u = 0
    · subst hu; rw [upd_self]; exact .inl ⟨.inl rfl, ht, hjt⟩
    · rw [hGu u hu]; exact .inr rfl
  · -- the threads: `main` alone, before its spawn
    show Thr (fun u => (upd G0 0 (gO rM .pre) u).2.x) m.threads
    refine ⟨by rw [hth]; rfl, .inl ⟨h1, ?_, fun u hu => ?_⟩⟩
    · show (upd G0 0 (gO rM .pre) 0).2.x = .pre
      rw [upd_self]; rfl
    · show (upd G0 0 (gO rM .pre) u).2.x = .none
      rw [hGu u (by unfold ThreadId at *; omega)]; rfl

end RwRead
end Zig
