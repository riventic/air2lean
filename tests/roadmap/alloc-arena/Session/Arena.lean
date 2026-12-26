import Session.Instance

/-!
# `arena_session`: the session over the patched arena over a fixed buffer

`arena_session_spec` is the contract of the translated `arena_session` (`session.zig`) from the program's globals
(`statics`): `twoRequests_spec`, which names no allocator, over the scope of the translated patched `ArenaAllocator`
whose child is the translated `FixedBufferAllocator` (`arenaScope` over `Fixed.finv`), for every byte `v` and every
capacity `cap` of the buffer, so for every point at which the memory runs out. No allocator contract is left open.
A second allocator, the log, holds a grant with `v` through the whole session: the result has `v` from that grant after
every reset and `deinit` of the arena (`x`'s high word), and the grant goes back to the log, not to the arena.

The arena and its child are globals of the program: an owned atomic word (`aptsE`, the arena's list heads) comes from
the program's start (`FAdmit.At.aptsE`), and the logic has no rule that makes one of a stack slot's plain bytes
(ledger `atomic-word-from-fresh-bytes`).
-/

namespace Session

open Zig Zig.FAssn AllocArena AllocArena.Core AllocArena.ArenaFixedLinux AllocArena.ArenaSpecFixed

/-! ## Creation -/

/-- `allocator()` of an initialized fixed buffer starts its ledger, at the index `0`. -/
theorem fixed_init (ctx : Ptr) (N : BumpBuf) :
    FTTotalTriple (bumpInit (Fixed.hdr ctx N 0) N) (heap_FixedBufferAllocator_allocator ctx)
      (fun a => ⟪a = (⟨ctx, ⟨some 25, 0⟩⟩ : mem_Allocator)⟫ ⋆
        FAssn.ex fun γ => Fixed.stateAt ctx N γ 0 0 ⋆ epTok γ 0 Frac.one) := by
  fsym

/-- `allocator()` of a fixed buffer over the `n` bytes at `p`. -/
theorem fixed_init_len (ctx p : Ptr) (n : BitVec 64) (A Sz : Nat) (K : BlockKind) :
    FTTotalTriple (bumpInit (alignedAt ctx 8 ⋆ up (pts ctx 8 0#64) ⋆ up (pts (ctx.add 8) 8 (⟨p, n⟩ : Slice)))
        ⟨p, n.toNat, A, Sz, K⟩) (heap_FixedBufferAllocator_allocator ctx)
      (fun a => ⟪a = (⟨ctx, ⟨some 25, 0⟩⟩ : mem_Allocator)⟫ ⋆
        FAssn.ex fun γ => Fixed.stateAt ctx ⟨p, n.toNat, A, Sz, K⟩ γ 0 0 ⋆ epTok γ 0 Frac.one) := by
  have h := fixed_init ctx ⟨p, n.toNat, A, Sz, K⟩
  simp only [Fixed.hdr, AllocArena.ArenaLinux.heap_FixedBufferAllocator.hdr, BitVec.ofNat_toNat, BitVec.setWidth_eq] at h
  exact h

/-- `allocator()` of a live fixed buffer changes nothing. -/
theorem fixed_allocator (ctx : Ptr) (N : BumpBuf) (γ : Nat) :
    FTTotalTriple (Fixed.finv ctx N γ 0).own (heap_FixedBufferAllocator_allocator ctx)
      (fun a => ⟪a = (⟨ctx, ⟨some 25, 0⟩⟩ : mem_Allocator)⟫ ⋆ (Fixed.finv ctx N γ 0).own) := by
  fsym

/-- `log.allocator().create(u64)` succeeds in a buffer with room for the word and its padding. -/
theorem createWord_room (ctx : Ptr) (N : BumpBuf) (γ : Nat) (hroom : 16 ≤ N.cap + 1) (hN : N.cap ≤ 2 ^ 63) :
    CTriple (Fixed.stateAt ctx N γ 0 0 ⋆ ((Fixed.finv ctx N γ 0).fee Frac.one ⋆ vtR ⟨some 25, 0⟩ Fixed.fns.toList))
      (mem_Allocator_create__anon_496c6df2f4ba ⟨ctx, ⟨some 25, 0⟩⟩)
      (fun r => (Fixed.finv ctx N γ 0).own ⋆ ((⟪Zig.isNonErr r = true⟫ ⋆ (Fixed.finv ctx N γ 0).allocResult 3 8 Frac.one r) ⋆
        vtR ⟨some 25, 0⟩ Fixed.fns.toList)) := by
  fsym [Fixed.alloc_room_dispatch ctx N γ 0 0]
  rfl

variable (CI : ChildAlloc)

/-- `arenaScope`'s value. -/
theorem arenaScope_val (ctx : Ptr) (P : FAssn) :
    FTTotalTriple P (session_arenaScope ctx)
      (fun s => ⟪s = (⟨⟨ctx, ⟨some 26, 0⟩⟩, ⟨some 17, 0⟩, ⟨some 18, 0⟩⟩ : session_Scope)⟫ ⋆ P) := by
  fsym

theorem arena_init (ctx : Ptr) :
    FTTotalTriple ((mem CI ctx none none ⋆ (CI.cown ⋆ vtR CI.vtp CI.fns.toList)) ⋆ plain) (session_arenaScope ctx)
      (fun s => ⟪s = (⟨⟨ctx, ⟨some 26, 0⟩⟩, ⟨some 17, 0⟩, ⟨some 18, 0⟩⟩ : session_Scope)⟫ ⋆
        FAssn.ex fun γ => (Code.specInv CI γ 0 ctx).own ⋆ epTok γ 0 Frac.one) :=
  FTTotalTriple.eupd (EUpd.trans (EUpd.frame nodeInv_start) (EUpd.of_imp fun _ h => by
    obtain ⟨γ, h⟩ := sep_ex.mp h
    exact ⟨γ, of_eq (Q := (Code.specInv CI γ 0 ctx).own ⋆ epTok γ 0 Frac.one) (by
      show (((inv CI γ 0 ctx).own ⋆ epTok γ 0 Frac.one) ⋆ plain) = (((inv CI γ 0 ctx).own ⋆ plain) ⋆ epTok γ 0 Frac.one)
      ac_rfl) h⟩)) (arenaScope_val ctx _)

/-- The struct in the global: any arena over the same child, reinitialized. -/
theorem arena_store {p : Ptr} {b : BlockId} {u f : Option Ptr} (_hb : p.block = some b) (h0 : p.off = 0) :
    FTTotalTriple (mem CI p u f)
      (Zig.store (α := heap_ArenaAllocator) 8 p ⟨⟨CI.cctx, CI.vtp⟩, ⟨none, none⟩⟩)
      (fun _ => mem CI p none none) := by
  have e : writeBytes CI.bytes 0 (Enc.encode (⟨CI.cctx, CI.vtp⟩ : mem_Allocator)) = CI.bytes :=
    writeBytes_all (bs := CI.bytes) rfl
  fsym [e]

/-- `ArenaAllocator.init`'s value. -/
theorem arena_init_val (a : mem_Allocator) (P : FAssn) :
    FTTotalTriple P (heap_ArenaAllocator_init a) (fun s => ⟪s = (⟨a, ⟨none, none⟩⟩ : heap_ArenaAllocator)⟫ ⋆ P) := by
  fsym

/-! ## `arena_session` -/

/-- `session_log`, and the first `c` bytes of `session_buffer`, at the addresses `A`. -/
abbrev logBuf (A : Nat) : BumpBuf := ⟨⟨some 19, 0⟩, 16, A, 16, .global⟩
abbrev nodeBuf (A c : Nat) : BumpBuf := ⟨⟨some 20, 0⟩, c, A, 1024, .global⟩

/-- `session_fixed` over the first `c` bytes of the buffer: the arena's child. -/
abbrev fixedChild (A c γ : Nat) : ChildAlloc :=
  { Fixed.finv ⟨some 21, 0⟩ (nodeBuf A c) γ 0 with cctx := ⟨some 21, 0⟩, vtp := ⟨some 25, 0⟩, fns := Fixed.fns }

/-- `session_arena`, its child `session_fixed.allocator()` and both lists empty. -/
def arenaAt : FAssn := mem (fixedChild 0 0 0) ⟨some 22, 0⟩ none none

/-- The store of an initialized arena into `session_arena`. -/
theorem arenaAt_store :
    FTTotalTriple arenaAt (Zig.store (α := heap_ArenaAllocator) 8 ⟨some 22, 0⟩ ⟨⟨⟨some 21, 0⟩, ⟨some 25, 0⟩⟩, ⟨none, none⟩⟩)
      (fun _ => arenaAt) := arena_store (fixedChild 0 0 0) rfl rfl

/-- The arena over a fixed buffer, ready for a session and after one. -/
@[fsym_atom] def arenaReady (A c : Nat) : FAssn := FAssn.ex fun γ => FAssn.ex fun γ' =>
  (Code.specInv (fixedChild A c γ) γ' 0 ⟨some 22, 0⟩).own ⋆ epTok γ' 0 Frac.one

/-- The arena after the session's `deinit`: its child has every block back. -/
@[fsym_atom] def arenaDone (A c e : Nat) : FAssn := FAssn.ex fun γ => FAssn.ex fun γ' => arenaClosed (fixedChild A c γ) γ' ⟨some 22, 0⟩ e

/-- The log after the session: its ledger has no grant, and its buffer is whole again, as at the start. -/
@[fsym_atom] def logDone (A : Nat) : FAssn := FAssn.ex fun γ => FAssn.ex fun q =>
  (noGrants none γ 1 ⋆ epTok γ 1 Frac.one) ⋆ (bumpBuf (logBuf A)).whole none q

/-- **A bump allocator given up**: with the whole epoch token no grant is out, so its ledger has none and the region
is whole again, with its bytes, its claim and the share that came with it. -/
theorem bump_close {t : STag} {N : BumpBuf} {γ e ei : Nat} :
    EUpd (bump t N γ e ei ⋆ epTok γ e Frac.one)
      (FAssn.ex fun q => (noGrants t γ (e + 1) ⋆ epTok γ (e + 1) Frac.one) ⋆ (bumpBuf N).whole t q) :=
  EUpd.ex fun q => by
    refine EUpd.trans (EUpd.of_imp (P' := (bumps (bumpBuf N) t [q] γ e ei ⋆ epTok γ e Frac.one) ⋆
      ((bumpBuf N).headMem [q] ⋆ emp)) fun _ h => of_eq (by
        simp only [BumpLayout.headMem, BumpLayout.mem, bumpBuf, Bool.false_eq_true, ite_false, Zig.sep_emp_eq]) h)
      (EUpd.trans (bumps_release fun hl => absurd hl (by simp)) (EUpd.exAll fun jh => EUpd.lift fun _ =>
        EUpd.of_imp fun _ h => ?_))
    have h := of_eq (Q := JunkAt jh ⋆ ((gauthP γ (e + 1) GMap.empty t ⋆ LedgerRcpts γ (e + 1) GMap.empty) ⋆
      (epTok γ (e + 1) Frac.one ⋆ (bumpBuf N).whole t q))) (by
        simp only [BumpLayout.wholes, BumpLayout.mem, bumpBuf, Bool.false_eq_true, ite_false, Zig.sep_emp_eq]; ac_rfl) h
    exact ⟨q, of_eq (by simp only [noGrants]; ac_rfl) (sep_mono_left (Q := Junk) (fun _ h => JunkAt.junk h) h)⟩

/-- `log.allocator().destroy(kept)`: the log's only grant goes back with the whole fee, so the log is done. Its struct
stays with the caller. -/
theorem log_destroy (ctx : Ptr) (A γ : Nat) (p : Ptr) (bs : Array Byte) (hbs : bs.size = 8) :
    CTriple ((Fixed.finv ctx (logBuf A) γ 0).own ⋆ ((Fixed.finv ctx (logBuf A) γ 0).granted p 3 Frac.one bs ⋆
        vtR ⟨some 25, 0⟩ Fixed.fns.toList))
      (mem_Allocator_destroy__anon_d74a2d8a982d ⟨ctx, ⟨some 25, 0⟩⟩ p)
      (fun _ => (FAssn.ex fun i => Fixed.hdr ctx (logBuf A) i) ⋆ (logDone A ⋆ ((Fixed.finv ctx (logBuf A) γ 0).freed p ⋆
        vtR ⟨some 25, 0⟩ Fixed.fns.toList))) := by
  refine CTriple.eupd_post (destroyWord_spec ctx ⟨some 25, 0⟩ Fixed.fns _ Frac.one
    (Fixed.cAllocSpec_dispatch ctx (logBuf A) γ 0) p bs hbs) fun _ => ?_
  let X := (Fixed.finv ctx (logBuf A) γ 0).freed p ⋆ vtR ⟨some 25, 0⟩ Fixed.fns.toList
  refine EUpd.trans (EUpd.of_imp (P' := FAssn.ex fun i => (Fixed.hdr ctx (logBuf A) i ⋆ X) ⋆
    (bump none (logBuf A) γ 0 i.toNat ⋆ epTok γ 0 Frac.one)) fun _ h => ?_) (EUpd.exAll fun i =>
      EUpd.trans (EUpd.frameL bump_close) (EUpd.of_imp fun _ h => ?_))
  · obtain ⟨i, h⟩ := sep_ex.mp h
    have h := of_eq (Q := ⟪0 < Frac.one.val⟫ ⋆ ((Fixed.hdr ctx (logBuf A) i ⋆ X) ⋆
      (bump none (logBuf A) γ 0 i.toNat ⋆ epTok γ 0 Frac.one))) (by
        show (_ ⋆ ((epTok γ 0 Frac.one ⋆ ⟪0 < Frac.one.val⟫) ⋆ X)) = _
        ac_rfl) h
    exact ⟨i, (sep_lift.mp h).2⟩
  · exact of_eq (by simp only [X]; ac_rfl) (sep_mono (P' := (FAssn.ex fun i => Fixed.hdr ctx (logBuf A) i) ⋆ X) (Q' := logDone A)
      (fun _ h => sep_mono_left (fun _ h => ⟨i, h⟩) h) (fun _ h => ⟨γ, h⟩) h)

theorem arenaAt_init (A c γ : Nat) :
    FTTotalTriple ((arenaAt ⋆ ((Fixed.finv ⟨some 21, 0⟩ (nodeBuf A c) γ 0).own ⋆ (epTok γ 0 Frac.one ⋆ vtR ⟨some 25, 0⟩ Fixed.fns.toList))) ⋆ plain)
      (session_arenaScope ⟨some 22, 0⟩)
      (fun s => ⟪s = (⟨⟨⟨some 22, 0⟩, ⟨some 26, 0⟩⟩, ⟨some 17, 0⟩, ⟨some 18, 0⟩⟩ : session_Scope)⟫ ⋆
        (arenaReady A c ⋆ (vtR ⟨some 25, 0⟩ Fixed.fns.toList ⋆ plain))) := by
  let V := vtR ⟨some 25, 0⟩ Fixed.fns.toList
  let O := (Fixed.finv ⟨some 21, 0⟩ (nodeBuf A c) γ 0).own
  refine FTTotalTriple.eupd (P' := ((mem (fixedChild A c γ) ⟨some 22, 0⟩ none none ⋆ ((fixedChild A c γ).cown ⋆ V)) ⋆ plain) ⋆ (V ⋆ plain))
    (EUpd.trans (EUpd.frameL EUpd.plain_dup) (EUpd.of_imp fun _ h => ?_))
    (FTTotalTriple.conseq (FTTotalTriple.frame (arena_init (fixedChild A c γ) ⟨some 22, 0⟩)) (fun _ h => h) fun _ _ h =>
      sep_mono_right (fun _ => sep_mono_left fun _ h => ⟨γ, h⟩) (sep_assoc h))
  have h : ((arenaAt ⋆ (O ⋆ (epTok γ 0 Frac.one ⋆ (V ⋆ V)))) ⋆ (plain ⋆ plain)) _ :=
    sep_mono_left (fun _ => sep_mono_right fun _ => sep_mono_right fun _ => sep_mono_right fun _ => Persistent.vtR.dup) h
  have h := of_eq (Q := (O ⋆ epTok γ 0 Frac.one) ⋆ ((arenaAt ⋆ V) ⋆ (plain ⋆ (V ⋆ plain)))) (by simp only [V, O]; ac_rfl) h
  exact of_eq (Q := ((mem (fixedChild A c γ) ⟨some 22, 0⟩ none none ⋆ ((fixedChild A c γ).cown ⋆ V)) ⋆ plain) ⋆ (V ⋆ plain))
    (show ((fixedChild A c γ).cown ⋆ ((mem (fixedChild A c γ) ⟨some 22, 0⟩ none none ⋆ V) ⋆ (plain ⋆ (V ⋆ plain)))) = _ by ac_rfl)
    (sep_mono_left (fun _ h => sep_mono_right (fun _ h =>
      ⟨Frac.one, sep_lift.mpr ⟨by decide, sep_comm (sep_lift.mpr ⟨by decide, h⟩)⟩⟩) h) h)

/-- The arena takes every request of the session. -/
theorem child_fits (A c γ γ' e : Nat) (hc : c ≤ 1024) :
    (Code.specInv (fixedChild A c γ) γ' e ⟨some 22, 0⟩).fits (24 : BitVec 64).toNat 3 ∧
      (Code.specInv (fixedChild A c γ) γ' e ⟨some 22, 0⟩).fits 1 0 := by
  constructor <;> intro m hm <;>
    simp only [need, show (24 : BitVec 64).toNat = 24 from rfl] at hm <;> show c + 2 ^ 3 + m ≤ 2 ^ 64 <;> omega


/-- **A fixed buffer over the first `n` bytes of a global** of `N` bytes: the rest of the buffer stays. -/
theorem fixed_init_global {ctx : Ptr} {j : BlockId} {n : BitVec 64} {A N : Nat} {q : Frac} {bs : Array Byte}
    (hs : bs.size = N) (hn : n.toNat ≤ N) (hA : A + N < 2 ^ 64) :
    FTTotalTriple ((alignedAt ctx 8 ⋆ up (pts ctx 8 0#64) ⋆ up (pts (ctx.add 8) 8 (⟨⟨some j, 0⟩, n⟩ : Slice))) ⋆ (known j A ⋆ (bshare j q N ⋆
        (up (regionIn ⟨some j, 0⟩ A N .global 1 bs) ⋆ bclaim j 0 N))))
      (heap_FixedBufferAllocator_allocator ctx)
      (fun a => ⟪a = (⟨ctx, ⟨some 25, 0⟩⟩ : mem_Allocator)⟫ ⋆ ((FAssn.ex fun γ =>
          Fixed.stateAt ctx ⟨⟨some j, 0⟩, n.toNat, A, N, .global⟩ γ 0 0 ⋆ epTok γ 0 Frac.one) ⋆
        (up (regionIn ⟨some j, n.toNat⟩ A N .global 1 (bs.extract n.toNat N)) ⋆ bclaim j n.toNat N))) := by
  refine FTTotalTriple.eupd (P' := bumpInit (alignedAt ctx 8 ⋆ up (pts ctx 8 0#64) ⋆ up (pts (ctx.add 8) 8 (⟨⟨some j, 0⟩, n⟩ : Slice)))
        ⟨⟨some j, 0⟩, n.toNat, A, N, .global⟩ ⋆
      (up (regionIn ⟨some j, n.toNat⟩ A N .global 1 (bs.extract n.toNat N)) ⋆ bclaim j n.toNat N)) ?_
    (FTTotalTriple.conseq (FTTotalTriple.frame (fixed_init_len ctx ⟨some j, 0⟩ n A N .global)) (fun _ h => h) fun _ _ h => sep_assoc h)
  subst hs
  refine EUpd.trans (EUpd.frameL (EUpd.frameL (EUpd.frame (Auto.share_weaken hn)))) (EUpd.of_imp fun _ h => ?_)
  rw [← bclaim_split (Nat.zero_le _) hn] at h
  have h := sep_mono_right (R := known j A ⋆ (bshare j q n.toNat ⋆ ((up (regionIn ⟨some j, 0⟩ A bs.size .global 1 (bs.extract 0 n.toNat)) ⋆
      up (regionIn ((⟨some j, 0⟩ : Ptr).add n.toNat) A bs.size .global 1 (bs.extract n.toNat bs.size))) ⋆
        (bclaim j 0 n.toNat ⋆ bclaim j n.toNat bs.size)))) (fun _ => sep_mono_right fun _ => sep_mono_right fun _ => sep_mono_left fun _ h =>
    up_regionIn_split (a' := 1) hn (Nat.mod_one _) h) h
  refine sep_mono_left (fun _ h => ⟨j, q, bs.extract 0 n.toNat, sep_lift.mpr ⟨⟨rfl, Int.le_refl 0, ?_, ?_⟩, h⟩⟩) (of_eq ?_ h)
  · show A + (0 + n.toNat) < 2 ^ 64
    omega
  · simp only [Array.size_extract]; omega
  · rw [show pshare (⟨some j, 0⟩ : Ptr) q (BumpBuf.fin ⟨⟨some j, 0⟩, n.toNat, A, bs.size, .global⟩) none = bshare j q n.toNat from by
        simp only [BumpBuf.fin, Int.toNat_zero, Nat.zero_add]; exact funext fun _ => propext (pshare_iff rfl),
      show pclaim (⟨some j, 0⟩ : Ptr) (Int.toNat 0) (BumpBuf.fin ⟨⟨some j, 0⟩, n.toNat, A, bs.size, .global⟩) none = bclaim j 0 n.toNat from by
        simp only [BumpBuf.fin, Int.toNat_zero, Nat.zero_add]; exact pclaim_eq rfl,
      show (⟨some j, 0⟩ : Ptr).add n.toNat = ⟨some j, n.toNat⟩ from by simp [Ptr.add]]
    dsimp only
    ac_rfl

/-- The fixed buffer over the whole log, at the index `0`. -/
theorem log_init {ctx : Ptr} {A : Nat} {q : Frac} {bs : Array Byte} (hs : bs.size = 16) (hA : A + 16 < 2 ^ 64) :
    FTTotalTriple ((alignedAt ctx 8 ⋆ up (pts ctx 8 0#64) ⋆ up (pts (ctx.add 8) 8 (⟨⟨some 19, 0⟩, 16#64⟩ : Slice))) ⋆ (known 19 A ⋆ (bshare 19 q 16 ⋆
        (up (regionIn ⟨some 19, 0⟩ A 16 .global 1 bs) ⋆ bclaim 19 0 16))))
      (heap_FixedBufferAllocator_allocator ctx)
      (fun a => ⟪a = (⟨ctx, ⟨some 25, 0⟩⟩ : mem_Allocator)⟫ ⋆ ((FAssn.ex fun γ =>
          Fixed.stateAt ctx (logBuf A) γ 0 0 ⋆ epTok γ 0 Frac.one) ⋆
        (up (regionIn ⟨some 19, 16⟩ A 16 .global 1 (bs.extract 16 16)) ⋆ bclaim 19 16 16))) :=
  fixed_init_global (n := 16#64) hs (by decide) hA

/-- `session_fixed` over the first `n` bytes of the buffer. -/
theorem nodes_init {n : BitVec 64} {A C : Nat} {q : Frac} {bs : Array Byte} (hs : bs.size = 1024) (hn : n.toNat ≤ 1024)
    (hA : A + 1024 < 2 ^ 64) (hC : C % 8 = 0) :
    FTTotalTriple ((known 21 C ⋆ (up (pts ⟨some 21, 0⟩ 8 0#64) ⋆ up (pts ((⟨some 21, 0⟩ : Ptr).add 8) 8 (⟨⟨some 20, 0⟩, n⟩ : Slice)))) ⋆
        (known 20 A ⋆ (bshare 20 q 1024 ⋆ (up (regionIn ⟨some 20, 0⟩ A 1024 .global 1 bs) ⋆ bclaim 20 0 1024))))
      (heap_FixedBufferAllocator_allocator ⟨some 21, 0⟩)
      (fun a => ⟪a = (⟨⟨some 21, 0⟩, ⟨some 25, 0⟩⟩ : mem_Allocator)⟫ ⋆ ((FAssn.ex fun γ =>
          (Fixed.finv ⟨some 21, 0⟩ (nodeBuf A n.toNat) γ 0).own ⋆ epTok γ 0 Frac.one) ⋆
        (up (regionIn ⟨some 20, n.toNat⟩ A 1024 .global 1 (bs.extract n.toNat 1024)) ⋆ bclaim 20 n.toNat 1024))) :=
  FTTotalTriple.conseq (fixed_init_global hs hn hA) (fun _ h => sep_mono_left (fun _ h => sep_mono_left (fun _ h =>
    ⟨21, C, sep_lift.mpr ⟨⟨rfl, hC⟩, h⟩⟩) h) h) fun _ _ h => sep_mono_right (fun _ => sep_mono_left
      fun _ ⟨γ, h⟩ => ⟨γ, sep_mono_left (fun _ x => ⟨0, x⟩) h⟩) h

/-- `@min(cap, session_buffer.len)`. -/
theorem capped (cap : BitVec 64) : (BitVec.ofInt 11 (val false (Zig.min false 1024#64 cap))).toNat = min 1024 cap.toNat := by
  have h : (Zig.min false 1024#64 cap).toNat = min 1024 cap.toNat := by
    simp only [Zig.min, Bool.false_eq_true, ↓reduceIte, BitVec.ule, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
      decide_eq_true_eq]
    have : (1024#64).toNat = 1024 := rfl
    split <;> omega
  simp only [val, Bool.false_eq_true, ↓reduceIte, h, BitVec.toNat_ofInt]
  omega

/-- The high word of the result is the log's byte. -/
theorem kept_word {v : BitVec 8} {i j : BitVec 64} (h : i.toNat = v.toNat) (hj : j = i) : shl j 32#6 = (v.setWidth 64) <<< 32 := by
  subst hj
  rw [show j = v.setWidth 64 from BitVec.eq_of_toNat_eq (by rw [h, BitVec.toNat_setWidth]; have := v.isLt; omega)]
  rfl

seal heap_FixedBufferAllocator_allocator heap_ArenaAllocator_init session_arenaScope session_twoRequests
  mem_Allocator_create__anon_496c6df2f4ba mem_Allocator_destroy__anon_d74a2d8a982d

/-- **The two requests over the arena over a fixed buffer.** -/
theorem arena_requests (A c : Nat) (hc : c ≤ 1024) (v : BitVec 8) :
    CTriple ((arenaReady A c ⋆ vtR ⟨some 26, 0⟩ ArenaSpecFixed.fns.toList) ⋆ plain)
      (session_twoRequests ⟨⟨⟨some 22, 0⟩, ⟨some 26, 0⟩⟩, ⟨some 17, 0⟩, ⟨some 18, 0⟩⟩ v)
      (fun x => ⟪∃ r1 r2, Replies v r1 r2 ∧ x = r1.getD 65535#64 ||| (r2.getD 65535#64) <<< 16⟫ ⋆
        ((arenaDone A c 2 ⋆ vtR ⟨some 26, 0⟩ ArenaSpecFixed.fns.toList) ⋆ plain)) := by
  simp only [arenaReady, sep_ex_eq]
  refine CTriple.ex fun γ => CTriple.ex fun γ' => ?_
  have h := arenaScope (fixedChild A c γ) (Fixed.cAllocSpec_dispatch ⟨some 21, 0⟩ (nodeBuf A c) γ 0) γ' ⟨some 22, 0⟩
  refine CTriple.conseq (twoRequests_spec (vtp := ⟨some 26, 0⟩) h (fun e => (child_fits A c γ γ' e hc).1)
    (fun e => (child_fits A c γ γ' e hc).2) v 0) (fun _ x => ?_)
    (fun _ _ x => ?_)
  · rw [h.fee_one]; exact sep_mono_left (fun _ => sep_assoc) x
  · exact sep_mono_right (fun _ => sep_mono_left fun _ => sep_mono_left fun _ x => ⟨γ, γ', x⟩) x

/-- What the session starts with: the program's log and buffer, `session_fixed` with any content, `session_arena`
and the two vtables. -/
def statics (A B C : Nat) (q q' : Frac) (x : heap_FixedBufferAllocator) (bl bb : Array Byte) : FAssn :=
  (known 19 A ⋆ (pshare ⟨some 19, 0⟩ q 16 none ⋆ (up (regionIn ⟨some 19, 0⟩ A 16 .global 1 bl) ⋆
    pclaim ⟨some 19, 0⟩ 0 16 none))) ⋆
  ((known 20 B ⋆ (pshare ⟨some 20, 0⟩ q' 1024 none ⋆ (up (regionIn ⟨some 20, 0⟩ B 1024 .global 1 bb) ⋆
    pclaim ⟨some 20, 0⟩ 0 1024 none))) ⋆
  ((known 21 C ⋆ up (pts ⟨some 21, 0⟩ 8 x)) ⋆ (arenaAt ⋆
    (vtR ⟨some 25, 0⟩ Fixed.fns.toList ⋆ vtR ⟨some 26, 0⟩ ArenaSpecFixed.fns.toList))))

/-- The result of the session: the two replies (`0xffff` for a request that ran out of memory) and the log's byte `v`. -/
def Served (v : BitVec 8) (x : BitVec 64) : Prop :=
  ∃ r1 r2, Replies v r1 r2 ∧ x = r1.getD 65535#64 ||| (r2.getD 65535#64) <<< 16 ||| (v.setWidth 64) <<< 32

set_option maxHeartbeats 1000000 in
theorem arena_session_walk (v : BitVec 8) (cap : BitVec 64) (A B C : Nat) (q q' : Frac) (x : heap_FixedBufferAllocator)
    (bl bb : Array Byte) (hl : bl.size = 16) (hb : bb.size = 1024) (hA : A + 16 < 2 ^ 64) (hB : B + 1024 < 2 ^ 64) (hC : C % 8 = 0) :
    CTriple (statics A B C q q' x bl bb ⋆ plain) (session_arena_session v cap)
      (fun x => FAssn.ex fun R : FAssn => ⟪Served v x⟫ ⋆ (arenaDone B (min 1024 cap.toNat) 2 ⋆ (logDone A ⋆ R))) := by
  have hc := capped cap
  unfold session_arena_session statics
  fsym [capped, fun ctx => log_init (ctx := ctx) (q := q) hl hA,
    fun (n : BitVec 64) (hn : n.toNat ≤ 1024) => nodes_init (q := q') hb hn hB hC, fixed_allocator, arena_init_val, arenaAt_store, arenaAt_init,
    fun ctx γ => createWord_room ctx (logBuf A) γ (Nat.le_succ 16) (by show 16 ≤ 2 ^ 63; decide),
    fun ctx γ => log_destroy ctx A γ,
    fun c (hc : c ≤ 1024) => arena_requests B c hc v]
  exact ⟨_, _, ⟨by assumption, by assumption⟩, by rw [kept_word (by assumption) rfl]⟩

end Session
