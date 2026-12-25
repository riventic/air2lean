import AllocFba.Admission
import AllocFba.Threads
import Proofs.Lists.Append
import ZigLean.Sep.Alloc.AllocBridge
import ZigLean.Sep.Iface.StartGlobals
import ZigLean.Witness

/-!
# The list theorems' premises hold for the real `FixedBufferAllocator`

`Lists.Append.append_spec`, `Lists.Alloc.push_spec` and `Lists.Alloc.freeAll_spec` hold for every
allocator whose environment
entries meet `CAllocSpec` (`Proofs/Lists/Append.lean`, `Alloc.lean`). Here that assumption and the
precondition are met by a concrete program and memory, so the theorems are not vacuous:

* **The environment** (`ext`, `env0`): the functions at the vtable entries `fns` run the
  translated `FixedBufferAllocator` (`tests/roadmap/alloc-fba/AllocFba/Gen.lean`), every other
  pointer is `.illegal` (`env_runs`). Its contract comes from the allocator's proof, its entries
  as thread triples (`AllocFba.FBA.fthread_*`), through the library bridge `CAllocSpec.env_ofRaw`
  (`ZigLean/Sep/Alloc/AllocBridge.lean`): nothing here is assumed about the allocator.
* **The memory** (`gs`): the program's globals at start, under any placement: the allocator
  struct (`end_index = 0`, its 16-byte buffer), the buffer, the vtable (a `const`), an empty list
  header. `start_admissible` shows the precondition there: the start resources with the claims of every
  global (`FAdmit.Start.init_claims`: no access recorded yet, so the thread owns every heap and
  the input is a concurrent claim's, `FAdmit.Start.cadmit`) become, by updates that keep the
  memory (`FAdmit.Start.eupd`), the
  allocator's invariant at the start of a new reset ledger (`Zig.bumpInit_start`: the struct's
  words, the buffer's region and claim, half of the buffer's extent lent off its authority), the
  fee and the list's unspent fee (each half of the new epoch's token: `FAllocInv.fee` is
  `epFee`), the list (`alist` of `[]`, whose items pointer is the header's own block) and the
  vtable (`gblock_vtR`); the rest joins the frame (`FAdmit.Start.frame`). The struct and its buffer
  are the creation precondition by `AllocFba.FBA.start_parts`.
* **A grant of the real allocator** (`granted_admissible`): a precondition that holds a grant is
  reached by running the allocator. The start is stated with `end_index = 0` and the buffer's
  address a multiple of 8 (`start_admissible_at`; `start_admissible` forgets both), `alloc` of
  `n ≤ 16` bytes at an alignment `2 ^ k ≤ 8` has room there and returns a grant
  (`AllocFba.FBA.fthread_alloc_room`, a total thread triple), and a total thread triple carries
  admissibility to the state after its run (`FTTAdmit.of_total`). `make_admissible` and
  `granted_admissible` are the two statements that the witnesses of the sentinel clients
  (`ListsFba.Sentinel`, `ListsFba.Wide`) instantiate.
* `Lists.Append.append_spec.nonvacuous`, `Lists.Alloc.push_spec.nonvacuous`,
  `Lists.Alloc.freeAll_spec.nonvacuous` (the empty list): the companions
  that the claims extractor checks against the statements (`docs/claim-strength.md`);
  `check.sh` runs the extractor over the two proof modules and this one.
-/

namespace ListsFba

open Zig Zig.Witness Zig.FAssn AllocFba.FBA

/-! ## The environment: the translated `FixedBufferAllocator` at the vtable `fns` -/

/-- The function pointers of the vtable. -/
def fns : VTableFns := ⟨⟨none, 4096⟩, ⟨none, 4112⟩, ⟨none, 4128⟩, ⟨none, 4144⟩⟩

abbrev ctx : Ptr := ⟨some 0, 0⟩
def bufp : Ptr := ⟨some 1, 0⟩
def vtp : Ptr := ⟨some 2, 0⟩
def hdr : Ptr := ⟨some 3, 0⟩

/-- The environment of the lists program: the allocator's entries at `fns`, nothing elsewhere. -/
instance ext : Lists.Open.Ext where
  call0 f c n a ra := if f = fns.alloc then
    ConcM.liftMem (AllocFba.Gen.heap_FixedBufferAllocator_alloc c n ⟨a.bits⟩ ra) else throw .illegal
  call1 f c s a n ra := if f = fns.remap then
    ConcM.liftMem (AllocFba.Gen.heap_FixedBufferAllocator_remap c s ⟨a.bits⟩ n ra) else throw .illegal
  call2 f c s a ra := if f = fns.free then
    ConcM.liftMem (AllocFba.Gen.heap_FixedBufferAllocator_free c s ⟨a.bits⟩ ra) else throw .illegal

/-- The environment's `resize` (the program never calls it). -/
def env0 : AllocEnv Lists.Open.Tgt :=
  { AllocEnv.closed with
    resize := fun f a => if f = fns.resize then
      ConcM.liftMem (AllocFba.impl.resize a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) else throw .illegal }

/-- The environment's allocator at `fns` runs the translated `FixedBufferAllocator`. -/
theorem env_runs : CVTable.env (Lists.Alloc.env env0) fns = CVTable.ofRaw AllocFba.impl := by
  simp only [CVTable.env, CVTable.ofRaw, Lists.Alloc.env, env0, Lists.Alloc.al, extCall, AllocFba.impl,
    CVTable.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext <;> first | rfl | simp [ext]

/-! ## The globals -/

/-- The header of an empty list whose items pointer is the header's own block. -/
def bs3 : Array Byte := Enc.encode (Lists.Append.hdrVal hdr 0 0)

theorem bs3_size : bs3.size = 32 := by decide +kernel

theorem bs3_decode : Enc.decode bs3 = pure (Lists.Append.hdrVal hdr 0 0) := result_eq _ (by decide +kernel)

/-- The program's globals: the allocator struct, its buffer, the vtable (a `const`), the list
header. -/
def gs : List (Array Byte × Nat × BlockKind) :=
  [(struct0, 8, .global), (Array.replicate 16 .undef, 8, .global), (vtableBytes fns.toList, 8, .constGlobal),
    (bs3, 8, .global)]

theorem fit : Mem.GlobalsFit gs := by
  unfold Mem.GlobalsFit; simp [gs, struct0_size, vtableBytes_size, VTableFns.toList, bs3_size]

theorem lo : ∀ g ∈ gs, g.2.2.mappedLo = 0 := by simp [gs, BlockKind.mappedLo]

/-! ## The precondition at program start -/

/-- The buffer (global 1, address `A1`) of the allocator struct (global 0). -/
abbrev B (A1 : Nat) : BumpBuf := startBuf A1

/-- Global 3 is an empty list: the header, the address of its items pointer's block, and the
list's unspent fee. -/
theorem header_parts (I : FAllocInv) (φ : Frac) (A3 : Nat) (h3 : A3 % 8 = 0) {r : Res}
    (h : (up (bytesAt ⟨some 3, 0⟩ A3 32 .global bs3) ⋆ (known 3 A3 ⋆ I.fee φ)) r) :
    Lists.Append.alist I φ hdr [] r := by
  refine ⟨hdr, 0, 0, Zig.sep_lift.mpr ⟨⟨rfl, Nat.le_refl _, by decide⟩, ?_⟩⟩
  simp only [Lists.ArrayList.buf]
  refine sep_mono_left (fun _ h => up_imp (fun _ hb => ?_) h)
    (sep_mono_right (fun _ h => sep_mono_left (fun _ h => ⟨3, A3, Zig.sep_lift.mpr ⟨rfl, h⟩⟩) h) h)
  exact ⟨A3, 32, .global, bs3, by simpa [hdr] using h3, bs3_size, bs3_decode, hb, by decide⟩

/-- What is left of the start resources besides the precondition (it joins the frame). -/
def left : FAssn :=
  startRest ⋆ (gblock 2 (vtableBytes fns.toList) 8 .constGlobal ⋆
    (bext 3 32 .global ⋆ (bclaim 3 0 32 ⋆ bclaim 2 0 32)))

/-- The allocator at the start of the epoch `0` of the ledger `γ`. -/
abbrev I0 (A1 γ : Nat) : FAllocInv := finv ctx (B A1) γ 0

/-- What the start resources become: the allocator's invariant, the client's fee, an empty list
(with its own fee) and the vtable. -/
def startPre (A1 γ : Nat) : FAssn :=
  (I0 A1 γ).own ⋆ ((I0 A1 γ).fee Frac.one.half ⋆
    (Lists.Append.alist (I0 A1 γ) Frac.one.half hdr [] ⋆ vtR vtp fns.toList))

/-- `startPre` with what the start memory fixes besides: `end_index = 0` (`fownAt`) and the
buffer's address, a multiple of its alignment 8. A witness that needs room in the buffer
(`granted_admissible`) starts here. -/
def startPreAt (A1 γ : Nat) : FAssn :=
  ⟪A1 % 8 = 0⟫ ⋆ (fownAt ctx (B A1) γ 0 0 ⋆ ((I0 A1 γ).fee Frac.one.half ⋆
    (Lists.Append.alist (I0 A1 γ) Frac.one.half hdr [] ⋆ vtR vtp fns.toList)))

/-- **The precondition of `append` (and of `push`) over the real `FixedBufferAllocator` holds in
the memory at program start**: the allocator's invariant over the struct and its buffer at the
start of a new ledger (`bumpInit_start`: `end_index = 0`), the fee and the list's fee (each half of
the epoch's token), an empty list, the vtable. -/
theorem start_admissible_at : ∃ A1 γ, FAdmit.Start (startPreAt A1 γ ⋆ plain) := by
  have h := (FAdmit.Start.init_claims Placement.fresh gs fit lo).mono fun _ h =>
    ac_cast h (Q := (globals gs ⋆ gclaims gs) ⋆ plain) (by ac_rfl)
  simp only [globals, gclaims, gs, List.length_cons, List.length_nil, sepN, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Nat.reduceAdd, struct0_size, bs3_size, vtableBytes_size, VTableFns.toList,
    Nat.reduceMul, Array.size_replicate, Zig.sep_emp_eq] at h
  -- the buffer's address `A1` and the new ledger's name `γ` come out of the update
  suffices hs : FAdmit.Start ((FAssn.ex fun A1 => FAssn.ex fun γ => startPreAt A1 γ ⋆ left) ⋆ plain) by
    simp only [sep_ex_eq] at hs
    obtain ⟨A1, hs⟩ := FAdmit.Start.ex hs
    obtain ⟨γ, hs⟩ := FAdmit.Start.ex hs
    exact ⟨A1, γ, FAdmit.Start.frame (R := left) (hs.mono fun _ h => ac_cast h (by ac_rfl))⟩
  refine h.eupd (EUpd.frame ?_)
  let V := gblock 2 (vtableBytes fns.toList) 8 .constGlobal
  refine EUpd.trans (EUpd.of_imp fun r h => ac_cast h
    (Q := ((gblock 0 struct0 8 .global ⋆ bclaim 0 0 24) ⋆
        (gblock 1 (Array.replicate 16 .undef) 8 .global ⋆ bclaim 1 0 16)) ⋆
      (V ⋆ (gblock 3 bs3 8 .global ⋆ (bclaim 3 0 32 ⋆ bclaim 2 0 32))))
    (by simp only [V, VTableFns.toList]; ac_rfl)) ?_
  -- the creation precondition (`start_parts`), a new ledger from it (`bumpInit_start`), the vtable
  refine EUpd.trans (EUpd.frame start_parts) ?_
  rw [sep_ex_eq]
  refine EUpd.exAll fun A1 => EUpd.trans (EUpd.of_imp fun _ => sep_assoc) (EUpd.lift fun h1 => ?_)
  refine EUpd.trans (EUpd.frame (EUpd.frame bumpInit_start)) ?_
  refine EUpd.trans (EUpd.frameL (EUpd.frame (gblock_vtR (by decide) (by decide)
    (by simp [VTableFns.toList])))) ?_
  refine EUpd.of_imp fun r h => ?_
  obtain ⟨γ, h⟩ := Zig.sep_ex.mp (sep_assoc h)
  -- the list's header, global 3, at the address `A3`
  obtain ⟨A3, h⟩ := Zig.sep_ex.mp (ac_cast h (Q := gblock 3 bs3 8 .global ⋆
    (((AllocFba.Gen.heap_FixedBufferAllocator.hdr ctx (B A1) 0 ⋆ bump none (B A1) γ 0 0) ⋆
      epTok γ 0 Frac.one) ⋆ (startRest ⋆ ((vtR vtp fns.toList ⋆ V) ⋆ (bclaim 3 0 32 ⋆ bclaim 2 0 32)))))
    (by simp only [V, vtp]; ac_rfl))
  obtain ⟨⟨-, h3⟩, h⟩ := Zig.sep_lift.mp (sep_assoc h)
  simp only [gext, bs3_size, Nat.reduceLT, ↓reduceIte] at h
  refine ⟨A1, γ, ?_⟩
  -- the epoch's token: half is the client's fee, half the list's unspent fee
  rw [← Frac.half_add_half Frac.one, epTok_add] at h
  have fee : ∀ r, epTok γ 0 Frac.one.half r → (I0 A1 γ).fee Frac.one.half r :=
    fun _ x => sep_comm (sep_lift.mpr ⟨Frac.half_pos (show (0 : Rat) < 1 by decide), x⟩)
  have h := ac_cast h (Q := (up (bytesAt ⟨some 3, 0⟩ A3 32 .global bs3) ⋆
      (known 3 A3 ⋆ epTok γ 0 Frac.one.half)) ⋆
    ((AllocFba.Gen.heap_FixedBufferAllocator.hdr ctx (B A1) 0 ⋆ bump none (B A1) γ 0 0) ⋆
      (epTok γ 0 Frac.one.half ⋆ (vtR vtp fns.toList ⋆ left)))) (by simp only [left, V]; ac_rfl)
  have h : (Lists.Append.alist (I0 A1 γ) Frac.one.half hdr [] ⋆ (fownAt ctx (B A1) γ 0 0 ⋆
      ((I0 A1 γ).fee Frac.one.half ⋆ (vtR vtp fns.toList ⋆ left)))) r :=
    sep_mono_right (fun _ x => sep_mono_right (fun _ y => sep_mono_left fee y) x)
      (sep_mono_left (fun _ x => header_parts (I0 A1 γ) Frac.one.half A3 (h3 (by decide))
        (sep_mono_right (fun _ y => sep_mono_right fee y) x)) h)
  exact ac_cast (Zig.sep_lift.mpr ⟨h1, h⟩) (by simp only [startPreAt]; ac_rfl)

/-- The start with the index forgotten (`startPre`: the allocator's invariant `own`). -/
theorem start_admissible : ∃ A1 γ, FAdmit.Start (startPre A1 γ ⋆ plain) :=
  have ⟨A1, γ, h⟩ := start_admissible_at
  ⟨A1, γ, h.mono fun _ h => sep_mono_left (fun _ h =>
    sep_mono_left (fun _ x => ⟨0, x⟩) (Zig.sep_lift.mp h).2) h⟩

/-- **`make`'s precondition at program start** (one statement for every `make` witness of the
sentinel clients): the allocator's invariant, the fee and the vtable; the empty list joins the
frame. -/
theorem make_admissible : ∃ A1 γ, CAdmit ((I0 A1 γ).own ⋆
    ((I0 A1 γ).fee Frac.one.half ⋆ vtR vtp fns.toList) ⋆ plain) :=
  have ⟨A1, γ, h⟩ := start_admissible
  ⟨A1, γ, (FAdmit.Start.frame (R := Lists.Append.alist (I0 A1 γ) Frac.one.half hdr [])
    (h.mono fun _ h => ac_cast h (by simp only [startPre]; ac_rfl))).cadmit⟩

/-- Requests up to `2 ^ 63` bytes at alignment up to 8 lie in the request domain.
The allocator may return out of memory when the request exceeds the 16-byte buffer. -/
theorem fits16 (A1 γ : Nat) {n k : Nat} (hk : k ≤ 3) (hn : n ≤ 2 ^ 63) :
    (I0 A1 γ).fits n k := by
  have : 2 ^ k ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) hk
  show 16 + 2 ^ k + n ≤ 2 ^ 64; omega

/-- **A state in which the real allocator has granted a buffer** (one statement for every
witness of a client that takes a grant: `append`, `resize`, `release`): `alloc` of `n ≤ 16`
bytes at an alignment `2 ^ k ≤ 8` from the program's start. The buffer's address is a multiple
of 8, so the request takes no padding (`fpad_of_aligned`) and has room in the 16 bytes; the total
triple `fthread_alloc_room` then returns a grant, and its run carries admissibility from the
start to the state after it (`FTTAdmit.of_total`). The client's fee is half of the start's: a
quarter of the epoch's token pays for the grant, the other is the fee of the next request. -/
theorem granted_admissible (n : BitVec 64) (k : Nat) (hn : 0 < n.toNat) (hk : k ≤ 3)
    (hroom : n.toNat ≤ 16) :
    ∃ A1 γ p bs, bs.size = n.toNat ∧ FTTAdmit ((I0 A1 γ).own ⋆
      ((I0 A1 γ).granted p k Frac.one.half.half bs ⋆
        ((I0 A1 γ).fee Frac.one.half.half ⋆ vtR vtp fns.toList)) ⋆ plain) := by
  obtain ⟨A1, γ, h⟩ := start_admissible_at
  have hq : 0 < Frac.one.half.half.val := Frac.half_pos (Frac.half_pos (show (0 : Rat) < 1 by decide))
  obtain ⟨h8, h⟩ := FTTAdmit.lift (h.fttadmit.mono fun _ h =>
    ac_cast h (Q := ⟪A1 % 8 = 0⟫ ⋆ ((fownAt ctx (B A1) γ 0 0 ⋆ epFee γ 0 Frac.one.half.half) ⋆
      (epFee γ 0 Frac.one.half.half ⋆ (vtR vtp fns.toList ⋆ (plain ⋆
        Lists.Append.alist (I0 A1 γ) Frac.one.half hdr [])))))
      (by simp only [startPreAt, show ∀ φ, (I0 A1 γ).fee φ = epFee γ 0 φ from fun _ => rfl]
          rw [← Frac.half_add_half Frac.one.half, epFee_add γ 0 hq hq, Frac.half_add_half]
          ac_rfl))
  have hpad : fpad (B A1) 0 k = 0 := fpad_of_aligned (by
    have : A1 % 2 ^ k = 0 := Nat.mod_eq_zero_of_dvd
      (Nat.dvd_trans (Nat.pow_dvd_pow 2 hk) (Nat.dvd_of_mod_eq_zero h8))
    simpa using this)
  obtain ⟨v, h⟩ := FTTAdmit.of_total ((fthread_alloc_room ctx (B A1) γ 0 0 n k 0
    Frac.one.half.half hn (by omega) (fits16 A1 γ hk (by omega))
    (by simpa [hpad] using hroom)).frame) h
  obtain ⟨p, h⟩ := FTTAdmit.ex (h.mono fun _ h => Zig.sep_ex.mp h)
  obtain ⟨-, h⟩ := FTTAdmit.lift (h.mono fun _ h => sep_assoc h)
  obtain ⟨bs, h⟩ := FTTAdmit.ex (h.mono fun _ h => Zig.sep_ex.mp (ac_cast h
    (Q := (FAssn.ex fun bs => ⟪bs.size = n.toNat⟫ ⋆ (I0 A1 γ).granted p k Frac.one.half.half bs) ⋆
      ((FAssn.ex fun j : BitVec 64 => ⟪j.toNat = (0 : BitVec 64).toNat + fpad (B A1) (0 : BitVec 64).toNat k + n.toNat⟫ ⋆
          fownAt ctx (B A1) γ 0 j) ⋆
        (epFee γ 0 Frac.one.half.half ⋆ (vtR vtp fns.toList ⋆ (plain ⋆
          Lists.Append.alist (I0 A1 γ) Frac.one.half hdr []))))) (by ac_rfl)))
  obtain ⟨hbs, h⟩ := FTTAdmit.lift (h.mono fun _ h => sep_assoc h)
  refine ⟨A1, γ, p, bs, hbs, FTTAdmit.frame
    (R := Lists.Append.alist (I0 A1 γ) Frac.one.half hdr []) (h.mono fun _ h => ?_)⟩
  have h : ((I0 A1 γ).granted p k Frac.one.half.half bs ⋆ ((I0 A1 γ).own ⋆
      ((I0 A1 γ).fee Frac.one.half.half ⋆ (vtR vtp fns.toList ⋆ (plain ⋆
        Lists.Append.alist (I0 A1 γ) Frac.one.half hdr []))))) _ :=
    sep_mono_right (fun _ x => sep_mono_left (fun _ ⟨j, y⟩ => ⟨j, (Zig.sep_lift.mp y).2⟩) x) h
  exact ac_cast h (by ac_rfl)

/-- `granted_admissible` for a client that takes only the grant (`release`): the second fee and
`plain` join the frame. -/
theorem granted_admissible' (n : BitVec 64) (k : Nat) (hn : 0 < n.toNat) (hk : k ≤ 3)
    (hroom : n.toNat ≤ 16) :
    ∃ A1 γ p bs, bs.size = n.toNat ∧ FTTAdmit ((I0 A1 γ).own ⋆
      ((I0 A1 γ).granted p k Frac.one.half.half bs ⋆ vtR vtp fns.toList)) :=
  have ⟨A1, γ, p, bs, hbs, h⟩ := granted_admissible n k hn hk hroom
  ⟨A1, γ, p, bs, hbs, FTTAdmit.frame (R := (I0 A1 γ).fee Frac.one.half.half ⋆ plain)
    (h.mono fun _ h => ac_cast h (by ac_rfl))⟩

/-! ## The premises are met -/

/-- The real allocator meets the contract that the list theorems assume. -/
theorem fba_spec (A1 γ : Nat) :
    CAllocSpec (CVTable.env (Lists.Alloc.env env0) fns) ctx (I0 A1 γ) :=
  CAllocSpec.env_ofRaw env_runs (fcallocSpec ctx (B A1) γ 0)

nonvacuity_witness Lists.Append.append_spec := by
  obtain ⟨A1, γ, h⟩ := start_admissible
  exact ⟨ext, ctx, vtp, fns, I0 A1 γ, env0, Frac.one.half, hdr, [], 0,
    fits16 A1 γ (by decide) (by
      change 4 * Lists.Append.growth.growTo 1 ≤ 2 ^ 63
      have := Lists.Append.growth.bound 1
      omega), fba_spec A1 γ,
    (FAdmit.Start.frame (R := plain) h).cadmit⟩

nonvacuity_witness Lists.Alloc.push_spec := by
  obtain ⟨A1, γ, h⟩ := make_admissible
  exact ⟨ext, ctx, vtp, fns, I0 A1 γ, env0, Frac.one.half, none, 0,
    by show 16 + _ + _ ≤ 2 ^ 64; decide, fba_spec A1 γ, h⟩

-- `freeAll` of the empty list (`list I φ none []` is `⟪none = none⟫`): the allocator's
-- invariant and the vtable; the fee, the header and `plain` join the frame.
/-- `freeAll`'s precondition for the empty list (`list I φ none []` is `⟪none = none⟫`): the
allocator's invariant, the vtable and `plain` (its loop's steps); the fee and the header join the
frame. -/
theorem freeAll_admissible {A1 γ : Nat} (h : FAdmit.Start (startPre A1 γ ⋆ plain)) :
    CAdmit ((I0 A1 γ).own ⋆ (Lists.Alloc.list (I0 A1 γ) Frac.one.half none [] ⋆
      vtR vtp fns.toList) ⋆ plain) :=
  (FAdmit.Start.frame (R := (I0 A1 γ).fee Frac.one.half ⋆
      Lists.Append.alist (I0 A1 γ) Frac.one.half hdr [])
    (h.mono fun _ h => sep_mono_left (fun _ h => sep_mono_right (fun _ h =>
      sep_mono_left (fun _ h => Zig.sep_lift.mpr ⟨rfl, h⟩) h) h)
      (ac_cast h (Q := ((I0 A1 γ).own ⋆ (vtR vtp fns.toList ⋆ plain)) ⋆
        ((I0 A1 γ).fee Frac.one.half ⋆ Lists.Append.alist (I0 A1 γ) Frac.one.half hdr []))
        (by simp only [startPre]; ac_rfl)))).cadmit

nonvacuity_witness Lists.Alloc.freeAll_spec := by
  obtain ⟨A1, γ, h⟩ := start_admissible
  exact ⟨ext, ctx, vtp, fns, I0 A1 γ, env0, Frac.one.half, none, [], fba_spec A1 γ,
    freeAll_admissible h⟩

nonvacuity_witness Lists.Alloc.freeAll_freed := by
  obtain ⟨A1, γ, h⟩ := start_admissible
  exact ⟨ext, ctx, vtp, fns, I0 A1 γ, env0, Frac.one.half, none, [], fba_spec A1 γ,
    freeAll_admissible h⟩

end ListsFba
