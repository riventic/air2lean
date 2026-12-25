import ZigLean.Sep.Iface.Dispatch
import ZigLean.Sep.Core.WitnessStart

/-!
# What a global of the start memory gives a program

At program start a global is a `gblock`: its initial bytes at an unknown address, the knowledge of that address
and the full extent. A proof from the start memory (`FAdmit.At.init_claims`, `FTotalTriple.run_init_stack_claims`)
turns the globals that the program uses into the resources its contracts ask for. What the client of an allocator
needs, for every block, size, alignment and kind:

* `gblock_vtR`: a `const` global whose bytes are the function pointers `fs` gives the persistent vtable `vtR`.
  `vtableBytes fs` are those bytes for every list `fs`, a vtable struct's encoding included;
* `gblock_region`: a global that is not `const` gives its bytes as a region, with half of its extent as a share.
  The claim on its bytes is `gclaims`' part, next to it.

Both are updates, so they apply to an admissible memory (`FAdmit.At.eupd`) and to a triple's precondition.
`FAdmit.At.init_claims_prefix` starts from the globals `gs` that the program uses and frames its others, whose number
differs by Zig version (`FTotalTriple.run_init_stack_claims_prefix` is its total-adequacy form).

Proof-only: not reachable from `ZigLean.lean`.
-/

namespace Zig

open FAssn

/-! ## The start memory -/

/-- **The globals `gs` that a program uses, at its start**, next to any others (`rest`), which join the frame. -/
theorem Witness.FAdmit.At.init_claims_prefix (σ : Placement) (gs rest : List (Array Byte × Nat × BlockKind))
    (hK : ∀ g ∈ gs ++ rest, g.2.2.mappedLo = 0) :
    FAdmit.At (Mem.ofGlobals σ (gs ++ rest)) (globals gs ⋆ (gclaims gs ⋆ plain)) := by
  have h := FAdmit.At.init_claims σ (gs ++ rest) hK
  rw [globals_append, gclaims_append] at h
  exact (h.mono fun _ x => ac_cast x (Q := (globals gs ⋆ (gclaims gs ⋆ plain)) ⋆
    (globalsAt gs.length rest ⋆ gclaimsAt gs.length rest)) (by ac_rfl)).frame

/-- What a memory holds, it holds with every sequence of the oracle's words. -/
theorem Witness.FAdmit.At.withOracle {m : Mem} {P : FAssn} (h : FAdmit.At m P) (arbitrary : Array (BitVec 64)) :
    FAdmit.At { m with arbitrary } P :=
  have ⟨r, rF, hh, hp⟩ := h
  ⟨r, rF, hh.withOracle arbitrary, hp⟩

/-! ## A vtable -/

/-- The bytes of a vtable: its function pointers in order. -/
def vtableBytes (fs : List Ptr) : Array Byte := fs.foldr (fun f bs => Enc.encode f ++ bs) #[]

theorem vtableBytes_size (fs : List Ptr) : (vtableBytes fs).size = 8 * fs.length := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    have hf : (Enc.encode f).size = 8 := LawfulEnc.size_encode f
    show (Enc.encode f ++ vtableBytes fs).size = _
    rw [Array.size_append, ih, hf, List.length_cons]; omega

theorem vtableBytes_decode (fs : List Ptr) : ∀ i (hi : i < fs.length),
    Enc.decode ((vtableBytes fs).extract (8 * i) (8 * i + 8)) = pure fs[i] := by
  induction fs with
  | nil => intro i hi; exact absurd hi (Nat.not_lt_zero i)
  | cons f fs ih =>
    intro i hi
    have hf : (Enc.encode f).size = 8 := LawfulEnc.size_encode f
    show Enc.decode ((Enc.encode f ++ vtableBytes fs).extract (8 * i) (8 * i + 8)) = _
    cases i with
    | zero =>
      rw [Array.extract_append, hf]
      simpa [← hf] using LawfulEnc.decode_encode f
    | succ i =>
      rw [Array.extract_append, hf, show 8 * (i + 1) - 8 = 8 * i by omega,
        show 8 * (i + 1) + 8 - 8 = 8 * i + 8 by omega, Array.extract_empty_of_size_le_start (by omega),
        Array.empty_append]
      exact ih i (by simpa using hi)

/-- **A `const` vtable global is known**: from the start on, block `j` holds the vtable `fs`. The global stays. -/
theorem gblock_vtR {j : BlockId} {a : Nat} {fs : List Ptr} (ha : 0 < a) (h8 : 8 ∣ a) (hpos : 0 < fs.length) :
    EUpd (gblock j (vtableBytes fs) a .constGlobal)
      (vtR ⟨some j, 0⟩ fs ⋆ gblock j (vtableBytes fs) a .constGlobal) := by
  intro m r rF hh ⟨A, h⟩ hs
  obtain ⟨hA, h⟩ := sep_lift.mp h
  have hal : (A + (⟨some j, 0⟩ : Ptr).off.toNat) % 8 = 0 := by
    simpa using Nat.mod_eq_zero_of_dvd (Nat.dvd_trans h8 (Nat.dvd_of_mod_eq_zero (hA.2 ha)))
  obtain ⟨r', hh', h⟩ := EUpd.frame (vtR_intro hal (vtableBytes_size fs) hpos (vtableBytes_decode fs)) m r rF hh h hs
  refine ⟨r', hh', sep_mono_right (fun _ x => ⟨A, sep_lift.mpr ⟨hA, x⟩⟩) (ac_cast h ?_)⟩
  ac_rfl

/-! ## A buffer -/

/-- **A global that is not `const` is a region** at every alignment `a'` that divides its own, at an address below
the bound of the memory, with half of its extent lent off its authority: a share that keeps `n` bytes live. -/
theorem gblock_region {j : BlockId} {bs : Array Byte} {a a' n : Nat} {K : BlockKind} (hK : K ≠ .constGlobal)
    (ha : 0 < a) (hd : a' ∣ a) (hpos : 0 < bs.size) (hn : n ≤ bs.size) :
    EUpd (gblock j bs a K) (FAssn.ex fun A => ⟪0 < A ∧ A % a = 0 ∧ A + bs.size ≤ 2 ^ 63⟫ ⋆
      ((up (regionIn ⟨some j, 0⟩ A bs.size K a' bs) ⋆ bshare j Frac.one.half n) ⋆
        (known j A ⋆ bauth j bs.size K Frac.one.half))) := by
  intro m r rF hh ⟨A, h⟩ hs
  obtain ⟨hA, h⟩ := sep_lift.mp h
  have hal := hA.2 ha
  rw [gext, ite_eq_left hpos, show bext j bs.size K = bauth j bs.size K (Frac.one.half.add Frac.one.half) by
    rw [Frac.half_add_half]; rfl] at h
  -- the bytes lie in a live block, below the bound
  have hb : A + bs.size ≤ 2 ^ 63 := by
    obtain ⟨r₁, r₂, hd, rfl, h1, -⟩ := h
    obtain ⟨b, blk, -, hblk, hlive, -, -, hend, haddr, -, -⟩ := (Holds.split hd hh).bytesAt_block h1 hpos
    have := hs.2.2.2 b blk hblk hlive
    simp only [Int.toNat_zero] at hend
    omega
  obtain ⟨r', hh', h⟩ := EUpd.frameL (EUpd.frameL (EUpd.lend hn (Frac.half_pos frac_one_pos))) m r rF hh h hs
  refine ⟨r', hh', A, sep_lift.mpr ⟨⟨hA.1, hal, hb⟩, ?_⟩⟩
  have hr : ∀ r, up (bytesAt ⟨some j, 0⟩ A bs.size K bs) r → up (regionIn ⟨some j, 0⟩ A bs.size K a' bs) r :=
    fun _ => up_imp fun _ y => Region.regionIn_of_block y
      (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hd (Nat.dvd_of_mod_eq_zero hal))) hK
  have h := sep_mono_left hr h
  exact ac_cast h (by ac_rfl)

end Zig
