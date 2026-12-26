import ZigLean.Os.Mmap
import ZigLean.Mem.Lemmas
import ZigLean.Mem.AllocLemmas

/-!
# Runs of the OS page-mapping model (premise OSM-01)

What `Os.mmap`, `Os.munmap` and `Os.mremap` (`ZigLean/Os/Mmap.lean`, `docs/os-mmap.md`) do from
a given memory, independent of any program logic: the page arithmetic, the `unmapCase` of a
whole mapping, its prefix and its tail, the run of each call, and that an access to an unmapped
byte and a second `munmap` are `.illegal` (`Os.munmap_whole_then_illegal` and its prefix and
tail forms). The full-state rules
(`ZigLean/Sep/Os/Mmap.lean`) are proved from these.
-/

namespace Zig

/-! ## Page arithmetic -/

theorem alignUp_mod_self {n P : Nat} (hP : 0 < P) : alignUp n P % P = 0 := by
  unfold alignUp; rw [if_neg (by omega)]; exact Nat.mul_mod_left _ _

theorem alignUp_lt {n P : Nat} (hP : 0 < P) : alignUp n P < n + P := by
  unfold alignUp; rw [if_neg (by omega)]
  have := Nat.div_mul_le_self (n + P - 1) P
  omega

theorem alignUp_add_aligned {a n P : Nat} (hP : 0 < P) (ha : a % P = 0) :
    alignUp (a + n) P = a + alignUp n P := by
  unfold alignUp; rw [if_neg (by omega), if_neg (by omega)]
  obtain ⟨q, rfl⟩ : ∃ q, a = P * q := ⟨a / P, (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero ha)).symm⟩
  rw [show P * q + n + P - 1 = (n + P - 1) + q * P by rw [Nat.mul_comm]; omega,
    Nat.add_mul_div_right _ _ hP, Nat.add_mul, Nat.mul_comm q P]
  omega

theorem alignUp_zero (P : Nat) : alignUp 0 P = 0 := by
  unfold alignUp; split
  · rfl
  · rename_i h; rw [Nat.zero_add, Nat.div_eq_of_lt (by omega)]; simp

theorem alignUp_of_mod {n P : Nat} (hP : 0 < P) (h : n % P = 0) : alignUp n P = n := by
  have := alignUp_add_aligned (a := n) (n := 0) hP h
  rw [Nat.add_zero, alignUp_zero, Nat.add_zero] at this; exact this

theorem add_le_of_mod {a b P : Nat} (ha : a % P = 0) (hb : b % P = 0) (h : a < b) :
    a + P ≤ b := by
  obtain ⟨q₁, rfl⟩ := Nat.dvd_of_mod_eq_zero ha
  obtain ⟨q₂, rfl⟩ := Nat.dvd_of_mod_eq_zero hb
  have : q₁ < q₂ := Nat.lt_of_mul_lt_mul_left h
  rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ this

/-- The only `d < P` with `a + d` a multiple of `P` is the distance to `alignUp a P`. -/
theorem alignUp_unique {a d P : Nat} (hP : 0 < P) (hd : d < P) (h : (a + d) % P = 0) :
    a + d = alignUp a P := by
  have h1 := alignUp_mod_self (n := a) hP
  have h2 := alignUp_lt (n := a) hP
  have h3 := le_alignUp a P
  rcases Nat.lt_trichotomy (a + d) (alignUp a P) with hlt | he | hgt
  · have := add_le_of_mod h h1 hlt; omega
  · exact he
  · have := add_le_of_mod h1 h hgt; omega

/-- An address whose rounding up to a divisor `P` of `M` leaves `[0, M)` by less than `P`:
`alignUp` leaves it too. -/
theorem le_alignUp_of_overflow {a P M : Nat} (hP : 0 < P) (hM : M % P = 0) (h : M ≤ a + (P - 1)) :
    M ≤ alignUp a P := by
  have h1 := alignUp_mod_self (n := a) hP
  have h3 := le_alignUp a P
  rcases Nat.lt_or_ge (alignUp a P) M with hlt | hge
  · have := add_le_of_mod h1 hM hlt; omega
  · exact hge

/-! ## The failure decision -/

/-- `mmap`/`mremap` fail exactly when `rawAlloc` would (`Mem.allocDenied`). -/
theorem mapDenied_iff (m : Mem) (n : Nat) : m.mapDenied n = true ↔ m.allocDenied n := by
  simp only [Mem.mapDenied, Mem.allocDenied, Bool.or_eq_true, decide_eq_true_eq, or_assoc]

/-- The finite-list policy and its oracle form (`AllocPolicy.asOracle`, M03) fail the same page
mappings: every `usize` request of a translated allocator gets the same decision. -/
theorem mapDenied_asOracle (m : Mem) (n : Nat) (hn : n < unboundedAllocBytes) :
    ({ m with allocPolicy := m.allocPolicy.asOracle } : Mem).mapDenied n = m.mapDenied n :=
  Bool.eq_iff_iff.mpr <| (mapDenied_iff _ n).trans <|
    (allocDenied_asOracle m n hn).trans (mapDenied_iff m n).symm

/-! ## mmap -/

theorem Os.mapPages_run (os : Os.Target) (hint : Option Ptr) (len : BitVec 64) (hlen : len.toNat ≠ 0)
    (m : Mem) :
    (Os.mapPages os hint len os.protReadWrite os.mapPrivateAnonymous Os.noFd 0).run m =
      if m.mapDenied len.toNat || !os.fits (m.mapAddr os.pageSize len.toNat) len.toNat then
        pure (.error "OutOfMemory", { m with allocs := m.allocs + 1 })
      else
        pure (.ok ⟨⟨some m.blocks.size, 0⟩, len⟩,
          ({ m with allocs := m.allocs + 1 } : Mem).afterMmap os.pageSize len.toNat) := by
  by_cases hd : (m.mapDenied len.toNat || !os.fits (m.mapAddr os.pageSize len.toNat) len.toNat)
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hd
    rcases hd with hd | hd <;> simp [Os.mapPages, hlen, hd, zig_unfold, set, StateT.set, MonadStateOf.set]
  · simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hd
    simp [Os.mapPages, hlen, hd, zig_unfold, set, StateT.set, MonadStateOf.set]

/-! ## munmap -/

/-- `munmap` of a range of a live mapping that `unmapCase` admits: record the removed bytes as a
write, then apply the case to the block. -/
theorem Os.munmap_run {m : Mem} (os : Os.Target) (s : Slice) {b : BlockId} {blk : Block}
    {lo : Nat} {u : Os.Unmap} (hb : s.ptr.block = some b) (hblk : m.blocks[b]? = some blk)
    (hl : blk.live) (hk : blk.kind = .mapped lo) (h0 : 0 ≤ s.ptr.off)
    (hal : (blk.addr + s.ptr.off.toNat) % os.pageSize = 0)
    (hu : Os.unmapCase os.pageSize lo blk.bytes.size s.ptr.off.toNat s.len.toNat = some u)
    (hst : m.SingleThread) :
    (Os.munmap os s).run m =
      pure ((), { (m.recordAt b s.ptr.off.toNat
        (Nat.min (s.ptr.off.toNat + alignUp s.len.toNat os.pageSize) blk.bytes.size -
          s.ptr.off.toNat) .write).retire b s.ptr.off.toNat
        (Nat.min (s.ptr.off.toNat + alignUp s.len.toNat os.pageSize) blk.bytes.size -
          s.ptr.off.toNat) with
        blocks := m.blocks.set! b (u.apply blk)
        dirtyFree := (m.recordAt b s.ptr.off.toNat
          (Nat.min (s.ptr.off.toNat + alignUp s.len.toNat os.pageSize) blk.bytes.size -
            s.ptr.off.toNat) .write).freedRange (blk.addr + s.ptr.off.toNat)
          (Nat.min (s.ptr.off.toNat + alignUp s.len.toNat os.pageSize) blk.bytes.size -
            s.ptr.off.toNat) }) := by
  have hrec := recordAccess_run (noRace_of_singleThread hst b s.ptr.off.toNat
    (Nat.min (s.ptr.off.toNat + alignUp s.len.toNat os.pageSize) blk.bytes.size - s.ptr.off.toNat)
    .write)
  simp only [StateT.run] at hrec
  simp [Os.munmap, Os.mappingAt, hb, hblk, hl, hk, h0, hal, hu, zig_unfold, hrec,
    ExceptT.bindCont, set, StateT.set, MonadStateOf.set, Mem.recordAt]

theorem unmapCase_whole {P lo S n : Nat} (hS : 0 < S) (hn : 0 < n)
    (heq : alignUp n P = alignUp S P) : Os.unmapCase P lo (lo + S) lo n = some .whole := by
  unfold Os.unmapCase; dsimp only
  rw [Nat.add_sub_cancel_left, if_neg (by omega), if_pos ⟨rfl, by rw [heq]⟩]

theorem unmapCase_prefix {P lo S n : Nat} (hS : 0 < S) (hn : 0 < n)
    (hlt : alignUp n P < alignUp S P) :
    Os.unmapCase P lo (lo + S) lo n = some (.prefix (lo + alignUp n P)) := by
  unfold Os.unmapCase; dsimp only
  rw [Nat.add_sub_cancel_left, if_neg (by omega), if_neg (by omega), if_pos rfl]

theorem unmapCase_tail {P lo S k n : Nat} (hk : 0 < k) (hkS : k < S) (hn : 0 < n)
    (heq : k + alignUp n P = alignUp S P) :
    Os.unmapCase P lo (lo + S) (lo + k) n = some (.tail (lo + k)) := by
  unfold Os.unmapCase; dsimp only
  rw [Nat.add_sub_cancel_left, if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos (by omega)]

/-! ## Unmapped bytes are illegal -/

/-- An access to a block that is dead, or below its first live offset, or past its bytes,
throws `.illegal`. -/
theorem access_illegal {m : Mem} {q : Ptr} {n a : Nat} {b : BlockId} {nb : Block}
    (hq : q.block = some b) (hb : m.blocks[b]? = some nb)
    (h : nb.live = false ∨ q.off.toNat < nb.kind.liveLo ∨ nb.bytes.size < q.off + n) :
    m.access q n a = throw .illegal := by
  unfold Mem.access
  simp only [hq, hb]
  rw [if_neg]
  rintro ⟨hl, h0, hn, -, hlo⟩
  have hle := nb.kind.liveLo_le_accessLo m.current
  rcases h with h | h | h
  · rw [hl] at h; cases h
  · omega
  · omega

theorem Os.mappingAt_dead {m : Mem} {p : Ptr} {b : BlockId} {blk : Block}
    (hb : p.block = some b) (hblk : m.blocks[b]? = some blk) (hl : blk.live = false) :
    (Os.mappingAt p).run m = throw .illegal := by
  cases hk : blk.kind <;>
    simp [Os.mappingAt, hb, hblk, hk, hl, zig_unfold, throw, throwThe, MonadExceptOf.throw,
      ExceptT.mk, StateT.lift, StateT.bind, ExceptT.bind, ExceptT.bindCont, get, getThe,
      MonadStateOf.get, StateT.get, pure, ExceptT.pure, StateT.run]

/-- `munmap` of a block that is not live (a double `munmap`) throws `.illegal`. -/
theorem Os.munmap_dead {m : Mem} (os : Os.Target) (s : Slice) {b : BlockId} {blk : Block}
    (hb : s.ptr.block = some b) (hblk : m.blocks[b]? = some blk) (hl : blk.live = false) :
    (Os.munmap os s).run m = throw .illegal := by
  have h := Os.mappingAt_dead (m := m) hb hblk hl
  simp only [StateT.run] at h
  simp only [Os.munmap, StateT.run, bind, StateT.bind, h]
  rfl

/-- `munmap` of a range that `unmapCase` admits as `u` returns, and the block is `u.apply blk`
afterwards. -/
theorem Os.munmap_apply {m : Mem} (os : Os.Target) (s : Slice) {b : BlockId} {blk : Block}
    {lo : Nat} {u : Os.Unmap} (hb : s.ptr.block = some b) (hblk : m.blocks[b]? = some blk)
    (hl : blk.live) (hk : blk.kind = .mapped lo) (h0 : 0 ≤ s.ptr.off)
    (hal : (blk.addr + s.ptr.off.toNat) % os.pageSize = 0)
    (hu : Os.unmapCase os.pageSize lo blk.bytes.size s.ptr.off.toNat s.len.toNat = some u)
    (hst : m.SingleThread) :
    ∃ m', (Os.munmap os s).run m = pure ((), m') ∧ m'.blocks[b]? = some (u.apply blk) := by
  refine ⟨_, Os.munmap_run os s hb hblk hl hk h0 hal hu hst, ?_⟩
  rw [Array.set!_eq_setIfInBounds]
  exact Array.getElem?_setIfInBounds_self_of_lt (Array.getElem?_eq_some_iff.mp hblk).1

/-- **No use after munmap, no double munmap.** After `munmap` of a whole mapping, every access to
its block and a second `munmap` of the same range throw `.illegal`. -/
theorem Os.munmap_whole_then_illegal {m : Mem} (os : Os.Target) (s : Slice) {b : BlockId}
    {blk : Block} {lo : Nat} (hb : s.ptr.block = some b) (hblk : m.blocks[b]? = some blk)
    (hl : blk.live) (hk : blk.kind = .mapped lo) (h0 : 0 ≤ s.ptr.off)
    (hal : (blk.addr + s.ptr.off.toNat) % os.pageSize = 0)
    (hu : Os.unmapCase os.pageSize lo blk.bytes.size s.ptr.off.toNat s.len.toNat = some .whole)
    (hst : m.SingleThread) :
    ∃ m', (Os.munmap os s).run m = pure ((), m') ∧ (Os.munmap os s).run m' = throw .illegal ∧
      ∀ q n a, q.block = some b → m'.access q n a = throw .illegal := by
  obtain ⟨m', hr, hb'⟩ := Os.munmap_apply os s hb hblk hl hk h0 hal hu hst
  exact ⟨m', hr, Os.munmap_dead os s hb hb' rfl, fun _ _ _ hq => access_illegal hq hb' (.inl rfl)⟩

/-- After `munmap` of a page prefix, every access below the new first live offset throws
`.illegal`. -/
theorem Os.munmap_prefix_access_illegal {m : Mem} (os : Os.Target) (s : Slice) {b : BlockId}
    {blk : Block} {lo newLo : Nat} (hb : s.ptr.block = some b) (hblk : m.blocks[b]? = some blk)
    (hl : blk.live) (hk : blk.kind = .mapped lo) (h0 : 0 ≤ s.ptr.off)
    (hal : (blk.addr + s.ptr.off.toNat) % os.pageSize = 0)
    (hu : Os.unmapCase os.pageSize lo blk.bytes.size s.ptr.off.toNat s.len.toNat =
      some (.prefix newLo))
    (hst : m.SingleThread) :
    ∃ m', (Os.munmap os s).run m = pure ((), m') ∧
      ∀ q n a, q.block = some b → q.off.toNat < newLo → m'.access q n a = throw .illegal := by
  obtain ⟨m', hr, hb'⟩ := Os.munmap_apply os s hb hblk hl hk h0 hal hu hst
  exact ⟨m', hr, fun _ _ _ hq ho => access_illegal hq hb' (.inr (.inl (by simpa [Os.Unmap.apply])))⟩

/-- After `munmap` of a page tail from offset `newHi`, every access that reaches `newHi` or beyond
throws `.illegal`. -/
theorem Os.munmap_tail_access_illegal {m : Mem} (os : Os.Target) (s : Slice) {b : BlockId}
    {blk : Block} {lo newHi : Nat} (hb : s.ptr.block = some b) (hblk : m.blocks[b]? = some blk)
    (hl : blk.live) (hk : blk.kind = .mapped lo) (h0 : 0 ≤ s.ptr.off)
    (hal : (blk.addr + s.ptr.off.toNat) % os.pageSize = 0)
    (hu : Os.unmapCase os.pageSize lo blk.bytes.size s.ptr.off.toNat s.len.toNat =
      some (.tail newHi))
    (hst : m.SingleThread) :
    ∃ m', (Os.munmap os s).run m = pure ((), m') ∧
      ∀ (q : Ptr) (n a : Nat), q.block = some b → (newHi : Int) < q.off + n →
        m'.access q n a = throw .illegal := by
  obtain ⟨m', hr, hb'⟩ := Os.munmap_apply os s hb hblk hl hk h0 hal hu hst
  refine ⟨m', hr, fun _ _ _ hq ho => access_illegal hq hb' (.inr (.inr ?_))⟩
  simp only [Os.Unmap.apply, Array.size_extract]; omega

/-! ## mremap -/

/-- The argument checks of `mremap` pass for the whole live mapping at `p`. -/
theorem Os.remapPages_eq {m : Mem} (os : Os.Target) {b : BlockId} {blk : Block} {lo : Nat}
    {oldLen newLen : BitVec 64} {flags : BitVec 32} (hhas : os.hasMremap = true)
    (hfl : flags = 0 ∨ flags = Os.mremapMayMove) (hblk : m.blocks[b]? = some blk) (hl : blk.live)
    (hK : blk.kind = .mapped lo) (hold0 : oldLen.toNat ≠ 0)
    (hold : alignUp oldLen.toNat os.pageSize = alignUp (blk.bytes.size - lo) os.pageSize) :
    (Os.remapPages os (some ⟨some b, lo⟩) oldLen newLen flags none).run m =
      (Os.mremapLive os ⟨some b, lo⟩ b blk lo newLen flags).run m := by
  rcases hfl with rfl | rfl <;>
  simp [Os.remapPages, Os.mappingAt, Os.mremapMayMove, hhas, hblk, hl, hK, hold0, hold, zig_unfold,
    ExceptT.bindCont]

theorem mremapFill_size (P cur n : Nat) : (mremapFill P cur n).size = n - cur := by
  simp [mremapFill]

theorem Os.mremapLive_zero {m : Mem} (os : Os.Target) (p : Ptr) (b : BlockId) (blk : Block)
    (lo : Nat) (newLen : BitVec 64) (flags : BitVec 32) (hn : newLen.toNat = 0) :
    (Os.mremapLive os p b blk lo newLen flags).run m = throw .unspecified := by
  simp [Os.mremapLive, hn, zig_unfold]

theorem Os.mremapLive_shrink {m : Mem} (os : Os.Target) (p : Ptr) (b : BlockId) (blk : Block)
    (lo : Nat) (newLen : BitVec 64) (flags : BitVec 32) (hn0 : newLen.toNat ≠ 0)
    (hn : newLen.toNat ≤ blk.bytes.size - lo) (hst : m.SingleThread) :
    (Os.mremapLive os p b blk lo newLen flags).run m =
      pure (.ok ⟨p, newLen⟩, (m.recordAt b (lo + alignUp newLen.toNat os.pageSize)
        (blk.bytes.size - (lo + alignUp newLen.toNat os.pageSize)) .write).mremapShrunk b blk lo
          (alignUp newLen.toNat os.pageSize)) := by
  have hrec := recordAccess_run (noRace_of_singleThread hst b
    (lo + alignUp newLen.toNat os.pageSize)
    (blk.bytes.size - (lo + alignUp newLen.toNat os.pageSize)) .write)
  simp only [StateT.run] at hrec
  simp [Os.mremapLive, hn0, hn, zig_unfold, hrec, ExceptT.bindCont, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet, Mem.recordAt]

/-- A growth, when the move's write of the old bytes races with nothing (`NoRace`): it fails,
moves or grows in place. -/
theorem Os.mremapLive_grow_of {m : Mem} (os : Os.Target) (p : Ptr) (b : BlockId) (blk : Block)
    (lo : Nat) (newLen : BitVec 64) (flags : BitVec 32)
    (hn : blk.bytes.size - lo < newLen.toNat)
    (hnr : NoRace m b lo (blk.bytes.size - lo) .write) :
    let n := alignUp newLen.toNat os.pageSize
    let m₁ : Mem := { m with allocs := m.allocs + 1 }
    (Os.mremapLive os p b blk lo newLen flags).run m =
      if m.mapDenied newLen.toNat then pure (.error "OutOfMemory", m₁)
      else if flags = Os.mremapMayMove ∧
          (m.allocPolicy.os.mremapMoves m.allocs newLen.toNat = true ∨ m.mappingRoom os.addrLimit b blk lo n = false) then
        if os.fits (m.mapAddr os.pageSize n) n = false then pure (.error "OutOfMemory", m₁)
        else pure (.ok ⟨⟨some m.blocks.size, 0⟩, newLen⟩,
          (m₁.recordAt b lo (blk.bytes.size - lo) .write).mremapMoved os.pageSize b blk lo n)
      else if m.mappingRoom os.addrLimit b blk lo n = false then pure (.error "OutOfMemory", m₁)
      else pure (.ok ⟨p, newLen⟩, m₁.mremapGrown os.pageSize b blk lo n) := by
  intro n m₁
  have hn0 : newLen.toNat ≠ 0 := by omega
  have hn' : ¬ newLen.toNat ≤ blk.bytes.size - lo := by omega
  have hnr : NoRace m₁ b lo (blk.bytes.size - lo) .write := hnr
  unfold NoRace at hnr
  by_cases hd : m.mapDenied newLen.toNat
  · simp [Os.mremapLive, hn0, hn', hd, zig_unfold, n, m₁, set, StateT.set, MonadStateOf.set]
  by_cases hmv : flags = Os.mremapMayMove ∧
      (m.allocPolicy.os.mremapMoves m.allocs newLen.toNat = true ∨ m.mappingRoom os.addrLimit b blk lo n = false)
  · simp only [hd, hmv, if_true, if_false, Bool.false_eq_true]
    by_cases hf : os.fits (m.mapAddr os.pageSize n) n = false
    · simp [Os.mremapLive, hn0, hn', hd, hmv, hf, zig_unfold, n, m₁, set, StateT.set,
        MonadStateOf.set, ExceptT.bindCont]
    simp only [m₁] at hnr
    simp [hf, hnr, Os.mremapLive, hn0, hn', hd, hmv, zig_unfold, n, set, StateT.set, MonadStateOf.set,
      recordAccess, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind, pure, StateT.run,
      ExceptT.pure, ExceptT.mk, ExceptT.bind, ExceptT.bindCont, Option.bind_some,
      Mem.recordAt, liftM, monadLift, MonadLift.monadLift, StateT.lift]
    rfl
  · simp only [hd, hmv, if_false, Bool.false_eq_true]
    by_cases ht : m.mappingRoom os.addrLimit b blk lo n = false
    · have hf : ¬ flags = Os.mremapMayMove := fun h => hmv ⟨h, .inr ht⟩
      simp [Os.mremapLive, hn0, hn', hd, hf, ht, zig_unfold, n, m₁, set, StateT.set,
        MonadStateOf.set, ExceptT.bindCont]
    · have hf : ¬ (flags = Os.mremapMayMove ∧ m.allocPolicy.os.mremapMoves m.allocs newLen.toNat = true) :=
        fun h => hmv ⟨h.1, .inl h.2⟩
      simp [Os.mremapLive, hn0, hn', hd, hf, ht, zig_unfold, n, m₁, set, StateT.set,
        MonadStateOf.set, ExceptT.bindCont, modify, modifyGet, MonadStateOf.modifyGet,
        StateT.modifyGet]

theorem Os.mremapLive_grow {m : Mem} (os : Os.Target) (p : Ptr) (b : BlockId) (blk : Block)
    (lo : Nat) (newLen : BitVec 64) (flags : BitVec 32)
    (hn : blk.bytes.size - lo < newLen.toNat) (hst : m.SingleThread) :
    let n := alignUp newLen.toNat os.pageSize
    let m₁ : Mem := { m with allocs := m.allocs + 1 }
    (Os.mremapLive os p b blk lo newLen flags).run m =
      if m.mapDenied newLen.toNat then pure (.error "OutOfMemory", m₁)
      else if flags = Os.mremapMayMove ∧
          (m.allocPolicy.os.mremapMoves m.allocs newLen.toNat = true ∨ m.mappingRoom os.addrLimit b blk lo n = false) then
        if os.fits (m.mapAddr os.pageSize n) n = false then pure (.error "OutOfMemory", m₁)
        else pure (.ok ⟨⟨some m.blocks.size, 0⟩, newLen⟩,
          (m₁.recordAt b lo (blk.bytes.size - lo) .write).mremapMoved os.pageSize b blk lo n)
      else if m.mappingRoom os.addrLimit b blk lo n = false then pure (.error "OutOfMemory", m₁)
      else pure (.ok ⟨p, newLen⟩, m₁.mremapGrown os.pageSize b blk lo n) :=
  Os.mremapLive_grow_of os p b blk lo newLen flags hn (noRace_of_singleThread hst _ _ _ _)

/-- A growth without `MAYMOVE` reads no recorded access, in every memory: it fails, or it grows in
place. -/
theorem Os.mremapLive_grow0 {m : Mem} (os : Os.Target) (p : Ptr) (b : BlockId) (blk : Block)
    (lo : Nat) (newLen : BitVec 64) (hn : blk.bytes.size - lo < newLen.toNat) :
    let n := alignUp newLen.toNat os.pageSize
    let m₁ : Mem := { m with allocs := m.allocs + 1 }
    (Os.mremapLive os p b blk lo newLen 0).run m =
      if m.mapDenied newLen.toNat then pure (.error "OutOfMemory", m₁)
      else if m.mappingRoom os.addrLimit b blk lo n = false then
        pure (.error "OutOfMemory", m₁)
      else pure (.ok ⟨p, newLen⟩, m₁.mremapGrown os.pageSize b blk lo n) := by
  intro n m₁
  have hn0 : newLen.toNat ≠ 0 := by omega
  have hn' : ¬ newLen.toNat ≤ blk.bytes.size - lo := by omega
  have hf : ¬ (0 : BitVec 32) = Os.mremapMayMove := by decide
  by_cases hd : m.mapDenied newLen.toNat
  · simp [Os.mremapLive, hn0, hn', hd, zig_unfold, n, m₁, set, StateT.set, MonadStateOf.set]
  by_cases ht : m.mappingRoom os.addrLimit b blk lo n = false
  · simp [Os.mremapLive, hn0, hn', hd, hf, ht, zig_unfold, n, m₁, set, StateT.set,
      MonadStateOf.set, ExceptT.bindCont, Os.mremapMayMove]
  · simp [Os.mremapLive, hn0, hn', hd, hf, ht, zig_unfold, n, m₁, set, StateT.set,
      MonadStateOf.set, ExceptT.bindCont, modify, modifyGet, MonadStateOf.modifyGet,
      StateT.modifyGet, Os.mremapMayMove]

end Zig
