import ZigLean.Sep.Thread.ThreadRest
import ZigLean.Sep.Mem.Ops
import ZigLean.Conc.Base.Lock

/-!
# Facts of a concurrent proof that do not depend on its protocol

Lemmas that every concurrent client proof needs, once, generic in the spawn shape, the block, its
size and the encoding width (CLAUDE.md "Build generic, prove individual items"). A client's own
invariant supplies the premises (who spawned which thread, which block holds which object).

- **Threads**: every handle is consumed, by the records' indices (`allConsumed_of_recs`, `main`'s end
  in strict mode); a clock below `main`'s, while `main` is the only thread, is below every thread's
  (`allLe_of_one`).
- **Blocks**: `Mem.BlkOk m b S a K` (block `b` live with `S` bytes of kind `K` at an address that is
  a multiple of `a`); its cells are live (`BlkOk.heap`), and a memory with the same cell at one of
  its bytes has the same block (`BlkOk.keep`). In the full-state logic a thread that holds the
  block's full extent (`bext`) in its part pins the block in every memory that holds the parts
  (`FOwned.blkOf`; with the block's bytes also their address and contents, `FOwned.bytesOf`), so
  the block's facts need not be kept by every step of the protocol. A byte of the protocol's rest
  gives its block's address (`FOwned.rest_addr`).
- **Encodings**: a lawful encoding decodes from the front of its own bytes
  (`LawfulEnc.decode_extract`); its size is `LawfulEnc.size_encode` (`size_encode_u32` at 32 bits).
-/

namespace Zig
section

open FAssn Conc Proto

/-! ## Threads -/

/-- **`main`'s end**: every handle is consumed when every other thread's record is joined (or
detached); `main`'s own always is. -/
theorem allConsumed_of_recs {m : Mem}
    (h : ∀ i, i < m.threads.size → ∃ r : ThreadRec, m.threads[i]? = some r ∧ r.joined = true) :
    allConsumed m := fun r hr => by
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hr
  obtain ⟨r, hr, hj⟩ := h i hi
  rw [Array.getElem?_eq_getElem hi] at hr; rw [Option.some.inj hr]; exact hj

/-- **After the last join**: every handle is consumed when every other record was joined before. -/
theorem allConsumed_join {m m' : Mem} {t u : ThreadId}
    (hj : ((Thread.join u).run { m with current := t }).run = some (.ok ((), m')))
    (h : ∀ i : ThreadId, i < m.threads.size → i ≠ u → ∃ r, m.threads[i]? = some r ∧ r.joined = true) :
    allConsumed m' := by
  obtain ⟨rec, hr, -, hm'⟩ := join_eq hj
  have hth : m'.threads = m.threads.set! u { rec with joined := true } := by rw [hm']
  refine allConsumed_of_recs fun i hi => ?_
  rw [hth, Array.set!_eq_setIfInBounds] at hi ⊢
  rw [Array.size_setIfInBounds] at hi
  by_cases e : i = u
  · subst e; exact ⟨_, Array.getElem?_setIfInBounds_self_of_lt hi, rfl⟩
  · rw [Array.getElem?_setIfInBounds_ne (Ne.symm e)]; exact h i hi e

/-- **The take of a group** at its await or cancel, by the thread that spawned its tasks `tids`. -/
theorem groupTake_run {m : Mem} {g : Ptr} {tids : Array ThreadId}
    (ht : (m.groups.filter (·.1 == g)).map (·.2) = tids)
    (hs : ∀ u ∈ tids, ∃ r, m.threads[u]? = some r ∧ r.spawner = m.current) :
    ((Thread.groupTake g).run m).run = some (.ok (tids,
      { m with scOff := m.scOffIf true, groups := m.groups.filter (·.1 != g) })) := by
  have h : tids.all (fun u => m.threads[u]?.any (·.spawner == m.current)) = true := by
    refine Array.all_eq_true_iff_forall_mem.mpr fun u hu => ?_
    obtain ⟨r, hr, e⟩ := hs u hu
    simp [hr, e]
  unfold Thread.groupTake
  simp only [StateT.run_bind, StateT.run_get, pure_bind, ht, h, ↓reduceIte]
  rfl

/-- **A move of a program place that may be the join call of `u`**: the memory stays, and with it who
waits for `u` (`w`), or the current thread consumes the handle (`Thread.claim`) and waits. An invariant
that keeps `u`'s record as a function of the joiner's program place moves the place and the record in
one step. -/
def JoinCall (u : ThreadId) (w w' : Option ThreadId) (m m' : Mem) : Prop :=
  (m' = m ∧ w' = w) ∨ (w' = some m.current ∧ ∃ rec, m.threads[u]? = some rec ∧ m' = m.claimed u rec)

namespace JoinCall

variable {m m' : Mem} {u : ThreadId} {w w' : Option ThreadId}

theorem same (h : w' = w) : JoinCall u w w' m m := .inl ⟨rfl, h⟩

theorem call {rec : ThreadRec} (hr : m.threads[u]? = some rec) (hw : w' = some m.current) :
    JoinCall u w w' m (m.claimed u rec) := .inr ⟨hw, rec, hr, rfl⟩

theorem size (h : JoinCall u w w' m m') : m'.threads.size = m.threads.size := by
  rcases h with ⟨rfl, -⟩ | ⟨-, _, -, rfl⟩
  · rfl
  · exact claimed_size

theorem ne (h : JoinCall u w w' m m') {v : ThreadId} (hv : v ≠ u) :
    m'.threads[v]? = m.threads[v]? := by
  rcases h with ⟨rfl, -⟩ | ⟨-, _, -, rfl⟩
  · rfl
  · exact claimed_ne hv

/-- `u`'s record after the move. -/
theorem row (h : JoinCall u w w' m m') {s : ThreadId} {b : Bool}
    (hr : m.threads[u]? = some { spawner := s, joined := b, joiner := w }) :
    m'.threads[u]? = some { spawner := s, joined := b, joiner := w' } := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, _, hr', rfl⟩
  · exact hr
  · rw [claimed_rec hr']; rw [hr] at hr'; cases hr'; rfl

/-- What a join call keeps (`X.claim`), the move keeps. -/
theorem keep (h : JoinCall u w w' m m') {P : Mem → Prop} (hm : P m)
    (hc : ∀ rec, m.threads[u]? = some rec → P (m.claimed u rec)) : P m' := by
  rcases h with ⟨rfl, -⟩ | ⟨-, rec, hr, rfl⟩
  · exact hm
  · exact hc rec hr

end JoinCall

/-- **`main` may wait for a thread whose handle it consumed**: nobody joins `main`, so no circle of
joins passes it. -/
theorem joinValid_main {m : Mem} {u : ThreadId} {r : ThreadRec} (h0 : m.threads[0]? = some r)
    (hr : r.joined = true) {s : ThreadId}
    (hu : m.threads[u]? = some { spawner := s, joined := false, joiner := some 0 }) :
    Thread.joinValid m 0 u = true :=
  joinValid_of hu rfl rfl rfl
    (joinCycle_of_free fun r' h => .inl (by rw [h0] at h; cases h; exact hr))

/-- `main` spawned every thread, by the records' indices. -/
theorem spawners_of_getElem {m : Mem}
    (h : ∀ i (hi : i < m.threads.size), (m.threads[i]'hi).spawner = 0) :
    ∀ r ∈ m.threads, r.spawner = 0 := fun r hr => by
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hr
  exact h i hi

/-- `main` spawned every thread, by the records: each thread's record (`main`'s included) names
`main` as its spawner. A client's thread shape gives the record of each index. -/
theorem spawners_of_recs {m : Mem}
    (h : ∀ i, i < m.threads.size → ∃ r : ThreadRec, m.threads[i]? = some r ∧ r.spawner = 0) :
    ∀ r ∈ m.threads, r.spawner = 0 :=
  spawners_of_getElem fun i hi => by
    obtain ⟨r, hr, hs⟩ := h i hi
    rw [Array.getElem?_eq_getElem hi] at hr; rw [Option.some.inj hr]; exact hs

/-- `main` spawned every thread, when the threads are `main` alone or `main` and one child of
`main` (a client with one spawn; `spawners_of_recs`). -/
theorem spawners_of_two {m : Mem} {r₀ : ThreadRec} (h0 : m.threads[0]? = some r₀)
    (hr₀ : r₀.spawner = 0)
    (h : m.threads.size = 1 ∨
      m.threads.size = 2 ∧ ∃ r₁ : ThreadRec, m.threads[1]? = some r₁ ∧ r₁.spawner = 0) :
    ∀ r ∈ m.threads, r.spawner = 0 :=
  spawners_of_recs fun i hi => by
    rcases (by rcases h with h | ⟨h, -⟩ <;> omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact ⟨r₀, h0, hr₀⟩
    · rcases h with h | ⟨-, h1⟩
      · omega
      · exact h1

/-- While `main` is the only thread, a clock below `main`'s is below every thread's. -/
theorem allLe_of_one {m : Mem} {c : VClock} (h1 : m.threads.size = 1)
    (h : VClock.le c (m.clocks[0]!) = true) : AllLe m c := fun u hu => by
  rw [h1] at hu
  obtain rfl : u = 0 := by omega
  exact h

end

/-! ## Blocks -/

/-- Block `b` is live with `S` bytes of kind `K`, at an address that is a multiple of `a`. -/
def Mem.BlkOk (m : Mem) (b : BlockId) (S a : Nat) (K : BlockKind) : Prop :=
  ∃ blk, m.blocks[b]? = some blk ∧ blk.live = true ∧ blk.bytes.size = S ∧ blk.addr % a = 0 ∧
    blk.kind = K

namespace Mem.BlkOk

variable {m m' : Mem} {b : BlockId} {S a : Nat} {K : BlockKind}

/-- The cell of byte `x` of the block. -/
theorem cell (hb : m.BlkOk b S a K) {x : Nat} (hx : x < S) (hlo : K.mappedLo ≤ x) :
    ∃ blk, m.blocks[b]? = some blk ∧ ∃ h : x < blk.bytes.size,
      m.heap (b, x) = some ⟨blk.bytes[x]'h, blk.addr, blk.bytes.size, blk.kind⟩ := by
  obtain ⟨blk, hblk, hl, hs, -, hk⟩ := hb
  refine ⟨blk, hblk, by omega, ?_⟩
  simp only [Mem.heap, hblk]
  rw [dite_eq_left_of_eq_true (eq_true ⟨hl, by omega, by rw [hk]; exact hlo⟩)]

/-- Byte `x` of the block is live. -/
theorem heap (hb : m.BlkOk b S a K) {x : Nat} (hx : x < S) (hlo : K.mappedLo ≤ x) :
    m.heap (b, x) ≠ none := by
  obtain ⟨blk, _, hx', h⟩ := hb.cell hx hlo
  rw [h]; simp

/-- **The same cell at one byte: the same block.** A cell has the block's address, size and kind. -/
theorem keep (hb : m.BlkOk b S a K) {x : Nat} (hx : x < S) (hlo : K.mappedLo ≤ x)
    (h : m'.heap (b, x) = m.heap (b, x)) : m'.BlkOk b S a K := by
  obtain ⟨blk, hblk, hl, hs, ha, hk⟩ := hb
  have hc : m.heap (b, x) = some ⟨blk.bytes[x]'(by omega), blk.addr, blk.bytes.size, blk.kind⟩ := by
    simp only [Mem.heap, hblk]
    rw [dite_eq_left_of_eq_true (eq_true ⟨hl, by omega, by rw [hk]; exact hlo⟩)]
  rw [hc] at h
  obtain ⟨blk', hblk', hl', hx', he⟩ := Mem.heap_some h
  simp only [Cell.mk.injEq] at he
  obtain ⟨-, hA, hS, hK⟩ := he
  exact ⟨blk', hblk', by simpa using hl', by rw [← hS, hs], by rw [← hA, ha], by rw [← hK, hk]⟩

end Mem.BlkOk

section

open FAssn

/-- **A part that holds a block's full extent pins the block**: in every memory that holds the
parts, the block is live with the extent's size and kind (`Holds.bauth`). -/
theorem FOwned.blkOf {own : ThreadId → Res} {rO : Res} {m : Mem} {t : ThreadId}
    (ho : FOwned own rO m) (ht : t < m.threads.size) {b : BlockId} {S : Nat} {K : BlockKind}
    {R : FAssn} (h : (bext b S K ⋆ R) (own t)) :
    ∃ blk, m.blocks[b]? = some blk ∧ blk.live = true ∧ blk.bytes.size = S ∧ blk.kind = K := by
  obtain ⟨rR, -, -, hh⟩ := ho.part ht
  obtain ⟨blk, hb, hl, hs, hk, -⟩ := hh.bauth (b := b) (S := S) (K := K) (q := Frac.one) h
  exact ⟨blk, hb, hl, hs, hk⟩

/-- **A part with a block's bytes and its full extent gives the block**: live, at the bytes'
address, with the extent's size and kind, and the bytes in it (`Holds.bytesAt_block`,
`FOwned.blkOf`). -/
theorem FOwned.bytesOf {own : ThreadId → Res} {rO : Res} {m : Mem} {t : ThreadId}
    (ho : FOwned own rO m) (ht : t < m.threads.size) {p : Ptr} {A S : Nat} {K : BlockKind}
    {bs : Array Byte} {b : BlockId} {R : FAssn} (hpb : p.block = some b) (hn : 0 < bs.size)
    (h : ((up (bytesAt p A S K bs) ⋆ bext b S K) ⋆ R) (own t)) :
    ∃ blk, m.blocks[b]? = some blk ∧ blk.live = true ∧ blk.addr = A ∧ blk.bytes.size = S ∧
      blk.kind = K ∧ blk.bytes.extract p.off.toNat (p.off.toNat + bs.size) = bs := by
  obtain ⟨blk, hb, hl, hs, hk⟩ := ho.blkOf ht (sep_assoc (sep_mono_left (fun _ => sep_comm) h))
  obtain ⟨rR, -, -, hh⟩ := ho.part ht
  obtain ⟨r₁, r₂, hd, e, h1, -⟩ := sep_assoc h
  rw [e] at hh
  obtain ⟨b', blk', hpb', hb', -, -, -, -, hA, -, hx⟩ := (Holds.split hd hh).bytesAt_block h1 hn
  rw [hpb] at hpb'; cases hpb'
  rw [hb] at hb'; cases hb'
  exact ⟨blk, hb, hl, hA, hs, hk, hx⟩

/-- `FOwned.bytesOf` as the current bytes of the memory (`curBytes`, the bytes that a load or
a futex wait at `p` reads). -/
theorem FOwned.curBytesOf {own : ThreadId → Res} {rO : Res} {m : Mem} {t : ThreadId}
    (ho : FOwned own rO m) (ht : t < m.threads.size) {p : Ptr} {A S : Nat} {K : BlockKind}
    {bs : Array Byte} {b : BlockId} {R : FAssn} (hpb : p.block = some b) (hn : 0 < bs.size)
    (h : ((up (bytesAt p A S K bs) ⋆ bext b S K) ⋆ R) (own t)) :
    Zig.Conc.Proto.curBytes m b p.off.toNat bs.size = bs := by
  obtain ⟨blk, hb, -, -, -, -, hx⟩ := ho.bytesOf ht hpb hn h
  unfold Zig.Conc.Proto.curBytes; rw [hb]; exact hx

/-- The bytes of `up (bytesAt p … bs)` are exactly `bs.size` bytes from `p`. -/
theorem up_bytesAt_some {p : Ptr} {A S : Nat} {K : BlockKind} {bs : Array Byte} {b : BlockId}
    {r : Res} (h : up (bytesAt p A S K bs) r) (hpb : p.block = some b) (l : Loc) :
    r.heap l ≠ none ↔ l.1 = b ∧ p.off.toNat ≤ l.2 ∧ l.2 < p.off.toNat + bs.size := by
  obtain ⟨⟨b', hb', -, hl⟩, -, -⟩ := h
  rw [hpb] at hb'; cases hb'
  have e : r.heap l ≠ none ↔ r.heap.erase l ≠ none := by simp [FHeap.erase]
  rw [e, hl l]; split <;> simp_all

/-- A byte of the protocol's rest is a live byte of its block, at the block's address. -/
theorem FOwned.rest_addr {own : ThreadId → Res} {rO : Res} {m : Mem} (ho : FOwned own rO m)
    {b : BlockId} {x : Nat} {fc : FCell} (hl : rO.heap (b, x) = some fc) :
    ∃ blk, m.blocks[b]? = some blk ∧ blk.live = true ∧ x < blk.bytes.size ∧
      blk.addr = fc.cell.addr := by
  have hc := ho.rest_cell hl
  cases e : m.heap (b, x) with
  | none => rw [e] at hc; cases hc
  | some c =>
    rw [e] at hc
    obtain ⟨blk, hblk, hlv, hx, rfl⟩ := Mem.heap_some e
    have := congrArg Cell.addr (Option.some.inj hc)
    simp only [Cell.norm] at this
    exact ⟨blk, hblk, hlv, hx, this⟩

/-! ## Encodings -/

/-- A lawful encoding decodes from the front of its own bytes. -/
theorem _root_.Zig.LawfulEnc.decode_extract {T : Type} [Enc T] [LawfulEnc T] (v : T) :
    Enc.decode ((Enc.encode v).extract 0 (0 + Enc.size T)) = (pure v : Result T) := by
  rw [Nat.zero_add, ← LawfulEnc.size_encode v, Array.extract_size]
  exact LawfulEnc.decode_encode v

/-- A `u32` is 4 bytes. -/
theorem _root_.Zig.LawfulEnc.size_encode_u32 (v : BitVec 32) : (Enc.encode v).size = 4 :=
  LawfulEnc.size_encode v

/-- The start memory of a program with no globals: no block, so its shapes and layout are well
formed and its heap is empty. -/
theorem Mem.ofGlobals_nil (σ : Placement) :
    ShapesWF (shapes (Mem.ofGlobals σ [])) ∧ (Mem.ofGlobals σ []).LiveLayout ∧
      (Mem.ofGlobals σ []).fheap = FHeap.empty := by
  have hbl : ∀ b : BlockId, (Mem.ofGlobals σ []).blocks[b]? = none := fun b => by
    show (#[] : Array Block)[b]? = none; simp
  refine ⟨⟨fun _ h => (by cases h), List.Pairwise.nil⟩,
    ⟨fun b _ _ _ _ hb => (by rw [hbl b] at hb; cases hb), fun b _ hb => by rw [hbl b] at hb; cases hb⟩,
    ?_⟩
  funext ⟨b, o⟩; simp [Mem.fheap, Mem.heap, FHeap.empty, hbl]

/-- The start memory of a program with no globals holds the parts: no thread owns anything, the
rest is empty. -/
theorem FOwned.start0 (σ : Placement) :
    FOwned (fun _ => rnil) rnil { Mem.ofGlobals σ [] with current := 0 } := by
  obtain ⟨hw, hl, hf⟩ := Mem.ofGlobals_nil σ
  have := (FOwned.start (m := Mem.ofGlobals σ []) rfl rfl hw hl
    (Mem.MsgCov.of_atomics rfl)).current 0
  rwa [hf] at this

/-- **The start in the plain mode** of a program with no globals (`FOwned.start_plain`): as
`FOwned.start0`, and `main` holds the plain mode (`plainOwn`). -/
theorem FOwned.start0_plain (σ : Placement) :
    FOwned plainOwn rnil { Mem.ofGlobals σ [] with current := 0 } := by
  obtain ⟨hw, hl, hf⟩ := Mem.ofGlobals_nil σ
  have := (FOwned.start_plain (m := Mem.ofGlobals σ []) rfl rfl hw hl
    (Mem.MsgCov.of_atomics rfl) Nat.one_pos).current 0
  rwa [hf] at this

/-- **The start of `main`** of a program with no globals (`m` its start memory, `mem0 σ`), as the
facts a `WP` walk of `main` needs: the parts (`FOwned.start0_plain`, with `plainOwn` as the
update the walk's later parts are, `upd (fun _ => rnil) 0 r`), the plain mode, one thread, no
atomic location, no waiter, no block. -/
theorem FOwned.start0_facts {σ : Placement} {m : Mem} (hm : m = Mem.ofGlobals σ []) :
    FOwned (Conc.upd (fun _ => rnil) 0 ⟨FHeap.empty, Know.none, Ghost.plain⟩) rnil
      { m with current := 0 } ∧
    plain (Conc.upd (fun _ => rnil) 0 ⟨FHeap.empty, Know.none, Ghost.plain⟩ 0) ∧
    m.threads = #[{ spawner := 0, joined := true }] ∧ m.atomics = #[] ∧ m.waiters = #[] ∧
    m.blocks.size = 0 := by
  subst hm
  exact ⟨FOwned.start0_plain σ, by rw [Conc.upd_self]; exact plain_intro, rfl, rfl, rfl, rfl⟩

/-- A cell of `r` that is a cell of the rest `rO` (`FOwned`) up to `Cell.norm` is the memory's,
up to `Cell.norm`. -/
theorem FOwned.rest_cell_norm {own : ThreadId → Res} {rO r : Res} {m : Mem}
    (ho : FOwned own rO m)
    (hsub : ∀ l fc, r.heap l = some fc → ∃ fc', rO.heap l = some fc' ∧ fc'.cell.norm = fc.cell.norm)
    {l : Loc} {fc : FCell} (hl : r.heap l = some fc) :
    (m.heap l).map Cell.norm = some fc.cell.norm := by
  obtain ⟨fc', h', hn⟩ := hsub l fc hl
  rw [ho.rest_cell h', hn]

/-- **Bytes of a thread rest are the memory's**: a part `r` of the rest `rO` (`FOwned`), up to
`Cell.norm`, with the bytes `bs` at `p` (`0 < bs.size`): `p`'s block holds `bs` there. -/
theorem FOwned.rest_bytes {own : ThreadId → Res} {rO r : Res} {m : Mem}
    (ho : FOwned own rO m) {p : Ptr}
    {A S : Nat} {K : BlockKind} {bs : Array Byte} {b : BlockId} (hp : up (bytesAt p A S K bs) r)
    (hpb : p.block = some b)
    (hsub : ∀ l fc, r.heap l = some fc → ∃ fc', rO.heap l = some fc' ∧ fc'.cell.norm = fc.cell.norm)
    (hpos : 0 < bs.size) :
    ∃ blk, m.blocks[b]? = some blk ∧ blk.bytes.extract p.off.toNat (p.off.toNat + bs.size) = bs := by
  have cell : ∀ j (hj : j < bs.size), ∃ blk, m.blocks[b]? = some blk ∧
      blk.bytes[p.off.toNat + j]? = some bs[j] := by
    intro j hj
    obtain ⟨fc, hfc, hc⟩ := up_bytesAt_cell hp hpb hj
    have hn := ho.rest_cell_norm hsub hfc
    cases e : m.heap (b, p.off.toNat + j) with
    | none => rw [e] at hn; cases hn
    | some c =>
      rw [e] at hn
      obtain ⟨blk, hb, -, hx, rfl⟩ := Mem.heap_some e
      have hbyte := congrArg Cell.byte (Option.some.inj hn)
      simp only [Cell.norm, hc] at hbyte
      exact ⟨blk, hb, by rw [Array.getElem?_eq_getElem hx, hbyte, getElem!_pos bs j hj]⟩
  obtain ⟨blk, hb, -⟩ := cell 0 hpos
  obtain ⟨blk', hb', hlast⟩ := cell (bs.size - 1) (by omega)
  rw [hb] at hb'; cases hb'
  have hlt := (Array.getElem?_eq_some_iff.mp hlast).1
  refine ⟨blk, hb, Array.ext (by simp only [Array.size_extract]; omega) fun j h1 h2 => ?_⟩
  obtain ⟨blk', hb', hx⟩ := cell j h2
  rw [hb] at hb'; cases hb'
  simp only [Array.getElem_extract]
  exact (Array.getElem?_eq_some_iff.mp hx).2

/-- **A plain load of bytes of a thread rest** `rO` (`FOwned`): the bytes `bs` at `p` of a part
`r` of the rest (up to `Cell.norm`) decode to `v`, at an aligned address. The load reads `v` and
records the read, the block exists, and `r` has every byte read. -/
theorem FOwned.loadRun {own : ThreadId → Res} {rO r : Res} {m : Mem}
    (ho : FOwned own rO m) {T : Type} [Enc T] {p : Ptr} {b : BlockId} {a A S : Nat}
    {K' : BlockKind} {bs : Array Byte} {v : T} (hpb : p.block = some b) (hn : 0 < Enc.size T)
    (hr : up (bytesAt p A S K' bs) r)
    (hsub : ∀ l fc, r.heap l = some fc → ∃ fc', rO.heap l = some fc' ∧ fc'.cell.norm = fc.cell.norm)
    (hbs : bs.size = Enc.size T) (hdec : Enc.decode bs = pure v) (ha : (A + p.off.toNat) % a = 0)
    (hK : K' ≠ .constGlobal) (hread : NoRace m b p.off.toNat (Enc.size T) .read) :
    (load T a p).run m = pure (v, m.recordAt b p.off.toNat (Enc.size T) .read) ∧
      b < m.blocks.size ∧
      ∀ x, p.off.toNat ≤ x → x < p.off.toNat + Enc.size T → r.heap (b, x) ≠ none := by
  have hpos : 0 < bs.size := by omega
  obtain ⟨blk, hblk, hx⟩ := ho.rest_bytes hr hpb hsub hpos
  obtain ⟨fc, hfc, hcell⟩ := up_bytesAt_cell hr hpb hpos
  have hm := ho.rest_cell_norm hsub hfc
  rw [Nat.add_zero] at hm
  obtain ⟨c, e⟩ : ∃ c, m.heap (b, p.off.toNat) = some c := by
    cases e : m.heap (b, p.off.toNat) with
    | none => rw [e] at hm; cases hm
    | some c => exact ⟨c, rfl⟩
  rw [e] at hm
  obtain ⟨blk'', hblk'', hlo⟩ := Mem.heap_some_lo e
  obtain ⟨blk', hblk', hl, _, hc'⟩ := Mem.heap_some e
  rw [hblk] at hblk' hblk''; cases hblk'; cases hblk''
  subst hc'
  have hn' := congrArg Cell.norm (Option.some.inj hm)
  rw [hcell] at hn'
  simp only [Cell.norm, Cell.mk.injEq] at hn'
  obtain ⟨_, hA, _, hk⟩ := hn'
  have h0 : 0 ≤ p.off := by obtain ⟨_, _, h0, _⟩ := hr.1; exact h0
  have hsz : p.off.toNat + bs.size ≤ blk.bytes.size := by
    have := congrArg Array.size hx
    simp only [Array.size_extract] at this; omega
  have hacc : m.access p (Enc.size T) a = pure (b, blk, p.off.toNat) :=
    access_of hpb hblk hl h0 (by omega) (by rw [hA]; exact ha) hlo
  have hkind : blk.kind ≠ .constGlobal := fun e' => by
    rw [e'] at hk; cases K' <;> simp_all [BlockKind.norm]
  have hd : Enc.decode (blk.bytes.extract p.off.toNat (p.off.toNat + Enc.size T)) = pure v := by
    rw [← hbs, hx]; exact hdec
  exact ⟨load_run hacc hd hkind hread, (Array.getElem?_eq_some_iff.mp hblk).1,
    fun x h1 h2 => (up_bytesAt_some hr hpb (b, x)).mpr ⟨rfl, h1, by omega⟩⟩

/-- **A live block's bytes as a part**: the memory's cells (`cellsAt`) of the `n` bytes at `p`
in its live block are `bytesAt` of the block's bytes there, at the block's address, size and
kind. -/
theorem up_bytesAt_cellsAt {m : Mem} {p : Ptr} {b : BlockId} {blk : Block} {n : Nat}
    (hpb : p.block = some b) (h0 : 0 ≤ p.off) (hb : m.blocks[b]? = some blk)
    (hl : blk.live = true) (hsz : p.off.toNat + n ≤ blk.bytes.size)
    (hlo : blk.kind.mappedLo ≤ p.off.toNat) :
    up (bytesAt p blk.addr blk.bytes.size blk.kind
        (blk.bytes.extract p.off.toNat (p.off.toNat + n)))
      (cellsAt (fun l => l.1 = b ∧ p.off.toNat ≤ l.2 ∧ l.2 < p.off.toNat + n) m) := by
  refine ⟨⟨b, hpb, h0, fun ⟨b', x⟩ => ?_⟩, rfl, rfl⟩
  simp only [FHeap.erase, cellsAt, Array.size_extract, Nat.min_eq_left hsz,
    Nat.add_sub_cancel_left]
  by_cases hin : b' = b ∧ p.off.toNat ≤ x ∧ x < p.off.toNat + n
  · obtain ⟨rfl, h1, h2⟩ := hin
    rw [if_pos ⟨rfl, h1, h2⟩, if_pos ⟨rfl, h1, h2⟩, Mem.heap_of hb,
      dif_pos ⟨hl, by omega, by omega⟩]
    simp only [Option.map_some, Option.some.injEq, Cell.mk.injEq, and_true]
    rw [getElem!_pos _ _ (by simp only [Array.size_extract]; omega), Array.getElem_extract]
    congr 1; omega
  · rw [if_neg hin, if_neg hin]; rfl

end
end Zig
