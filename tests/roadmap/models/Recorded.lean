import ZigLean.Env.Linux
import ZigLean.Mem.Thread
import tests.roadmap.models.Fill

/-! What `"footprint": "recorded"` (premise EXT-04) admits and what it refuses. `writev` and `readv`
have the evidence. A model that hides an access has none, so no proof makes the generated obligation
check. Refused:

* a byte read (`silent`) or changed (`poke`) without an entry, a freed block (`release`), a dependence on
  state that no entry names (`counter`, `readsSc`);
* an entry that no race check passed (`unchecked`), of an atomic kind (`atomicFill`, `atomicPeek`), or on
  bytes that the thread may not access (`peek`: a dead block, another thread's `errno` cell);
* a run without a value that depends on a byte without a race check (`spin`);
* a host that is asked or changed by a thread that stays on the SC order (`askOnSc`, `hostOnSc`). -/
namespace RecordedTest
open Zig Zig.Env Zig.Env.Linux Zig.External

private def table : Ptr := ⟨some 0, 0⟩
private def buf : Ptr := ⟨some 1, 0⟩

/-- One iovec, the two bytes `x`, `2` in a block of kind `K`. The host accepts the whole request when
its first byte is 1, else one byte. -/
private def mem (K : BlockKind) (x : UInt8) : Mem :=
  { blocks := #[⟨Enc.encode buf ++ Enc.encode (2 : BitVec 64), 8, .heap, true, 4096⟩,
      ⟨received [x, 2], 1, K, true, 8192⟩]
    host := { ops := { Ops.closedAll with
      isOpen := fun _ h => h == 7
      write := fun hist h bytes =>
        (.ok (if bytes.head? = some 1 then bytes.length else 1), .write h bytes :: hist)
      read := fun hist h n => (.ok [5], .read h n :: hist) } } }

/-! ## Admitted -/

example : Contract.Recorded writev := writevRecorded
example : Contract.Recorded readv := readvRecorded

/-- The result and the blocks of the added entries of a successful run. -/
private def obs (f : BitVec 32 × Ptr × BitVec 64 → MemM (BitVec 64)) (m : Mem) :
    Option (Nat × List BlockId) :=
  match f (7, table, 1) m with
  | some (.ok (r, m')) => some (r.toNat, m'.footprint.toList.map (·.block))
  | _ => none

/-- Why `Agree` names the `const` globals (MM-20): the two memories differ in a byte of one only,
both runs add the same two entries, all in the iovec table, and the results differ. -/
theorem writev_const : obs writev (mem .constGlobal 1) = some (2, [0, 0]) ∧
    obs writev (mem .constGlobal 9) = some (1, [0, 0]) := by decide +kernel

/-- In any other block the third entry names the bytes. -/
theorem writev_heap : obs writev (mem .heap 1) = some (2, [0, 0, 1]) := by decide +kernel

private def store (i : Int) : MemM Unit := storeBytes (buf.add i) 1 #[.int 9]
private def isIllegal (r : Option (Except Error (Unit × Mem))) : Bool :=
  match r with | some (.error .illegal) => true | _ => false
private def isOk (r : Option (Except Error (Unit × Mem))) : Bool :=
  match r with | some (.ok _) => true | _ => false

/-- A `const` global never changes, so its unrecorded reads race with nothing: a store is
`.illegal`. -/
theorem const_store : isIllegal (store 0 (mem .constGlobal 1)) = true := by decide +kernel

/-! ## Refused -/

/-- The value of a successful run. -/
private def val {α : Type} (r : Option (Except Error (α × Mem))) : Option α :=
  match r with | some (.ok (v, _)) => some v | _ => none

private theorem noEntries {m m' : Mem} {t : Trace} (h : Kept t m m')
    (e : m'.footprint = m.footprint) : t.log = [] := by
  have := h.footprint
  rw [e] at this
  have := congrArg Array.size this
  simp only [Array.size_append, List.size_toArray] at this
  exact List.length_eq_zero_iff.mp (by omega)

/-- Two memories that differ in the first byte of a heap block agree when no entry names it. -/
private theorem agree {t : Trace} (h : t.log = []) : Agree t (mem .heap 1) (mem .heap 9) where
  bytes := by simp [h]
  const := fun b blk hb hk => by
    match b with
    | 0 => cases hb; cases hk
    | 1 => cases hb; cases hk
    | b + 2 => cases hb
  env := fun _ => rfl
  forms := fun b => by
    match b with
    | 0 => rfl
    | 1 => simp [mem, blockForm, received_size]
    | b + 2 => rfl
  current := rfl
  threads := rfl
  clocks := rfl
  footprint := rfl

/-- (W1) Reads a byte and records nothing. -/
def silent (p : Ptr) : MemM (Option Byte) := fun m =>
  pure (byteAt m (p.block.getD 0) 0, m)

theorem silent_refused : ¬ Contract.Recorded silent := by
  intro h
  obtain ⟨t, -, k, s⟩ := (h buf).1 (mem .heap 1) _ _ rfl
  obtain ⟨n', r, -⟩ := s _ (agree (noEntries k rfl))
  have e : byteAt (mem .heap 9) 1 0 = byteAt (mem .heap 1) 1 0 := Option.some.inj (congrArg val r)
  exact absurd e (by decide +kernel)

/-- Changes a byte and records nothing. -/
def poke (p : Ptr) : MemM Unit := fun m =>
  match m.blocks[p.block.getD 0]? with
  | some blk => pure ((), m.write (p.block.getD 0) blk 0 #[.int 7])
  | none => pure ((), m)

theorem poke_refused : ¬ Contract.Recorded poke := by
  intro h
  obtain ⟨t, -, k, -⟩ := (h buf).1 (mem .heap 1) _ _ rfl
  obtain ⟨e, he, -⟩ := k.writes 1 0 (by decide +kernel)
  rw [noEntries k rfl] at he
  cases he

/-- Ends a block's life. No entry says so, so another thread's access would not race. -/
def release (p : Ptr) : MemM Unit := fun m =>
  match m.blocks[p.block.getD 0]? with
  | some blk => pure ((), { m with blocks := m.blocks.set! (p.block.getD 0) { blk with live := false } })
  | none => pure ((), m)

theorem release_refused : ¬ Contract.Recorded release := by
  intro h
  obtain ⟨t, -, k, -⟩ := (h buf).1 (mem .heap 1) _ _ rfl
  exact absurd (congrArg (Option.map (·.1.live)) (k.forms 1)) (by decide +kernel)

/-- Adds an entry with a clock that every thread knows already: a later access never races with it. -/
def unchecked (p : Ptr) : MemM Unit := fun m =>
  pure ((), { m with footprint := m.footprint.push ⟨m.current, #[], p.block.getD 0, 0, 1, .read⟩ })

/-- The entries of a successful run. -/
private def entries {α : Type} (r : Option (Except Error (α × Mem))) : List FootprintEntry :=
  match r with | some (.ok (_, m')) => m'.footprint.toList | _ => []

/-- Every entry of a recorded run from an empty log is checked. -/
private theorem checked {α : Type} {P : Trace → Prop} {x : MemM α} (h : RecordedRun P x) {m : Mem}
    (hm : m.footprint = #[]) {e : FootprintEntry} (he : e ∈ entries (x m)) : Checked m e := by
  unfold entries at he
  split at he
  · rename_i v m' hr
    obtain ⟨t, -, k, -⟩ := h.1 m v m' hr
    refine k.checked e ?_
    rw [k.footprint, hm] at he
    simpa using he
  · cases he

theorem unchecked_refused : ¬ Contract.Recorded unchecked := by
  intro h
  exact absurd (checked (h buf) (m := mem .heap 1) rfl (List.mem_singleton_self _)).own (by decide +kernel)

/-! ### The kind of an entry -/

/-- A plain `memset` of two bytes, modelled with an atomic entry. -/
def atomicFill (p : Ptr) : MemM Unit := claimRange p 2 .atomicWrite
/-- A plain read of two bytes, modelled with an atomic entry. -/
def atomicPeek (p : Ptr) : MemM Unit := claimRange p 2 .atomicRead

private theorem kind_refused {f : Ptr → MemM Unit} {k : AccessKind} (h : Contract.Recorded f)
    (hk : (entries (f buf (mem .heap 1))).map (·.kind) = [k]) : k.Plain := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp (hk ▸ List.mem_singleton_self k)
  exact (checked (h buf) rfl he).plain

theorem atomicFill_refused : ¬ Contract.Recorded atomicFill := fun h =>
  absurd (kind_refused (k := .atomicWrite) h (by decide +kernel)) (by simp [AccessKind.Plain])

theorem atomicPeek_refused : ¬ Contract.Recorded atomicPeek := fun h =>
  absurd (kind_refused (k := .atomicRead) h (by decide +kernel)) (by simp [AccessKind.Plain])

/-! ### An entry on bytes that the thread may not access -/

/-- Reads the first byte of block 0 with an entry that passed the race check, but without
`Mem.access`. -/
def peek (_ : Unit) : MemM (Option Byte) := fun m =>
  match raceCheck m ((m.clocks[m.current]!).bump m.current) 0 0 1 .read with
  | some e => some (.error e)
  | none => some (.ok (byteAt m 0 0, m.recordAt 0 0 1 .read))

/-- One block, of kind `K`. -/
private def one (K : BlockKind) (live : Bool) : Mem := { blocks := #[⟨#[.int 5], 1, K, live, 4096⟩] }

private theorem peek_refused_at {K : BlockKind} {live : Bool} (h : Contract.Recorded peek)
    (hr : entries (peek () (one K live)) = [⟨0, #[1], 0, 0, 1, .read⟩])
    (ha : (one K live).access ⟨some 0, 0⟩ 1 1 = throw .illegal) : False := by
  obtain ⟨blk, hx, -⟩ := (checked (h ()) (m := one K live) rfl (hr ▸ List.mem_singleton_self _)).access
  have hx : (one K live).access ⟨some 0, 0⟩ 1 1 = pure (0, blk, 0) := hx
  rw [ha] at hx
  cases hx

/-- A dead block. -/
theorem peek_dead_refused : ¬ Contract.Recorded peek := fun h =>
  peek_refused_at (K := .heap) (live := false) h (by with_unfolding_all rfl) rfl

/-- The `errno` cell of thread 1, read by thread 0. No entry on it ever races (`raceCheck`). -/
theorem peek_errno_refused : ¬ Contract.Recorded peek := fun h =>
  peek_refused_at (K := .errno 1) (live := true) h (by with_unfolding_all rfl) rfl

/-! ### A run without a value -/

/-- Waits for ever while the first byte of block 0 is 0, else panics. No entry says that it reads it. -/
def spin (_ : Unit) : MemM Unit := fun m =>
  if byteAt m 0 0 = some (.int 0) then none else some (.error .panic)

/-- Block 0 with the byte `x`, seen by thread 1 while a store of thread 2 to it is not ordered before. -/
private def racy (x : Byte) : Mem :=
  { blocks := #[⟨#[x], 1, .heap, true, 4096⟩]
    clocks := #[#[], #[], #[0, 0, 1]], current := 1
    footprint := #[⟨2, #[0, 0, 1], 0, 0, 1, .write⟩] }

/-- No checked entry of thread 1 names the byte. -/
private theorem racy_unchecked {x : Byte} {e : FootprintEntry} (c : Checked (racy x) e) :
    ¬ e.Has 0 0 := by
  rintro ⟨hb, h0, h1⟩
  have hc : VClock.concurrent #[0, 0, 1] e.clock = true := by
    have h2 : e.clock.get 2 = 0 := c.others 2 (show (2 : Nat) ≠ 1 by decide)
    have h3 : 0 < e.clock.get 1 := c.own
    unfold VClock.concurrent
    rw [VClock.le_eq_false (i := 2) (by rw [h2]; decide),
      VClock.le_eq_false (i := 1) (show VClock.get #[0, 0, 1] 1 < _ from h3)]
    rfl
  have hr : raceCheck (racy x) e.clock e.block e.off e.len e.kind = none := c.free
  unfold raceCheck raceAt at hr
  rw [hb, show (racy x).solo = false from rfl, show (racy x).isErrno 0 = false from rfl,
    ite_eq_right (by decide), Array.findSome?_eq_none_iff] at hr
  have hr := hr ⟨2, #[0, 0, 1], 0, 0, 1, .write⟩ (by simp [racy])
  have hl : 0 < e.len := by omega
  rcases c.plain with hk | hk <;> simp [hc, hl, hk, racePair, AccessKind.isWrite,
    AccessKind.isAtomic, Nat.lt_one_iff.mp (Nat.lt_succ_of_le h0)] at hr

theorem spin_refused : ¬ Contract.Recorded spin := by
  intro h
  obtain ⟨t, c, s⟩ := (h ()).2 (racy (.int 0)) (fun _ h => nomatch h) (fun h => nomatch h)
  have hn : Agree t (racy (.int 0)) (racy (.int 1)) :=
    { bytes := fun e he i hi => by
        have hne : ¬ (e.block = 0 ∧ i = 0) := by
          rintro ⟨hb, rfl⟩
          exact racy_unchecked (c e he) (hb ▸ hi)
        unfold byteAt
        match hb : e.block, i with
        | 0, 0 => exact absurd ⟨hb, rfl⟩ hne
        | 0, i + 1 => rfl
        | b + 1, i => rfl
      const := fun b blk hb hk => by
        match b with
        | 0 => cases hb; cases hk
        | b + 1 => cases hb
      env := fun _ => rfl
      forms := fun b => by
        match b with
        | 0 => rfl
        | b + 1 => rfl
      current := rfl, threads := rfl, clocks := rfl, footprint := rfl }
  have e : spin () (racy (.int 1)) = spin () (racy (.int 0)) := s _ hn
  cases e

/-- With the read recorded the same model has the evidence: from `racy` it ends with `.illegal`. -/
def spinRead (p : Ptr) : MemM Unit := do
  let bs ← loadBytes p 1 1
  if bs = #[.int 0] then (fun _ => none) else throw .panic

theorem spinRead_recorded : Contract.Recorded spinRead := fun p =>
  .bind (P := Trace.Settled) (Q := Trace.Settled) (.loadBytes p 1 1) fun _ =>
    .ite (.ofView false (fun _ => none) (fun _ => rfl) fun _ _ _ => rfl) (.throw _)

/-! ### The host and the SC order (ORD-07) -/

/-- Changes the host's log; the thread stays on the SC order. -/
def hostOnSc (_ : Unit) : MemM Unit := fun m =>
  pure ((), m.putEnv .host { m.host with log := .closed 0 :: m.host.log })

theorem hostOnSc_refused : ¬ Contract.Recorded hostOnSc := by
  intro h
  obtain ⟨t, p, k, -⟩ := (h ()).1 (mem .heap 1) _ _ rfl
  cases ha : t.asks with
  | false =>
    have := congrArg (·.log.length) (Mem.env_eq_iff.mp (k.env ha)).2.1
    cases this
  | true =>
    have := k.scOff
    rw [p ha] at this
    exact absurd (congrArg Array.size this) (by decide +kernel)

/-- The result depends on the host; the thread stays on the SC order. -/
def askOnSc (_ : Unit) : MemM Nat := fun m => pure (m.host.log.length, m)

theorem askOnSc_refused : ¬ Contract.Recorded askOnSc := by
  intro h
  obtain ⟨t, p, k, s⟩ := (h ()).1 (mem .heap 1) _ _ rfl
  cases ha : t.asks with
  | false =>
    obtain ⟨n', r, -⟩ := s ((mem .heap 1).putEnv .host { (mem .heap 1).host with log := [.closed 0] })
      ⟨by simp [noEntries k rfl], fun _ _ h _ => h, by simp [ha], fun _ => rfl, rfl, rfl, rfl, rfl⟩
    have e : 1 = 0 := Option.some.inj (congrArg val r)
    exact absurd e (by decide)
  | true =>
    have := k.scOff
    rw [p ha] at this
    exact absurd (congrArg Array.size this) (by decide +kernel)

/-- The result depends on whether the thread is on the SC order, which no other clause names. -/
def readsSc (_ : Unit) : MemM Bool := fun m => pure (m.onSc m.current, m)

theorem readsSc_refused : ¬ Contract.Recorded readsSc := by
  intro h
  obtain ⟨t, -, k, s⟩ := (h ()).1 (mem .heap 1) _ _ rfl
  obtain ⟨n', r, -⟩ := s ((mem .heap 1).leaveSc true)
    ⟨by simp [noEntries k rfl], fun _ _ h _ => h, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, rfl⟩
  have e : val (readsSc () ((mem .heap 1).leaveSc true)) = some false := by decide +kernel
  have e : some ((mem .heap 1).onSc (mem .heap 1).current) = some false := (congrArg val r).symm.trans e
  exact absurd (Option.some.inj e) (by decide +kernel)

/-! ### State that no entry names -/

/-- Depends on the number of allocations, which no entry names. -/
def counter (_ : Unit) : MemM Nat := fun m => pure (m.allocs, m)

theorem counter_refused : ¬ Contract.Recorded counter := by
  intro h
  obtain ⟨t, -, k, s⟩ := (h ()).1 (mem .heap 1) _ _ rfl
  obtain ⟨n', r, -⟩ := s { mem .heap 1 with allocs := 1 }
    ⟨by simp [noEntries k rfl], fun _ _ h _ => h, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, rfl⟩
  have e : 1 = 0 := Option.some.inj (congrArg val r)
  exact absurd e (by decide)

/-- (W2) A footprint on the iovec parameter does not cover the bytes that the iovecs name. -/
theorem writev_no_params : ¬ writevContract.Respects
    { reads := fun a => [Region.block a.2.1], writes := fun _ => [] } := by
  intro h
  have := h.1 (7, table, 1) (mem .heap 1) ⟨0, #[], 1, 0, 1, .read⟩ rfl
  simp [Footprint.Covers, Region.block, table] at this

/-- The proof of a parameter footprint is not one of a recorded footprint. -/
example : True := by
  fail_if_success
    have : FillExample.contract.Holds .total [.illegal] .tracked FillExample.fill ∧
        Contract.Recorded FillExample.fill := FillExample.evidence
  trivial

/-! ## Races with the recorded entries -/

/-- Two threads, neither synchronized with the other: `x` in thread 1, then `y` in thread 2. -/
private def par (x y : MemM Unit) : MemM Unit := do
  discard Thread.fork
  discard Thread.fork
  modify ({ · with current := 1 }); x
  modify ({ · with current := 2 }); y

-- Without evidence the silent model would hide this race, which a recorded read shows.
#guard isOk (par (store 0) (discard (silent buf)) (mem .heap 1))
#guard isIllegal (par (store 0) (discard (loadBytes buf 1 1)) (mem .heap 1))
#guard isIllegal (par (store 0) (recorded (discard (writev (7, table, 1)))) (mem .heap 1))
#guard isIllegal (par (recorded (discard (writev (7, table, 1)))) (store 1) (mem .heap 1))
-- (W3) The host sends one byte. The rest of the range is recorded too.
#guard isIllegal (par (recorded (discard (readv (7, table, 1)))) (store 1) (mem .heap 1))
#guard isOk (par (recorded (discard (writev (7, table, 1)))) (discard (loadBytes buf 1 1)) (mem .heap 1))

/-! The kernel copies all 16 bytes of every iovec, also of an empty one, whose base it does not use. -/

/-- One empty iovec, whose base has the bytes `base`. -/
private def emptyVec (base : Array Byte) : Mem :=
  let b : Block := ⟨base ++ Enc.encode (0 : BitVec 64), 8, .heap, true, 4096⟩
  { mem .heap 1 with blocks := (mem .heap 1).blocks.set! 0 b }
private def empty : Mem := emptyVec (Enc.encode buf)
private def storeBase : MemM Unit := Zig.store 8 table buf
private def storeLen : MemM Unit := Zig.store 8 (table.add 8) (0 : BitVec 64)
private def wv : MemM Unit := recorded (discard (writev (7, table, 1)))
private def rv : MemM Unit := recorded (discard (readv (7, table, 1)))

theorem empty_base_writev : isIllegal (par storeBase wv empty) = true := by decide +kernel
theorem empty_base_writev' : isIllegal (par wv storeBase empty) = true := by decide +kernel
theorem empty_base_readv : isIllegal (par storeBase rv empty) = true := by decide +kernel
theorem empty_base_readv' : isIllegal (par rv storeBase empty) = true := by decide +kernel
#guard isIllegal (par storeLen wv empty)
#guard isOk (par (pure ()) wv empty)
#guard isOk (par (pure ()) rv empty)
-- A base that is no pointer is no fault of an empty iovec: its bytes are not decoded.
#guard isOk (wv (emptyVec (Array.replicate 8 .undef)))

end RecordedTest
