import ZigLean.Env.Linux
import ZigLean.Mem.Thread
import tests.roadmap.models.Fill

/-! What `"footprint": "recorded"` (premise EXT-04) admits and what it refuses. `writev` and `readv`
have the evidence. A model that hides an access has none, so no proof makes the generated obligation
check: it reads bytes without an entry (`silent`), changes them without one (`poke`), frees a block
(`release`), adds an entry that no race check passed (`unchecked`), or depends on state that no entry
names (`counter`). -/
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

private theorem noEntries {m m' : Mem} {δ : List FootprintEntry} (h : Kept δ m m')
    (e : m'.footprint = m.footprint) : δ = [] := by
  have := h.footprint
  rw [e] at this
  have := congrArg Array.size this
  simp only [Array.size_append, List.size_toArray] at this
  exact List.length_eq_zero_iff.mp (by omega)

/-- Two memories that differ in the first byte of a heap block agree when no entry names it. -/
private theorem agree : Agree [] (mem .heap 1) (mem .heap 9) where
  bytes := by simp
  const := fun b blk hb hk => by
    match b with
    | 0 => cases hb; cases hk
    | 1 => cases hb; cases hk
    | b + 2 => cases hb
  env := rfl
  forms := fun b => by
    match b with
    | 0 => rfl
    | 1 => simp [mem, blockForm, received_size]
    | b + 2 => rfl
  current := rfl
  threads := rfl
  clocks := rfl
  footprint := rfl
  compared := rfl
  scOff := rfl

/-- (W1) Reads a byte and records nothing. -/
def silent (p : Ptr) : MemM (Option Byte) := fun m =>
  pure (byteAt m (p.block.getD 0) 0, m)

theorem silent_refused : ¬ Contract.Recorded silent := by
  intro h
  obtain ⟨δ, k, s⟩ := h buf (mem .heap 1) _ _ rfl
  obtain rfl := noEntries k rfl
  obtain ⟨n', r, -⟩ := s _ agree
  have e : byteAt (mem .heap 9) 1 0 = byteAt (mem .heap 1) 1 0 := Option.some.inj (congrArg val r)
  exact absurd e (by decide +kernel)

/-- Changes a byte and records nothing. -/
def poke (p : Ptr) : MemM Unit := fun m =>
  match m.blocks[p.block.getD 0]? with
  | some blk => pure ((), m.write (p.block.getD 0) blk 0 #[.int 7])
  | none => pure ((), m)

theorem poke_refused : ¬ Contract.Recorded poke := by
  intro h
  obtain ⟨δ, k, -⟩ := h buf (mem .heap 1) _ _ rfl
  obtain rfl := noEntries k rfl
  obtain ⟨e, he, -⟩ := k.writes 1 0 (by decide +kernel)
  cases he

/-- Ends a block's life. No entry says so, so another thread's access would not race. -/
def release (p : Ptr) : MemM Unit := fun m =>
  match m.blocks[p.block.getD 0]? with
  | some blk => pure ((), { m with blocks := m.blocks.set! (p.block.getD 0) { blk with live := false } })
  | none => pure ((), m)

theorem release_refused : ¬ Contract.Recorded release := by
  intro h
  obtain ⟨δ, k, -⟩ := h buf (mem .heap 1) _ _ rfl
  exact absurd (congrArg (Option.map (·.1.live)) (k.forms 1)) (by decide +kernel)

/-- Adds an entry with a clock that every thread knows already: a later access never races with it. -/
def unchecked (p : Ptr) : MemM Unit := fun m =>
  pure ((), { m with footprint := m.footprint.push ⟨m.current, #[], p.block.getD 0, 0, 1, .read⟩ })

theorem unchecked_refused : ¬ Contract.Recorded unchecked := by
  intro h
  obtain ⟨δ, k, -⟩ := h buf (mem .heap 1) _ _ rfl
  have e := k.footprint
  have hm : (⟨0, #[], 1, 0, 1, .read⟩ : FootprintEntry) ∈ δ := by
    have := congrArg Array.toList e
    simp only [mem, Array.toList_append, List.nil_append] at this
    rw [← this]
    exact List.mem_singleton_self _
  exact absurd (k.checked _ hm).own (by decide +kernel)

/-- Depends on the number of allocations, which no entry names. -/
def counter (_ : Unit) : MemM Nat := fun m => pure (m.allocs, m)

theorem counter_refused : ¬ Contract.Recorded counter := by
  intro h
  obtain ⟨δ, k, s⟩ := h () (mem .heap 1) _ _ rfl
  obtain rfl := noEntries k rfl
  obtain ⟨n', r, -⟩ := s { mem .heap 1 with allocs := 1 }
    ⟨by simp, fun _ _ h _ => h, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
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

end RecordedTest
