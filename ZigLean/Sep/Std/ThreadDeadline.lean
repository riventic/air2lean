import ZigLean.Sep.Std.ThreadFutexTimed
import ZigLean.Sep.Std.ThreadTimer
import ZigLean.Sep.Mem.Try

/-!
# `Thread.Futex.Deadline` with a timeout, once for every program

`Condition.timedWait` and `ResetEvent.timedWait` (Zig 0.14.1 and 0.15.2) keep a `Deadline` in a 48-byte
block on the waiter's stack: the timeout, then a `Timer`. `Deadline.init(d)` starts the timer.
`Deadline.wait(p, e)` reads the timer and calls `Thread.Futex.timedWait(p, e, d - elapsed)`, with `0` once
the elapsed time is past `d`.

`ThreadDeadlineCode` is that code in a program's generated code, over its futex code
(`ThreadFutexCode`), its `Thread.Futex.timedWait` (`FutexTimedCode`) and its timer (`TimerCode`). The
waiter's part while the block lives is `TPart`: the block, the clock's state, and the rest `rF` of the
part, which holds the plain mode. `init_part` and `read_part` are the calls of the timer on that part.
-/

namespace Zig

open FAssn Conc Os

/-! ## A contract in the plain mode, on a part that holds it -/

/-- The plain mode can be dropped. -/
theorem EUpd.plain_drop {P : FAssn} : EUpd (P ⋆ plain) P :=
  EUpd.drop fun _ h => by
    obtain ⟨r₁, r₂, -, rfl, h₁, h₂⟩ := h
    refine ⟨by simp [h₁.1, h₂.1], by simp [h₁.2.1, h₂.2.1, Know.union_none], ?_⟩
    rw [h₁.2.2, h₂.2.2]
    exact .add ⟨fun _ _ => rfl, fun _ _ => rfl⟩ ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- **A contract that needs the plain mode, by a thread whose part `rF` holds it.** -/
theorem CTriple.on_plain {Tgt α : Type} {P : FAssn} {x : ConcM Tgt α} {Q : α → FAssn} {rF : Res}
    (h : CTriple (P ⋆ plain) x (fun a => Q a ⋆ plain)) (hF : rF.Plain) :
    CTriple (P ⋆ (· = rF)) x (fun a => Q a ⋆ (· = rF)) := by
  refine CTriple.eupd (P' := (P ⋆ plain) ⋆ (· = rF)) ?_ ((h.frame (R := (· = rF))).eupd_post
    (Q' := fun a => Q a ⋆ (· = rF)) fun a => ?_)
  · have h1 : EUpd (P ⋆ (· = rF)) ((P ⋆ (· = rF)) ⋆ plain) := EUpd.plain_split fun r hr => by
      obtain ⟨r₁, r₂, -, rfl, -, rfl⟩ := hr
      exact hF.rsum_right _
    exact h1.trans (EUpd.of_imp fun r hr => by
      rw [show ((P ⋆ plain) ⋆ (· = rF)) = ((P ⋆ (· = rF)) ⋆ plain) by ac_rfl]; exact hr)
  · refine EUpd.trans (EUpd.of_imp (P' := (Q a ⋆ (· = rF)) ⋆ plain) fun r hr => by
      rw [show ((Q a ⋆ (· = rF)) ⋆ plain) = ((Q a ⋆ plain) ⋆ (· = rF)) by ac_rfl]; exact hr)
      EUpd.plain_drop

/-! ## The deadline block -/

namespace ThreadDeadline

/-- The bytes of a `Deadline` with the timeout `d` and the timer's bytes `T`. -/
def bytes (d : BitVec 64) (T : Array Byte) : Array Byte := Enc.encode (some d : Option (BitVec 64)) ++ T

/-- The bytes of a timeout: its number, the flag byte, the padding. -/
theorem encode_some (d : BitVec 64) : Enc.encode (some d : Option (BitVec 64)) =
    Enc.encode d ++ (#[.int 1] ++ Array.replicate 7 .undef) := by
  have hs : (Enc.encode d).size = 8 := LawfulEnc.size_encode d
  have hn : alignUp (Enc.size (BitVec 64) + 1) (Enc.align (BitVec 64)) = 16 := by decide
  have he : Enc.encode (some d : Option (BitVec 64)) =
    padTo (alignUp (Enc.size (BitVec 64) + 1) (Enc.align (BitVec 64))) (Enc.encode d ++ #[.int 1]) := rfl
  rw [he, hn, padTo, Array.size_append, hs, Array.append_assoc]
  rfl

theorem size_some (d : BitVec 64) : (Enc.encode (some d : Option (BitVec 64))).size = 16 := by
  rw [encode_some, Array.size_append, show (Enc.encode d).size = 8 from LawfulEnc.size_encode d]; rfl

theorem bytes_size {d : BitVec 64} {T : Array Byte} (hT : T.size = 32) : (bytes d T).size = 48 := by
  rw [bytes, Array.size_append, size_some, hT]

/-- `Deadline.init`'s two stores over any 48 bytes. -/
theorem bytes_eq {bs : Array Byte} (hbs : bs.size = 48) {d : BitVec 64} {T : Array Byte}
    (hT : T.size = 32) :
    writeBytes (writeBytes bs 0 (Enc.encode (some d : Option (BitVec 64)))) 16 T = bytes d T := by
  have e := writeBytes_append (a := bs) (o := 0) (cs := Enc.encode (some d : Option (BitVec 64)))
    (ds := T) (by rw [size_some, hT]; omega)
  rw [size_some] at e
  rw [e, bytes, writeBytes_all (by rw [Array.size_append, size_some, hT, hbs])]

/-- A stored timeout reads back. -/
theorem decode_some (d : BitVec 64) :
    (Enc.decode (Enc.encode (some d : Option (BitVec 64))) : Result (Option (BitVec 64))) =
      pure (some d) := by
  have hs : (Enc.encode d).size = 8 := LawfulEnc.size_encode d
  have hp := encode_some d
  refine opt_decode_of (by rw [size_some]; decide) ?_ ?_
  · rw [hp, show Enc.size (BitVec 64) = 8 from rfl, Array.getElem?_append_right (by omega), hs]; rfl
  · rw [hp, show Enc.size (BitVec 64) = 8 from rfl, Array.extract_append, hs,
      Array.extract_eq_self_of_le (by rw [hs]; decide), Array.extract_eq_empty_of_le (by simp),
      Array.append_empty]
    exact LawfulEnc.decode_encode d

/-- The read of `timeout`. -/
theorem bytes_timeout (d : BitVec 64) (T : Array Byte) :
    (Enc.decode ((bytes d T).extract 0 (0 + 16)) : Result (Option (BitVec 64))) = pure (some d) := by
  have he : (bytes d T).extract 0 (0 + 16) = Enc.encode (some d : Option (BitVec 64)) := by
    rw [bytes, Array.extract_append, size_some, ← size_some d]; simp
  rw [he, decode_some]

/-- The read of `timeout` in `Deadline.init`, before the store of the timer. -/
theorem init_timeout {α : Type} {bs : Array Byte} (hbs : bs.size = 48) (d : BitVec 64) :
    (Bytes.get (Option (BitVec 64)) (α := α)
      (writeBytes bs 0 (Enc.encode (some d : Option (BitVec 64)))) 0) = pure (some d) := by
  have he := extract_writeBytes_in bs (Enc.encode (some d : Option (BitVec 64))) 0 0 16
    (by rw [size_some, hbs]; decide) (Nat.le_refl 0) (by rw [size_some]; decide)
  rw [Bytes.get, show Enc.size (Option (BitVec 64)) = 16 by decide, he, ← size_some d]
  simp only [Nat.sub_zero, Nat.zero_add, Array.extract_size]
  exact decode_some d

/-- **A waiter's part while its deadline block lives**: the block `q`, the state of the clock `K`, and
the rest `rF` of the part. -/
abbrev TPart (K : FAssn) (rF : Res) (q : Ptr) (bs : Array Byte) : FAssn :=
  SPart 48 8 (fun _ => K ⋆ (· = rF)) q bs

variable {Tgt : Type} {env : Os.Env} {V : Clock → Int → Prop} {K : FAssn} {rF : Res} {q : Ptr}

/-- The read of `timeout` in the block. -/
theorem load_timeout {P : BlockId → FAssn} {d : BitVec 64} {T : Array Byte} (hT : T.size = 32) :
    FTTriple (SPart 48 8 P q (bytes d T)) (Zig.load (Option (BitVec 64)) 8 q)
      (fun x => ⟪x = some d⟫ ⋆ SPart 48 8 P q (bytes d T)) :=
  SPart.step fun A b hq h0 hA => by
    have hs := bytes_size (d := d) hT
    have hd := bytes_timeout d T
    fsym [FTotalTriple.loadBlock (T := Option (BitVec 64)) (A := A) (S := 48) (K := .stack)
      (al := 8) hq (by decide) (by rw [hs]; decide) hd (by simp [h0, hA])]

/-- A part's residual is one resource: the block next to it. -/
theorem fix {n a : Nat} {P : BlockId → FAssn} {bs : Array Byte} {r : Res} (h : SPart n a P q bs r) :
    ∃ b r₀, P b r₀ ∧ SPart n a (fun _ => (· = r₀)) q bs r := by
  obtain ⟨A, b, hq, h0, hA, r₁, r₂, hd, rfl, hb, hp⟩ := h.get
  exact ⟨b, r₂, hp, SPart.of hq h0 hA ⟨r₁, r₂, hd, rfl, hb, rfl⟩⟩

/-- The block's residual changes with the caller's own step on it. -/
theorem on_rest {α : Type} {x : ConcM Tgt α} {P : FAssn} {Q : α → FAssn} {n a : Nat}
    {bs : Array Byte} (h : CTriple P x Q) :
    CTriple (SPart n a (fun _ => P) q bs) x (fun v => SPart n a (fun _ => Q v) q bs) := by
  unfold SPart
  refine CTriple.ex fun A => CTriple.ex fun b => CTriple.lift fun hb => ?_
  refine (h.frame (R := up (bytesAt q A n .stack bs) ⋆ bext b n .stack)).conseq
    (fun r hr => sep_comm hr) fun v r hr => ?_
  exact ⟨A, b, sep_lift.mpr ⟨hb, sep_comm hr⟩⟩

end ThreadDeadline

open ThreadDeadline

namespace TimerCode

variable {Tgt : Type} {env : Os.Env} (C : TimerCode Tgt env) {V : Clock → Int → Prop} {rF : Res}
  {q : Ptr}

/-- **`Timer.start()` by the waiter**, next to its block. -/
theorem start_part (hv : env.ClockLt) (hF : rF.Plain) {bs : Array Byte} :
    CTriple (TPart (clockIn env V C.clock) rF q bs) C.start
      (fun x r => ∃ t s, x = .ok t ∧ Reading V C.clock s ∧ Enc.encode t = Timer.bytes s s ∧
        TPart (clockIn env V C.clock) rF q bs r) := by
  refine (on_rest ((C.start_ct V hv).on_plain hF)).post fun x r h => ?_
  obtain ⟨A, b, hq, h0, hA, h⟩ := h.get
  obtain ⟨rB, rR, hd, rfl, hb, hR⟩ := h
  obtain ⟨rQ, r', hd', rfl, ⟨s, hs⟩, hr⟩ := hR
  obtain ⟨⟨hv, t, rfl, ht⟩, hK⟩ := sep_lift.mp hs
  exact ⟨t, s, rfl, hv, ht, SPart.of hq h0 hA ⟨rB, _, hd, rfl, hb, rQ, r', hd', rfl, hK, hr⟩⟩

/-- **`Timer.read` by the waiter**, on the timer in its deadline block: the block's `previous` is a
reading `v`, not below the last one. The rule says nothing of the result: `Deadline.wait` waits with
whatever is left. -/
theorem read_part (hv : env.ClockLt) (hV : ElapsedFits V C.clock) (hF : rF.Plain) {d : BitVec 64}
    {s p : Nat} (hs : Reading V C.clock s) (hp : Reading V C.clock p) (hsp : s ≤ p) :
    CTriple (TPart (clockIn env V C.clock) rF q (bytes d (Timer.bytes s p))) (C.read (q.add 16))
      (fun _ r => ∃ v, Reading V C.clock v ∧ s ≤ v ∧
        TPart (clockIn env V C.clock) rF q (bytes d (Timer.bytes s v)) r) := by
  -- the block's bytes: the timeout's and the timer's
  have hsplit : ∀ A v r, up (bytesAt q A 48 .stack (bytes d (Timer.bytes s v))) r ↔
      (up (bytesAt q A 48 .stack (Enc.encode (some d : Option (BitVec 64)))) ⋆
        up (bytesAt (q.add 16) A 48 .stack (Timer.bytes s v))) r := fun A v r => by
    have h : ∀ h, (bytesAt q A 48 .stack (Enc.encode (some d : Option (BitVec 64))) ∗
        bytesAt (q.add 16) A 48 .stack (Timer.bytes s v)) h ↔
        bytesAt q A 48 .stack (bytes d (Timer.bytes s v)) h := fun h => by
      have := Region.bytesAt_append (p := q) (A := A) (S := 48) (K := .stack)
        (bs := Enc.encode (some d : Option (BitVec 64))) (bs' := Timer.bytes s v) (h := h)
      rwa [size_some] at this
    exact ⟨fun hr => up_sep ⟨(h _).mpr hr.1, hr.2⟩, fun hr => ⟨(h _).mp (sep_up hr).1, (sep_up hr).2⟩⟩
  unfold TPart SPart
  refine CTriple.ex fun A => CTriple.ex fun b => CTriple.lift fun ⟨hq, h0, hA⟩ => ?_
  have hal : (A + (q.add 16).off.toNat) % 8 = 0 := by simp [Ptr.add, h0]; omega
  refine (((C.read_ct V hv hV (tp := q.add 16) (b := b) (S := 48) hq hal hs hp hsp).on_plain hF).frame
    (R := up (bytesAt q A 48 .stack (Enc.encode (some d : Option (BitVec 64)))) ⋆
      bext b 48 .stack)).conseq (fun r hr => ?_) fun x r hr => ?_
  · have hr := sep_mono_left (fun _ h => sep_mono_left (fun _ h => (hsplit A p _).mp h) h) hr
    rw [show (((clockIn env V C.clock ⋆ up (bytesAt (q.add 16) A 48 .stack (Timer.bytes s p))) ⋆
        (· = rF)) ⋆ (up (bytesAt q A 48 .stack (Enc.encode (some d : Option (BitVec 64)))) ⋆
        bext b 48 .stack)) = (((up (bytesAt q A 48 .stack (Enc.encode (some d : Option (BitVec 64)))) ⋆
        up (bytesAt (q.add 16) A 48 .stack (Timer.bytes s p))) ⋆ bext b 48 .stack) ⋆
        (clockIn env V C.clock ⋆ (· = rF))) by ac_rfl]
    exact hr
  · obtain ⟨r₁, r₂, hd, rfl, ⟨r₃, r₄, hd', rfl, ⟨v, hv⟩, hrF⟩, hB⟩ := hr
    obtain ⟨⟨hv, hpv, -⟩, hK⟩ := sep_lift.mp hv
    refine ⟨v, hv, Nat.le_trans hsp hpv, A, b, sep_lift.mpr ⟨⟨hq, h0, hA⟩, ?_⟩⟩
    refine sep_mono_left (fun _ h => sep_mono_left (fun _ h => (hsplit A v _).mpr h) h) ?_
    rw [show (((up (bytesAt q A 48 .stack (Enc.encode (some d : Option (BitVec 64)))) ⋆
        up (bytesAt (q.add 16) A 48 .stack (Timer.bytes s v))) ⋆ bext b 48 .stack) ⋆
        (clockIn env V C.clock ⋆ (· = rF))) =
        (((clockIn env V C.clock ⋆ up (bytesAt (q.add 16) A 48 .stack (Timer.bytes s v))) ⋆
        (· = rF)) ⋆ (up (bytesAt q A 48 .stack (Enc.encode (some d : Option (BitVec 64)))) ⋆
        bext b 48 .stack)) by ac_rfl]
    exact ⟨_, r₂, hd, rfl, ⟨r₃, r₄, hd', rfl, hK, hrF⟩, hB⟩

end TimerCode

/-- `Thread.Futex.Deadline` with a timeout in a program's generated code (module doc). -/
structure ThreadDeadlineCode (Tgt : Type) (env : Os.Env) extends ThreadFutexCode Tgt where
  /-- The program's `Thread.Futex.timedWait`. -/
  TF : FutexTimedCode Tgt
  /-- The program's `std.time.Timer`. -/
  TM : TimerCode Tgt env
  /-- `Deadline.init(d)`: the start of the timer (std panics on its error), then the two stores. -/
  dinit_some : ∃ k : BitVec 64 → Except ErrName TM.T → ConcM Tgt (Array Byte),
    (∀ d, dinit (some d) = TM.start >>= k d) ∧
      ∀ d t, k d (.ok t) = pure (writeBytes (writeBytes (Array.replicate 48 Byte.undef) 0
        (Enc.encode (some d : Option (BitVec 64)))) 16 (Enc.encode t))
  /-- `Deadline.wait` with a timeout `d`: the read of the timer, then `Thread.Futex.timedWait` with some
  number of nanoseconds (`d` less the elapsed time, or 0). -/
  dwait_some : ∃ (kN : Ptr → BitVec 32 → CM Tgt σd Ed)
      (k : Ptr → BitVec 32 → BitVec 64 → BitVec 64 → CM Tgt σd Ed)
      (fin : Ed → ConcM Tgt (Except ErrName Unit)),
    (∀ q p e, dwait q p e = do
      let r ← StateT.run' (do
          let x ← load (Option (BitVec 64)) 8 q
          if Option.isSome x then do
            let d ← optPayload x
            let tp ← callMC (ptrProject q (·.add 16))
            let v ← callC (TM.read tp)
            k p e d v
          else kN p e) default
      fin r) ∧
    (∀ p e d v, ∃ ns, k p e d v = do
      let z ← callC (TF.timedWait p e ns)
      pure (dret z)) ∧
    ∀ v, fin (dret v) = pure v

end Zig
