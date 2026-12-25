import ZigLean.Env.Linux
import ZigLean.Sep.Fsym.AutoAll
import ZigLean.Sep.Inv.Offer
import ZigLean.Sep.Core.Init

/-!
# E03: the requests of a read or a write loop

What the proofs about translated std I/O say of the host after a loop of requests on one handle,
stated once for every Zig version and target: `HostWrote` (by `Wrote` and `Failed`) for writes, whose
laws are the `@[fsym]` rules that the contracts and the generated invariants of `writeAll` need
(`EnvStd15/StdWriteSpec.lean`, `docs/invariant-synthesis.md`, the offer family), and `Got` for a loop
of reads, with one lemma per answer of the host. The proofs of each translation (`FileClose/`,
`ReadClose/`) import this module; `check.sh` compiles it.
-/

namespace EnvStdIo
open Zig Zig.Env Zig.Env.Linux Zig.FAssn

/-! ## Error names

The Zig error of each modelled error in the switch of `posix.write` and of `posix.read` (an error
that the switch does not list is `error.Unexpected`): the same in every supported version. -/

@[fsym_arith] def writeErrName : IoError → ErrName
  | .wouldBlock => "WouldBlock"
  | .brokenPipe => "BrokenPipe"
  | .noSpaceLeft => "NoSpaceLeft"
  | .accessDenied => "AccessDenied"
  | .inputOutput => "InputOutput"
  | .connectionReset => "ConnectionResetByPeer"

@[fsym_arith] def readErrName : IoError → ErrName
  | .wouldBlock => "WouldBlock"
  | .brokenPipe => "Unexpected"
  | .noSpaceLeft => "Unexpected"
  | .accessDenied => "Unexpected"
  | .inputOutput => "InputOutput"
  | .connectionReset => "ConnectionResetByPeer"

/-- What `posix.read` returns for the `Ops.read` result. -/
def readResult : Except IoError (List UInt8) → Except ErrName (BitVec 64)
  | .ok bytes => .ok (BitVec.ofNat 64 bytes.length)
  | .error e => .error (readErrName e)

/-- **What one read says**, whose answer is `a`: the number of the received bytes, or the answer's error under its Zig
name. The statement of `posix.read` names it (`EnvStd15/PosixSpec.lean`), and its two rules close it. -/
inductive ReadAnswer (a : Except IoError (List UInt8)) : Except ErrName (BitVec 64) → Prop
  | ok {bytes : List UInt8} {n : BitVec 64} (received : a = .ok bytes) (count : bytes.length = n.toNat) :
      ReadAnswer a (.ok n)
  | error {e : IoError} (failed : a = .error e) : ReadAnswer a (.error (readErrName e))

namespace ReadAnswer

variable {a : Except IoError (List UInt8)} {bytes : List UInt8} {n : BitVec 64} {e : IoError}
  {en : ErrName} {r : Except ErrName (BitVec 64)}

@[fsym] theorem received (ha : a = .ok bytes) (hn : n.toNat = bytes.length) : ReadAnswer a (.ok n) := .ok ha hn.symm

@[fsym] theorem fails (ha : a = .error e) (hen : readErrName e = en) : ReadAnswer a (.error en) := hen ▸ .error ha

theorem result (h : ReadAnswer a r) : r = readResult a := by
  obtain ⟨rfl, hn⟩ | rfl := h
  · simp [readResult, hn]
  · rfl

end ReadAnswer

/-- Closing an open handle releases it and keeps the others. -/
theorem afterClose_isOpen {H0 H : Host} {errs : List IoError} {h : Handle}
    (hc : Contract H.ops errs) (ho : H.ops.isOpen H.env h = true)
    (hopen : ∀ h', H.ops.isOpen H.env h' = H0.ops.isOpen H0.env h') :
    (H.afterClose h).ops.isOpen (H.afterClose h).env h = false ∧
      ∀ h', h' ≠ h → (H.afterClose h).ops.isOpen (H.afterClose h).env h' =
        H0.ops.isOpen H0.env h' :=
  ⟨hc.closeReleases _ h ho, fun h' hne => (hc.closeFrame _ h h' hne).trans (hopen h')⟩

/-! ## A loop of writes -/

/-- Every event is a write to `h`. -/
def OnlyWrites (h : Handle) (evs : List Event) : Prop := ∀ ev ∈ evs, ∃ c, ev = .wrote h c

theorem OnlyWrites.append {h : Handle} {a b : List Event} (ha : OnlyWrites h a)
    (hb : OnlyWrites h b) : OnlyWrites h (a ++ b) := by
  intro ev hev
  rcases List.mem_append.mp hev with hev | hev
  · exact ha ev hev
  · exact hb ev hev

theorem written_append (a b : List Event) : written (a ++ b) = written a ++ written b := by
  induction a with
  | nil => rfl
  | cons ev rest ih => cases ev <;> simp [written, ih]

theorem OnlyWrites.not_closed {h : Handle} {evs : List Event} (hw : OnlyWrites h evs) :
    Event.closed h ∉ evs := by
  intro hm
  obtain ⟨_, hc⟩ := hw _ hm
  cases hc

/-- Since `H0`, the host `H` took only writes to `h`, which accepted `out`; the open handles are
`H0`'s. -/
structure Wrote (H0 H : Host) (h : Handle) (out : List UInt8) : Prop where
  isOpen : ∀ h', H.ops.isOpen H.env h' = H0.ops.isOpen H0.env h'
  log : ∃ evs, H.log = H0.log ++ evs ∧ OnlyWrites h evs ∧ written evs = out

/-- Since `H0`, the host `H` took writes to `h` that accepted `out`, then a write that failed
with `e`; the open handles are `H0`'s. -/
structure Failed (H0 H : Host) (h : Handle) (out : List UInt8) (e : IoError) : Prop where
  isOpen : ∀ h', H.ops.isOpen H.env h' = H0.ops.isOpen H0.env h'
  log : ∃ pre, H.log = H0.log ++ (pre ++ [.failed h e]) ∧ OnlyWrites h pre ∧ written pre = out

theorem Wrote.none (H : Host) (h : Handle) : Wrote H H h [] :=
  ⟨fun _ => rfl, [], by simp, fun _ hev => by simp at hev, rfl⟩

theorem Wrote.append {H0 H1 H2 : Host} {h : Handle} {a b : List UInt8} (h1 : Wrote H0 H1 h a)
    (h2 : Wrote H1 H2 h b) : Wrote H0 H2 h (a ++ b) := by
  obtain ⟨hopen, evs, hlog, honly, hwr⟩ := h1
  obtain ⟨hopen', evs', hlog', honly', hwr'⟩ := h2
  exact ⟨fun h' => (hopen' h').trans (hopen h'), evs ++ evs', by rw [hlog', hlog, List.append_assoc],
    honly.append honly', by rw [written_append, hwr, hwr']⟩

theorem Wrote.failed {H0 H1 H2 : Host} {h : Handle} {a b : List UInt8} {e : IoError} (h1 : Wrote H0 H1 h a)
    (h2 : Failed H1 H2 h b e) : Failed H0 H2 h (a ++ b) e := by
  obtain ⟨hopen, evs, hlog, honly, hwr⟩ := h1
  obtain ⟨hopen', evs', hlog', honly', hwr'⟩ := h2
  exact ⟨fun h' => (hopen' h').trans (hopen h'), evs ++ evs', by simp [hlog', hlog],
    honly.append honly', by rw [written_append, hwr, hwr']⟩

/-- What writes that were offered the bytes `xs` made of the host `H`: with the result `n`, the first `n` bytes
are accepted; with an error of `errs`, a proper prefix, then the write that failed. The relation composes:
writes that took `i` bytes, then one that is offered the rest. -/
inductive HostWrote (errs : List IoError) (h : Handle) (H H' : Host) (xs : List UInt8) :
    Except ErrName (BitVec 64) → Prop
  | ok {n : BitVec 64} (ops : H'.ops = H.ops) (le : n.toNat ≤ xs.length) (wrote : Wrote H H' h (xs.take n.toNat)) :
      HostWrote errs h H H' xs (.ok n)
  | error {e : IoError} {i : Nat} (ops : H'.ops = H.ops) (mem : e ∈ errs) (lt : i < xs.length)
      (failed : Failed H H' h (xs.take i) e) : HostWrote errs h H H' xs (.error (writeErrName e))

/-- The host `H` meets ENV-01's contract, and the handle `h` is open. -/
@[fsym_atom] def openHost (errs : List IoError) (h : Handle) (H : Host) : FAssn :=
  ⟪Contract H.ops errs ∧ H.ops.isOpen H.env h = true⟫ ⋆ hostOwn H

namespace HostWrote

variable {errs : List IoError} {h : Handle} {H H₁ H₂ : Host} {xs : List UInt8} {i j n : BitVec 64} {en : ErrName}

@[fsym] theorem start (hj : j.toNat = 0) : HostWrote errs h H H xs (.ok j) :=
  .ok rfl (by omega) (by simpa [hj] using Wrote.none H h)

@[fsym] theorem next (h₁ : HostWrote errs h H H₁ xs (.ok i)) (h₂ : HostWrote errs h H₁ H₂ (xs.drop i.toNat) (.ok n))
    (hj : j.toNat = i.toNat + n.toNat) : HostWrote errs h H H₂ xs (.ok j) := by
  obtain ⟨o₁, l₁, w₁⟩ := h₁
  obtain ⟨o₂, l₂, w₂⟩ := h₂
  simp at l₂
  exact .ok (o₂.trans o₁) (by omega) (by rw [hj, List.take_add]; exact w₁.append w₂)

@[fsym] theorem fails (h₁ : HostWrote errs h H H₁ xs (.ok i))
    (h₂ : HostWrote errs h H₁ H₂ (xs.drop i.toNat) (.error en)) : HostWrote errs h H H₂ xs (.error en) := by
  obtain ⟨o₁, l₁, w₁⟩ := h₁
  obtain _ | @⟨_, k, o₂, m, l₂, f⟩ := h₂
  simp at l₂
  exact .error (o₂.trans o₁) m (i := i.toNat + k) (by omega) (by rw [List.take_add]; exact w₁.failed f)

/-- The writes keep the operations, so the host's contract. -/
@[fsym] theorem contract {r : Except ErrName (BitVec 64)} (hw : HostWrote errs h H H₁ xs r)
    (hc : Contract H.ops errs) : Contract H₁.ops errs := by
  obtain ⟨o, _, _⟩ | ⟨o, _, _, _⟩ := hw <;> rwa [o]

/-- They keep the open handle. -/
theorem isOpen {r : Except ErrName (BitVec 64)} (hw : HostWrote errs h H H₁ xs r)
    (ho : H.ops.isOpen H.env h = true) : H₁.ops.isOpen H₁.env h = true := by
  obtain ⟨_, _, w⟩ | ⟨_, _, _, f⟩ := hw
  · rw [w.isOpen, ho]
  · rw [f.isOpen, ho]

/-- One write of the host that accepted `n` of the `c` offered bytes. -/
@[fsym] theorem one {q : Ptr} {c : Nat} (hc : Contract H.ops errs) (ho : H.ops.isOpen H.env h = true)
    (hr : (H.ops.write H.env h (offered xs q q c)).1 = .ok n.toNat) (hn : n.toNat ≤ c) (hl : c ≤ xs.length) :
    HostWrote errs h H (H.afterWrite h (offered xs q q c)).2 xs (.ok n) := by
  refine .ok (by simp) (by omega) ⟨fun h' => ?_, [.wrote h ((offered xs q q c).take n.toNat)],
    Host.afterWrite_log_ok hr, fun ev hev => ⟨_, List.mem_singleton.mp hev⟩, ?_⟩
  · rw [Host.afterWrite_ops, Host.afterWrite_isOpen hc ho]
  · simp [written, Env.offered, List.take_take, Nat.min_eq_left hn]

/-- One write of the host that failed. -/
@[fsym] theorem oneFails {q : Ptr} {c : Nat} {e : IoError} (hc : Contract H.ops errs)
    (ho : H.ops.isOpen H.env h = true) (hr : (H.ops.write H.env h (offered xs q q c)).1 = .error e)
    (hl : 0 < xs.length) (hen : writeErrName e = en) :
    HostWrote errs h H (H.afterWrite h (offered xs q q c)).2 xs (.error en) :=
  hen ▸ .error (by simp) (hc.writeError H.env h _ e _ ho (by rw [← hr])) hl
    ⟨fun h' => by rw [Host.afterWrite_ops, Host.afterWrite_isOpen hc ho], [], by rw [Host.afterWrite_log_err hr]; simp,
      fun _ hev => by simp at hev, by simp [written]⟩

end HostWrote

/-- What `writeAll` made of the host: every byte accepted, or the first error after a proper prefix. -/
inductive HostWroteAll (errs : List IoError) (h : Handle) (H H' : Host) (xs : List UInt8) : Except ErrName Unit → Prop
  | ok (ops : H'.ops = H.ops) (wrote : Wrote H H' h xs) : HostWroteAll errs h H H' xs (.ok ())
  | error {e : IoError} {i : Nat} (ops : H'.ops = H.ops) (mem : e ∈ errs) (lt : i < xs.length)
      (failed : Failed H H' h (xs.take i) e) : HostWroteAll errs h H H' xs (.error (writeErrName e))

@[fsym] theorem HostWroteAll.whole {errs : List IoError} {h : Handle} {H H' : Host} {xs : List UInt8} {n : BitVec 64}
    (hw : HostWrote errs h H H' xs (.ok n)) (hn : n.toNat = xs.length) : HostWroteAll errs h H H' xs (.ok ()) := by
  obtain ⟨o, _, w⟩ := hw
  exact .ok o (by rwa [hn, List.take_length] at w)

@[fsym] theorem HostWroteAll.fails {errs : List IoError} {h : Handle} {H H' : Host} {xs : List UInt8} {en : ErrName}
    (hw : HostWrote errs h H H' xs (.error en)) : HostWroteAll errs h H H' xs (.error en) := by
  obtain _ | ⟨o, m, l, f⟩ := hw
  exact .error o m l f

/-! ## A loop of reads -/

/-- The index of a loop that runs while it is not the length, below it. -/
theorem toNat_lt_of_bne {i len : BitVec 64} (hne : (i != len) = true) (hle : i.toNat ≤ len.toNat) :
    i.toNat < len.toNat :=
  Nat.lt_of_le_of_ne hle fun e => (bne_iff_ne.mp hne) (BitVec.eq_of_toNat_eq e)

theorem toNat_eq_of_not_bne {i len : BitVec 64} (h : ¬(i != len) = true) : i.toNat = len.toNat :=
  congrArg BitVec.toNat (by simpa using h)

/-- Every event is a read of `h` that received a byte. -/
def OnlyReads (h : Handle) (evs : List Event) : Prop :=
  ∀ ev ∈ evs, ∃ c, ev = .received h c ∧ c ≠ []

/-- The bytes that the reads of a log received, in order. -/
def readBytes : List Event → List UInt8
  | [] => []
  | .received _ b :: rest => b ++ readBytes rest
  | _ :: rest => readBytes rest

theorem readBytes_append (a b : List Event) :
    readBytes (a ++ b) = readBytes a ++ readBytes b := by
  induction a with
  | nil => rfl
  | cons ev rest ih => cases ev <;> simp [readBytes, ih]

theorem OnlyReads.not_closed {h : Handle} {evs : List Event} (hr : OnlyReads h evs) :
    Event.closed h ∉ evs := by
  intro hm
  obtain ⟨_, hc, _⟩ := hr _ hm
  cases hc

/-- Since `H0`, the host `H` took only reads of `h` that received a byte, then the events `last`; the
reads received `i` bytes, and `cs` is `bs` with them stored in order from its start on. The open
handles are `H0`'s. -/
structure Got (H0 H : Host) (h : Handle) (bs cs : Array Byte) (i : Nat) (last : List Event) :
    Prop where
  isOpen : ∀ h', H.ops.isOpen H.env h' = H0.ops.isOpen H0.env h'
  log : ∃ evs, H.log = H0.log ++ (evs ++ last) ∧ OnlyReads h evs ∧ (readBytes evs).length = i ∧
    cs = writeBytes bs 0 (received (readBytes evs))

theorem Got.refl (H : Host) (h : Handle) {bs : Array Byte} {i : Nat} (hi : i = 0) :
    Got H H h bs bs i [] :=
  ⟨fun _ => rfl, [], by simp, fun _ hev => by simp at hev, by simp [readBytes, hi],
    by simp [readBytes, received, writeBytes_empty]⟩

variable {H0 H : Host} {errs : List IoError} {h : Handle} {bs cs : Array Byte} {i c : Nat}

/-- A read stored at the index that received `n` bytes: the index moves to `j`. -/
theorem Got.step {k j : Nat} {n : BitVec 64} (hg : Got H0 H h bs cs i [])
    (hc : Contract H.ops errs) (ho : H.ops.isOpen H.env h = true)
    (hr : ReadAnswer (H.afterRead h c).1 (.ok n)) (hm : AtMost (.ok n : Except ErrName (BitVec 64)) c)
    (hne : n.toNat ≠ 0) (hk : k = i) (hle : i + c ≤ bs.size) (hj : j = i + n.toNat) :
    Got H0 (H.afterRead h c).2 h bs
      (writeBytes cs k (received (readGot (H.afterRead h c).1))) j [] := by
  obtain ⟨hopen, evs, hlog, honly, hlen, rfl⟩ := hg
  obtain @⟨bytes, _, hr, hn⟩ := hr
  have hle : i + n.toNat ≤ bs.size := Nat.le_trans (Nat.add_le_add_left hm i) hle
  rw [← hn] at hne hle hj
  refine ⟨fun h' => ?_, evs ++ [.received h bytes], ?_, ?_, ?_, ?_⟩
  · rw [Host.afterRead_ops, Host.afterRead_isOpen hc ho, hopen]
  · rw [Host.afterRead_log_ok hr, hlog]; simp
  · intro ev hev
    rcases List.mem_append.mp hev with hev | hev
    · exact honly ev hev
    · exact ⟨bytes, by simpa using hev, by simpa using hne⟩
  · simp [readBytes_append, readBytes, hlen, hj]
  · have ha : received (readBytes evs) ++ received bytes = received (readBytes evs ++ bytes) := by
      simp [received]
    rw [hr, hk, readBytes_append, show readBytes [.received h bytes] = bytes by simp [readBytes],
      ← ha, ← writeBytes_append (by simp only [received_size]; omega), received_size, hlen,
      Nat.zero_add]
    rfl

/-- Storing what a read received keeps the buffer's size. -/
theorem size_afterRead {k : Nat} {n : BitVec 64} (hr : ReadAnswer (H.afterRead h c).1 (.ok n))
    (hm : AtMost (.ok n : Except ErrName (BitVec 64)) c) (hle : k + c ≤ cs.size) :
    (writeBytes cs k (received (readGot (H.afterRead h c).1))).size = cs.size := by
  obtain ⟨hr, hn⟩ := hr
  exact writeBytes_size _ _ _ (by rw [hr, received_size, readGot, hn]; exact Nat.le_trans (Nat.add_le_add_left hm k) hle)

/-- A read that received no byte (end of input). -/
theorem Got.eof {k : Nat} {n : BitVec 64} (hg : Got H0 H h bs cs i [])
    (hc : Contract H.ops errs) (ho : H.ops.isOpen H.env h = true)
    (hr : ReadAnswer (H.afterRead h c).1 (.ok n)) (he : n.toNat = 0) (hk : k ≤ cs.size) :
    Got H0 (H.afterRead h c).2 h bs
      (writeBytes cs k (received (readGot (H.afterRead h c).1))) i [.received h []] := by
  obtain ⟨hopen, evs, hlog, honly, hlen, hcs⟩ := hg
  obtain @⟨bytes, _, hr, hn⟩ := hr
  obtain rfl : bytes = [] := List.length_eq_zero_iff.mp (hn.trans he)
  refine ⟨fun h' => ?_, evs, ?_, honly, hlen, ?_⟩
  · rw [Host.afterRead_ops, Host.afterRead_isOpen hc ho, hopen]
  · rw [Host.afterRead_log_ok hr, hlog]; simp
  · rw [hr, ← hcs]; simp [readGot, received, writeBytes_empty hk]

/-- A read that failed with `e`. -/
theorem Got.fail {k : Nat} {e : IoError} (hg : Got H0 H h bs cs i [])
    (hc : Contract H.ops errs) (ho : H.ops.isOpen H.env h = true)
    (hr : (H.afterRead h c).1 = .error e) (hk : k ≤ cs.size) :
    e ∈ errs ∧ Got H0 (H.afterRead h c).2 h bs
      (writeBytes cs k (received (readGot (H.afterRead h c).1))) i [.failed h e] := by
  obtain ⟨hopen, evs, hlog, honly, hlen, hcs⟩ := hg
  refine ⟨Host.afterRead_mem_errs hc ho hr, fun h' => ?_, evs, ?_, honly, hlen, ?_⟩
  · rw [Host.afterRead_ops, Host.afterRead_isOpen hc ho, hopen]
  · rw [Host.afterRead_log_err hr, hlog]; simp
  · rw [hr, ← hcs]; simp [readGot, received, writeBytes_empty hk]

/-- The first error after `i < len` received bytes, in `readAll`'s exit form. -/
theorem Got.failPost {k len : Nat} {en : ErrName} (hg : Got H0 H h bs cs i [])
    (hc : Contract H.ops errs) (ho : H.ops.isOpen H.env h = true)
    (hr : ReadAnswer (H.afterRead h c).1 (.error en)) (hk : k ≤ cs.size) (hi : i < len) :
    ∃ e' i', en = readErrName e' ∧ e' ∈ errs ∧ i' < len ∧
      Got H0 (H.afterRead h c).2 h bs
        (writeBytes cs k (received (readGot (H.afterRead h c).1))) i' [.failed h e'] := by
  obtain _ | hr := hr
  have hf := hg.fail hc ho hr hk
  exact ⟨_, i, rfl, hf.1, hi, hf.2⟩

/-- Since `H0`, the host took the reads of `readAll` that received `i` of `len` asked bytes: all of
them, or fewer and then the end of the input. -/
def GotAll (H0 H : Host) (h : Handle) (bs cs : Array Byte) (i len : Nat) : Prop :=
  (i = len ∧ Got H0 H h bs cs i []) ∨ (i < len ∧ Got H0 H h bs cs i [.received h []])

theorem isOpen_afterRead (hc : Contract H.ops errs) (ho : H.ops.isOpen H.env h = true) :
    (H.afterRead h c).2.ops.isOpen (H.afterRead h c).2.env h = true := by
  rw [Host.afterRead_ops, Host.afterRead_isOpen hc ho, ho]

/-! ## A scripted host -/

/-- Descriptor 3 is open until closed. Each of the first `n` writes accepts at most two bytes, and
the next one fails with `brokenPipe`; each of the first `n` reads receives at most two bytes `7`, and
the next one meets the end of the input. -/
def scripted (n : Nat) : Ops Hist where
  clock hist k := (hist.length, hist ++ [.clock k])
  isOpen hist h := h == 3 && !(hist.contains (.close 3))
  read hist h max :=
    if (hist.filter fun r => r matches .read ..).length < n then
      (.ok (List.replicate (min 2 max) 7), hist ++ [.read h max])
    else (.ok [], hist ++ [.read h max])
  write hist h bytes :=
    if (hist.filter fun r => r matches .write ..).length < n then
      (.ok (min 2 bytes.length), hist ++ [.write h bytes])
    else (.error .brokenPipe, hist ++ [.write h bytes])
  close hist h := hist ++ [.close h]

/-- The scripted host meets ENV-01's contract, whatever `n` is. -/
theorem scripted_contract (n : Nat) : Contract (scripted n) [.brokenPipe] where
  readBound s h max bytes s' _ hr := by
    simp only [scripted] at hr
    split at hr <;> cases hr <;> simp [Nat.min_le_right]
  readError s h max e s' _ hr := by
    simp only [scripted] at hr
    split at hr <;> cases hr
  readFrame s h max h' _ := by simp only [scripted]; split <;> simp
  writeProgress s h buf k s' _ hne hw := by
    have := List.length_pos_iff.mpr hne
    simp only [scripted] at hw
    split at hw <;> cases hw
    omega
  writeError s h buf e s' _ hw := by
    simp only [scripted] at hw
    split at hw <;> cases hw
    simp
  writeFrame s h buf h' _ := by simp only [scripted]; split <;> simp
  closeReleases s h ho := by simp_all [scripted]
  closeFrame s h h' hne := by
    by_cases h3 : h' = 3
    · subst h3; simp [scripted, hne]
    · simp [scripted, beq_eq_false_iff_ne.mpr h3]
  clockMonotone s r k _ := by
    cases r <;> simp only [Ops.next, scripted] <;> (try split) <;> simp

/-- The bytes of the only global of `demoMem`. -/
def demoBuf : List UInt8 := [1, 2, 3, 4, 5]

def demoGlobals : List (Array Byte × Nat × BlockKind) := [(received demoBuf, 1, .global)]

/-- Descriptor 3 is open, and nothing has happened yet. -/
def demoHost (n : Nat) : Host := { ops := scripted n }

/-- Five bytes at the start of a global block, and the scripted host. -/
def demoMem (n : Nat) : Mem := { Mem.ofGlobals .fresh demoGlobals with host := demoHost n }

def demoSlice : Slice := ⟨⟨some 0, 0⟩, 5⟩

/-- **A triple whose precondition is the scripted host and the owned bytes of `demoSlice` runs from
`demoMem n`**: it returns, in a memory that holds the postcondition. So the precondition holds of a
concrete memory. -/
theorem runs_demoMem {α : Type} {c : MemM α} {Q : Nat → α → FAssn} (n : Nat)
    (ht : ∀ A, FTotalTriple
      (hostOwn (demoHost n) ⋆ up (bytesAt demoSlice.ptr A 5 .global (received demoBuf)) ⋆ plain)
      c (Q A)) :
    ∃ A x m' r r', c.run (demoMem n) = pure (x, m') ∧ Holds m' r r' ∧ Q A x r := by
  have hg : globals demoGlobals = gblock 0 (received demoBuf) 1 .global := by
    simp [globals, demoGlobals, sepN, sep_emp_eq]
  have ht' : FTotalTriple (hostOwn (demoHost n) ⋆ globals demoGlobals ⋆ plain) c
      fun x => FAssn.ex fun A => Q A x ⋆ (known 0 A ⋆ gext 0 5 .global) := by
    rw [hg, gblock, show (received demoBuf).size = 5 from received_size _, sep_ex_eq, sep_comm_eq,
      sep_ex_eq]
    refine FTotalTriple.ex fun A => ?_
    refine (((ht A).frame (R := known 0 A ⋆ gext 0 5 .global)).post fun _ _ h => ⟨A, h⟩).pre
      fun r h => ?_
    have h' : (⟪0 < A ∧ (0 < 1 → A % 1 = 0)⟫ ⋆
        ((hostOwn (demoHost n) ⋆ up (bytesAt demoSlice.ptr A 5 .global (received demoBuf)) ⋆ plain) ⋆
          (known 0 A ⋆ gext 0 5 .global))) r := ac_cast h (by ac_rfl)
    exact (sep_lift.mp h').2
  obtain ⟨x, m', r', hrun, hh, ⟨A, r₁, r₂, hd, rfl, hq, -⟩, -⟩ :=
    FTotalTriple.run_init_env_plain .fresh demoGlobals
      (by simp [Mem.GlobalsFit, demoGlobals, received_size, demoBuf]) (by decide) .host (demoHost n)
      ht'
  exact ⟨A, x, m', r₁, _, hrun, Holds.split hd hh, hq⟩

/-- The result, the host's log and the buffer of a run from `demoMem n`. -/
def demoRun {α : Type} (n : Nat) (c : MemM α) : Option (α × List Event × Option (List UInt8)) :=
  match (c >>= fun r => loadBytes demoSlice.ptr 5 1 >>= fun bs => pure (r, bs)).run (demoMem n) with
  | some (.ok ((r, bs), m)) => some (r, m.host.log, byteValues? bs.toList)
  | _ => none

end EnvStdIo
