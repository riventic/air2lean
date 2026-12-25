import ZigLean.Sep.Mem.Ops
import ZigLean.Sep.Fsym.AutoAttr
import ZigLean.Env.Linux

/-!
# Rules of the host requests (premises ENV-01, ENV-03)

The step rules of the bound host requests `Env.Linux.write`, `read` and `close` in the full-state
logic, over the host fragment `hostOwn H` (`ZigLean/Sep/Core/Ghost.lean`, `docs/sep-full-state.md`
§Environment fragments). Each rule is stated once for every installed host `H`: a client relies
only on what `hostOwn H` and the request's arguments say, never on which host is installed. The
rules of `read` and of an accepted `write` take ENV-01's `Env.Contract H.ops errs` (the received
bytes fit the request; an accepted write takes `0 < n ≤ c` bytes); a failed `write` and `close`
need nothing of `H` beyond the open handle. A zero count skips the request, so neither `read`
nor `write` needs buffer ownership or a host contract in that case.

Each request is the host component's own step (`Holds.putEnv` with `k := .host`): the fragment
`hostOwn H` becomes `hostOwn H'` for the host after the request, and nothing else of the memory
but the buffer the request reads or writes changes. The run of each request is read off its
model's contract evidence (`Env.Linux.write_ok`, `read_ok`, `read_ok_none`) or its model
(`close_ok`).
-/

namespace Zig

namespace Env

/-- The error of a host answer, `none` for a success. -/
def errOf? {α : Type} : Except IoError α → Option IoError
  | .ok _ => none
  | .error e => some e

theorem errOf?_eq_some {α : Type} {r : Except IoError α} {e : IoError} :
    errOf? r = some e ↔ r = .error e := by
  cases r <;> simp [errOf?]

/-- An answer that is no success and none of the first five errors is the sixth. -/
theorem errOf?_last {α : Type} {r : Except IoError α} (h0 : ¬errOf? r = none)
    (h1 : ¬errOf? r = some .wouldBlock) (h2 : ¬errOf? r = some .brokenPipe)
    (h3 : ¬errOf? r = some .noSpaceLeft) (h4 : ¬errOf? r = some .accessDenied)
    (h5 : ¬errOf? r = some .inputOutput) : errOf? r = some .connectionReset := by
  cases r with
  | ok _ => exact absurd rfl h0
  | error e => cases e <;> simp_all [errOf?]

/-- The bytes a read received fit its count (ENV-01's `readBound`). -/
theorem readGot_le {H : Host} {errs : List IoError} (hc : Contract H.ops errs) {h : Handle}
    (ho : H.ops.isOpen H.env h = true) (n : Nat) :
    (Linux.readGot (H.afterRead h n).1).length ≤ n := by
  unfold Host.afterRead
  cases hrd : H.ops.read H.env h n with
  | mk res s' => cases res with
    | error e => simp [Linux.readGot]
    | ok b => simpa [Linux.readGot] using hc.readBound H.env h n _ s' ho hrd

/-- A read keeps the installed operations. -/
@[simp] theorem Host.afterRead_ops (H : Host) (h : Handle) (n : Nat) :
    (H.afterRead h n).2.ops = H.ops := by
  unfold Host.afterRead
  cases H.ops.read H.env h n with
  | mk res s' => cases res <;> rfl

/-- A read on an open handle keeps which handles are open (ENV-01's `readFrame`; stated in the
`simp` normal form of `Host.afterRead_ops`). -/
theorem Host.afterRead_isOpen {H : Host} {errs : List IoError} (hc : Contract H.ops errs)
    {h : Handle} (ho : H.ops.isOpen H.env h = true) (n : Nat) (h' : Handle) :
    H.ops.isOpen (H.afterRead h n).2.env h' = H.ops.isOpen H.env h' := by
  have hf := hc.readFrame H.env h n h' ho
  unfold Host.afterRead
  cases hrd : H.ops.read H.env h n with
  | mk res s' =>
    rw [hrd] at hf
    cases res <;> exact hf

/-- The log after a read that received `b` (`[]`: end of input). -/
theorem Host.afterRead_log_ok {H : Host} {h : Handle} {n : Nat} {b : List UInt8}
    (hr : (H.afterRead h n).1 = .ok b) :
    (H.afterRead h n).2.log = H.log ++ [.received h b] := by
  unfold Host.afterRead at hr ⊢
  cases hrd : H.ops.read H.env h n with
  | mk res s' => rw [hrd] at hr; cases res <;> cases hr; rfl

/-- The log after a failed read: the error. -/
theorem Host.afterRead_log_err {H : Host} {h : Handle} {n : Nat} {e : IoError}
    (hr : (H.afterRead h n).1 = .error e) :
    (H.afterRead h n).2.log = H.log ++ [.failed h e] := by
  unfold Host.afterRead at hr ⊢
  cases hrd : H.ops.read H.env h n with
  | mk res s' => rw [hrd] at hr; cases res <;> cases hr; rfl

/-- The error of a failed read is one that the contract allows (ENV-01's `readError`). -/
theorem Host.afterRead_mem_errs {H : Host} {errs : List IoError} (hc : Contract H.ops errs)
    {h : Handle} (ho : H.ops.isOpen H.env h = true) {n : Nat} {e : IoError}
    (hr : (H.afterRead h n).1 = .error e) : e ∈ errs := by
  unfold Host.afterRead at hr
  cases hrd : H.ops.read H.env h n with
  | mk res s' => rw [hrd] at hr; cases res <;> cases hr; exact hc.readError H.env h n _ s' ho hrd

-- The size of a buffer of defined bytes (the bounds of pointers into it, for the arithmetic).
attribute [fsym_arith] Linux.received_size

/-- The defined bytes of a part of a received buffer are that part. -/
theorem byteValues?_received_extract (b : List UInt8) (i j : Nat) :
    Linux.byteValues? ((Linux.received b).extract i j).toList = some ((b.drop i).take (j - i)) := by
  rw [Linux.received_eq, Array.toList_extract, List.extract_eq_take_drop, List.toList_toArray,
    ← List.map_drop, ← List.map_take, Linux.byteValues?_map]

/-- A pointer into the block of `q`, at or after `q`, is `q` moved by their distance. -/
theorem add_off_sub {p q : Ptr} (hpb : p.block = q.block) (hpo : q.off ≤ p.off) :
    q.add ((p.off - q.off).toNat : Nat) = p := by
  obtain ⟨pb, po⟩ := p
  obtain ⟨qb, qo⟩ := q
  simp only [Ptr.add, Ptr.mk.injEq] at hpb hpo ⊢
  exact ⟨hpb.symm, by omega⟩

/-- The `n` bytes from the pointer `p` on of a buffer `buf` at `q` (what a write at `p` offers). -/
def offered (buf : List UInt8) (q p : Ptr) (n : Nat) : List UInt8 :=
  (buf.drop (p.off - q.off).toNat).take n

/-- A write keeps the installed operations. -/
@[simp] theorem Host.afterWrite_ops (H : Host) (h : Handle) (b : List UInt8) :
    (H.afterWrite h b).2.ops = H.ops := by
  unfold Host.afterWrite
  cases H.ops.write H.env h b with
  | mk res s' => cases res <;> rfl

/-- A write on an open handle keeps which handles are open (ENV-01's `writeFrame`). -/
theorem Host.afterWrite_isOpen {H : Host} {errs : List IoError} (hc : Contract H.ops errs)
    {h : Handle} (ho : H.ops.isOpen H.env h = true) (b : List UInt8) (h' : Handle) :
    H.ops.isOpen (H.afterWrite h b).2.env h' = H.ops.isOpen H.env h' := by
  have hf := hc.writeFrame H.env h b h' ho
  unfold Host.afterWrite
  cases hw : H.ops.write H.env h b with
  | mk res s' =>
    rw [hw] at hf
    cases res <;> exact hf

/-- The log after an accepted write: the accepted prefix. -/
theorem Host.afterWrite_log_ok {H : Host} {h : Handle} {b : List UInt8} {n : Nat}
    (hr : (H.ops.write H.env h b).1 = .ok n) :
    (H.afterWrite h b).2.log = H.log ++ [.wrote h (b.take n)] := by
  unfold Host.afterWrite
  cases hw : H.ops.write H.env h b with
  | mk res s' => rw [hw] at hr; subst hr; rfl

/-- The log after a failed write: the error. -/
theorem Host.afterWrite_log_err {H : Host} {h : Handle} {b : List UInt8} {e : IoError}
    (hr : (H.ops.write H.env h b).1 = .error e) :
    (H.afterWrite h b).2.log = H.log ++ [.failed h e] := by
  unfold Host.afterWrite
  cases hw : H.ops.write H.env h b with
  | mk res s' => rw [hw] at hr; subst hr; rfl

-- A request keeps the installed operations (for the arithmetic's normal form of hosts' facts).
attribute [fsym_arith] Host.afterRead_ops Host.afterWrite_ops

end Env

section

open FAssn

namespace FTotalTriple

/-- **`write` of `n` owned, defined bytes** from byte `k` of `bytesAt` on an open handle: the
result and the host after the request (`Host.afterWrite`); the bytes stay. The walk takes its
cases by the host's answer (`write_ok_hostOwn`, `write_err_hostOwn`, below). -/
theorem write_hostOwn {H : Env.Host} {fd : BitVec 32} {h : Env.Handle} {q : Ptr}
    {A S k n : Nat} {K : BlockKind} {bs : Array Byte} {buf : List UInt8}
    (hfd : Env.Linux.handle? fd = some h) (ho : H.ops.isOpen H.env h = true) (hn : 0 < n)
    (hk : k + n ≤ bs.size) (hn64 : n < 2 ^ 64)
    (hbuf : Env.Linux.byteValues? (bs.extract k (k + n)).toList = some buf) :
    FTotalTriple (hostOwn H ⋆ up (bytesAt q A S K bs))
      (Env.Linux.write (fd, q.add k, BitVec.ofNat 64 n))
      (fun v => ⟪v = (H.afterWrite h buf).1⟫ ⋆
        (hostOwn (H.afterWrite h buf).2 ⋆ up (bytesAt q A S K bs))) :=
  of_run fun m r rF hh hp hs => by
    have hH : m.host = H := hh.env hp
    have hl := (loadBytes_bytesAt (q := q) (A := A) (S := S) (K := K) (bs := bs) (k := k)
      (al := 1) hn hk (Nat.mod_one _)).frame (R := hostOwn H)
    obtain ⟨x, m1, r1, hrun, hh1, hq1, hs1⟩ := hl.runs hh (sep_comm hp) hs
    have hq1' : ((⟪x = bs.extract k (k + n)⟫ ⋆ up (bytesAt q A S K bs)) ⋆ hostOwn H) r1 := hq1
    have hq2 : (⟪x = bs.extract k (k + n)⟫ ⋆ (up (bytesAt q A S K bs) ⋆ hostOwn H)) r1 :=
      sep_assoc hq1'
    obtain ⟨rfl, hq3⟩ := (sep_lift.mp hq2 : x = _ ∧ (up (bytesAt q A S K bs) ⋆ hostOwn H) r1)
    have hq4 : (hostOwn H ⋆ up (bytesAt q A S K bs)) r1 := sep_comm hq3
    have hH1 : m1.host = H := hh1.env hq4
    obtain ⟨r₂, hb₂, rfl⟩ := envOwn_sep_elim hq4
    have hl' : ((loadBytes (q.add k) n 1).run m).run = some (.ok (bs.extract k (k + n), m1)) := by
      rw [hrun]; try rfl
    have hw := Env.Linux.write_ok ⟨hfd, by rw [hH]; exact ho⟩ (by omega) hn64 hl' hbuf
    rw [hH1] at hw
    exact ⟨_, _, _, hw, (hh1.putEnv (k := .host) (H.afterWrite h buf).2).leaveSc true,
      sep_lift.mpr ⟨rfl, envOwn_sep_intro hb₂⟩, (hs1.putEnv .host (H.afterWrite h buf).2).leaveSc true⟩

/-- **`read` of at most `n` bytes** starting at offset `k` in an owned writable buffer on an
open handle of a host that meets ENV-01's contract: the raw return (`readRet`), the host after the
request (`Host.afterRead`), and the received bytes (`readGot`, none on an error) stored. The walk
takes its cases by the host's answer (`read_ok_hostOwn`, `read_err_hostOwn`, below). -/
theorem read_hostOwn {H : Env.Host} {errs : List Env.IoError}
    (hc : Env.Contract H.ops errs) {fd : BitVec 32} {h : Env.Handle} {q : Ptr} {A S k n : Nat}
    {K : BlockKind} {bs : Array Byte} (hfd : Env.Linux.handle? fd = some h)
    (ho : H.ops.isOpen H.env h = true) (hn : 0 < n) (hk : k + n ≤ bs.size) (hn64 : n < 2 ^ 64)
    (hK : K ≠ .constGlobal) :
    FTotalTriple (hostOwn H ⋆ up (bytesAt q A S K bs))
      (Env.Linux.read (fd, q.add k, BitVec.ofNat 64 n))
      (fun v => ⟪v = Env.Linux.readRet (H.afterRead h n).1⟫ ⋆
        (hostOwn (H.afterRead h n).2 ⋆ up (bytesAt q A S K
          (writeBytes bs k (Env.Linux.received (Env.Linux.readGot (H.afterRead h n).1)))))) :=
  of_run fun m r rF hh hp hs => by
    have hH : m.host = H := hh.env hp
    obtain ⟨r₂, hb₂, rfl⟩ := envOwn_sep_elim hp
    have ho' : Env.Linux.OpenAt fd m h := ⟨hfd, by rw [hH]; exact ho⟩
    have hh1 := (hh.putEnv (k := .host) (H.afterRead h n).2).leaveSc true
    have hs1 := (hs.putEnv .host (H.afterRead h n).2).leaveSc true
    by_cases hg : Env.Linux.readGot (H.afterRead h n).1 = []
    · -- An error or no bytes: only the host changes.
      have hw := Env.Linux.read_ok_none (p := q.add k) ho' (by omega) hn64 (by rw [hH]; exact hg)
      rw [hH] at hw
      refine ⟨_, _, _, hw, hh1, sep_lift.mpr ⟨rfl, envOwn_sep_intro ?_⟩, hs1⟩
      rw [hg, show Env.Linux.received [] = #[] by simp [Env.Linux.received],
        writeBytes_empty (by omega)]
      exact hb₂
    · -- Received bytes: the host changes, then the bytes are stored.
      cases hR : (H.afterRead h n).1 with
      | error e => exact absurd (by simp [hR, Env.Linux.readGot]) hg
      | ok bytes =>
        have hne : bytes ≠ [] := fun e => hg (by simp [hR, e, Env.Linux.readGot])
        have hlen : bytes.length ≤ n := by
          revert hR
          unfold Env.Host.afterRead
          cases hrd : H.ops.read H.env h n with
          | mk res s' =>
            cases res with
            | error e => intro hR; cases hR
            | ok b => intro hR; cases hR; exact hc.readBound H.env h n _ s' ho hrd
        have hsz : (Env.Linux.received bytes).size = bytes.length := Env.Linux.received_size bytes
        have hst := (storeBytes_bytesAt (q := q) (A := A) (S := S) (K := K) (bs := bs) (k := k)
          (al := 1) (bs' := Env.Linux.received bytes)
          (by
            rw [hsz]
            cases bytes with
            | nil => exact absurd rfl hne
            | cons _ _ => exact Nat.succ_pos _) (by omega) (Nat.mod_one _) hK).frame
          (R := hostOwn (H.afterRead h n).2)
        obtain ⟨u, m2, r3, hrun, hh3, hq3, hs3⟩ :=
          hst.runs hh1 (sep_comm (envOwn_sep_intro hb₂)) hs1
        have hse : ((storeBytes (q.add k) 1 (Env.Linux.received bytes)).run
            (m.hostStep (m.host.afterRead h n).2)).run = some (.ok ((), m2)) := by
          rw [hH, Mem.hostStep, hrun]; try rfl
        have hw := Env.Linux.read_ok ho' (by omega) hn64 (by rw [hH]; exact hR) hne hse
        exact ⟨_, _, _, hw, hh3, sep_lift.mpr ⟨rfl, sep_comm hq3⟩, hs3⟩

/-! ### The host's answer, case by case

A client's code tests the raw return (std's `errno` and its `switch`), so the walk needs the
answer's case: success, or which error. The rules below are `read_hostOwn` for one case each, at
any pointer `p` into the buffer at `q` and a count word `c` (the form the translated code passes: a
client that fills its buffer in several reads asks from an index on). Each case's side
condition `errOf? r = k` is closed, so the walk splits on it (the rules' cases), and its post
equates the answer `r` to a constructor, which the walk substitutes everywhere (a success's bytes
as a fresh local). The last error's rule takes the other six cases' negations, so the split is
exhaustive. The program's errno of the raw return is the caller's (`errno_ok_step`,
`errno_err_step`). -/

/-- **`read` that received bytes** (the host answered with a success). -/
theorem read_ok_hostOwn {H : Env.Host} {errs : List Env.IoError}
    (hc : Env.Contract H.ops errs) {fd : BitVec 32} {h : Env.Handle} {p q : Ptr} {A S : Nat}
    {K : BlockKind} {bs : Array Byte} {c : BitVec 64} (hfd : Env.Linux.handle? fd = some h)
    (ho : H.ops.isOpen H.env h = true) (hpb : p.block = q.block) (hpo : q.off ≤ p.off)
    (hn : 0 < c.toNat) (hk : (p.off - q.off).toNat + c.toNat ≤ bs.size)
    (hK : K ≠ .constGlobal) (hr : Env.errOf? (H.afterRead h c.toNat).1 = none) :
    FTotalTriple (hostOwn H ⋆ up (bytesAt q A S K bs)) (Env.Linux.read (fd, p, c))
      (fun v => FAssn.ex fun bytes : List UInt8 =>
        ⟪(H.afterRead h c.toNat).1 = .ok bytes ∧ bytes.length ≤ c.toNat ∧
          v = BitVec.ofNat 64 bytes.length⟫ ⋆
        (hostOwn (H.afterRead h c.toNat).2 ⋆ up (bytesAt q A S K
          (writeBytes bs (p.off - q.off).toNat
            (Env.Linux.received (Env.Linux.readGot (H.afterRead h c.toNat).1)))))) := by
  have ht := read_hostOwn hc (q := q) (k := (p.off - q.off).toNat) (A := A) (S := S) (K := K)
    (bs := bs) (n := c.toNat) hfd ho hn hk c.isLt hK
  simp only [Env.add_off_sub hpb hpo, BitVec.ofNat_toNat, BitVec.setWidth_eq] at ht
  refine ht.post fun v r hq => ?_
  obtain ⟨hv, hq⟩ := sep_lift.mp hq
  obtain ⟨bytes, hR⟩ : ∃ bytes, (H.afterRead h c.toNat).1 = .ok bytes := by
    cases hx : (H.afterRead h c.toNat).1 with
    | ok b => exact ⟨b, rfl⟩
    | error e => rw [hx] at hr; cases hr
  rw [hR] at hv
  have hb : bytes.length ≤ c.toNat := by
    simpa [hR, Env.Linux.readGot] using Env.readGot_le hc ho c.toNat
  exact ⟨bytes, sep_lift.mpr ⟨⟨hR, hb, hv⟩, hq⟩⟩

/-- **`read` that failed with `e`**: the raw return is `-errno(e)`, no byte is stored. -/
theorem read_err_hostOwn {H : Env.Host} {fd : BitVec 32} {h : Env.Handle} {p q : Ptr} {A S : Nat}
    {K : BlockKind} {bs : Array Byte} {c : BitVec 64} (e : Env.IoError)
    (hfd : Env.Linux.handle? fd = some h) (ho : H.ops.isOpen H.env h = true) (hn : 0 < c.toNat)
    (hk : (p.off - q.off).toNat + c.toNat ≤ bs.size)
    (hr : Env.errOf? (H.afterRead h c.toNat).1 = some e) :
    FTotalTriple (hostOwn H ⋆ up (bytesAt q A S K bs)) (Env.Linux.read (fd, p, c))
      (fun v => ⟪(H.afterRead h c.toNat).1 = .error e ∧ v = Env.Linux.errReturn e⟫ ⋆
        (hostOwn (H.afterRead h c.toNat).2 ⋆ up (bytesAt q A S K
          (writeBytes bs (p.off - q.off).toNat
            (Env.Linux.received (Env.Linux.readGot (H.afterRead h c.toNat).1)))))) :=
  of_run fun m r rF hh hp hs => by
    have hH : m.host = H := hh.env hp
    obtain ⟨r₂, hb₂, rfl⟩ := envOwn_sep_elim hp
    have hR : (H.afterRead h c.toNat).1 = .error e := Env.errOf?_eq_some.mp hr
    have hw := Env.Linux.read_ok_none (p := p) (n := c.toNat) ⟨hfd, by rw [hH]; exact ho⟩
      (by omega) c.isLt (by rw [hH, hR]; rfl)
    rw [hH, hR, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hw
    refine ⟨_, _, _, hw, (hh.putEnv (k := .host) (H.afterRead h c.toNat).2).leaveSc true,
      sep_lift.mpr ⟨⟨hR, rfl⟩, envOwn_sep_intro ?_⟩, (hs.putEnv .host (H.afterRead h c.toNat).2).leaveSc true⟩
    rw [hR, show Env.Linux.received (Env.Linux.readGot (.error e)) = #[] by
      simp [Env.Linux.received, Env.Linux.readGot], writeBytes_empty (by omega)]
    exact hb₂

attribute [fsym] read_ok_hostOwn

section ReadErrors

variable {H : Env.Host} {fd : BitVec 32} {h : Env.Handle} {p q : Ptr} {A S : Nat} {K : BlockKind}
  {bs : Array Byte} {c : BitVec 64}

@[fsym] theorem read_wouldBlock_hostOwn
    (hfd : Env.Linux.handle? fd = some h) (ho : H.ops.isOpen H.env h = true)
    (hpb : p.block = q.block) (hpo : q.off ≤ p.off) (hn : 0 < c.toNat)
    (hk : (p.off - q.off).toNat + c.toNat ≤ bs.size)
    (hr : Env.errOf? (H.afterRead h c.toNat).1 = some .wouldBlock) :
    FTotalTriple (hostOwn H ⋆ up (bytesAt q A S K bs)) (Env.Linux.read (fd, p, c))
      (fun v => ⟪(H.afterRead h c.toNat).1 = .error .wouldBlock ∧
          v = Env.Linux.errReturn .wouldBlock⟫ ⋆
        (hostOwn (H.afterRead h c.toNat).2 ⋆ up (bytesAt q A S K
          (writeBytes bs (p.off - q.off).toNat
            (Env.Linux.received (Env.Linux.readGot (H.afterRead h c.toNat).1)))))) :=
  read_err_hostOwn _ hfd ho hn hk hr

@[fsym] theorem read_brokenPipe_hostOwn
    (hfd : Env.Linux.handle? fd = some h) (ho : H.ops.isOpen H.env h = true)
    (hpb : p.block = q.block) (hpo : q.off ≤ p.off) (hn : 0 < c.toNat)
    (hk : (p.off - q.off).toNat + c.toNat ≤ bs.size)
    (hr : Env.errOf? (H.afterRead h c.toNat).1 = some .brokenPipe) :
    FTotalTriple (hostOwn H ⋆ up (bytesAt q A S K bs)) (Env.Linux.read (fd, p, c))
      (fun v => ⟪(H.afterRead h c.toNat).1 = .error .brokenPipe ∧
          v = Env.Linux.errReturn .brokenPipe⟫ ⋆
        (hostOwn (H.afterRead h c.toNat).2 ⋆ up (bytesAt q A S K
          (writeBytes bs (p.off - q.off).toNat
            (Env.Linux.received (Env.Linux.readGot (H.afterRead h c.toNat).1)))))) :=
  read_err_hostOwn _ hfd ho hn hk hr

@[fsym] theorem read_noSpaceLeft_hostOwn
    (hfd : Env.Linux.handle? fd = some h) (ho : H.ops.isOpen H.env h = true)
    (hpb : p.block = q.block) (hpo : q.off ≤ p.off) (hn : 0 < c.toNat)
    (hk : (p.off - q.off).toNat + c.toNat ≤ bs.size)
    (hr : Env.errOf? (H.afterRead h c.toNat).1 = some .noSpaceLeft) :
    FTotalTriple (hostOwn H ⋆ up (bytesAt q A S K bs)) (Env.Linux.read (fd, p, c))
      (fun v => ⟪(H.afterRead h c.toNat).1 = .error .noSpaceLeft ∧
          v = Env.Linux.errReturn .noSpaceLeft⟫ ⋆
        (hostOwn (H.afterRead h c.toNat).2 ⋆ up (bytesAt q A S K
          (writeBytes bs (p.off - q.off).toNat
            (Env.Linux.received (Env.Linux.readGot (H.afterRead h c.toNat).1)))))) :=
  read_err_hostOwn _ hfd ho hn hk hr

@[fsym] theorem read_accessDenied_hostOwn
    (hfd : Env.Linux.handle? fd = some h) (ho : H.ops.isOpen H.env h = true)
    (hpb : p.block = q.block) (hpo : q.off ≤ p.off) (hn : 0 < c.toNat)
    (hk : (p.off - q.off).toNat + c.toNat ≤ bs.size)
    (hr : Env.errOf? (H.afterRead h c.toNat).1 = some .accessDenied) :
    FTotalTriple (hostOwn H ⋆ up (bytesAt q A S K bs)) (Env.Linux.read (fd, p, c))
      (fun v => ⟪(H.afterRead h c.toNat).1 = .error .accessDenied ∧
          v = Env.Linux.errReturn .accessDenied⟫ ⋆
        (hostOwn (H.afterRead h c.toNat).2 ⋆ up (bytesAt q A S K
          (writeBytes bs (p.off - q.off).toNat
            (Env.Linux.received (Env.Linux.readGot (H.afterRead h c.toNat).1)))))) :=
  read_err_hostOwn _ hfd ho hn hk hr

@[fsym] theorem read_inputOutput_hostOwn
    (hfd : Env.Linux.handle? fd = some h) (ho : H.ops.isOpen H.env h = true)
    (hpb : p.block = q.block) (hpo : q.off ≤ p.off) (hn : 0 < c.toNat)
    (hk : (p.off - q.off).toNat + c.toNat ≤ bs.size)
    (hr : Env.errOf? (H.afterRead h c.toNat).1 = some .inputOutput) :
    FTotalTriple (hostOwn H ⋆ up (bytesAt q A S K bs)) (Env.Linux.read (fd, p, c))
      (fun v => ⟪(H.afterRead h c.toNat).1 = .error .inputOutput ∧
          v = Env.Linux.errReturn .inputOutput⟫ ⋆
        (hostOwn (H.afterRead h c.toNat).2 ⋆ up (bytesAt q A S K
          (writeBytes bs (p.off - q.off).toNat
            (Env.Linux.received (Env.Linux.readGot (H.afterRead h c.toNat).1)))))) :=
  read_err_hostOwn _ hfd ho hn hk hr

/-- The last error: none of the other cases. -/
@[fsym] theorem read_connectionReset_hostOwn
    (hfd : Env.Linux.handle? fd = some h) (ho : H.ops.isOpen H.env h = true)
    (hpb : p.block = q.block) (hpo : q.off ≤ p.off) (hn : 0 < c.toNat)
    (hk : (p.off - q.off).toNat + c.toNat ≤ bs.size)
    (h0 : ¬Env.errOf? (H.afterRead h c.toNat).1 = none)
    (h1 : ¬Env.errOf? (H.afterRead h c.toNat).1 = some .wouldBlock)
    (h2 : ¬Env.errOf? (H.afterRead h c.toNat).1 = some .brokenPipe)
    (h3 : ¬Env.errOf? (H.afterRead h c.toNat).1 = some .noSpaceLeft)
    (h4 : ¬Env.errOf? (H.afterRead h c.toNat).1 = some .accessDenied)
    (h5 : ¬Env.errOf? (H.afterRead h c.toNat).1 = some .inputOutput) :
    FTotalTriple (hostOwn H ⋆ up (bytesAt q A S K bs)) (Env.Linux.read (fd, p, c))
      (fun v => ⟪(H.afterRead h c.toNat).1 = .error .connectionReset ∧
          v = Env.Linux.errReturn .connectionReset⟫ ⋆
        (hostOwn (H.afterRead h c.toNat).2 ⋆ up (bytesAt q A S K
          (writeBytes bs (p.off - q.off).toNat
            (Env.Linux.received (Env.Linux.readGot (H.afterRead h c.toNat).1)))))) :=
  read_err_hostOwn _ hfd ho hn hk (Env.errOf?_last h0 h1 h2 h3 h4 h5)

end ReadErrors

/-! ### The answer of a write, case by case

As for `read`: one rule per case of the host's answer to a `write` of the `c` bytes at `p` into a
buffer of defined bytes at `q` (`received buf`, the bytes `bytesAt` holds of a byte array whose
bytes are all defined), each with the closed side condition `errOf? (H.ops.write H.env h b).1 = k`
on the offered bytes `b = offered buf q p c.toNat`; the last error's rule takes the others'
negations. -/

section WriteAnswers

variable {H : Env.Host} {fd : BitVec 32} {h : Env.Handle} {p q : Ptr} {A S : Nat} {K : BlockKind}
  {buf : List UInt8} {c : BitVec 64}

/-- `write_hostOwn` of the `c` bytes at `p` of a buffer of defined bytes at `q`. -/
private theorem write_received (hfd : Env.Linux.handle? fd = some h)
    (ho : H.ops.isOpen H.env h = true) (hpb : p.block = q.block) (hpo : q.off ≤ p.off)
    (hn : 0 < c.toNat) (hk : (p.off - q.off).toNat + c.toNat ≤ buf.length) :
    FTotalTriple (hostOwn H ⋆ up (bytesAt q A S K (Env.Linux.received buf)))
      (Env.Linux.write (fd, p, c))
      (fun v => ⟪v = (H.afterWrite h (Env.offered buf q p c.toNat)).1⟫ ⋆
        (hostOwn (H.afterWrite h (Env.offered buf q p c.toNat)).2 ⋆
          up (bytesAt q A S K (Env.Linux.received buf)))) := by
  have ht := write_hostOwn (q := q) (A := A) (S := S) (K := K) (k := (p.off - q.off).toNat)
    (n := c.toNat) hfd ho hn (by rw [Env.Linux.received_size]; exact hk) c.isLt
    (by rw [Env.byteValues?_received_extract, Nat.add_sub_cancel_left])
  rw [Env.add_off_sub hpb hpo] at ht
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq, Env.offered] using ht

/-- **`write` that was accepted**: `0 < n ≤ c` bytes (ENV-01's `writeProgress`). -/
theorem write_ok_hostOwn {errs : List Env.IoError} (hc : Env.Contract H.ops errs)
    (hfd : Env.Linux.handle? fd = some h) (ho : H.ops.isOpen H.env h = true)
    (hpb : p.block = q.block) (hpo : q.off ≤ p.off)
    (hn : 0 < c.toNat) (hk : (p.off - q.off).toNat + c.toNat ≤ buf.length)
    (hr : Env.errOf? (H.ops.write H.env h (Env.offered buf q p c.toNat)).1 = none) :
    FTotalTriple (hostOwn H ⋆ up (bytesAt q A S K (Env.Linux.received buf)))
      (Env.Linux.write (fd, p, c))
      (fun v => FAssn.ex fun n : Nat =>
        ⟪(H.ops.write H.env h (Env.offered buf q p c.toNat)).1 = .ok n ∧ 0 < n ∧ n ≤ c.toNat ∧
          v = BitVec.ofNat 64 n⟫ ⋆
        (hostOwn (H.afterWrite h (Env.offered buf q p c.toNat)).2 ⋆
          up (bytesAt q A S K (Env.Linux.received buf)))) := by
  refine (write_received hfd ho hpb hpo hn hk).post fun v r hq => ?_
  obtain ⟨hv, hq⟩ := sep_lift.mp hq
  obtain ⟨n, hR⟩ : ∃ n, (H.ops.write H.env h (Env.offered buf q p c.toNat)).1 = .ok n := by
    cases hx : (H.ops.write H.env h (Env.offered buf q p c.toNat)).1 with
    | ok n => exact ⟨n, rfl⟩
    | error e => rw [hx] at hr; cases hr
  have hw : H.ops.write H.env h (Env.offered buf q p c.toNat) =
      (.ok n, (H.ops.write H.env h (Env.offered buf q p c.toNat)).2) := by rw [← hR]
  have hne : Env.offered buf q p c.toNat ≠ [] := by
    intro e; have := congrArg List.length e; simp [Env.offered] at this; omega
  obtain ⟨hpos, hle⟩ := hc.writeProgress H.env h _ n _ ho hne hw
  have hlen : (Env.offered buf q p c.toNat).length ≤ c.toNat := by simp [Env.offered]; omega
  refine ⟨n, sep_lift.mpr ⟨⟨hR, hpos, by omega, ?_⟩, hq⟩⟩
  rw [hv]; unfold Env.Host.afterWrite; rw [hw]

/-- **`write` that failed with `e`**: the raw return is `-errno(e)`. -/
theorem write_err_hostOwn (e : Env.IoError) (hfd : Env.Linux.handle? fd = some h)
    (ho : H.ops.isOpen H.env h = true) (hpb : p.block = q.block) (hpo : q.off ≤ p.off)
    (hn : 0 < c.toNat) (hk : (p.off - q.off).toNat + c.toNat ≤ buf.length)
    (hr : Env.errOf? (H.ops.write H.env h (Env.offered buf q p c.toNat)).1 = some e) :
    FTotalTriple (hostOwn H ⋆ up (bytesAt q A S K (Env.Linux.received buf)))
      (Env.Linux.write (fd, p, c))
      (fun v => ⟪(H.ops.write H.env h (Env.offered buf q p c.toNat)).1 = .error e ∧
          v = Env.Linux.errReturn e⟫ ⋆
        (hostOwn (H.afterWrite h (Env.offered buf q p c.toNat)).2 ⋆
          up (bytesAt q A S K (Env.Linux.received buf)))) := by
  refine (write_received hfd ho hpb hpo hn hk).post fun v r hq => ?_
  obtain ⟨hv, hq⟩ := sep_lift.mp hq
  have hR := Env.errOf?_eq_some.mp hr
  have hw : H.ops.write H.env h (Env.offered buf q p c.toNat) =
      (.error e, (H.ops.write H.env h (Env.offered buf q p c.toNat)).2) := by rw [← hR]
  refine sep_lift.mpr ⟨⟨hR, ?_⟩, hq⟩
  rw [hv]; unfold Env.Host.afterWrite; rw [hw]

attribute [fsym] write_ok_hostOwn

@[fsym] theorem write_wouldBlock_hostOwn (hfd : Env.Linux.handle? fd = some h)
    (ho : H.ops.isOpen H.env h = true) (hpb : p.block = q.block) (hpo : q.off ≤ p.off)
    (hn : 0 < c.toNat) (hk : (p.off - q.off).toNat + c.toNat ≤ buf.length)
    (hr : Env.errOf? (H.ops.write H.env h (Env.offered buf q p c.toNat)).1 = some .wouldBlock) :
    FTotalTriple (hostOwn H ⋆ up (bytesAt q A S K (Env.Linux.received buf)))
      (Env.Linux.write (fd, p, c))
      (fun v => ⟪(H.ops.write H.env h (Env.offered buf q p c.toNat)).1 = .error .wouldBlock ∧
          v = Env.Linux.errReturn .wouldBlock⟫ ⋆
        (hostOwn (H.afterWrite h (Env.offered buf q p c.toNat)).2 ⋆
          up (bytesAt q A S K (Env.Linux.received buf)))) :=
  write_err_hostOwn _ hfd ho hpb hpo hn hk hr

@[fsym] theorem write_brokenPipe_hostOwn (hfd : Env.Linux.handle? fd = some h)
    (ho : H.ops.isOpen H.env h = true) (hpb : p.block = q.block) (hpo : q.off ≤ p.off)
    (hn : 0 < c.toNat) (hk : (p.off - q.off).toNat + c.toNat ≤ buf.length)
    (hr : Env.errOf? (H.ops.write H.env h (Env.offered buf q p c.toNat)).1 = some .brokenPipe) :
    FTotalTriple (hostOwn H ⋆ up (bytesAt q A S K (Env.Linux.received buf)))
      (Env.Linux.write (fd, p, c))
      (fun v => ⟪(H.ops.write H.env h (Env.offered buf q p c.toNat)).1 = .error .brokenPipe ∧
          v = Env.Linux.errReturn .brokenPipe⟫ ⋆
        (hostOwn (H.afterWrite h (Env.offered buf q p c.toNat)).2 ⋆
          up (bytesAt q A S K (Env.Linux.received buf)))) :=
  write_err_hostOwn _ hfd ho hpb hpo hn hk hr

@[fsym] theorem write_noSpaceLeft_hostOwn (hfd : Env.Linux.handle? fd = some h)
    (ho : H.ops.isOpen H.env h = true) (hpb : p.block = q.block) (hpo : q.off ≤ p.off)
    (hn : 0 < c.toNat) (hk : (p.off - q.off).toNat + c.toNat ≤ buf.length)
    (hr : Env.errOf? (H.ops.write H.env h (Env.offered buf q p c.toNat)).1 = some .noSpaceLeft) :
    FTotalTriple (hostOwn H ⋆ up (bytesAt q A S K (Env.Linux.received buf)))
      (Env.Linux.write (fd, p, c))
      (fun v => ⟪(H.ops.write H.env h (Env.offered buf q p c.toNat)).1 = .error .noSpaceLeft ∧
          v = Env.Linux.errReturn .noSpaceLeft⟫ ⋆
        (hostOwn (H.afterWrite h (Env.offered buf q p c.toNat)).2 ⋆
          up (bytesAt q A S K (Env.Linux.received buf)))) :=
  write_err_hostOwn _ hfd ho hpb hpo hn hk hr

@[fsym] theorem write_accessDenied_hostOwn (hfd : Env.Linux.handle? fd = some h)
    (ho : H.ops.isOpen H.env h = true) (hpb : p.block = q.block) (hpo : q.off ≤ p.off)
    (hn : 0 < c.toNat) (hk : (p.off - q.off).toNat + c.toNat ≤ buf.length)
    (hr : Env.errOf? (H.ops.write H.env h (Env.offered buf q p c.toNat)).1 = some .accessDenied) :
    FTotalTriple (hostOwn H ⋆ up (bytesAt q A S K (Env.Linux.received buf)))
      (Env.Linux.write (fd, p, c))
      (fun v => ⟪(H.ops.write H.env h (Env.offered buf q p c.toNat)).1 = .error .accessDenied ∧
          v = Env.Linux.errReturn .accessDenied⟫ ⋆
        (hostOwn (H.afterWrite h (Env.offered buf q p c.toNat)).2 ⋆
          up (bytesAt q A S K (Env.Linux.received buf)))) :=
  write_err_hostOwn _ hfd ho hpb hpo hn hk hr

@[fsym] theorem write_inputOutput_hostOwn (hfd : Env.Linux.handle? fd = some h)
    (ho : H.ops.isOpen H.env h = true) (hpb : p.block = q.block) (hpo : q.off ≤ p.off)
    (hn : 0 < c.toNat) (hk : (p.off - q.off).toNat + c.toNat ≤ buf.length)
    (hr : Env.errOf? (H.ops.write H.env h (Env.offered buf q p c.toNat)).1 = some .inputOutput) :
    FTotalTriple (hostOwn H ⋆ up (bytesAt q A S K (Env.Linux.received buf)))
      (Env.Linux.write (fd, p, c))
      (fun v => ⟪(H.ops.write H.env h (Env.offered buf q p c.toNat)).1 = .error .inputOutput ∧
          v = Env.Linux.errReturn .inputOutput⟫ ⋆
        (hostOwn (H.afterWrite h (Env.offered buf q p c.toNat)).2 ⋆
          up (bytesAt q A S K (Env.Linux.received buf)))) :=
  write_err_hostOwn _ hfd ho hpb hpo hn hk hr

/-- The last error: none of the other cases. -/
@[fsym] theorem write_connectionReset_hostOwn (hfd : Env.Linux.handle? fd = some h)
    (ho : H.ops.isOpen H.env h = true) (hpb : p.block = q.block) (hpo : q.off ≤ p.off)
    (hn : 0 < c.toNat) (hk : (p.off - q.off).toNat + c.toNat ≤ buf.length)
    (h0 : ¬Env.errOf? (H.ops.write H.env h (Env.offered buf q p c.toNat)).1 = none)
    (h1 : ¬Env.errOf? (H.ops.write H.env h (Env.offered buf q p c.toNat)).1 = some .wouldBlock)
    (h2 : ¬Env.errOf? (H.ops.write H.env h (Env.offered buf q p c.toNat)).1 = some .brokenPipe)
    (h3 : ¬Env.errOf? (H.ops.write H.env h (Env.offered buf q p c.toNat)).1 = some .noSpaceLeft)
    (h4 : ¬Env.errOf? (H.ops.write H.env h (Env.offered buf q p c.toNat)).1 = some .accessDenied)
    (h5 : ¬Env.errOf? (H.ops.write H.env h (Env.offered buf q p c.toNat)).1 = some .inputOutput) :
    FTotalTriple (hostOwn H ⋆ up (bytesAt q A S K (Env.Linux.received buf)))
      (Env.Linux.write (fd, p, c))
      (fun v => ⟪(H.ops.write H.env h (Env.offered buf q p c.toNat)).1 = .error .connectionReset ∧
          v = Env.Linux.errReturn .connectionReset⟫ ⋆
        (hostOwn (H.afterWrite h (Env.offered buf q p c.toNat)).2 ⋆
          up (bytesAt q A S K (Env.Linux.received buf)))) :=
  write_err_hostOwn _ hfd ho hpb hpo hn hk (Env.errOf?_last h0 h1 h2 h3 h4 h5)

end WriteAnswers

/-! ### The program's errno of a raw return

std's `os.linux.errno` (`errnoFromSyscall`) is translated per program, with the program's own
`os.linux.E`. Its two facts (a count below `2^63` is `SUCCESS`; `-errno(e)` is `e`'s code) are the
program's obligations, proved once over its code; these steps give them to the walk
(`fsym [errno_ok_step errno_ok, errno_err_step errno_err]`). -/

theorem errno_ok_step {E : Type} {errno : BitVec 64 → Result E} {succ : E} {P : FAssn} {n : Nat}
    (hok : ∀ n, n < 2 ^ 63 → errno (BitVec.ofNat 64 n) = pure succ) (hn : n < 2 ^ 63) :
    FTotalTriple P (StateT.lift (errno (BitVec.ofNat 64 n))) (fun x => ⟪x = succ⟫ ⋆ P) := by
  rw [hok n hn]
  exact (FTotalTriple.ret (Q := fun x => ⟪x = succ⟫ ⋆ P) succ).pre fun _ hp => sep_lift.mpr ⟨rfl, hp⟩

theorem errno_err_step {E : Type} {errno : BitVec 64 → Result E} {code : Env.IoError → E}
    {P : FAssn} (herr : ∀ e, errno (Env.Linux.errReturn e) = pure (code e)) (e : Env.IoError) :
    FTotalTriple P (StateT.lift (errno (Env.Linux.errReturn e))) (fun x => ⟪x = code e⟫ ⋆ P) := by
  rw [herr e]
  exact (FTotalTriple.ret (Q := fun x => ⟪x = code e⟫ ⋆ P) (code e)).pre fun _ hp =>
    sep_lift.mpr ⟨rfl, hp⟩

/-- A zero count still checks the descriptor, but leaves the host and the bytes unchanged. -/
private theorem zeroCount {H : Env.Host} {fd : BitVec 32} {h : Env.Handle}
    {cmd : MemM (BitVec 64)} (hfd : Env.Linux.handle? fd = some h) (ho : H.ops.isOpen H.env h = true)
    (hrun : ∀ m, Env.Linux.OpenAt fd m h → cmd m = pure (0, m.leaveSc true)) :
    FTotalTriple (hostOwn H) cmd (fun v => ⟪v = 0⟫ ⋆ hostOwn H) :=
  of_run fun m r rF hh hp hs => by
    have hH : m.host = H := hh.env (sep_emp.mpr hp)
    exact ⟨0, _, r, hrun m ⟨hfd, by rw [hH]; exact ho⟩, hh.leaveSc true,
      sep_lift.mpr ⟨rfl, hp⟩, hs.leaveSc true⟩

@[fsym] theorem write_zero_hostOwn {H : Env.Host} {fd : BitVec 32} {h : Env.Handle} {p : Ptr}
    (hfd : Env.Linux.handle? fd = some h) (ho : H.ops.isOpen H.env h = true) :
    FTotalTriple (hostOwn H) (Env.Linux.write (fd, p, 0)) (fun v => ⟪v = 0⟫ ⋆ hostOwn H) :=
  zeroCount hfd ho fun _ hopen => by simp [Env.Linux.write, hopen.run]

@[fsym] theorem read_zero_hostOwn {H : Env.Host} {fd : BitVec 32} {h : Env.Handle} {p : Ptr}
    (hfd : Env.Linux.handle? fd = some h) (ho : H.ops.isOpen H.env h = true) :
    FTotalTriple (hostOwn H) (Env.Linux.read (fd, p, 0)) (fun v => ⟪v = 0⟫ ⋆ hostOwn H) :=
  zeroCount hfd ho fun _ hopen => by simp [Env.Linux.read, hopen.run]

/-- **`close` of an open handle**: returns `0`, and the host after the request
(`Host.afterClose`). -/
@[fsym] theorem close_hostOwn {H : Env.Host} {fd : BitVec 32} {h : Env.Handle}
    (hfd : Env.Linux.handle? fd = some h) (ho : H.ops.isOpen H.env h = true) :
    FTotalTriple (hostOwn H) (Env.Linux.close fd) (fun v => ⟪v = 0⟫ ⋆ hostOwn (H.afterClose h)) :=
  of_run fun m r rF hh hp hs => by
    have hH : m.host = H := hh.env (sep_emp.mpr hp)
    obtain ⟨r₂, hb₂, rfl⟩ := envOwn_sep_elim (sep_emp.mpr hp)
    have hw := Env.Linux.close_ok (m := m) ⟨hfd, by rw [hH]; exact ho⟩
    rw [hH] at hw
    exact ⟨_, _, _, hw, (hh.putEnv (k := .host) (H.afterClose h)).leaveSc true,
      sep_lift.mpr ⟨rfl, sep_emp.mp (envOwn_sep_intro hb₂)⟩, (hs.putEnv .host (H.afterClose h)).leaveSc true⟩

end FTotalTriple

end
end Zig
