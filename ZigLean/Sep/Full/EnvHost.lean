import ZigLean.Sep.Full.Ops
import ZigLean.Sep.Full.AutoAttr
import ZigLean.Env.Linux

/-!
# Rules of the host requests (premises ENV-01, ENV-03)

The step rules of the bound host requests `Env.Linux.write`, `read` and `close` in the full-state
logic, over the host fragment `hostOwn H` (`ZigLean/Sep/Full/Ghost.lean`, `docs/sep-full-state.md`
§Environment fragments). Each rule is stated once for every installed host `H`: a client relies
only on what `hostOwn H` and the request's arguments say, never on which host is installed. The
rule of `read` takes ENV-01's `Env.Contract H.ops errs` (the received bytes fit the request);
`write` and `close` need nothing of `H` beyond the open handle. A zero count skips the
request, so neither `read` nor `write` needs buffer ownership or a host contract in that case.

Each request is the host component's own step (`Holds.putEnv` with `k := .host`): the fragment
`hostOwn H` becomes `hostOwn H'` for the host after the request, and nothing else of the memory
but the buffer the request reads or writes changes. The run of each request is read off its
model's contract evidence (`Env.Linux.write_ok`, `read_ok`, `read_ok_none`) or its model
(`close_ok`).
-/

namespace Zig
namespace Full

open FAssn

namespace FTotalTriple

/-- **`write` of `n` owned, defined bytes** from byte `k` of `bytesAt` on an open handle: the
result and the host after the request (`Host.afterWrite`); the bytes stay. -/
@[fsym] theorem write_hostOwn {H : Env.Host} {fd : BitVec 32} {h : Env.Handle} {q : Ptr}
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
    exact ⟨_, _, _, hw, hh1.putEnv (k := .host) (H.afterWrite h buf).2,
      sep_lift.mpr ⟨rfl, envOwn_sep_intro hb₂⟩, hs1.putEnv .host (H.afterWrite h buf).2⟩

/-- **`read` of at most `n` bytes** starting at offset `k` in an owned writable buffer on an
open handle of a host that meets ENV-01's contract: the raw return (`readRet`), the host after the
request (`Host.afterRead`), and the received bytes (`readGot`, none on an error) stored. -/
@[fsym] theorem read_hostOwn {H : Env.Host} {errs : List Env.IoError}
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
    have hh1 := hh.putEnv (k := .host) (H.afterRead h n).2
    have hs1 := hs.putEnv .host (H.afterRead h n).2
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
            (m.putEnv .host (m.host.afterRead h n).2)).run = some (.ok ((), m2)) := by
          rw [hH, hrun]; try rfl
        have hw := Env.Linux.read_ok ho' (by omega) hn64 (by rw [hH]; exact hR) hne hse
        exact ⟨_, _, _, hw, hh3, sep_lift.mpr ⟨rfl, sep_comm hq3⟩, hs3⟩

/-- A zero count still checks the descriptor, but leaves the host and memory unchanged. -/
private theorem zeroCount {H : Env.Host} {fd : BitVec 32} {h : Env.Handle}
    {cmd : MemM (BitVec 64)} (hfd : Env.Linux.handle? fd = some h) (ho : H.ops.isOpen H.env h = true)
    (hrun : ∀ m, Env.Linux.OpenAt fd m h → cmd m = pure (0, m)) :
    FTotalTriple (hostOwn H) cmd (fun v => ⟪v = 0⟫ ⋆ hostOwn H) :=
  of_run fun m r rF hh hp hs => by
    have hH : m.host = H := hh.env (sep_emp.mpr hp)
    exact ⟨0, m, r, hrun m ⟨hfd, by rw [hH]; exact ho⟩, hh, sep_lift.mpr ⟨rfl, hp⟩, hs⟩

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
    exact ⟨_, _, _, hw, hh.putEnv (k := .host) (H.afterClose h),
      sep_lift.mpr ⟨rfl, sep_emp.mp (envOwn_sep_intro hb₂)⟩, hs.putEnv .host (H.afterClose h)⟩

end FTotalTriple

end Full
end Zig
