import ZigLean.Sep.Os.EnvFiles
import ZigLean.Sep.Mem.Try

/-!
# Vectored requests (premises ENV-01, ENV-03, EXT-04)

`Env.Linux.readv` and `writev` take a table of iovecs in memory, each a base and a length, and make
one request for all the bytes that the table names.

* **The table** is `vecsAt iov vs`, an array of `std.posix.iovec` or `iovec_const`.
* **The bytes to write** are those of the program's slices, `offersAt D`. The table names slices of
  `D` in any order and number, so two iovecs may name the same bytes, as a splat does.
* **The buffers to fill** (`rangesAt`) are owned; `fillParts` is their state after the request.
* **`writev_hostOwn`, `readv_hostOwn`**: the request on the host itself. **`writev_hostFiles`,
  `readv_hostFiles`** (`@[fsym]`): the request on one open file of a host that several files share
  (`EnvFiles.lean`); the file's log grows by what was accepted or delivered (`FileSent`,
  `FileReceived`).
* Each request is local to the thread that holds the rule's precondition (`ThreadLocal`), so the same
  rules hold in a concurrent program.
-/

namespace Zig

open FAssn Conc Env Env.Linux

/-- The non-empty iovecs of a table, as the models return them. -/
def liveVecs (vs : List (Ptr × BitVec 64)) : List (Ptr × Nat) :=
  (vs.filter (·.2 ≠ 0)).map fun v => (v.1, v.2.toNat)

/-- The number of bytes that a table names. -/
def vecBytes (vs : List (Ptr × BitVec 64)) : Nat := (vs.map (·.2.toNat)).sum

theorem liveVecs_cons (v : Ptr × BitVec 64) (vs : List (Ptr × BitVec 64)) :
    liveVecs (v :: vs) = if v.2 = 0 then liveVecs vs else (v.1, v.2.toNat) :: liveVecs vs := by
  by_cases h : v.2 = 0
  · rw [ite_eq_left h, liveVecs, List.filter_cons_of_neg (by simpa using h)]; rfl
  · rw [ite_eq_right h, liveVecs, List.filter_cons_of_pos (by simpa using h)]; rfl

theorem liveVecs_sum : ∀ vs, ((liveVecs vs).map (·.2)).sum = vecBytes vs
  | [] => rfl
  | v :: vs => by
    have ih := liveVecs_sum vs
    rw [liveVecs_cons]
    by_cases h : v.2 = 0
    · rw [ite_eq_left h, ih]; simp [vecBytes, h]
    · rw [ite_eq_right h]; simp only [List.map_cons, List.sum_cons, ih]; simp [vecBytes]

/-! ### Loads from a part of the precondition

A load leaves the resources as they are, so what loads from a part of `P` loads from `P`. Parts may
overlap: this is how two iovecs name the same bytes. -/

section Within

variable {P X : FAssn}

theorem FTotalTriple.load_within {T : Type} [Enc T] {p : Ptr} {a : Nat} {v : T}
    (h : FTotalTriple X (Zig.load T a p) (fun x => ⟪x = v⟫ ⋆ X)) (hw : Within X P) :
    FTotalTriple P (Zig.load T a p) (fun x => ⟪x = v⟫ ⋆ P) :=
  of_run fun m r rF hh hp hs => by
    obtain ⟨R, hr⟩ := hw r hp
    obtain ⟨u, m', r', hrun, -, hq, hs'⟩ := (h.frame (R := R)).runs hh hr hs
    obtain ⟨b, blk, o, -, -, -, rfl⟩ := Proto.load_ok hrun
    exact ⟨u, _, r, hrun, hh.readAt _ _ _ _ _, sep_lift.mpr ⟨(sep_lift.mp (sep_assoc hq)).1, hp⟩, hs'⟩

theorem FTotalTriple.loadBytes_within {p : Ptr} {n a : Nat} {bs : Array Byte}
    (h : FTotalTriple X (Zig.loadBytes p n a) (fun x => ⟪x = bs⟫ ⋆ X)) (hw : Within X P) :
    FTotalTriple P (Zig.loadBytes p n a) (fun x => ⟪x = bs⟫ ⋆ P) :=
  of_run fun m r rF hh hp hs => by
    obtain ⟨R, hr⟩ := hw r hp
    obtain ⟨u, m', r', hrun, -, hq, hs'⟩ := (h.frame (R := R)).runs hh hr hs
    obtain ⟨b, blk, o, -, -, -, rfl⟩ := Proto.loadBytes_ok hrun
    exact ⟨u, _, r, hrun, hh.readAt _ _ _ _ _, sep_lift.mpr ⟨(sep_lift.mp (sep_assoc hq)).1, hp⟩, hs'⟩

end Within

/-! ### A table of typed iovecs, and slices to write -/

/-- The table `vs` at `p`, an array of `std.posix.iovec` or `iovec_const`: 16 bytes each, the base and
the length. -/
def vecsAt (p : Ptr) : List (Ptr × BitVec 64) → FAssn
  | [] => FAssn.emp
  | v :: vs => up (pts p 8 v.1) ⋆ (up (pts (p.add 8) 8 v.2) ⋆ vecsAt (p.add 16) vs)

theorem vecsAt_within : ∀ {vs : List (Ptr × BitVec 64)} {p : Ptr} {i : Nat} {v : Ptr × BitVec 64},
    vs[i]? = some v → Within (up (pts (iovAt p i) 8 v.1)) (vecsAt p vs) ∧
      Within (up (pts ((iovAt p i).add 8) 8 v.2)) (vecsAt p vs)
  | [], _, _, _, h => nomatch h
  | v :: vs, p, 0, _, h => by
    cases h
    have e : iovAt p 0 = p := Ptr.add_zero p
    rw [e]
    exact ⟨(Within.refl _).sepL, ((Within.refl _).sepL).sepR⟩
  | v :: vs, p, i + 1, _, h => by
    have e : iovAt p (i + 1) = iovAt (p.add 16) i := by
      rw [iovAt, iovAt, Ptr.add_add]; congr 1; omega
    obtain ⟨h1, h2⟩ := vecsAt_within (vs := vs) (p := p.add 16) (i := i) (by simpa using h)
    rw [e]
    exact ⟨h1.sepR.sepR, h2.sepR.sepR⟩

/-- The table of the slices `D`. -/
def partVecs (D : List DataPart) : List (Ptr × BitVec 64) := D.map fun d => (d.s.ptr, d.s.len)

/-- The bytes of the slices `D` (`dataAt` without the slices). -/
def offersAt : List DataPart → FAssn
  | [] => FAssn.emp
  | d :: ds => ⟪d.s.len.toNat = d.bytes.length⟫ ⋆
      (up (bytesAt d.s.ptr d.A d.S d.K (d.bytes.map wbyte).toArray) ⋆ offersAt ds)

theorem offersAt_len : ∀ {D : List DataPart} {r : Res}, offersAt D r →
    ∀ d ∈ D, d.s.len.toNat = d.bytes.length
  | [], _, _, _, h => nomatch h
  | d :: ds, r, h, x, hx => by
    obtain ⟨hd, r₁, r₂, -, -, -, h⟩ := sep_lift.mp h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hd
    · exact offersAt_len h x hx

theorem offersAt_within : ∀ {D : List DataPart} {d : DataPart}, d ∈ D →
    Within (up (bytesAt d.s.ptr d.A d.S d.K (d.bytes.map wbyte).toArray)) (offersAt D)
  | [], _, h => nomatch h
  | x :: ds, d, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ((Within.refl _).sepL).sepR
    · exact (offersAt_within h).sepR.sepR

/-- **`E` names slices of `D`**, in any order and number, and each slice has the length of its bytes
(which `offersAt D` has as a fact: `offersAt_len`). -/
structure Offered (D E : List DataPart) : Prop where
  len : ∀ d ∈ D, d.s.len.toNat = d.bytes.length
  mem : ∀ e ∈ E, e ∈ D

namespace Offered

variable {D E : List DataPart} {e : DataPart}

theorem tail (h : Offered D (e :: E)) : Offered D E :=
  ⟨h.len, fun x hx => h.mem x (List.mem_cons_of_mem _ hx)⟩

theorem size (h : Offered D (e :: E)) : e.s.len.toNat = e.bytes.length :=
  h.len e (h.mem e (List.mem_cons_self ..))

theorem vecBytes : ∀ {E}, Offered D E → Zig.vecBytes (partVecs E) = (E.map (·.bytes)).flatten.length
  | [], _ => rfl
  | _ :: _, h => by
    have ih := h.tail.vecBytes
    simp only [Zig.vecBytes, partVecs, List.map_cons, List.sum_cons, List.flatten_cons,
      List.length_append] at ih ⊢
    rw [ih, h.size]

private theorem bytes (h : Offered D (e :: E)) :
    Within (up (bytesAt e.s.ptr e.A e.S e.K (e.bytes.map wbyte).toArray)) (offersAt D) :=
  offersAt_within (h.mem e (List.mem_cons_self ..))

/-- A slice's bytes load. -/
theorem load (h : Offered D (e :: E)) (h0 : e.s.len ≠ 0) :
    FTotalTriple (offersAt D) (Zig.loadBytes e.s.ptr e.s.len.toNat 1)
      (fun x => ⟪x = (e.bytes.map wbyte).toArray⟫ ⋆ offersAt D) := by
  have hn : 0 < e.s.len.toNat := Nat.pos_of_ne_zero fun e => h0 (BitVec.eq_of_toNat_eq e)
  have hs : (e.bytes.map wbyte).toArray.size = e.s.len.toNat := by simp [h.size]
  have hload := FTotalTriple.loadBytes_bytesAt (q := e.s.ptr) (A := e.A) (S := e.S) (K := e.K)
    (bs := (e.bytes.map wbyte).toArray) (k := 0) (al := 1) hn (by omega) (Nat.mod_one _)
  rw [Int.ofNat_zero, Ptr.add_zero, Nat.zero_add, ← hs, Array.extract_size, hs] at hload
  exact hload.loadBytes_within h.bytes

theorem reads (h : Offered D (e :: E)) : ReadsPtr (offersAt D) e.s.ptr e.s.len.toNat := by
  have hs : (e.bytes.map wbyte).toArray.size = e.s.len.toNat := by simp [h.size]
  exact (hs ▸ ReadsPtr.of_owns OwnsPtr.bytesAt).of_within h.bytes

end Offered

/-! ### The buffers of a `readv` -/

/-- The table of the buffers `D`. -/
def bufVecs (D : List BufPart) : List (Ptr × BitVec 64) := D.map fun d => (d.s.ptr, d.s.len)

/-- The bytes of the buffers `D`, in blocks that the program can write (`buffersAt` without the
slices). -/
def rangesAt : List BufPart → FAssn
  | [] => FAssn.emp
  | d :: ds => ⟪d.K ≠ .constGlobal ∧ d.bytes.size = d.s.len.toNat⟫ ⋆
      (up (bytesAt d.s.ptr d.A d.S d.K d.bytes) ⋆ rangesAt ds)

/-- The buffers after `got` was stored over them, each filled before the next. -/
def fillParts : List BufPart → List UInt8 → List BufPart
  | [], _ => []
  | d :: ds, got =>
    { d with bytes := writeBytes d.bytes 0 (received (got.take d.s.len.toNat)) } ::
      fillParts ds (got.drop d.s.len.toNat)

theorem received_nil : received [] = #[] := by simp [received]

@[simp] theorem fillParts_nil : ∀ D, fillParts D [] = D
  | [] => rfl
  | d :: ds => by
    simp only [fillParts, List.take_nil, List.drop_nil, received_nil, fillParts_nil ds,
      writeBytes_empty (Nat.zero_le _)]

/-- The buffers stay where they are. -/
theorem fillParts_place : ∀ D got, (fillParts D got).map (·.place) = D.map (·.place)
  | [], _ => rfl
  | d :: ds, got => by simp only [fillParts, List.map_cons, fillParts_place ds]; rfl

/-- The first bytes of the filled buffers are the bytes received. -/
theorem bufferBytes_fillParts : ∀ (D : List BufPart) (got : List UInt8),
    (∀ d ∈ D, d.bytes.size = d.s.len.toNat) → got.length ≤ vecBytes (bufVecs D) →
    (bufferBytes (fillParts D got)).take got.length = got.map wbyte ∧
      (bufferBytes (fillParts D got)).length = vecBytes (bufVecs D)
  | [], got, _, h => by
    obtain rfl : got = [] := List.eq_nil_of_length_eq_zero (by simpa [vecBytes, bufVecs] using h)
    exact ⟨rfl, rfl⟩
  | d :: ds, got, hsz, h => by
    have hd := hsz d (List.mem_cons_self ..)
    have hv : vecBytes (bufVecs (d :: ds)) = d.s.len.toNat + vecBytes (bufVecs ds) := by
      simp [vecBytes, bufVecs]
    rw [hv] at h
    obtain ⟨ih, il⟩ := bufferBytes_fillParts ds (got.drop d.s.len.toNat)
      (fun x hx => hsz x (List.mem_cons_of_mem _ hx)) (by rw [List.length_drop]; omega)
    have hr : (received (got.take d.s.len.toNat)).toList = (got.take d.s.len.toNat).map wbyte := by
      rw [received_eq]; rfl
    have hrs : (received (got.take d.s.len.toNat)).size = Min.min d.s.len.toNat got.length := by
      rw [received_size, List.length_take]
    have hw : (writeBytes d.bytes 0 (received (got.take d.s.len.toNat))).toList =
        (got.take d.s.len.toNat).map wbyte ++
          d.bytes.toList.drop (Min.min d.s.len.toNat got.length) := by
      rw [writeBytes_eq]
      simp only [Array.toList_append, hr, hrs, Nat.zero_add, Array.toList_extract,
        List.extract_eq_take_drop, Nat.sub_self, List.take_zero, List.nil_append]
      congr 1
      exact List.take_of_length_le (by simp)
    have hb : bufferBytes (fillParts (d :: ds) got) =
        (writeBytes d.bytes 0 (received (got.take d.s.len.toNat))).toList ++
          bufferBytes (fillParts ds (got.drop d.s.len.toNat)) := by
      simp [bufferBytes, fillParts]
    have hl : (writeBytes d.bytes 0 (received (got.take d.s.len.toNat))).toList.length =
        d.s.len.toNat := by
      rw [hw]; simp only [List.length_append, List.length_map, List.length_take, List.length_drop,
        Array.length_toList]; omega
    refine ⟨?_, by rw [hb, List.length_append, hl, il, hv]⟩
    rw [hb]
    by_cases hg : got.length ≤ d.s.len.toNat
    · rw [List.take_append_of_le_length (by rw [hl]; exact hg), hw, Nat.min_eq_right hg,
        List.take_of_length_le hg, List.take_append_of_le_length (by simp)]
      exact List.take_of_length_le (by simp)
    · rw [List.take_append, List.take_of_length_le (by rw [hl]; omega), hl,
        show got.length - d.s.len.toNat = (got.drop d.s.len.toNat).length by simp, ih, hw,
        Nat.min_eq_left (by omega), List.drop_eq_nil_of_le (by simp [hd]), List.append_nil,
        ← List.map_append, List.take_append_drop]

/-! ### The host after a vectored request -/

/-- The return and the host after a `writev` that offers `buf`: no byte is no request. -/
def _root_.Zig.Env.Host.afterWritev (H : Host) (h : Handle) (buf : List UInt8) : BitVec 64 × Host :=
  if buf = [] then (0, H) else H.afterWrite h buf

/-- The answer and the host after a `readv` of at most `n` bytes: no byte is no request. -/
def _root_.Zig.Env.Host.afterReadv (H : Host) (h : Handle) (n : Nat) :
    Except IoError (List UInt8) × Host :=
  if n = 0 then (.ok [], H) else H.afterRead h n

/-! ### The rules on the host -/

namespace FTotalTriple

variable {P : FAssn}

/-- One iovec's length, and its base. -/
private theorem loadIovec {iov : Ptr} {vs : List (Ptr × BitVec 64)} (h : Within (vecsAt iov vs) P)
    {i : Nat} {v : Ptr × BitVec 64} (hv : vs[i]? = some v) :
    FTotalTriple P (Zig.load (BitVec 64) 8 ((iovAt iov i).add 8)) (fun x => ⟪x = v.2⟫ ⋆ P) ∧
      FTotalTriple P (Zig.load Ptr 8 (iovAt iov i)) (fun x => ⟪x = v.1⟫ ⋆ P) :=
  ⟨(FTotalTriple.load (by decide)).load_within ((vecsAt_within hv).2.trans h),
    (FTotalTriple.load (by decide)).load_within ((vecsAt_within hv).1.trans h)⟩

/-- The base of an empty iovec: read, not used. -/
private theorem skipBase {iov : Ptr} {vs : List (Ptr × BitVec 64)} (h : Within (vecsAt iov vs) P)
    {i : Nat} {v : Ptr × BitVec 64} (hv : vs[i]? = some v) :
    FTotalTriple P (loadDiscardBytes 8 8 (iovAt iov i)) (fun _ => P) :=
  of_run fun m r rF hh hp hs => by
    obtain ⟨u, m', r', hrun, -, -, hs'⟩ := (loadIovec h hv).2.runs hh hp hs
    obtain ⟨b, blk, o, ha, -, -, rfl⟩ := Proto.load_ok hrun
    exact ⟨(), _, r, loadDiscardBytes_read ha (noRace_of_singleThread hs.1.single _ _ _ _),
      hh.readAt _ _ _ _ _, hp, hs'⟩

theorem loadIovecs {iov : Ptr} {vs : List (Ptr × BitVec 64)} (h : Within (vecsAt iov vs) P) :
    ∀ k i room, i + k = vs.length → vecBytes (vs.drop i) ≤ room →
      FTotalTriple P (Env.Linux.loadIovecs iov i room k) (fun r => ⟪r = liveVecs (vs.drop i)⟫ ⋆ P)
  | 0, i, room, hi, _ => by
    rw [List.drop_eq_nil_of_le (by omega)]
    exact (ret (Q := fun r => ⟪r = []⟫ ⋆ P) []).pre fun _ hp => sep_lift.mpr ⟨rfl, hp⟩
  | k + 1, i, room, hi, hroom => by
    have hlt : i < vs.length := by omega
    have hv : vs[i]? = some vs[i] := List.getElem?_eq_getElem hlt
    rw [List.drop_eq_getElem_cons hlt] at hroom ⊢
    simp only [vecBytes, List.map_cons, List.sum_cons] at hroom
    unfold Env.Linux.loadIovecs
    refine (loadIovec h hv).1.bind fun len => .lift fun e => ?_
    subst e
    rw [ite_eq_right (by omega)]
    refine (loadIovecs h k (i + 1) (room - vs[i].2.toNat) (by omega)
      (by simp only [vecBytes]; omega)).bind fun rest => .lift fun e => ?_
    subst e
    rw [liveVecs_cons]
    by_cases h0 : vs[i].2 = 0
    · rw [ite_eq_left (show vs[i].2.toNat = 0 by rw [h0]; rfl), ite_eq_left h0]
      exact (skipBase h hv).bind fun _ =>
        (ret (Q := fun r => ⟪r = _⟫ ⋆ P) _).pre fun _ hp => sep_lift.mpr ⟨rfl, hp⟩
    · rw [ite_eq_right (show ¬ vs[i].2.toNat = 0 from fun e => h0 (BitVec.eq_of_toNat_eq e)),
        ite_eq_right h0]
      refine (loadIovec h hv).2.bind fun base => .lift fun e => ?_
      subst e
      exact (ret (Q := fun r => ⟪r = _⟫ ⋆ P) _).pre fun _ hp => sep_lift.mpr ⟨rfl, hp⟩

theorem gather {D : List DataPart} : ∀ {E}, Offered D E →
    FTotalTriple (offersAt D) (Env.Linux.gather (liveVecs (partVecs E)))
      (fun r => ⟪r = (E.map (·.bytes)).flatten.map wbyte⟫ ⋆ offersAt D)
  | [], _ => (ret (Q := fun r => ⟪r = []⟫ ⋆ offersAt D) []).pre fun _ hp => sep_lift.mpr ⟨rfl, hp⟩
  | e :: E, h => by
    rw [partVecs, List.map_cons, liveVecs_cons]
    by_cases h0 : e.s.len = 0
    · have he : e.bytes = [] := List.eq_nil_of_length_eq_zero (by rw [← h.size, h0]; rfl)
      rw [ite_eq_left h0, List.map_cons, he]
      exact gather h.tail
    · rw [ite_eq_right h0]
      unfold Env.Linux.gather
      refine (h.load h0).bind fun bs => .lift fun e => (gather h.tail).bind fun r => .lift fun e' => ?_
      subst e e'
      exact (ret (Q := fun r => ⟪r = _⟫ ⋆ offersAt D) _).pre fun _ hp => sep_lift.mpr ⟨by simp, hp⟩

/-- **The write claim of an owned range**: one recorded access, and the bytes stay. -/
theorem claimRange_bytesAt {q : Ptr} {A S : Nat} {K : BlockKind} {bs : Array Byte} (hn : 0 < bs.size)
    (hK : K ≠ .constGlobal) :
    FTotalTriple (up (bytesAt q A S K bs)) (External.claimRange q bs.size .write)
      (fun _ => up (bytesAt q A S K bs)) :=
  of_run fun m r rF hh hp hs => by
    obtain ⟨b, blk, hacc, -, hKn, -⟩ := hh.bytesAt_access (k := 0) (al := 1) hp hn (by omega)
      (Nat.mod_one _)
    rw [Int.ofNat_zero, Ptr.add_zero] at hacc
    have hK' : blk.kind ≠ .constGlobal := fun e => hK (by
      have h : K.norm = .constGlobal := by rw [← hKn, e]; rfl
      cases K <;> simp_all [BlockKind.norm])
    exact ⟨(), _, r, External.claimRange_run hacc (fun h => absurd h hK')
      (fun _ => noRace_of_singleThread hs.1.single _ _ _ _), hh.readAt _ _ _ _ _, hp,
      hs.readAt _ _ _ _ _⟩

theorem claimRanges : ∀ D, FTotalTriple (rangesAt D) (Env.Linux.claimRanges (liveVecs (bufVecs D)))
    (fun _ => rangesAt D)
  | [] => ret (Q := fun _ => rangesAt []) ()
  | d :: ds => .lift fun ⟨hK, hsz⟩ => by
    have back : ∀ r, (up (bytesAt d.s.ptr d.A d.S d.K d.bytes) ⋆ rangesAt ds) r → rangesAt (d :: ds) r :=
      fun _ h => sep_lift.mpr ⟨⟨hK, hsz⟩, h⟩
    rw [bufVecs, List.map_cons, liveVecs_cons]
    by_cases h0 : d.s.len = 0
    · rw [ite_eq_left h0]
      exact ((claimRanges ds).frame.conseq (fun _ => sep_comm) fun _ _ => sep_comm).post fun _ => back
    · rw [ite_eq_right h0]
      have hn : 0 < d.s.len.toNat := Nat.pos_of_ne_zero fun e => h0 (BitVec.eq_of_toNat_eq e)
      unfold Env.Linux.claimRanges
      rw [← hsz]
      exact (claimRange_bytesAt (by omega) hK).frame.bind fun _ =>
        ((claimRanges ds).frame.conseq (fun _ => sep_comm) fun _ _ => sep_comm).post fun _ => back

/-- The received bytes, stored over the buffers. -/
theorem scatter : ∀ (D : List BufPart) (got : List UInt8), got.length ≤ vecBytes (bufVecs D) →
    FTotalTriple (rangesAt D) (Env.Linux.scatter (liveVecs (bufVecs D)) got)
      (fun _ => rangesAt (fillParts D got))
  | [], got, h => by
    obtain rfl : got = [] := List.eq_nil_of_length_eq_zero (by simpa [vecBytes, bufVecs] using h)
    exact ret (Q := fun _ => rangesAt []) ()
  | d :: ds, got, h => .lift fun ⟨hK, hsz⟩ => by
    by_cases hg : got = []
    · subst hg
      have e : ∀ iovs, Env.Linux.scatter iovs [] = Pure.pure () := fun iovs => by cases iovs <;> rfl
      rw [fillParts_nil, e]
      exact (ret (Q := fun _ => rangesAt (d :: ds)) ()).pre fun _ h => sep_lift.mpr ⟨⟨hK, hsz⟩, h⟩
    have hv : vecBytes (bufVecs (d :: ds)) = d.s.len.toNat + vecBytes (bufVecs ds) := by
      simp [vecBytes, bufVecs]
    rw [hv] at h
    have ih := scatter ds (got.drop d.s.len.toNat) (by rw [List.length_drop]; omega)
    have hrs : (received (got.take d.s.len.toNat)).size = Min.min d.s.len.toNat got.length := by
      rw [received_size, List.length_take]
    have hsz' : (writeBytes d.bytes 0 (received (got.take d.s.len.toNat))).size = d.s.len.toNat := by
      rw [writeBytes_size _ _ _ (by omega), hsz]
    have back : ∀ r, (up (bytesAt d.s.ptr d.A d.S d.K
        (writeBytes d.bytes 0 (received (got.take d.s.len.toNat)))) ⋆
        rangesAt (fillParts ds (got.drop d.s.len.toNat))) r → rangesAt (fillParts (d :: ds) got) r :=
      fun _ h => sep_lift.mpr ⟨⟨hK, hsz'⟩, h⟩
    rw [bufVecs, List.map_cons, liveVecs_cons]
    by_cases h0 : d.s.len = 0
    · rw [ite_eq_left h0]
      have e0 : d.s.len.toNat = 0 := by rw [h0]; rfl
      simp only [e0, List.take_zero, List.drop_zero, received_nil, writeBytes_empty (Nat.zero_le _)] at back ih ⊢
      exact (ih.frame.conseq (fun _ => sep_comm) fun _ _ => sep_comm).post fun _ => back
    · rw [ite_eq_right h0]
      have hn : 0 < d.s.len.toNat := Nat.pos_of_ne_zero fun e => h0 (BitVec.eq_of_toNat_eq e)
      have hgl : 0 < got.length := List.length_pos_iff.mpr hg
      unfold Env.Linux.scatter
      rw [ite_eq_right (by simpa using hg)]
      have hst := storeBytes_bytesAt (q := d.s.ptr) (A := d.A) (S := d.S) (K := d.K) (bs := d.bytes)
        (k := 0) (al := 1) (bs' := received (got.take d.s.len.toNat)) (by omega) (by omega)
        (Nat.mod_one _) hK
      rw [Int.ofNat_zero, Ptr.add_zero] at hst
      exact hst.frame.bind fun _ =>
        (ih.frame.conseq (fun _ => sep_comm) fun _ _ => sep_comm).post fun _ => back

variable {H H' : Host} {errs : List IoError} {fd : BitVec 32} {h : Handle}

/-- A step that only asks the host. -/
theorem of_request {α : Type} {cmd : MemM α} {v : α}
    (hrun : ∀ m : Mem, m.host = H → cmd.run m = Pure.pure (v, m.hostStep H')) :
    FTotalTriple (hostOwn H) cmd (fun x => ⟪x = v⟫ ⋆ hostOwn H') :=
  of_run fun m r rF hh hp hs => by
    obtain ⟨r₂, hb₂, rfl⟩ := envOwn_sep_elim (sep_emp.mpr hp)
    exact ⟨_, _, _, hrun m (hh.env (sep_emp.mpr hp)), (hh.putEnv (k := .host) H').leaveSc true,
      sep_lift.mpr ⟨rfl, sep_emp.mp (envOwn_sep_intro hb₂)⟩, (hs.putEnv .host H').leaveSc true⟩

theorem opened (hfd : handle? fd = some h) (ho : H.ops.isOpen H.env h = true) :
    FTotalTriple (hostOwn H) (Env.Linux.opened fd) (fun x => ⟪x = h⟫ ⋆ hostOwn H) :=
  of_run fun m r rF hh hp hs => by
    have hH : m.host = H := hh.env (sep_emp.mpr hp)
    exact ⟨h, m, r, opened_run ⟨hfd, by rw [hH]; exact ho⟩, hh, sep_lift.mpr ⟨rfl, hp⟩, hs⟩

/-- The table, then the bytes that it names. -/
theorem gatherAll {iov : Ptr} {n : Nat} {D E : List DataPart} (hO : Offered D E) (hlen : E.length = n)
    (hsum : (E.map (·.bytes)).flatten.length ≤ iovByteLimit) :
    FTotalTriple (vecsAt iov (partVecs E) ⋆ offersAt D)
      (Env.Linux.loadIovecs iov 0 iovByteLimit n >>= Env.Linux.gather)
      (fun r => ⟪r = (E.map (·.bytes)).flatten.map wbyte⟫ ⋆
        (vecsAt iov (partVecs E) ⋆ offersAt D)) := by
  refine (loadIovecs (.refl _) n 0 _ (by simpa [partVecs] using hlen.symm)
    (by simpa [hO.vecBytes] using hsum)).frame.bind fun _ => .pre (.lift fun e => ?_)
      fun _ hq => sep_assoc hq
  subst e
  rw [List.drop_zero]
  exact (gather hO).frame.conseq (fun _ hq => sep_comm hq) fun _ _ hq =>
    sep_mono_right (fun _ hq => sep_comm hq) (sep_assoc hq)

/-- The request for gathered bytes `buf`. -/
theorem _root_.Zig.Env.Linux.writevSend_file {bytes : List Byte} {buf : List UInt8}
    (hC : Contract H.ops errs) (ho : H.ops.isOpen H.env h = true) (hb : byteValues? bytes = some buf)
    (m : Mem) (hm : m.host = H) :
    (writevSend h bytes).run m =
      Pure.pure ((H.afterWritev h buf).1, m.hostStep (H.afterWritev h buf).2) := by
  subst hm
  by_cases h0 : bytes = []
  · subst h0
    obtain rfl : buf = [] := (Option.some.inj hb).symm
    exact writevSend_nil h m
  · have hbuf : buf ≠ [] := by
      rintro rfl
      cases bytes with
      | nil => exact h0 rfl
      | cons b bs => cases b <;> simp [byteValues?] at hb
    rw [Host.afterWritev, ite_eq_right hbuf]
    exact writevSend_run h0 hb fun n hn => hC.writeProgress _ h buf n _ ho hbuf (Prod.ext hn rfl)

/-- **`writev` of the slices `E`** on an open handle: one request for their bytes in order, the result
and the host after it (`Host.afterWritev`). The table and the bytes stay. -/
theorem writev_hostOwn {iov : Ptr} {c : BitVec 64} {D E : List DataPart} (hC : Contract H.ops errs)
    (hfd : handle? fd = some h) (ho : H.ops.isOpen H.env h = true) (hO : Offered D E)
    (hlen : E.length = c.toNat) (hmax : c.toNat ≤ iovMax)
    (hsum : (E.map (·.bytes)).flatten.length ≤ iovByteLimit) :
    FTotalTriple (hostOwn H ⋆ (vecsAt iov (partVecs E) ⋆ offersAt D)) (Env.Linux.writev (fd, iov, c))
      (fun v => ⟪v = (H.afterWritev h (E.map (·.bytes)).flatten).1⟫ ⋆
        (hostOwn (H.afterWritev h (E.map (·.bytes)).flatten).2 ⋆
          (vecsAt iov (partVecs E) ⋆ offersAt D))) := by
  rw [writev_eq]
  refine (opened hfd ho).frame.bind fun x => .pre (.lift fun e => ?_) fun _ hq => sep_assoc hq
  rw [e, ite_eq_right (by omega)]
  refine ((gatherAll hO hlen hsum).frame.pre fun _ hq => sep_comm hq).bind fun bytes =>
    .pre (.lift fun e => ?_) fun _ hq => sep_assoc hq
  subst e
  exact (of_request (writevSend_file hC ho (byteValues?_map _))).frame.conseq (fun _ hq => sep_comm hq)
    fun _ _ hq => sep_assoc hq

/-- **`readv` into owned buffers** on an open handle of a host that meets ENV-01's contract: one
request for as many bytes as the buffers have, the raw return (`readRet`), the host after it
(`Host.afterReadv`), and the received bytes stored over the buffers in order. The table stays. -/
theorem readv_hostOwn {iov : Ptr} {c : BitVec 64} {D : List BufPart} (hC : Contract H.ops errs)
    (hfd : handle? fd = some h) (ho : H.ops.isOpen H.env h = true)
    (hT : Within (vecsAt iov (bufVecs D)) P) (hlen : D.length = c.toNat) (hmax : c.toNat ≤ iovMax)
    (hsum : vecBytes (bufVecs D) ≤ iovByteLimit) :
    FTotalTriple (hostOwn H ⋆ (P ⋆ rangesAt D)) (Env.Linux.readv (fd, iov, c))
      (fun v => ⟪v = readRet (H.afterReadv h (vecBytes (bufVecs D))).1⟫ ⋆
        (hostOwn (H.afterReadv h (vecBytes (bufVecs D))).2 ⋆
          (P ⋆ rangesAt (fillParts D (readGot (H.afterReadv h (vecBytes (bufVecs D))).1))))) := by
  rw [readv_eq]
  refine (opened hfd ho).frame.bind fun x => .pre (.lift fun e => ?_) fun _ hq => sep_assoc hq
  rw [e, ite_eq_right (by omega)]
  have hR : FTotalTriple (P ⋆ rangesAt D) (readRanges iov c.toNat)
      (fun r => ⟪r = liveVecs (bufVecs D)⟫ ⋆ (P ⋆ rangesAt D)) := by
    unfold readRanges
    refine ((loadIovecs hT c.toNat 0 _ (by simp [bufVecs, hlen]) (by simpa using hsum)).frame).bind
      fun r => .pre (.lift fun e => ?_) fun _ hq => sep_assoc hq
    subst e
    rw [List.drop_zero]
    exact ((claimRanges D).frame.conseq (fun _ => sep_comm) fun _ _ => sep_comm).bind fun _ =>
      (ret (Q := fun r => ⟪r = _⟫ ⋆ _) _).pre fun _ hq => sep_lift.mpr ⟨rfl, hq⟩
  refine (hR.frame.pre fun _ hq => sep_comm hq).bind fun r =>
    .pre (.lift fun e => ?_) fun _ hq => sep_assoc hq
  subst e
  rw [liveVecs_sum]
  by_cases h0 : vecBytes (bufVecs D) = 0
  · rw [ite_eq_left h0, Host.afterReadv, ite_eq_left h0]
    simp only [readGot, fillParts_nil]
    exact (of_request (H := H) (H' := H) (v := (0 : BitVec 64)) fun m hm => by subst hm; rfl).frame.conseq
      (fun _ hq => sep_comm hq) fun _ _ hq => sep_assoc hq
  rw [ite_eq_right h0, Host.afterReadv, ite_eq_right h0]
  have hle := readGot_le hC ho (vecBytes (bufVecs D))
  refine ((of_request (H := H) (H' := (H.afterRead h (vecBytes (bufVecs D))).2)
    (v := (H.afterRead h (vecBytes (bufVecs D))).1) (cmd := readvAsk h (vecBytes (bufVecs D)))
    fun m hm => by subst hm; rfl).frame.pre fun _ hq => sep_comm hq).bind fun r =>
      .pre (.lift fun e => ?_) fun _ hq => sep_assoc hq
  subst e
  revert hle
  generalize (H.afterRead h (vecBytes (bufVecs D))).1 = r
  intro hle
  cases r with
  | error e =>
    simp only [readGot, fillParts_nil]
    exact (ret (Q := fun v => ⟪v = _⟫ ⋆ _) _).pre fun _ hq => sep_lift.mpr ⟨rfl, hq⟩
  | ok got =>
    refine (((scatter D got hle).frame (R := hostOwn (H.afterRead h (vecBytes (bufVecs D))).2 ⋆ P)).pre
      fun r hq => ?_).bind fun _ => (ret (Q := fun v => ⟪v = _⟫ ⋆ _) _).pre fun r hq =>
        sep_lift.mpr ⟨rfl, ?_⟩
    · exact sep_comm (sep_assoc' hq)
    · exact sep_assoc (sep_comm hq)

end FTotalTriple

/-! ## In a thread -/

namespace ThreadLocal

variable {P : FAssn}

theorem loadIovecs {iov : Ptr} {vs : List (Ptr × BitVec 64)} (h : Within (vecsAt iov vs) P) :
    ∀ k i room, i + k = vs.length → vecBytes (vs.drop i) ≤ room →
      ThreadLocal P (Env.Linux.loadIovecs iov i room k)
  | 0, _, _, _, _ => ThreadLocal.pure _
  | k + 1, i, room, hi, hroom => by
    have hlt : i < vs.length := by omega
    have hv : vs[i]? = some vs[i] := List.getElem?_eq_getElem hlt
    rw [List.drop_eq_getElem_cons hlt] at hroom
    simp only [vecBytes, List.map_cons, List.sum_cons] at hroom
    have hr {q : Ptr} {T : Type} [Enc T] {x : T} (hx : Within (up (pts q 8 x)) (vecsAt iov vs)) :
        ReadsPtr P q (Enc.size T) := (ReadsPtr.of_owns OwnsPtr.pts).of_within (hx.trans h)
    unfold Env.Linux.loadIovecs
    refine bind_of (loadOwned (hr (vecsAt_within hv).2)) (FTotalTriple.loadIovec h hv).1.1
      fun len => .lift fun e => ?_
    subst e
    rw [ite_eq_right (by omega)]
    refine bind_of (loadIovecs h k (i + 1) _ (by omega) (by simp only [vecBytes]; omega))
      (FTotalTriple.loadIovecs h k (i + 1) _ (by omega) (by simp only [vecBytes]; omega)).1
      fun rest => .lift fun _ => ite (fun _ => bind_of (ThreadLocal.loadDiscardBytes
        (hr (vecsAt_within hv).1)) (FTotalTriple.skipBase h hv).1 fun _ => ThreadLocal.pure _) fun _ => ?_
    exact bind_of (loadOwned (hr (vecsAt_within hv).1)) (FTotalTriple.loadIovec h hv).2.1
      fun _ => ThreadLocal.pure _

theorem gather {D : List DataPart} : ∀ {E}, Offered D E →
    ThreadLocal (offersAt D) (Env.Linux.gather (liveVecs (partVecs E)))
  | [], _ => ThreadLocal.pure _
  | e :: E, h => by
    rw [partVecs, List.map_cons, liveVecs_cons]
    by_cases h0 : e.s.len = 0
    · rw [ite_eq_left h0]; exact gather h.tail
    · rw [ite_eq_right h0]
      unfold Env.Linux.gather
      exact bind_of (loadBytesOwned h.reads) (h.load h0).1 fun _ => .lift fun _ =>
        bind_of (gather h.tail) (FTotalTriple.gather h.tail).1 fun _ => ThreadLocal.pure _

/-- **The write claim of an owned range** is local: no other thread's access of it is unordered with
the claim. -/
theorem claimRange {p : Ptr} {n : Nat} (hown : OwnsPtr P p n) :
    ThreadLocal P (External.claimRange p n .write) := by
  refine intro fun m r rF hh hp hc ho => ⟨?_, fun v m₀ e => ?_⟩
  · unfold External.claimRange
    refine RunFp.get_bind rfl (RunFp.bind (RunFp.lift _) fun x m₁ h => ?_)
    obtain ⟨b, blk, o⟩ := x
    obtain ⟨ha, rfl⟩ := Proto.MemM.lift_ok h
    obtain ⟨hpb, rfl, -⟩ := access_at (Proto.access_pure ha)
    obtain ⟨h1, h2⟩ := noRace_owned (k := .write) hc ho (hown b hpb r hp)
    exact RunFp.recordAccessIn h1 h2
  · obtain ⟨b, blk, o, ha, hw, -, rfl⟩ := External.claimRange_ok e
    obtain ⟨hpb, rfl, hblk, hb⟩ := access_at ha
    refine ⟨Mem.readAt_cases (P := (FStepIn rF.owned m.noFp · _)) (.refl _ _)
      (.recordAt (m := m.noFp) hc.1 hh.erase_disj_owned (hown b hpb r hp) hb
        fun _ ⟨blk', h1, h2⟩ => ?_), fun _ _ _ h => ?_⟩
    · rw [hblk] at h1; cases h1; cases hw h2
    · rwa [Mem.heap_readAt] at h

/-- The bytes of a buffer are owned. -/
private theorem owns {q : Ptr} {A S n : Nat} {K : BlockKind} {bs : Array Byte} (hn : n ≤ bs.size) :
    OwnsPtr (up (bytesAt q A S K bs)) q n :=
  fun b hb r hr x h1 h2 => OwnsPtr.bytesAt b hb r hr x h1 (by omega)

theorem claimRanges : ∀ D, ThreadLocal (rangesAt D) (Env.Linux.claimRanges (liveVecs (bufVecs D)))
  | [] => ThreadLocal.pure _
  | d :: ds => .lift fun ⟨hK, hsz⟩ => by
    rw [bufVecs, List.map_cons, liveVecs_cons]
    by_cases h0 : d.s.len = 0
    · rw [ite_eq_left h0]; exact (claimRanges ds).frameL
    · rw [ite_eq_right h0]
      have hn : 0 < d.s.len.toNat := Nat.pos_of_ne_zero fun e => h0 (BitVec.eq_of_toNat_eq e)
      unfold Env.Linux.claimRanges
      rw [← hsz]
      exact bind_of (claimRange (owns (Nat.le_refl _))).frame
        (FTotalTriple.claimRange_bytesAt (by omega) hK).frame.1 fun _ => (claimRanges ds).frameL

theorem scatter : ∀ (D : List BufPart) (got : List UInt8),
    ThreadLocal (rangesAt D) (Env.Linux.scatter (liveVecs (bufVecs D)) got)
  | [], got => by
    show ThreadLocal _ (Env.Linux.scatter [] got)
    unfold Env.Linux.scatter
    exact ite (fun _ => ThreadLocal.pure _) fun _ => ThreadLocal.throw _
  | d :: ds, got => .lift fun ⟨hK, hsz⟩ => by
    rw [bufVecs, List.map_cons, liveVecs_cons]
    by_cases h0 : d.s.len = 0
    · rw [ite_eq_left h0]; exact (scatter ds got).frameL
    rw [ite_eq_right h0]
    have hn : 0 < d.s.len.toNat := Nat.pos_of_ne_zero fun e => h0 (BitVec.eq_of_toNat_eq e)
    unfold Env.Linux.scatter
    refine ite (fun _ => ThreadLocal.pure _) fun hg => ?_
    have hgl : 0 < got.length := List.length_pos_iff.mpr (by simpa using hg)
    have hrs : (received (got.take d.s.len.toNat)).size = Min.min d.s.len.toNat got.length := by
      rw [received_size, List.length_take]
    have hst := FTotalTriple.storeBytes_bytesAt (q := d.s.ptr) (A := d.A) (S := d.S) (K := d.K)
      (bs := d.bytes) (k := 0) (al := 1) (bs' := received (got.take d.s.len.toNat)) (by omega)
      (by omega) (Nat.mod_one _) hK
    rw [Int.ofNat_zero, Ptr.add_zero] at hst
    exact bind_of (ThreadLocal.storeBytes (owns (Nat.le_trans (Nat.le_of_eq hrs) (by omega)))).frame hst.frame.1 fun _ =>
      (scatter ds _).frameL

variable {H : Host} {errs : List IoError} {fd : BitVec 32} {h : Handle}

/-- The run of a request on an open handle, after the handle. -/
private theorem of_opened {α : Type} {f : Handle → MemM α} (hfd : handle? fd = some h)
    (ho : H.ops.isOpen H.env h = true) (hl : ThreadLocal (hostOwn H ⋆ P) (f h)) :
    ThreadLocal (hostOwn H ⋆ P) (Env.Linux.opened fd >>= f) :=
  of_run (fun _ hr => ⟨_, hr⟩) (fun m hm => by
    rw [StateT.run_bind, opened_run ⟨hfd, by rw [hm]; exact ho⟩, pure_bind]) hl

/-- **`writev` is local** to the thread that holds the host, the table and a read of the bytes. -/
theorem env_writev {iov : Ptr} {c : BitVec 64} {D E : List DataPart} (hC : Contract H.ops errs)
    (hfd : handle? fd = some h) (ho : H.ops.isOpen H.env h = true)
    (hO : Offered D E) (hlen : E.length = c.toNat) (hmax : c.toNat ≤ iovMax)
    (hsum : (E.map (·.bytes)).flatten.length ≤ iovByteLimit) :
    ThreadLocal (hostOwn H ⋆ (vecsAt iov (partVecs E) ⋆ offersAt D)) (Env.Linux.writev (fd, iov, c)) := by
  rw [writev_eq]
  refine of_opened hfd ho ?_
  rw [ite_eq_right (by omega)]
  have hl : 0 + c.toNat = (partVecs E).length := by simpa [partVecs] using hlen.symm
  have hv : vecBytes ((partVecs E).drop 0) ≤ iovByteLimit := by simpa [hO.vecBytes] using hsum
  have hg : ThreadLocal (vecsAt iov (partVecs E) ⋆ offersAt D)
      (Env.Linux.loadIovecs iov 0 iovByteLimit c.toNat >>= Env.Linux.gather) :=
    bind_of (loadIovecs (.refl _) _ _ _ hl hv).frame
      (FTotalTriple.loadIovecs (.refl _) _ _ _ hl hv).frame.1
      fun r => .pre (.lift fun e => by subst e; exact (gather hO).frameL) fun _ hq => sep_assoc hq
  refine bind_of hg.frameL ((FTotalTriple.gatherAll hO hlen hsum).frame.pre
    fun _ hq => sep_comm hq).1 fun bytes => .pre (.lift fun e => ?_) fun _ hq => sep_assoc hq
  subst e
  exact (of_hostStep (R := vecsAt iov (partVecs E) ⋆ offersAt D) (H' := (H.afterWritev h (E.map (·.bytes)).flatten).2)
    (c := Pure.pure (H.afterWritev h (E.map (·.bytes)).flatten).1)
    (writevSend_file hC ho (byteValues?_map _)) (ThreadLocal.pure _)).pre fun _ hq => sep_comm hq

/-- **`readv` is local** to the thread that holds the host, the table and the buffers. -/
theorem env_readv {iov : Ptr} {c : BitVec 64} {D : List BufPart} (hfd : handle? fd = some h)
    (ho : H.ops.isOpen H.env h = true) (hT : Within (vecsAt iov (bufVecs D)) P)
    (hlen : D.length = c.toNat) (hmax : c.toNat ≤ iovMax)
    (hsum : vecBytes (bufVecs D) ≤ iovByteLimit) :
    ThreadLocal (hostOwn H ⋆ (P ⋆ rangesAt D)) (Env.Linux.readv (fd, iov, c)) := by
  have hl : 0 + c.toNat = (bufVecs D).length := by simpa [bufVecs] using hlen.symm
  rw [readv_eq]
  refine of_opened hfd ho ?_
  rw [ite_eq_right (by omega)]
  unfold readRanges
  simp only [bind_assoc, pure_bind]
  refine bind_of (loadIovecs hT _ _ _ hl (by simpa using hsum)).frame.frameL
    (((FTotalTriple.loadIovecs hT _ _ _ hl (by simpa using hsum)).frame.frame.pre
      fun _ hq => sep_comm hq)).1 fun r => .pre (.lift fun e => ?_)
        fun _ hq => sep_assoc (sep_mono_left (fun _ hq => sep_assoc hq) hq)
  subst e
  rw [List.drop_zero, liveVecs_sum]
  refine bind_of ((claimRanges D).frameL.frame) (((FTotalTriple.claimRanges D).frame.conseq
    (fun _ => sep_comm) fun _ _ => sep_comm).frame).1 fun _ => ?_
  refine ThreadLocal.pre (ite (fun _ => ?_) fun _ => ?_) fun _ hq => sep_comm hq
  · exact of_hostStep (H' := H) (c := Pure.pure 0) (fun m hm => by subst hm; rfl) (ThreadLocal.pure _)
  refine of_hostStep (H' := (H.afterRead h (vecBytes (bufVecs D))).2)
    (c := match (H.afterRead h (vecBytes (bufVecs D))).1 with
      | .error e => Pure.pure (errReturn e)
      | .ok bytes => Env.Linux.scatter (liveVecs (bufVecs D)) bytes >>= fun _ =>
        Pure.pure (BitVec.ofNat 64 bytes.length)) (fun m hm => by subst hm; rfl) ?_
  cases (H.afterRead h (vecBytes (bufVecs D))).1 with
  | error e => exact ThreadLocal.pure _
  | ok got => exact (map (scatter D got) _).frameL.frameL

end ThreadLocal

/-! ## On an open file of a shared host -/

namespace Env

/-- What a `writev` of `buf` returns as `v`, and what it leaves of the file's log `l`: the first `n`
bytes accepted, at least one if any was offered, or an error of `errs` and nothing accepted. -/
def FileSent (errs : List IoError) (buf : List UInt8) (l l' : FileLog) (v : BitVec 64) : Prop :=
  (∃ n, v = BitVec.ofNat 64 n ∧ n ≤ buf.length ∧ (buf ≠ [] → 0 < n) ∧
    l' = { l with wrote := l.wrote ++ buf.take n }) ∨
  ∃ e ∈ errs, v = errReturn e ∧ l' = l

/-- What a `readv` of at most `max` bytes returns as `v`, and what it leaves of the file's log `l`: the
bytes `got` delivered (none at the end of the file), or an error of `errs` and nothing delivered. -/
def FileReceived (errs : List IoError) (max : Nat) (got : List UInt8) (l l' : FileLog)
    (v : BitVec 64) : Prop :=
  got.length ≤ max ∧ l' = { l with read := l.read ++ got } ∧
    (v = BitVec.ofNat 64 got.length ∨ got = [] ∧ ∃ e ∈ errs, v = errReturn e)

variable {H : Host} {errs : List IoError} {h : Handle}

theorem Host.afterWritev_file (hC : Contract H.ops errs) (ho : H.ops.isOpen H.env h = true)
    (buf : List UInt8) : FileRequest errs h H (H.afterWritev h buf).2 ∧
      FileSent errs buf (fileLog h H.log) (fileLog h (H.afterWritev h buf).2.log)
        (H.afterWritev h buf).1 := by
  unfold Host.afterWritev
  by_cases h0 : buf = []
  · rw [ite_eq_left h0]
    exact ⟨.refl hC, .inl ⟨0, rfl, Nat.zero_le _, fun h => absurd h0 h, by simp⟩⟩
  rw [ite_eq_right h0]
  have hops := Host.afterWrite_ops H h buf
  have hopen := Host.afterWrite_isOpen hC ho buf
  cases hw : H.ops.write H.env h buf with | mk r s' => ?_
  cases r with
  | ok n =>
    have hlog := Host.afterWrite_log_ok (H := H) (h := h) (b := buf) (n := n) (by rw [hw])
    obtain ⟨hpos, hle⟩ := hC.writeProgress H.env h buf n s' ho h0 hw
    refine ⟨.of_event hC hops hopen hlog fun h' hne l => ite_eq_right (Ne.symm hne), .inl ⟨n, ?_, hle,
      fun _ => hpos, ?_⟩⟩
    · unfold Host.afterWrite; rw [hw]
    · rw [hlog, fileLog_append]; exact ite_eq_left rfl
  | error e =>
    have hlog := Host.afterWrite_log_err (H := H) (h := h) (b := buf) (e := e) (by rw [hw])
    refine ⟨.of_event hC hops hopen hlog fun _ _ _ => rfl, .inr ⟨e,
      hC.writeError H.env h buf e s' ho hw, ?_, ?_⟩⟩
    · unfold Host.afterWrite; rw [hw]
    · rw [hlog, fileLog_append]; rfl

theorem Host.afterReadv_file (hC : Contract H.ops errs) (ho : H.ops.isOpen H.env h = true)
    (n : Nat) : FileRequest errs h H (H.afterReadv h n).2 ∧
      FileReceived errs n (readGot (H.afterReadv h n).1) (fileLog h H.log)
        (fileLog h (H.afterReadv h n).2.log) (readRet (H.afterReadv h n).1) := by
  unfold Host.afterReadv
  by_cases h0 : n = 0
  · rw [ite_eq_left h0]
    exact ⟨.refl hC, Nat.zero_le _, by simp [readGot], .inl rfl⟩
  rw [ite_eq_right h0]
  have hops := Host.afterRead_ops H h n
  have hopen := Host.afterRead_isOpen hC ho n
  have hle := readGot_le hC ho n
  cases hr : (H.afterRead h n).1 with
  | ok got =>
    have hlog := Host.afterRead_log_ok hr
    rw [hr] at hle
    refine ⟨.of_event hC hops hopen hlog fun h' hne l => ite_eq_right (Ne.symm hne), hle, ?_, .inl rfl⟩
    rw [hlog, fileLog_append]; exact ite_eq_left rfl
  | error e =>
    have hlog := Host.afterRead_log_err hr
    refine ⟨.of_event hC hops hopen hlog fun _ _ _ => rfl, Nat.zero_le _, ?_,
      .inr ⟨rfl, e, Host.afterRead_mem_errs hC ho hr, rfl⟩⟩
    rw [hlog, fileLog_append]; simp [readGot, fileStep]

end Env

section Files

variable {P : FAssn} {errs : List IoError} {γ : Nat} {fd : BitVec 32} {l : FileLog} {iov : Ptr}
  {c : BitVec 64}

variable {D E : List DataPart} {B : List BufPart}

/-- What `writev_hostFiles` needs of the slices, from a resource that has their bytes. -/
private theorem offered_of (hE : ∀ e ∈ E, e ∈ D) {r : Res}
    (hp : ((hostFiles errs γ ⋆ openFile γ fd l) ⋆ (vecsAt iov (partVecs E) ⋆ offersAt D)) r) :
    Offered D E :=
  have ⟨_, _, _, _, _, _, _, _, _, _, ho⟩ := hp
  ⟨offersAt_len ho, hE⟩

/-- **`writev` of the parts `E` of the program's slices `D`** to an open file, in one request: the
file's log grows by the accepted bytes (`FileSent`), and every other file keeps its own. `E` may name
a slice twice (a splat) or leave one out. -/
@[fsym] theorem FTotalTriple.writev_hostFiles (hlen : E.length = c.toNat)
    (hE : ∀ e ∈ E, e ∈ D) (hmax : c.toNat ≤ 1024)
    (hsum : (E.map (·.bytes)).flatten.length ≤ 2 ^ 63 - 1) :
    FTotalTriple ((hostFiles errs γ ⋆ openFile γ fd l) ⋆ (vecsAt iov (partVecs E) ⋆ offersAt D))
      (Env.Linux.writev (fd, iov, c))
      (fun v => FAssn.ex fun l' : FileLog => (hostFiles errs γ ⋆ openFile γ fd l') ⋆
        (⟪FileSent errs (E.map (·.bytes)).flatten l l' v⟫ ⋆
          (vecsAt iov (partVecs E) ⋆ offersAt D))) := by
  refine FTotalTriple.pre (.lift fun hO => ?_) fun r hp => sep_lift.mpr ⟨offered_of hE hp, hp⟩
  refine .of_hostFiles (Q := fun v l' => ⟪FileSent errs _ l l' v⟫ ⋆ _) fun H h hC hfd ho hl =>
    (writev_hostOwn hC hfd ho hO hlen hmax hsum).post fun v r hq => ?_
  obtain ⟨hv, hq⟩ := sep_lift.mp hq
  obtain ⟨hR, hS⟩ := Host.afterWritev_file hC ho (E.map (·.bytes)).flatten
  rw [hl] at hS
  exact ⟨_, sep_lift.mpr ⟨hR, sep_mono_right (fun _ hq => sep_lift.mpr ⟨hv ▸ hS, hq⟩) hq⟩⟩

/-- The same call is local to the thread that holds the rule's precondition. A provider for a whole
precondition has a variable there, so the precondition is an equation. -/
@[fsym_provider] theorem ThreadLocal.writev_hostFiles
    (hP : P = ((hostFiles errs γ ⋆ openFile γ fd l) ⋆ (vecsAt iov (partVecs E) ⋆ offersAt D)))
    (hlen : E.length = c.toNat) (hE : ∀ e ∈ E, e ∈ D) (hmax : c.toNat ≤ 1024)
    (hsum : (E.map (·.bytes)).flatten.length ≤ 2 ^ 63 - 1) :
    ThreadLocal P (Env.Linux.writev (fd, iov, c)) := by
  subst hP
  exact fun m r rF hh hp hc hs => ThreadLocal.of_hostFiles (fun _ _ hC hfd ho _ =>
    env_writev hC hfd ho (offered_of hE hp) hlen hmax hsum) m r rF hh hp hc hs

/-- **`readv` into the buffers `B`** from an open file, in one request: the delivered bytes `got` are
stored over the buffers in order, the file's log grows by them (`FileReceived`), and every other file
keeps its own. -/
@[fsym] theorem FTotalTriple.readv_hostFiles (hlen : B.length = c.toNat) (hmax : c.toNat ≤ 1024)
    (hsum : vecBytes (bufVecs B) ≤ 2 ^ 63 - 1) :
    FTotalTriple ((hostFiles errs γ ⋆ openFile γ fd l) ⋆ (vecsAt iov (bufVecs B) ⋆ rangesAt B))
      (Env.Linux.readv (fd, iov, c))
      (fun v => FAssn.ex fun l' : FileLog => (hostFiles errs γ ⋆ openFile γ fd l') ⋆
        (FAssn.ex fun got : List UInt8 =>
          ⟪FileReceived errs (vecBytes (bufVecs B)) got l l' v⟫ ⋆
            (vecsAt iov (bufVecs B) ⋆ rangesAt (fillParts B got)))) := by
  refine .of_hostFiles (Q := fun v l' => FAssn.ex fun got : List UInt8 =>
    ⟪FileReceived errs _ got l l' v⟫ ⋆ (_ ⋆ rangesAt (fillParts B got))) fun H h hC hfd ho hl =>
      (readv_hostOwn hC hfd ho (Within.refl _) hlen hmax hsum).post fun v r hq => ?_
  obtain ⟨hv, hq⟩ := sep_lift.mp hq
  obtain ⟨hR, hS⟩ := Host.afterReadv_file hC ho (vecBytes (bufVecs B))
  rw [hl] at hS
  exact ⟨_, sep_lift.mpr ⟨hR, sep_mono_right (fun _ hq => ⟨_, sep_lift.mpr ⟨hv ▸ hS, hq⟩⟩) hq⟩⟩

/-- The same call is local to the thread that holds the rule's precondition. -/
@[fsym_provider] theorem ThreadLocal.readv_hostFiles
    (hP : P = ((hostFiles errs γ ⋆ openFile γ fd l) ⋆ (vecsAt iov (bufVecs B) ⋆ rangesAt B)))
    (hlen : B.length = c.toNat) (hmax : c.toNat ≤ 1024)
    (hsum : vecBytes (bufVecs B) ≤ 2 ^ 63 - 1) :
    ThreadLocal P (Env.Linux.readv (fd, iov, c)) :=
  hP ▸ .of_hostFiles fun _ _ _ hfd ho _ => env_readv hfd ho (Within.refl _) hlen hmax hsum

end Files

end Zig
