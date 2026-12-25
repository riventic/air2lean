import Session.Answer
import ZigLean.Sep.Alloc.ResetScope
import ZigLean.Sep.Mem.OptionEnc

namespace Session

open Zig Zig.FAssn AllocArena.ArenaFixedLinux AllocArena.ArenaSpecFixed

/-- A request: its fields and its reply. -/
structure Req where
  fs : List (Array (BitVec 8))
  reply : Option (BitVec 64)

/-- A `Request` and its fields. -/
def reqNode (p : Ptr) (r : Req) (q : Option Ptr) : FAssn :=
  FAssn.ex fun hd : Option Ptr => up (pts p 8 q) ⋆ (up (pts (p.add 8) 8 hd) ⋆
    (up (pts (p.add 16) 8 r.reply) ⋆ fields hd r.fs))

/-- The list of the requests. -/
abbrev requests (hd : Option Ptr) (rs : List Req) : FAssn := listSeg reqNode hd none rs

/-- `rs'` are the requests `rs` answered: each reply is the checksum of the request's fields, or
`null` (no memory). -/
def Answered (rs rs' : List Req) : Prop :=
  rs'.map (·.fs) = rs.map (·.fs) ∧ ∀ r ∈ rs', r.reply = some (fieldSum r.fs) ∨ r.reply = none

/-- The module's functions of the type of `Scope.reset` and `Scope.deinit`. -/
def callbacks : Table Tgt Ptr Unit :=
  [(⟨some 17, 0⟩, session_arenaReset), (⟨some 18, 0⟩, session_arenaDeinit),
    (⟨some 21, 0⟩, fun c => ConcM.liftMem (session_fixedReset c)),
    (⟨some 22, 0⟩, fun c => ConcM.liftMem (session_fixedDeinit c))]

variable {ctx vtp rp dp : Ptr} {fns : VTableFns} {γ : Nat} {I : Nat → FAllocInv} {closed : Nat → FAssn}

/-- An answered request in front of answered requests. -/
theorem answered_cons {r : Req} {rs rs' : List Req} {p : Ptr} {q hd : Option Ptr} {v : Option (BitVec 64)}
    (h : Answered rs rs') (hv : v = some (fieldSum r.fs) ∨ v = none) :
    EUpd (requests q rs' ⋆ (up (pts p 8 q) ⋆ (up (pts (p.add 8) 8 hd) ⋆ (up (pts (p.add 16) 8 v) ⋆ fields hd r.fs))))
      (FAssn.ex fun rs' => ⟪Answered (r :: rs) rs'⟫ ⋆ requests (some p) rs') := by
  refine EUpd.of_imp fun _ hr => ⟨⟨r.fs, v⟩ :: rs', sep_lift.mpr ⟨⟨by simp [h.1], ?_⟩, ?_⟩⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hv
    · exact h.2 x hx
  · refine ⟨p, q, sep_lift.mpr ⟨rfl, ?_⟩⟩
    refine sep_ex.mpr ⟨hd, ?_⟩
    exact ac_cast hr (by ac_rfl)

seal session_answer in
set_option maxHeartbeats 1000000 in
/-- `serve`'s loop, by induction on the requests: one epoch per request. -/
theorem serve_loop (h : ResetScope (CVTable.dispatch tables fns) ctx (callbacks.call rp) (callbacks.call dp) γ I closed)
    (hf : ∀ e, (I e).fits (24 : BitVec 64).toNat 3) :
    ∀ (rs : List Req) (it : Option Ptr) (e : Nat),
      (∀ r ∈ rs, ∀ v ∈ r.fs, 0 < v.size → ∀ e, (I e).fits v.size 0) →
      CTriple (((I e).own ⋆ ((I e).fee Frac.one ⋆ (requests it rs ⋆ vtR vtp fns.toList))) ⋆ plain)
        ((Zig.loop (session_serve.loop5 ⟨⟨ctx, vtp⟩, rp, dp⟩) session_serve.again5).run ⟨it⟩)
        (fun r => ⟪r.1 = .br4⟫ ⋆ ((FAssn.ex fun rs' => ⟪Answered rs rs'⟫ ⋆
          ((I (e + rs.length)).own ⋆ ((I (e + rs.length)).fee Frac.one ⋆ (requests it rs' ⋆ vtR vtp fns.toList)))) ⋆ plain))
  | [], none, e, _ => by
    rw [CM.loop_run]
    conv in StateT.run (session_serve.loop5 _) _ => rw [session_serve.loop5]
    have : Answered [] [] := ⟨rfl, by simp⟩
    fsym [session_serve.again5.eq_def]
  | r :: rs, some p, e, hv => by
    rw [CM.loop_run]
    conv in StateT.run (session_serve.loop5 _) _ => rw [session_serve.loop5]
    have ih := fun it => serve_loop h hf rs it (e + 1) (fun r hr => hv r (by simp [hr]))
    rw [show e + 1 + rs.length = e + (r :: rs).length by simp; omega] at ih
    have hr := fun v hv' h0 => hv r (by simp) v hv' h0 e
    fsym [session_serve.again5.eq_def, ih, answer_spec ctx vtp fns (h.ledger e) (h.alloc e) (hf e), h.reset_fee e, answered_cons (r := r) (rs := rs)]
  | [], some _, _, _ | _ :: _, none, _, _ => by
    rw [CM.loop_run]
    conv in StateT.run (session_serve.loop5 _) _ => rw [session_serve.loop5]
    fsym

seal session_serve.loop5 in
/-- **`serve`**, for every allocator with a reset ledger: every request is answered, the scope is reset after
each one and ends deinitialized. -/
theorem serve_spec (h : ResetScope (CVTable.dispatch tables fns) ctx (callbacks.call rp) (callbacks.call dp) γ I closed)
    (hf : ∀ e, (I e).fits (24 : BitVec 64).toNat 3) (rs : List Req) (hd : Option Ptr) (e : Nat)
    (hv : ∀ r ∈ rs, ∀ v ∈ r.fs, 0 < v.size → ∀ e, (I e).fits v.size 0) :
    CTriple (((I e).own ⋆ ((I e).fee Frac.one ⋆ (requests hd rs ⋆ vtR vtp fns.toList))) ⋆ plain)
      (session_serve ⟨⟨ctx, vtp⟩, rp, dp⟩ hd)
      (fun _ => (FAssn.ex fun rs' => ⟪Answered rs rs'⟫ ⋆
        (closed (e + rs.length) ⋆ (requests hd rs' ⋆ vtR vtp fns.toList))) ⋆ plain) := by
  unfold session_serve
  fsym [serve_loop h hf rs hd e hv, h.deinit_fee (e + rs.length)]

end Session
