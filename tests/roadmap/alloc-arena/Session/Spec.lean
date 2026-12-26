import Session.Answer
import ZigLean.Sep.Alloc.ResetScope
import ZigLean.Sep.Mem.OptionEnc

/-!
# The session, for every allocator with a reset

`serve_spec`: `serve` over every list of requests and every scope that meets `ResetScope`: each request is
answered with the checksum of its fields or with `null` (`Answered`), the scope is reset after each one and
ends in `closed (e + n)`, `n` the number of requests. It names no allocator; the instances are in
`Session/Instance.lean`.
-/

namespace Session

open Zig Zig.FAssn AllocArena.ArenaFixedLinux AllocArena.ArenaSpecFixed

/-- A request: its node, its fields and its reply. -/
structure Req where
  node : Ptr
  hd : Option Ptr
  fs : List Fld
  reply : Option (BitVec 64)

/-- A `Request` and its fields. -/
def reqNode (p : Ptr) (r : Req) (q : Option Ptr) : FAssn :=
  ⟪p = r.node⟫ ⋆ (up (pts p 8 q) ⋆ (up (pts (p.add 8) 8 r.hd) ⋆ (up (pts (p.add 16) 8 r.reply) ⋆ fields r.hd r.fs)))

/-- The list of the requests. -/
abbrev requests (hd : Option Ptr) (rs : List Req) : FAssn := listSeg reqNode hd none rs

/-- The checksum of a request. -/
def Req.sum (r : Req) : BitVec 64 := fieldSum (r.fs.map (·.vs))

/-- The answer of a request: the checksum of its fields, or `null` (no memory). -/
def Answers (r r' : Req) : Prop := r' = { r with reply := some r.sum } ∨ r' = { r with reply := none }

/-- `rs'` are the requests `rs`, each one answered. -/
def Answered : List Req → List Req → Prop
  | [], [] => True
  | r :: rs, r' :: rs' => Answers r r' ∧ Answered rs rs'
  | _, _ => False

/-- The module's functions of the type of `Scope.reset` and `Scope.deinit`. -/
def callbacks : Table Tgt Ptr Unit :=
  [(⟨some 17, 0⟩, session_arenaReset), (⟨some 18, 0⟩, session_arenaDeinit),
    (⟨some 23, 0⟩, fun c => ConcM.liftMem (session_fixedReset c)),
    (⟨some 24, 0⟩, fun c => ConcM.liftMem (session_fixedDeinit c))]

variable {ctx vtp rp dp : Ptr} {fns : VTableFns} {γ : Nat} {I : Nat → FAllocInv} {closed : Nat → FAssn}

/-- An answered request in front of answered requests. -/
theorem answered_cons {r : Req} {rs rs' : List Req} {q : Option Ptr} {v : Option (BitVec 64)}
    (h : Answered rs rs') (hv : v = some r.sum ∨ v = none) :
    EUpd (requests q rs' ⋆ (up (pts r.node 8 q) ⋆ (up (pts (r.node.add 8) 8 r.hd) ⋆ (up (pts (r.node.add 16) 8 v) ⋆ fields r.hd r.fs))))
      (FAssn.ex fun rs' => ⟪Answered (r :: rs) rs'⟫ ⋆ requests (some r.node) rs') := by
  refine EUpd.of_imp fun _ hr => ⟨{ r with reply := v } :: rs', sep_lift.mpr ⟨⟨?_, h⟩, r.node, q, ?_⟩⟩
  · rcases hv with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  · exact sep_lift.mpr ⟨rfl, sep_assoc' (sep_lift.mpr ⟨rfl, ac_cast hr (by ac_rfl)⟩)⟩

seal session_answer in
set_option maxHeartbeats 1000000 in
/-- `serve`'s loop, by induction on the requests: one epoch per request. -/
theorem serve_loop (h : ResetScope (CVTable.dispatch tables fns) ctx (callbacks.call rp) (callbacks.call dp) γ I closed)
    (hf : ∀ e, (I e).fits (24 : BitVec 64).toNat 3) :
    ∀ (rs : List Req) (it : Option Ptr) (e : Nat),
      (∀ r ∈ rs, ∀ f ∈ r.fs, 0 < f.vs.size → ∀ e, (I e).fits f.vs.size 0) →
      CTriple (((I e).own ⋆ ((I e).fee Frac.one ⋆ (requests it rs ⋆ vtR vtp fns.toList))) ⋆ plain)
        ((Zig.loop (session_serve.loop5 ⟨⟨ctx, vtp⟩, rp, dp⟩) session_serve.again5).run ⟨it⟩)
        (fun r => ⟪r.1 = .br4⟫ ⋆ ((FAssn.ex fun rs' => ⟪Answered rs rs'⟫ ⋆
          ((I (e + rs.length)).own ⋆ ((I (e + rs.length)).fee Frac.one ⋆ (requests it rs' ⋆ vtR vtp fns.toList)))) ⋆ plain))
  | [], none, e, _ => by
    rw [CM.loop_run]
    conv in StateT.run (session_serve.loop5 _) _ => rw [session_serve.loop5]
    have : Answered [] [] := trivial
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
    (hv : ∀ r ∈ rs, ∀ f ∈ r.fs, 0 < f.vs.size → ∀ e, (I e).fits f.vs.size 0) :
    CTriple (((I e).own ⋆ ((I e).fee Frac.one ⋆ (requests hd rs ⋆ vtR vtp fns.toList))) ⋆ plain)
      (session_serve ⟨⟨ctx, vtp⟩, rp, dp⟩ hd)
      (fun _ => (FAssn.ex fun rs' => ⟪Answered rs rs'⟫ ⋆
        (closed (e + rs.length) ⋆ (requests hd rs' ⋆ vtR vtp fns.toList))) ⋆ plain) := by
  unfold session_serve
  fsym [serve_loop h hf rs hd e hv, h.deinit_fee (e + rs.length)]

end Session
