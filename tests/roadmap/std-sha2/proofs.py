#!/usr/bin/env python3
"""Render `StdSha2/Proofs.lean` for a translation of `sha2.zig` (A02).

    proofs.py GEN            print the proof file of the translation GEN
    proofs.py --check        the retained Proofs.lean is the rendering of the retained Gen.lean

The proof is one text (`TEMPLATE`) for SHA-256 and SHA-512 and for every Zig version. What differs is
read off the translation: the names and numbers of its loops, exits and locals, the alignments of its two
stack arrays, and how it cuts the unrolled rounds into tail calls (`partN`, recognized by their round
constants). Nothing here is trusted: Lean checks the rendered file against the translation.
"""
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
SPEC = HERE.parents[2] / "ZigLean" / "Sha2.lean"

HEAD = '''import StdSha2.Gen
import StdSha2.Rules

/-!
# std's software SHA-2 `round` is the compression function of FIPS 180-4 (A02)

`round256_spec` and `round512_spec`: from any state and any block, `round` ends with the state's hash value
replaced by `compress` of it and the block, keeps the block, and gives its stack room back. The state is
owned as its field `s` alone, so the block may be the state's own buffer (as `update` calls it).

Rendered by `proofs.py` from `Gen.lean` (one text for both functions and every Zig version). The invariants
of the three loops are written by hand: `air2lean-invgen` has no family for an array filled by index from its
earlier items, nor for one array added to another (ledger `invgen-indexed-fill`).
-/

open Zig Zig.FAssn Zig.Sha2

namespace StdSha2
'''

TEMPLATE = '''
/-! ## SHA-@F@ -/

namespace Sha@F@

open @R@

local notation "Locals" => @R@Locals
local notation "Exit" => @R@Exit

/-- `std.math.rotr` rotates. -/
theorem rotr (x r : BitVec @w@) (h : r.toNat < @w@) : @ROTR@ x r = pure (x.rotateRight r.toNat) := by
  have hm : Zig.mod false r (@w@ : BitVec @w@) = pure r := by
    simp [Zig.mod]; exact congrArg pure (BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt h]))
  have hc : Zig.intCast false false @lg@ r = pure (BitVec.ofNat @lg@ r.toNat) := intCast_unsigned_of_lt h
  have e : (BitVec.ofNat @lg@ r.toNat).toNat = r.toNat := (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt h)
  have hr := (rotateRight_shifts (k := @lg@) rfl x (BitVec.ofNat @lg@ r.toNat)).trans (congrArg x.rotateRight e)
  unfold @ROTR@
  rw [hm]
  simp only [zig_unfold, hc]
  exact congrArg (fun x => some (Except.ok x)) hr

/-- Up to Zig 0.16 the bytes of a word are cast through memory. -/
theorem bytes_word (v : Vector (BitVec 8) @wb@) : reprCast (BitVec @w@) v = pure (BitCast.ofLanes v) :=
  reprCast_array_int 1 @wb@ rfl rfl v

/-- `store_word` at the word size: std's big-endian load of word `n` of the block, stored to the schedule. -/
@[fsym] theorem load_word {bs : List (BitVec 8)} {ws : Array Byte} {n m k o : Nat} {hl : k + @wb@ ≤ bs.length}
    (h : FirstItems (schedule sha@F@ (blockWord @w@ bs)) ws n) (hn : n < 16) (hk : k = @wb@ * n) (ho : o = @wb@ * n)
    (hfit : o + @wb@ ≤ ws.size) (hm : m = n + 1) :
    FirstItems (schedule sha@F@ (blockWord @w@ bs))
      (writeBytes ws o (Enc.encode (byteSwap (BitCast.ofLanes (itemsAt bs k @wb@ hl)) : BitVec @w@))) m :=
  store_word (l := @wb@) (P := sha@F@) h hn hk ho hfit hm

/-! ### The loops -/

/-- The schedule in memory: the first `n` words of `f`. -/
abbrev filled (q : Ptr) (A : Nat) (f : Nat → BitVec @w@) (n : Nat) : FAssn :=
  FAssn.ex fun ws : Array Byte => ⟪ws.size = @WS@ ∧ FirstItems f ws n⟫ ⋆ up (regionIn q A @WS@ .stack @WA@ ws)

@[fsym_inv] def _root_.StdSha2.@R@.loop@L0@.inv (@P0@ v : Ptr) (@F0@ : BitVec 64) (bs : List (BitVec 8)) (A : Nat)
    (s : Locals) : FAssn :=
  (FAssn.ex fun n => ⟪s = { @S0@ }⟫) ⋆ ⟪bs.length = @BL@ ∧ s.@C0@.toNat ≤ 16⟫ ⋆ up (arr @BP@ bs) ⋆
    filled i2 A (schedule sha@F@ (blockWord @w@ bs)) s.@C0@.toNat ⋆ unmetered

@[fsym_inv] def _root_.StdSha2.@R@.loop@L0@.meas (s : Locals) : Nat := 16 - s.@C0@.toNat

@[fsym_inv] def _root_.StdSha2.@R@.loop@L0@.post (@P0@ v : Ptr) (@F0@ : BitVec 64) (bs : List (BitVec 8)) (A : Nat)
    (r : Exit × Locals) : FAssn :=
  (FAssn.ex fun n => ⟪n.toNat = 16 ∧ r = (.br@X0@, { @S0@ })⟫) ⋆ up (arr @BP@ bs) ⋆
    filled i2 A (schedule sha@F@ (blockWord @w@ bs)) 16 ⋆ unmetered

@[fsym_inv] def _root_.StdSha2.@R@.loop@L1@.inv (i2 v : Ptr) (@F1@ : BitVec 64) (M : Nat → BitVec @w@) (A : Nat)
    (s : Locals) : FAssn :=
  (FAssn.ex fun n => ⟪s = { @S1@ }⟫) ⋆ ⟪16 ≤ s.@C1@.toNat ∧ s.@C1@.toNat ≤ @N@⟫ ⋆
    filled i2 A (schedule sha@F@ M) s.@C1@.toNat ⋆ unmetered

@[fsym_inv] def _root_.StdSha2.@R@.loop@L1@.meas (s : Locals) : Nat := @N@ - s.@C1@.toNat

set_option linter.unusedVariables false in
@[fsym_inv] def _root_.StdSha2.@R@.loop@L1@.post (i2 v : Ptr) (@F1@ : BitVec 64) (M : Nat → BitVec @w@) (A : Nat)
    (r : Exit × Locals) : FAssn :=
  (FAssn.ex fun n => ⟪r = (.br@X1@, { @S1@ })⟫) ⋆ up (pts i2 @WA@ (words @N@ (schedule sha@F@ M))) ⋆ unmetered

@[fsym_inv] def _root_.StdSha2.@R@.loop@L2@.inv (q : Ptr) (v H : Vector (BitVec @w@) 8) (s : Locals) : FAssn :=
  FAssn.ex fun u : Vector (BitVec @w@) 8 =>
    ⟪s.@C2@.toNat ≤ 8 ∧ Added H v u s.@C2@.toNat⟫ ⋆ up (pts q @DA@ u) ⋆ unmetered

@[fsym_inv] def _root_.StdSha2.@R@.loop@L2@.meas (s : Locals) : Nat := 8 - s.@C2@.toNat

@[fsym_inv] def _root_.StdSha2.@R@.loop@L2@.post (q : Ptr) (v H : Vector (BitVec @w@) 8) (r : Exit × Locals) : FAssn :=
  ⟪r.1 = .br@X2@⟫ ⋆ up (pts q @DA@ (Vector.zipWith (· + ·) H v)) ⋆ unmetered

/-! ### The rounds

The translation cuts the @N@ unrolled rounds into tail calls (`part…`). The specification of each is the rest
of the function: from the array after `t` rounds to the sum at `d.s`. Once proved, a part is irreducible: a
call whose state does not fit the specification fails there, and is not walked into the rounds that follow. -/

abbrev FromRound (c : Ptr → Ptr → Ptr → MM Locals Exit) (t : Nat) : Prop :=
  ∀ (p0 i2 v : Ptr) (s : Locals) (W : Nat → BitVec @w@) (H H' : Vector (BitVec @w@) 8), 0 ≤ p0.off →
    FTotalTriple (up (pts @D@ @DA@ H') ⋆ up (pts v @VA@ (Sha2.state sha@F@ W H t)) ⋆ up (pts i2 @WA@ (words @N@ W)) ⋆
        unmetered)
      ((c p0 i2 v).run s)
      (fun r => ⟪r.1 = .ret⟫ ⋆ up (pts @D@ @DA@ (Vector.zipWith (· + ·) H' (Sha2.state sha@F@ W H @N@))) ⋆
        (FAssn.ex fun x : Vector (BitVec @w@) 8 => up (pts v @VA@ x)) ⋆ up (pts i2 @WA@ (words @N@ W)) ⋆ unmetered)

@PARTS@
set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
/-- **std's software SHA-@F@ `round` is the compression function**, for every hash value `H` and every block
`bs` of @BL@ bytes: it terminates without illegal behaviour, the hash value becomes `compress sha@F@ H bs`, and
the block, the stack and everything else are as before. -/
theorem _root_.StdSha2.round@F@_spec {κ : StackPos} [κ.Budgeted] {k : Nat}
    (hk : stackCharge @WS@ @WA@ + stackCharge @VS@ @VA@ ≤ k) (p0 p1 : Ptr) (H : Vector (BitVec @w@) 8)
    (bs : List (BitVec 8)) (h : bs.length = @BL@)@HP@ :
    FTotalTriple (up (pts @D@ @DA@ H) ⋆ up (arr p1 bs) ⋆ room κ k ⋆ unmetered) (@R@ p0 p1)
      (fun _ => up (pts @D@ @DA@ (compress sha@F@ H (blockWord @w@ bs))) ⋆ up (arr p1 bs) ⋆ room κ k ⋆ unmetered) := by
  have := lawfulEnc_vector (α := BitVec @w@) 8
  have e : pts @D@ @DA@ H = pts @D@ @DA@ (Sha2.state sha@F@ (schedule sha@F@ (blockWord @w@ bs)) H 0) := by
    rw [state_zero]
  rw [compress_eq (n := @N@) rfl rfl, e]
  unfold @R@
  fsym [@RULES@, @FIRST@, bytes_word, words_done (N := @N@), FTotalTriple.store_value]

end Sha@F@
'''

PART = '''theorem part{n}_spec : FromRound part{n} {t} := by
  intro p0 i2 v s W H H' hp
  unfold part{n}
  fsym [@RULES@{rest}]

attribute [local irreducible] part{n}

'''

LAST = '''theorem part{n}_spec : FromRound part{n} {t} := by
  intro p0 i2 v s W H H' hp
  have h0 : Added H' (Sha2.state sha@F@ W H @N@) H' 0 := .zero rfl
  unfold part{n}
  fsym [@RULES@, Added.sum]

attribute [local irreducible] part{n}

'''

# `encField_loadElem` is a registered rule, named here for its place in the order (ledger `union-payload-load-first`).
RULES = "rotr, words_get, round_store, round_store0, FTotalTriple.encField_loadElem"


def one(pattern, text):
    found = set(re.findall(pattern, text))
    assert len(found) == 1, (pattern, found)
    return found.pop()


def constants(family):
    text = SPEC.read_text()
    text = text[text.index(f"def sha{family} "):]
    text = text[text.index("K := ["):]
    return [int(x, 16) for x in re.findall(r"0x([0-9a-f]+)", text[:text.index("]")])]


def member(gen, family):
    """The substitutions of TEMPLATE for `Sha2x32`/`Sha2x64` in the translation `gen`."""
    word = {"256": 4, "512": 8}[family]
    ks = constants(family)
    base = one(rf"(?m)^def (crypto_sha2_Sha2x\S+__{family}_round) ", gen)
    defs = {m[1]: m[0] for m in re.finditer(rf"(?m)^def {base}(\S*) .*\n(?:.+\n)*", gen)}
    fields = re.findall(r"(?m)^  (\w+) : ", one(rf"structure {base}Locals where\n((?:  .+\n)+)", gen))
    loops = sorted(int(k[5:]) for k in defs if k.startswith(".loop"))
    assert len(loops) == 3, loops
    entry = defs[""]
    (ws, wa), (vs, va) = re.findall(r"allocStack (\d+) (\d+)", entry)
    sub = {"F": family, "R": base, "w": 8 * word, "wb": word, "lg": {4: 5, 8: 6}[word], "N": len(ks), "BL": 16 * word,
           "WS": ws, "WA": wa, "VS": vs, "VA": va,
           "ROTR": one(rf"(?m)^def (math_rotr\S+) \(p0 : BitVec {8 * word}\)", gen)}
    assert int(ws) == len(ks) * word and int(vs) == 8 * word
    for k, number in enumerate(loops):
        body = defs[f".loop{number}"]
        counter = one(r"\{ s with (\w+) := ", body)
        rest = [f for f in fields if f not in ("s", "v", counter)]
        value = {"s": "i2", "v": "v", counter: "n"}
        sub |= {f"L{k}": number, f"C{k}": counter, f"X{k}": one(r"else \(do\n      pure \.br(\d+)\)\)", body),
                f"F{k}": " ".join(rest), f"S{k}": ", ".join(f"{f} := {value.get(f, f)}" for f in fields)}
    # the state's field `s`: where the entry loads it from
    sub["DA"], source = re.search(rf"load \(Vector \(BitVec {8 * word}\) 8\) (\d+) (i\d+)", entry).groups()
    sub["D"] = {"pure p0": "p0", "Zig.callM (Zig.ptrProject p0 (·.add 16))": "(p0.add 16)"}[
        one(rf"let {source} ← (.*)", entry)]
    sub["HP"] = "" if sub["D"] == "p0" else " (hp : 0 ≤ p0.off)"
    sub["P0"] = " ".join(re.findall(r"\((\w+) : Zig\.Ptr\)", defs[f".loop{loops[0]}"].split("\n")[0]))
    sub["BP"] = one(r"(\w+)", sub["P0"].replace("i2", ""))
    # the parts in the order of their rounds, each by the first round constant of its body
    parts = []
    for key, body in defs.items():
        if key.startswith(".part"):
            rounds = [ks.index(int(x)) for x in re.findall(rf"\((\d+) : BitVec {8 * word}\)\)\n", body) if int(x) in ks]
            assert rounds == list(range(rounds[0], rounds[0] + len(rounds))), (key, rounds)
            parts.append((rounds[0], len(rounds), int(key[5:])))
    parts.sort(reverse=True)
    end, text, after = len(ks), "", None
    for t, n, number in parts:
        assert t + n == end, (family, number, t, n, end)
        end = t
        rest = f", (part{after}_spec _ _ _ _ _ _ _)"
        text += (LAST if after is None else PART).format(n=number, t=t, rest="" if after is None else rest)
        after = number
    return sub | {"PARTS": text, "FIRST": f"(part{after}_spec _ _ _ _ _ _ _)", "RULES": RULES}


def render(gen):
    out = HEAD
    for family in ("256", "512"):
        text = TEMPLATE
        sub = member(gen, family)
        for key in ("PARTS", *(k for k in sub if k != "PARTS")):
            text = text.replace(f"@{key}@", str(sub[key]))
        assert not re.search(r"@\w+@", text), re.search(r"@\w+@", text)
        out += text
    return out + "\nend StdSha2\n"


def main(argv):
    if argv == ["--check"]:
        fresh = render((HERE / "StdSha2" / "Gen.lean").read_text())
        if (HERE / "StdSha2" / "Proofs.lean").read_text() != fresh:
            print("StdSha2/Proofs.lean is not the rendering of StdSha2/Gen.lean (proofs.py)", file=sys.stderr)
            return 1
        print("PASS std-sha2: Proofs.lean is the rendering of Gen.lean")
        return 0
    if len(argv) != 1:
        print(__doc__, file=sys.stderr)
        return 2
    sys.stdout.write(render(Path(argv[0]).read_text()))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
