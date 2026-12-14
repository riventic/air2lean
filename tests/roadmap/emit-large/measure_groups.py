#!/usr/bin/env python3
"""Measure where a recursive declaration group (one `mutual` block) stops compiling.

The bounds of `SplitBound` (`groupWeight`, `groupConcWeight`, `groupMembers` in
`Air2Lean/Emit.lean`, docs/generated-code.md §Split bodies) are set below the failure points this
script finds. It generates rings of straight-line recursive functions (`ring.zig` below: member `k`
runs `steps` statements, then calls member `k + 1 mod n` last), exports their AIR with the patched
Zig 0.17.1, translates them with the group bounds off and elaborates the module under Lean's
default limits. Heartbeats are deterministic, so the failure points do not depend on machine load.

    measure_groups.py [--series weight|members|corner|all] [--modes mm,cm,m] [--rings 1,2,4,8]
                      [--steps S] [--split-weights 8,4,...] [--jobs J] [--out RESULTS.jsonl]
    measure_groups.py --zig MODE RING STEPS   print that ring's Zig source (check.sh)

- `weight`: for each mode and ring size, the largest `steps` whose ring elaborates (bisection);
  each result records the group's total weight and definitions (the translator's
  RECURSIVE_GROUP_LIMIT report).
- `members`: for each mode, the largest ring of members of one statement that elaborates.
- `corner`: for each mode and ring size, the ring of `--steps` statements per member translated
  with each `--split-weight`: a lower split weight cuts the same total weight into more, lighter
  definitions, so the member bound is reached at the weight bound.

Run it under scripts/build-guard.py (it starts `--jobs` Lean processes and Zig compilers at once):

    AIR2LEAN_ZIG_AIR=$(scripts/zig-air.sh 0.17.1) python3 -B scripts/build-guard.py --jobs 6 \
      --report R.json --log L.log -- python3 -B tests/roadmap/emit-large/measure_groups.py --jobs 6
"""
import argparse
import concurrent.futures
import json
import os
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path

REPO = Path(__file__).resolve().parents[3]
OFF = ["--split-group-weight", str(2**40), "--split-group-members", str(2**40)]
REPORT = re.compile(r"`mutual` block of (\d+) definitions of total weight (\d+)")

# One statement of a member, per mode: `mm` (globals, `Zig.MM`), `cm` (an atomic, `Zig.CM`) and
# `m` (overflow-checked arithmetic on a local, `Zig.M`).
STEP = {
    "mm": "g = g *% 3 +% x +% {i}; h +%= g;",
    "cm": "_ = @atomicRmw(u32, &g, .Add, x +% {i}, .seq_cst); h +%= g;",
    "m": "acc = (acc ^ {i}) * 3 + x;",
}


def ring_zig(mode, n, steps):
    """A ring of `n` members of `steps` statements each, written out: a straight line, with no
    block per statement (an `inline for` would nest one per iteration)."""
    body = "\n".join("    " + STEP[mode].format(i=i) for i in range(steps))
    if mode == "m":
        return f"""fn member(comptime k: u32, d: u32, x: u64, acc0: u64) u64 {{
    var acc = acc0 >> 8;
    acc ^= x;
{body}
    if (d == 0) return acc;
    return member((k + 1) % {n}, d - 1, x, acc);
}}
pub fn ring(d: u32, x: u64) u64 {{ return member(0, d, x, 0); }}
comptime {{ _ = &ring; }}
"""
    return f"""var g: u32 = 0;
var h: u64 = 0;
fn member(comptime k: u32, d: u32, x: u32) u64 {{
{body}
    if (d == 0) return h;
    return member((k + 1) % {n}, d - 1, x +% (k + 1));
}}
pub fn ring(d: u32, x: u32) u64 {{ g = x; h = 0; return member(0, d, x); }}
comptime {{ _ = &ring; }}
"""


def run(cmd, **kw):
    return subprocess.run(cmd, capture_output=True, text=True, **kw)


def measure(mode, n, steps, zig, translator, lean_timeout, split=None):
    """Translate and elaborate one ring: its group's definitions and weight, and Lean's verdict."""
    what = f"{mode} ring {n} steps {steps} split {split}"
    split_args = ["--split-weight", str(split)] if split else []
    with tempfile.TemporaryDirectory(prefix="air2lean-groups-") as tmp:
        tmp = Path(tmp)
        (tmp / "ring.zig").write_text(ring_zig(mode, n, steps))
        air = tmp / "air"
        air.mkdir()
        env = dict(os.environ, ZIG_AIR_JSON_DIR=str(air), ZIG_AIR_JSON_FILTER="ring.")
        r = run([zig, "build-obj", "-fno-emit-bin", "-OReleaseSafe", "-fno-error-tracing",
                 "-target", "x86_64-linux", "-mcpu=baseline", "ring.zig"], cwd=tmp, env=env)
        if r.returncode:
            raise SystemExit(f"zig failed for {what}:\n{r.stderr}")
        # The group's size, from the rejection at the smallest bounds.
        r = run([translator, str(air), "-o", str(tmp / "R.lean"), "--namespace", "R",
                 "--prefix", "ring.", *split_args,
                 "--split-group-weight", "2", "--split-group-members", "1"])
        m = REPORT.search(r.stderr + r.stdout)
        if not m:
            raise SystemExit(f"no RECURSIVE_GROUP_LIMIT report for {what}:\n{r.stderr}")
        members, weight = int(m.group(1)), int(m.group(2))
        gen = tmp / "Gen.lean"
        r = run([translator, str(air), "-o", str(gen), "--namespace", "Ring", "--prefix", "ring.",
                 *split_args, *OFF])
        if r.returncode:
            raise SystemExit(f"translation failed for {what}:\n{r.stderr}")
        start = time.monotonic()
        try:
            r = run([sys.executable, "-B", str(REPO / "scripts/lean-deps.py"), "--lean", str(gen)],
                    cwd=REPO, timeout=lean_timeout)
            out, ok = r.stdout + r.stderr, r.returncode == 0
        except subprocess.TimeoutExpired:
            out, ok = "wall-clock timeout", False
        errors = re.findall(r"error[^:]*: (.*)", out)
        return {"mode": mode, "ring": n, "steps": steps, "split": split, "definitions": members,
                "weight": weight, "ok": ok, "seconds": round(time.monotonic() - start, 1),
                "error": errors[0][:160] if errors else ("" if ok else out[-300:])}


def bisect(probe, lo_ok, hi):
    """The largest `x` in [lo_ok, hi) with `probe(x)` ok, given `probe(lo_ok)` ok; `hi` is doubled
    until it fails. Returns (last ok result, first failing result)."""
    good = probe(lo_ok)
    if not good["ok"]:
        return None, good
    while True:
        bad = probe(hi)
        if not bad["ok"]:
            break
        good, lo_ok, hi = bad, hi, hi * 2
    while hi - lo_ok > 1:
        mid = (lo_ok + hi) // 2
        r = probe(mid)
        if r["ok"]:
            good, lo_ok = r, mid
        else:
            bad, hi = r, mid
    return good, bad


def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--series", default="all", choices=["weight", "members", "corner", "all"])
    ap.add_argument("--modes", default="mm,cm,m")
    ap.add_argument("--rings", default="1,2,4,8")
    ap.add_argument("--steps", type=int, default=0, help="corner: statements per member")
    ap.add_argument("--split-weights", default="", help="corner: the --split-weight values")
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--lean-timeout", type=int, default=1800)
    ap.add_argument("--out", type=Path)
    ap.add_argument("--zig", nargs=3, metavar=("MODE", "RING", "STEPS"),
                    help="print the ring's Zig source and stop (check.sh)")
    a = ap.parse_args()
    if a.zig:
        print(ring_zig(a.zig[0], int(a.zig[1]), int(a.zig[2])), end="")
        return
    zig = os.environ.get("AIR2LEAN_ZIG_AIR") or sys.exit("set AIR2LEAN_ZIG_AIR (scripts/zig-air.sh 0.17.1)")
    translator = os.environ.get("AIR2LEAN_TRANSLATOR", str(REPO / ".lake/build/bin/air2lean"))
    log = a.out.open("a") if a.out else None
    modes, rings = a.modes.split(","), [int(n) for n in a.rings.split(",")]

    def probe(mode, n, steps, split=None):
        r = measure(mode, n, steps, zig, translator, a.lean_timeout, split)
        line = json.dumps(r)
        print(line, flush=True)
        if log:
            log.write(line + "\n")
            log.flush()
        return r

    series = []
    if a.series in ("weight", "all"):
        for mode in modes:
            for n in rings:
                series.append((f"weight {mode} ring {n}",
                               lambda mode=mode, n=n: bisect(lambda s: probe(mode, n, s), 1, 64)))
    if a.series in ("members", "all"):
        # The smallest member of each mode: one statement in `cm`, an atomic, which a member
        # needs to run in `Zig.CM`; none in the others.
        for mode in modes:
            steps = 1 if mode == "cm" else 0
            series.append((f"members {mode} tiny",
                           lambda mode=mode, steps=steps: bisect(lambda n: probe(mode, n, steps), 8, 64)))
    if a.series == "corner":
        if not a.split_weights:
            ap.error("--series corner needs --split-weights")
        for mode in modes:
            for n in rings:
                for split in map(int, a.split_weights.split(",")):
                    series.append((f"corner {mode} ring {n} steps {a.steps} split {split}",
                                   lambda mode=mode, n=n, split=split:
                                       (probe(mode, n, a.steps, split), None)))
    with concurrent.futures.ThreadPoolExecutor(a.jobs) as pool:
        futures = [(name, pool.submit(fn)) for name, fn in series]
        summary = []
        for name, fut in futures:
            good, bad = fut.result()
            summary.append({"series": name, "last_ok": good, "first_fail": bad})
    print(json.dumps({"summary": summary}, indent=1))


if __name__ == "__main__":
    main()
