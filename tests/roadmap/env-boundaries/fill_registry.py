#!/usr/bin/env python3
"""Fill an `air2lean --model-registry-template` with the ZigLean.Env.Linux bindings (ENV-03).

usage: fill_registry.py TEMPLATE.json OUTPUT.json [--assume-no-libc]
For exports without link_libc, the caller must explicitly supply ENV-03's no-libc premise.
Only os.linux.read/write/close/readv/writev are bound; any other missing symbol is an error.
"""
import json
import sys

sys.dont_write_bytecode = True

# symbol: (implementation, contract, evidence, safety errors, footprint)
BINDINGS = {
    "os.linux.close": ("close", "closeContract", "closeEvidence", ["illegal"],
                       {"reads": [], "writes": []}),
    "os.linux.write": ("write", "writeContract", "writeEvidence", ["illegal", "unspecified"],
                       {"reads": [1], "writes": []}),
    "os.linux.read": ("read", "readContract", "readEvidence", ["illegal"],
                      {"reads": [], "writes": [1]}),
    # The iovecs name the bytes in memory, not an argument: no footprint (not callable from
    # concurrent code, EXT-04).
    "os.linux.writev": ("writev", "writevContract", "writevEvidence", ["illegal", "unspecified"],
                        None),
    "os.linux.readv": ("readv", "readvContract", "readvEvidence", ["illegal", "unspecified"],
                       None),
}


def fill(template: dict, *, assume_no_libc=False) -> dict:
    models = []
    for entry in template["models"]:
        symbol = entry["symbol"]
        if symbol not in BINDINGS:
            raise SystemExit(f"fill_registry: no ENV-03 binding for {symbol}")
        profile = entry.get("profile", {})
        target = profile.get("target_triple", "").split("-")
        if (len(target) < 3 or target[0] not in ("x86_64", "aarch64")
                or target[1].split(".")[0] != "linux" or profile.get("pointer_bits") != 64
                or profile.get("endian") != "little"):
            raise SystemExit(f"fill_registry: unsupported ENV-03 target for {symbol}")
        if profile.get("link_libc", not assume_no_libc) is not False:
            raise SystemExit(f"fill_registry: ENV-03 requires a program without libc for {symbol}")
        impl, contract, proof, errors, footprint = BINDINGS[symbol]
        entry = dict(entry, **{
            "import": "ZigLean.Env.Linux",
            "implementation": f"Zig.Env.Linux.{impl}",
            "contract": f"Zig.Env.Linux.{contract}",
            "trust": "proved",
            "proof": f"Zig.Env.Linux.{proof}",
            "termination": "total",
            "errors": errors,
            "effects": "tracked",
            "dependencies": [],
        })
        if footprint is not None:
            entry["footprint"] = footprint
        else:
            # A template cannot grant concurrency to a model without footprint evidence.
            entry.pop("footprint", None)
        models.append(entry)
    return {"schema": template["schema"], "models": models}


if __name__ == "__main__":
    if len(sys.argv) != 3 and not (len(sys.argv) == 4 and sys.argv[3] == "--assume-no-libc"):
        raise SystemExit(__doc__)
    with open(sys.argv[1]) as stream:
        registry = fill(json.load(stream), assume_no_libc=len(sys.argv) == 4)
    with open(sys.argv[2], "w") as stream:
        json.dump(registry, stream, indent=1, sort_keys=True)
        stream.write("\n")
