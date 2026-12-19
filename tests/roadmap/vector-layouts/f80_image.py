"""Check f80_image.zig records, including undefined padding positions but not their contents."""
import json
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
REGISTRY = json.loads((HERE.parents[2] / "compatibility.json").read_text())
VERSIONS = [v["version"] for v in REGISTRY["zig"]["versions"]]
TARGETS = ("aarch64-macos", "aarch64-linux", "x86_64-linux")
MODES = ("Debug", "ReleaseSafe")


def lane(index, replaced):
    """Little-endian extended precision, explicit integer bit, sign alternating by index."""
    if replaced:
        return (1 << 63).to_bytes(8, "little") + (16382).to_bytes(2, "little")
    magnitude = index + 1
    exponent = magnitude.bit_length() - 1
    significand = magnitude << (63 - exponent)
    header = ((index % 2) << 15) | (16383 + exponent)
    return significand.to_bytes(8, "little") + header.to_bytes(2, "little")


def layouts(scalar_align):
    yield "f80", 16, scalar_align, 16, 1, None
    for n in range(1, 6):
        yield f"f80array{n}", 16 * n, scalar_align, 16, n, None
        if scalar_align == 8:
            size, align, stride = 16 * n, scalar_align, 16
        else:
            size = align = 1 << (10 * n - 1).bit_length()
            stride = 10
        changes = (None, 0) if n == 1 else (None, 0, n - 1)
        for changed in changes:
            suffix = "" if changed is None else f"[{changed}]"
            yield f"f80x{n}{suffix}", size, align, stride, n, changed


def check(text, version, target, mode):
    if version not in VERSIONS or target not in TARGETS or mode not in MODES:
        raise ValueError(f"unprobed profile {version} {target} {mode}")
    if version == "0.17.1":
        mode_tag = {"Debug": "debug", "ReleaseSafe": "safe"}[mode]
        scalar_align = 8 if target.startswith("aarch64-") else 16
    elif version in ("0.14.1", "0.15.2", "0.16.0"):
        mode_tag = mode
        scalar_align = 16
    else:
        raise ValueError(f"no f80 probe rule for Zig {version}")
    lines = text.splitlines()
    if lines[:3] != [f"meta zig {version}", f"meta target {target}", f"meta mode {mode_tag}"]:
        raise ValueError(f"wrong probe metadata: {lines[:3]}")
    expected = list(layouts(scalar_align))
    if len(lines) != 3 + len(expected):
        raise ValueError("wrong number of f80 probe rows")
    for line, (name, size, align, stride, n, changed) in zip(lines[3:], expected):
        fields = line.split()
        if fields[:4] != ["image", name, str(size), str(align)]:
            raise ValueError(f"expected {name} size {size} align {align}, got {fields[:4]}")
        if len(fields) != size + 4 or any(not re.fullmatch("[0-9a-f]{2}", b) for b in fields[4:]):
            raise ValueError(f"{name}: expected {size} bytes")
        image = bytes.fromhex(" ".join(fields[4:]))
        for i in range(n):
            start = i * stride
            actual = image[start:start + 10]
            value = lane(i, i == changed)
            if actual != value:
                raise ValueError(f"{name} lane {i} byte {start}: expected {value.hex()}, got {actual.hex()}")


if __name__ == "__main__":
    version, target, mode, *paths = sys.argv[1:]
    if not paths:
        sys.exit("expected at least one probe output")
    for path in paths:
        try:
            check(Path(path).read_text(), version, target, mode)
        except ValueError as exc:
            sys.exit(f"{path}: {exc}")
