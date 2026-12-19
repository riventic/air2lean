"""Translation options shared by golden generation and canonical-body checks."""

from pathlib import Path


def translation_args(example, host, exists, read_text):
    """Read from a checkout or Git snapshot. An OS file replaces all defaults, even if empty."""
    base = f"examples/{example}/translate"
    for path in (f"{base}-{host.partition('-')[0]}.args", f"{base}.args"):
        if exists(path):
            return read_text(path).split()
    return []


def example_args(root, example, host="linux"):
    """Public bodies and stage2 use Linux. Host-specific checks supply their own OS."""
    root = Path(root)
    return translation_args(example, host, lambda p: (root / p).is_file(),
                            lambda p: (root / p).read_text(encoding="utf-8"))
