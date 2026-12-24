"""The start memory of a run of a generated module (docs/generated-code.md §Globals), for the tools
that run one: `scripts/lean-eval.py` and `tests/roadmap/fuzz/zig_gen.py`."""
import re

# A program that reads the oracle of arbitrary words takes them as `mem0`'s last parameter: return
# addresses, for example. A run that is compared with native code gets distinct words that are never
# 0, as no native return address is 0; a query past the last one answers 0. The result of such a run
# must not depend on them.
WORDS = '(Array.ofFn fun k : Fin 1024 => BitVec.ofNat 64 (0x400010 + 16 * k.val))'


def start_memory(gen_text):
    """The module's start memory as Lean text, without its namespace; None if it has no `mem0`."""
    mem0 = re.search(r'^def mem0 (.*)$', gen_text, re.M)
    if not mem0:
        return None
    return 'mem0 .fresh' + (f' {WORDS}' if '(arbitrary : ' in mem0[1] else '')
