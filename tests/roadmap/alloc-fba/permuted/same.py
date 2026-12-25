#!/usr/bin/env python3
"""permuted/client/heap/FixedBufferAllocator.zig is the std file of the stock compiler ZIG with its
two fields in the other order, and permuted/client.zig is ../client.zig over it.

    python3 -B tests/roadmap/alloc-fba/permuted/same.py ZIG
"""
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
NAME = 'client/heap/FixedBufferAllocator.zig'


def swapped(text, old, new):
    if text.count(old) != 1:
        sys.exit(f'{old!r} does not occur exactly once')
    return text.replace(old, new)


lib = Path(re.search(r'lib_dir"?\s*[:=]\s*"([^"]+)"', subprocess.run(
    [sys.argv[1], 'env'], check=True, capture_output=True, text=True).stdout).group(1))
std = swapped((lib / 'std/heap/FixedBufferAllocator.zig').read_text(), '@import("../std.zig")', '@import("std")')
std = swapped(std, 'end_index: usize,\nbuffer: []u8,\n', 'buffer: []u8,\nend_index: usize,\n')
if re.sub(r'\A(//.*\n)+', '', (HERE / NAME).read_text()) != std:
    sys.exit(f"permuted/{NAME} is not this compiler's file with the fields permuted")
client = swapped((HERE.parent / 'client.zig').read_text(), 'const std = @import("std");\n',
                 f'const FixedBufferAllocator = @import("{NAME}");\n')
if (HERE / 'client.zig').read_text() != client.replace('std.heap.FixedBufferAllocator', 'FixedBufferAllocator'):
    sys.exit('permuted/client.zig is not client.zig over the permuted allocator')
