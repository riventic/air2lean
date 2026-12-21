env -u AIR2LEAN_CAS_DIR lake build --no-build ZigLean.Range ZigLean.Bit:c.o ZigLean.Sep.Full.Const 2>&1 | tail -20
ls -la --time-style=full-iso .lake/build/lib/lean/ZigLean/Range* .lake/build/ir/ZigLean/Range* .lake/build/lib/lean/ZigLean/Sep/Full/Const* | head -20
git log -1 --format=%H
