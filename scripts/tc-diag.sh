T=$(python3 -B scripts/lean-deps.py --all)
env -u AIR2LEAN_CAS_DIR lake build --no-build $T 2>&1 | tail -30
echo ---- with cas
lake build --no-build $T 2>&1 | tail -5
for m in ZigLean.Range ZigLean.Bit; do ls -la --time-style=full-iso .lake/build/lib/lean/$m.* .lake/build/ir/$m.* 2>&1 | head; done
