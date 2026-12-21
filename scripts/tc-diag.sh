T=$(python3 -B scripts/lean-deps.py --all)
python3 -B scripts/fixtures.py build 2>&1 | tail -5
echo ---- nocas
env -u AIR2LEAN_CAS_DIR lake build --no-build $T 2>&1 | tail -30
echo ---- cas
lake build --no-build $T 2>&1 | tail -5
