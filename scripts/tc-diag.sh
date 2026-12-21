set -x
echo CAS=$AIR2LEAN_CAS_DIR
scripts/full-build.sh --no-fixtures --rss-mib 8000 || exit 1
T=$(python3 -B scripts/lean-deps.py --all)
env -u AIR2LEAN_CAS_DIR python3 -B scripts/build-guard.py --rss-mib 3000 --lean-threads 1 -- lake build --no-build $T 2>&1 | tail -40
