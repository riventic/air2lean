cd "$(dirname "$0")/.."
T=$(python3 -B scripts/lean-deps.py --all)
pids=""
trap 'kill $pids 2>/dev/null' EXIT
for i in 1 2 3; do
  (end=$((SECONDS+240)); while [ $SECONDS -lt $end ]; do python3 -B scripts/fixtures.py build >/dev/null 2>&1; done) &
  pids="$pids $!"
done
bad=0; n=0
end=$((SECONDS+240))
while [ $SECONDS -lt $end ]; do
  out=$(env -u AIR2LEAN_CAS_DIR lake build --no-build $T 2>&1); rc=$?
  n=$((n+1))
  if [ $rc != 0 ]; then bad=$((bad+1)); echo "$out" | grep -E "Building|error" | head -5; fi
done
echo "runs=$n bad=$bad"
