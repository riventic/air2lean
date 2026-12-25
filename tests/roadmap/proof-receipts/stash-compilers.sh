# Sourced by CI's "Revision-bound theorem audit receipt" step (docs/proof-receipts.md): the receipt
# audits a checkout without the compilers that CI unpacks at its root. Moves the ones present out
# of $repo_root into a new directory under $temp_root (both physical paths) and puts them back when
# the shell exits, also after a failure. A checkout that has none (a local run: the compilers come
# from the shared cache) has nothing to move. test_ci_stash.py runs this file with stubs.
receipt_compilers=(host-zig zig-air-0.16.0)
compiler_stash=$(mktemp -d "$temp_root/proof-receipt-compilers.XXXXXX")
restore_receipt_compilers() {
  original_status=$?
  trap - EXIT
  restore_failed=0
  for compiler in "${receipt_compilers[@]}"; do
    if [ -e "$compiler_stash/$compiler" ] || [ -L "$compiler_stash/$compiler" ]; then
      if [ -e "$repo_root/$compiler" ] || [ -L "$repo_root/$compiler" ]; then
        echo "proof receipt compiler restore collision: $repo_root/$compiler; retained $compiler_stash/$compiler" >&2
        restore_failed=1
      elif ! mv -T --no-clobber -- "$compiler_stash/$compiler" "$repo_root/$compiler"; then
        echo "proof receipt compiler restore failed: $compiler_stash/$compiler" >&2
        restore_failed=1
      elif [ -e "$compiler_stash/$compiler" ] || [ -L "$compiler_stash/$compiler" ]; then
        echo "proof receipt compiler restore skipped; retained $compiler_stash/$compiler" >&2
        restore_failed=1
      fi
    fi
  done
  if [ "$original_status" -eq 0 ] && [ "$restore_failed" -ne 0 ]; then original_status=2; fi
  exit "$original_status"
}
# Install before validation or either move; a partial setup also restores owned roots.
trap restore_receipt_compilers EXIT
python3 - "$repo_root" "$compiler_stash" "${receipt_compilers[@]}" <<'PYSTASH'
from pathlib import Path
import subprocess, sys
root, stash = map(Path, sys.argv[1:3])
names = sys.argv[3:]
if root.resolve(strict=True) != root or stash.resolve(strict=True) != stash or stash.is_relative_to(root):
    raise SystemExit('proof receipt compiler stash requires physical paths outside the checkout')
tracked = subprocess.run(['git', '-C', str(root), 'ls-files', '-z', '--', *names],
                         check=True, stdout=subprocess.PIPE, timeout=5).stdout
if tracked:
    raise SystemExit('proof receipt compiler roots contain tracked files')
for name in names:
    path = root / name
    if not path.exists() and not path.is_symlink():
        continue
    if path.is_symlink() or not path.is_dir() or path.resolve(strict=True) != path:
        raise SystemExit('proof receipt compiler root must be a physical directory: ' + str(path))
PYSTASH
for compiler in "${receipt_compilers[@]}"; do
  [ -e "$repo_root/$compiler" ] || continue
  mv -T --no-clobber -- "$repo_root/$compiler" "$compiler_stash/$compiler"
  if [ -e "$repo_root/$compiler" ] || [ -L "$repo_root/$compiler" ]; then
    echo "proof receipt compiler stash move incomplete: $repo_root/$compiler" >&2
    exit 2
  fi
done
