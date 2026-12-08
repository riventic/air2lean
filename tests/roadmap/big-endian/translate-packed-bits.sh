#!/usr/bin/env bash
# TEMP helper (deleted before READY): translate packed_bits.zig's exports.
set -euo pipefail
cd "$(dirname "$0")/../../.."
for v in 0.17.1 0.16.0; do
  V="V${v//./_}"
  for pair in S390x:s390x-linux Mips64:mips64-linux X64:x86_64-linux; do
    ns=${pair%%:*}; t=${pair#*:}
    out=tests/roadmap/big-endian/BigEndian/PackedBits/$V/$ns
    mkdir -p "$out"
    .lake/build/bin/air2lean "tests/roadmap/big-endian/air/$v/packed_bits/$t" -o "$out/Gen.lean" \
      --namespace "BigEndian.PackedBits.$V.$ns" --prefix packed_bits.
  done
done
