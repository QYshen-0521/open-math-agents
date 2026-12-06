#!/usr/bin/env bash
# Run with the repository's Lean 4.33.1 and mathlib on the search path.
set -euo pipefail
cd "$(dirname "$0")/.."
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
mkdir -p "$work"/{OMAStatements,OMAReductions,A121571}
export LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}"
cp A121571/upstream/oeis-a121571.lean "$work/OMAStatements/S_oeis_a121571.lean"
cp A121571/upstream/oeis-a121571.R1.lean "$work/OMAReductions/R_oeis_a121571_R1.lean"
cp A121571/upstream/oeis-a121571.R1.H3.R1.lean "$work/OMAReductions/R_oeis_a121571_R1_H3_R1.lean"
for x in Quotient BitRows H4Rows Pilot145 H4Packed H4Exact Pages PageCount PagePilot PageTotal PageBench; do
  cp "A121571/$x.lean" "$work/A121571/"
done
cd "$work"
lean --version
for x in OMAStatements/S_oeis_a121571 OMAReductions/R_oeis_a121571_R1 OMAReductions/R_oeis_a121571_R1_H3_R1 A121571/{Quotient,BitRows,H4Rows,Pilot145,H4Packed,H4Exact,Pages,PageCount,PagePilot,PageTotal,PageBench}; do
  sha256sum "$x.lean"
  /usr/bin/time -f 'seconds=%e rss_kib=%M exit=%x' timeout 240 lean -j1 -o "$x.olean" "$x.lean"
done
