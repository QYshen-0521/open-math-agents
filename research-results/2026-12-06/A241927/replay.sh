#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
mkdir -p "$work"/{OMAStatements,A241927}
export LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}"
cp "${1:-../../statements/oeis-a241927.lean}" "$work/OMAStatements/S_oeis_a241927.lean"
cp A241927/{Progressions,Forced}.lean "$work/A241927/"
cd "$work"
lean --version
for x in OMAStatements/S_oeis_a241927 A241927/{Progressions,Forced}; do
  sha256sum "$x.lean"
  /usr/bin/time -f 'seconds=%e rss_kib=%M exit=%x' timeout 180 lean -j1 -o "$x.olean" "$x.lean"
done
