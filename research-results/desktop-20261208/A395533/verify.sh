#!/usr/bin/env bash
# Lean 4.33.1 and the pinned Mathlib environment from the Left to Solve checker.
# OMA_MATHLIB, LEAN_HOME and LEAN_CHECKER may be set explicitly.
set -eu
S=$(cd "$(dirname "$0")" && pwd)
D=${LEAN_HOME:-$HOME/.cache/oma-lean-4.33.1}
M=${OMA_MATHLIB:-$D/site-lib}
W=$(mktemp -d)
trap 'rm -f "$W"/SieveCli.c "$W"/SieveCore.c' EXIT
export PATH="$D/bin:$PATH"
export LEAN_PATH="$W:$M"
mkdir "$W/OMAStatements"
cp "$S/Statement.lean" "$W/OMAStatements/S_oeis_a395533.lean"
cp "$S"/{Sigma,SieveCore,Sieve,Audit,SieveCli}.lean "$W/"
cd "$W"
for f in OMAStatements/S_oeis_a395533 Sigma SieveCore Sieve Audit; do
  "$D/bin/lean" -j1 -o "$f.olean" "$f.lean"
done
if [[ -n "${LEAN_CHECKER:-}" ]]; then
  for f in Sigma SieveCore Sieve; do "$D/bin/lean" -j1 --run "$LEAN_CHECKER" --verbose "$f"; done
fi
if [[ "${1:-}" = native ]]; then
  "$D/bin/lean" -j1 -c SieveCore.c SieveCore.lean
  "$D/bin/lean" -j1 -c SieveCli.c SieveCli.lean
  if [[ -x "$D/bin/leanc" ]]; then
    "$D/bin/leanc" -O3 -DNDEBUG -o sigma-check SieveCore.c SieveCli.c
  else
    gcc -O3 -fwrapv -DNDEBUG -I"${LEAN_HEADER_ROOT:-$D/include}" -L"$D/lib/lean" -Wl,-rpath,"$D/lib/lean" SieveCore.c SieveCli.c -lleanshared -o sigma-check
  fi
  ./sigma-check 5591723860 1048576
fi
