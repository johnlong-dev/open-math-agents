#!/usr/bin/env bash
# Run from any directory with the project's pinned Lean toolchain and Mathlib cache.
set -euo pipefail

src=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$src/../.." && pwd)
fc=${OMA_FC:-"$repo/.oma/formal-conjectures"}
build="$repo/.oma/erdos396-checked"
mkdir -p "$build"

if [ -x "$repo/.oma/elan/bin/lake" ]; then
  export ELAN_HOME="$repo/.oma/elan"
  export PATH="$ELAN_HOME/bin:$PATH"
fi

cd "$fc"
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
for unit in WeightedOffsets LocalCompensation CarryCover Companions DeficitStructure \
    DeficitCounterexample TwoPrimeDeficit WindowValuations TernaryClass EndpointObstruction; do
  lake env lean --root="$src" -o "$build/$unit.olean" "$src/$unit.lean"
done
lake env lean --root="$src" "$src/Audit.lean" | tee "$build/axioms.txt"
python3 - "$src/Audit.lean" "$build/axioms.txt" <<'PY'
from pathlib import Path
import re
import sys

expected = set(re.findall(r'^#print axioms (\S+)$', Path(sys.argv[1]).read_text(), re.M))
report = Path(sys.argv[2]).read_text()
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
checked = set(re.findall(r"'([^']+)' does not depend on any axioms", report))
for name, axioms in re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", report):
    extra = {axiom.strip() for axiom in axioms.split(',')} - allowed
    if extra:
        raise SystemExit(f'{name} depends on extra axioms {sorted(extra)}')
    checked.add(name)
if not expected or checked != expected:
    raise SystemExit(f'Incomplete axiom report for {sorted(expected ^ checked)}')
print(f'{len(checked)} declarations passed the axiom audit.')
PY
python3 "$src/verify_deficit_counterexample.py"
