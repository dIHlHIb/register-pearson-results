#!/bin/sh
set -eu
cd "$(dirname "$0")"
stage="$(mktemp -d)"
sources="Census Paths Bands Width Flow Necessary Routing Compiler Slim Offset Exact SizeLower OptSize Tradeoff Fixed Capacity Envelope AnyGap Boundary Rigidity JointBuild Family Interior Charge Narrow Separation Compression Round Pareto"
cleanup() {
  for f in $sources; do
    if test -f "$stage/$f.olean"; then unlink "$stage/$f.olean"; fi
  done
  for f in lean.log test.json; do
    if test -f "$stage/$f"; then unlink "$stage/$f"; fi
  done
  rmdir "$stage"
}
trap cleanup EXIT
export LEAN_PATH="$stage"
for f in $sources; do
  echo "Checking $f.lean"
  if ! "${LEAN:-lean}" -DwarningAsError=true -j1 -o "$stage/$f.olean" "$f.lean" >>"$stage/lean.log" 2>&1; then
    cat "$stage/lean.log" >&2
    exit 1
  fi
done
python3 -B - "$stage/lean.log" <<'PY'
import sys
from pathlib import Path
lines=Path(sys.argv[1]).read_text().splitlines()
if len(lines) != 44:
    raise SystemExit('Unexpected number of axiom checks')
for line in lines:
    if 'does not depend on any axioms' in line:
        continue
    if 'depends on axioms: [' not in line or set(line.split('[')[-1].rstrip(']').split(', '))-{'propext','Classical.choice','Quot.sound'}:
        raise SystemExit(line)
    print(line)
print('44 dependency reports checked')
PY
python3 -B checks.py > "$stage/test.json"
diff -u checks.json "$stage/test.json"
python3 -B machine.py 6 6 > "$stage/test.json"
diff -u majority14.json "$stage/test.json"
python3 -B families_check.py > "$stage/test.json"
diff -u families.json "$stage/test.json"
python3 -B check_pareto.py > "$stage/test.json"
diff -u pareto_checks.json "$stage/test.json"
echo "Verified 29 proof modules, the numerical checks and the sample gate table."
