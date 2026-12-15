#!/bin/sh
# Run from any directory. The optional native and MATLAB tests need extra tools.
set -eu
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
version=$("${LEAN:-lean}" --version)
case "$version" in
    *"version 4.19.0,"*|*"version 4.19.0 "*) printf '%s\n' "$version" ;;
    *) echo 'Lean 4.19.0 is required. See README.md.' >&2; exit 1 ;;
esac
python3 - <<'PY'
import hashlib
import pathlib
import sys

if sys.version_info < (3, 10):
    raise SystemExit("Python 3.10+ is required")
for folder in ("abelian-register", "monotone-pearson", "thresholds"):
    root = pathlib.Path(folder)
    manifest = "SHA256SUMS" if folder == "thresholds" else "MANIFEST.sha256"
    rows = (root / manifest).read_text(encoding="utf-8").splitlines()
    for row in rows:
        wanted, name = row.split("  ", 1)
        if not name or ".." in pathlib.Path(name).parts or pathlib.Path(name).is_absolute():
            raise SystemExit("Invalid manifest entry")
        path = root / name
        if hashlib.sha256(path.read_bytes()).hexdigest() != wanted:
            raise SystemExit("Checksum mismatch: "+str(path))
    print(f"{folder}: verified {len(rows)} files")
PY
scratch=$(mktemp -d)
cleanup() {
    for log in "$scratch/register" "$scratch/pearson"; do
        if test -f "$log"; then unlink "$log"; fi
    done
    rmdir "$scratch"
}
trap cleanup EXIT
run_checks() {
    printf 'Running %s\n' "$1"
    if ! sh "$1" > "$2" 2>&1; then
        cat "$2" >&2
        exit 1
    fi
    python3 - "$2" "$3" "$4" <<'PY'
from pathlib import Path
import sys

log, reference, expected = sys.argv[1:]
def checks(path):
    return [s for s in Path(path).read_text(encoding="utf-8").splitlines()
            if "depends on axioms:" in s or "does not depend on any axioms" in s]
actual = checks(log)
if actual != checks(reference) or len(actual) != int(expected):
    raise SystemExit("Axiom dependency list changed")
for line in actual:
    if "depends on axioms:" in line:
        deps = line.split("depends on axioms:")[1].strip(" []").split(", ")
        if set(deps) - {"propext", "Classical.choice", "Quot.sound"}:
            raise SystemExit("Unexpected axiom in "+line)
print(len(actual), "dependency checks reproduced")
PY
    tail -1 "$2"
}
run_checks abelian-register/verify_core.sh "$scratch/register" abelian-register/core.log 633
run_checks monotone-pearson/verify_pearson.sh "$scratch/pearson" monotone-pearson/verification.log 1087
sh thresholds/verify.sh
echo 'PASS: three proof builds, axiom checks and requested data checks.'
