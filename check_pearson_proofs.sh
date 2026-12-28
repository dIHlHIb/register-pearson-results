#!/bin/sh
# dIHlHIb. AI-generated. No human review.
set -eu
cd "$(dirname "$0")"
lean --version | grep 'version 4\.19\.0[ ,)]'
for f in PearsonEdge.lean PearsonWork.lean PearsonMajority.lean; do
    lean -j1 "$f"
done
