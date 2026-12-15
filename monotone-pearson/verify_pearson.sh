#!/bin/sh
set -eu
cd "$(dirname "$0")"
build="$(mktemp -d)"
sources="CorrelationKernel SparseReadout MovingVariance TentLoss TentPacket Packing PearsonGate Calibration OVGate PacketOverlap Alignments Combined Placed PlaceAtoms PlaceMix PlaceCross PlaceSteps WindowGeometry WindowBasis PlaceSlope WindowLayout OVSignal Quadratic SparseShape BalancedRows ThresholdWindow IntersectionSignal BitDependence SampleProjection BooleanProduct BlockError StrictSandwich Screen Buffered BufferedGate PieceSigns SplineTail OutputBudget CutBudget MarginFamily BucketCost BucketMoment BucketTail DyadicBudget DyadicHash EventMass GridChord GridCurvature LocalDegree MarginSpline PartExponent WindowPartition BucketBridge BucketBudget DyadicOdds DyadicRetry DyadicStep MarginEngine MarginGap MarginRows BucketReconstruct BucketWork DyadicNoise DyadicWork MarginBuffer MarginEnergy MarginError MarginReverse MarginScale DyadicRoutes GridGate GridIdentity MarginRaw MarginTransfer DyadicMean DyadicProducts DyadicTerminal GridInterpolated MarginUpper DyadicCoin DyadicInput DyadicPath MarginSharp DyadicAlgorithm DyadicSkew Adaptive AdaptiveCost AdaptiveRetry RampEnergy PulseWindows PulseMass PulseSignal PulseFamily PulseRange BoxPackets BoxCertificate BoxWork VariationBudget Coherent CoherentMass CoherentPower CoherentGap CoherentSharp CoherentScale CarrierBlock CarrierLayout CarrierLaw CarrierGuard CarrierReport CarrierScale CarrierCuts CarrierCertificate CarrierExample CarrierNegative SeparateScale SeparateChoice SeparatePower SeparateLower GroupedCarrier YoungSum TemplateTV WindowTV MarginChange TemplateBound BlockCenter SubBlock NormLayers PatternPieces AsymmetricUpper StepSweep EdgePeriod DriftCell CellSearch"
finish() {
  for src in $sources; do
    if test -f "$build/$src.olean"; then unlink "$build/$src.olean"; fi
  done
  for key in match projection certified events grid adaptive box variation joint carrier separate step trillion catalog drift native; do
    if test -f "$build/$key.json"; then unlink "$build/$key.json"; fi
  done
  rmdir "$build"
}
trap finish EXIT
export LEAN_PATH="$build"
export PYTHONDONTWRITEBYTECODE=1
for src in $sources; do
  printf 'Checking %s.lean\n' "$src"
  "${LEAN:-lean}" -DwarningAsError=true -j1 -o "$build/$src.olean" "$src.lean"
done
for key in match projection certified events grid adaptive box variation joint carrier separate step trillion catalog drift; do
  script="check_$key.py"
  if test "$key" = match; then script=check_matches.py; fi
  if test "$key" = trillion; then
    python3 -B trillion.py --full > "$build/$key.json"
  else
    python3 -B "$script" > "$build/$key.json"
  fi
  diff -u "${key}_checks.json" "$build/$key.json"
  echo "$key data reproduced"
done
batch=checkPearson
if test "${RUN_NATIVE:-0}" = 1; then
  python3 -B check_native.py > "$build/native.json"
  diff -u native_checks.json "$build/native.json"
  batch='checkPearson; checkNative(false)'
  echo 'C++ integer tests reproduced'
fi
if test "${RUN_MATLAB:-0}" = 1; then
  "${MATLAB:-matlab}" -singleCompThread -batch "$batch"
fi
echo 'All requested checks passed.'
