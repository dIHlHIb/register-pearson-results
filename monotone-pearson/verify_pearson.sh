#!/bin/sh
set -eu
cd "$(dirname "$0")"
build="$(mktemp -d)"
sources="CorrelationKernel SparseReadout MovingVariance TentLoss TentPacket Packing PearsonGate Calibration OVGate PacketOverlap Alignments Combined Placed PlaceAtoms PlaceMix PlaceCross PlaceSteps WindowGeometry WindowBasis PlaceSlope WindowLayout OVSignal Quadratic SparseShape BalancedRows ThresholdWindow IntersectionSignal BitDependence SampleProjection BooleanProduct BlockError StrictSandwich Screen Buffered BufferedGate PieceSigns SplineTail OutputBudget CutBudget MarginFamily BucketCost BucketMoment BucketTail DyadicBudget DyadicHash EventMass GridChord GridCurvature LocalDegree MarginSpline PartExponent WindowPartition BucketBridge BucketBudget DyadicOdds DyadicRetry DyadicStep MarginEngine MarginGap MarginRows BucketReconstruct BucketWork DyadicNoise DyadicWork MarginBuffer MarginEnergy MarginError MarginReverse MarginScale DyadicRoutes GridGate GridIdentity MarginRaw MarginTransfer DyadicMean DyadicProducts DyadicTerminal GridInterpolated MarginUpper DyadicCoin DyadicInput DyadicPath MarginSharp DyadicAlgorithm DyadicSkew Adaptive AdaptiveCost AdaptiveRetry RampEnergy PulseWindows PulseMass PulseSignal PulseFamily PulseRange BoxPackets BoxCertificate BoxWork VariationBudget Coherent CoherentMass CoherentPower CoherentGap CoherentSharp CoherentScale CarrierBlock CarrierLayout CarrierLaw CarrierGuard CarrierReport CarrierScale CarrierCuts CarrierCertificate CarrierExample CarrierNegative SeparateScale SeparateChoice SeparatePower SeparateLower GroupedCarrier YoungSum TemplateTV WindowTV MarginChange TemplateBound BlockCenter SubBlock NormLayers PatternPieces AsymmetricUpper StepSweep EdgePeriod DriftCell CellSearch BitMass BitConcentration BitEnvelope BitCharges BitTemplate BitSwitch BitCover BitUpper BitFees AlphabetCost AlphabetAnchor AlphabetSplit AlphabetUpper BinaryChoice BinaryYoung BinaryAlternation BinaryCubic BinaryRotation BinaryMix BinaryExamples PrefixSearch GridTriangle GridRepair GridAnchor GridResidual GridClip GridMass GridWork BinaryInsert BinaryRaised BinaryFloorChoice BinaryUniform BinaryEndpoint BinaryPick BinaryRetain BinaryDual TranslateRank CycleOverlap CyclePacking BinaryNeighbors BinaryMarkers BinaryClipped BinaryDistance TripleCubic TripleMoments TripleBits TripleProjection TripleDual TripleText TripleMonotone WordShort WordDual WordTail WordCrossover WordReplace WordRoute WordBracket WordMiddle WordOctic WordPhases WordRolling WordFive WordGroup WordRadicals WordConjugates LagTwo WordTwelve PriceRefine ThreeBasis CurveControl PeriodicMix PeriodicPair PhaseAverage FourPhase BulkPeriod BulkDecode BulkLedger BulkLayout BulkTotals BulkCertificate BulkNine BulkOracle BulkPulse GolayTrain GolayBlocks GolayRamp GolayScales GolayProfile GolayOracle PeakTile PeakPack PeakDecode PeakBound PeakProof PeakFinite PeakEdges PeakReport TraceAverage TraceScale TraceAmplitude TraceStep TraceWeight TraceNecessity TraceDigits TraceLane TraceAssembly TraceEncode TracePlan TraceAllot TracePack TraceSynthesis TraceFinite TraceFeedback TraceBoundary TraceColumns TraceCapacity TraceCatalogue SharpLength SharpMiddle SharpLarge SharpPrice SharpMoment SharpProjection SharpSegments SharpAtom SharpGlue SharpBound SharpCell SharpExact ThreePolar ThreeSupport ThreeEnvelope UniversalCell UniversalFar UniversalToll UniversalBound UniversalGram UniversalFilter UniversalTest UniversalCenter UniversalHigh UniversalTail UniversalPrice UniversalZone UniversalOrthogonal UniversalResponse UniversalMass UniversalHard UniversalWord UniversalDictionary UniversalPad UniversalCommon UniversalTrillion EntropyCharge EntropyVariance EntropyDeficit EntropyMoment JointChain JointSum JointScale JointSquare JointLag JointAtom JointBound JointSlide JointMessage JointBinary JointTiles JointReply BankCell BankValue BankLayout BankPower BankProduct BankTheorem FrameIdentity MotifSum ShortCut ShortBill ConePolynomial ConeChange ConeCheck MotifEnergy MotifData ConeData ShortRows ShortTable ChannelVertex ChannelNumbers ConeRun FrameChannels FrameBlocks FrameSix FrameChoice TypeRounding TypeExchange GameSeparation GameNoise GameRatio MajorityScore MajorityMass MajorityLog MajorityRun MomentMajorant ReversePair ReverseStep ReverseLaw ReverseInitial ReverseChannel SexticRay ReverseSeries MomentNewton MomentCheck MomentMiddle MomentRun Motif10 Motif36 MotifFrame MotifShift MotifPattern MotifPrice MotifCombine MotifBound ScaleBox ScalePrice ScaleMaximum ScaleGap ScaleAverage ScaleCover ScaleChunks ScaleTrim ScaleTheorem RateTruncate RateChunks RateAdaptive SexticMoment SexticTable BlockDual BlockSeam BlockMass WaveCut WaveData WaveBounds WaveRun PhaseLeg PhaseGrid PhaseRun TestPeriod TestPrice TestGap"
keys="match projection certified events grid adaptive box variation joint carrier separate alphabet binary cubic cutoff stability triple word patterns forcing complete algebraic quartic phases five twelve step trillion catalog drift lag prices curve periodic stabilization bulk bulk_family golay peaks peak_cap edges edge_search trace_synthesis trace_capacity sharp_lag three_scores universal storage sparse_book bank"
finish() {
  for src in $sources; do
    if test -f "$build/$src.olean"; then unlink "$build/$src.olean"; fi
  done
  for key in $keys native; do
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
for key in $keys; do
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
