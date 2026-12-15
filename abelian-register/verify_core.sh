#!/bin/sh
set -eu
cd "$(dirname "$0")"
build="$(mktemp -d)"
sources="Counting UniqueSum RegisterBridge RegisterLower DetUpper Register RegisterSharp TwoBit Shift ChipExample MaxLoss LossFrontier ProductBound FactorTwo OneBit OneNecessary ShiftNecessary ShiftTwo ExactCoarse Sharp GridConverse ParityFamily InfiniteSharp WrapCost WrapWitness NoWrap ChipFrontier AffineLift AffineLocal Balanced AffineOptimal Slope SlopeWitness SlopeLocal SlopeMatch SlopeCritical SlopePair SlopeSpan SlopeRescue SlopeSelect SlopeUpper SlopeExact SlopePeak SlopeDual SlopeCover SevenSelect SevenExact Corner CornerBudget CornerUpper CornerPrice CornerSelect CornerExact CornerCatalog BytePrices Plateau PlateauBase PlateauBad PlateauFull PlateauCore PlateauDecode PlateauPrice PlateauMatch PlateauExact PlateauReverse PlateauBand ChipRanges PhaseTable PhaseLocal PhaseGlobal PhaseCapacity PhaseExact PhaseUnique PhaseDecoder PhaseFreedom ReservePrice ReserveLift ReserveJump ReserveBad ReservePay ReserveFlex ReserveFund ReserveExact ReserveLocal ReserveStructure ReservePhase AffineRectangle ReserveLimit ReserveCyclic IntervalRows IntervalPrice IntervalReverse IntervalSplit IntervalWrap IntervalExact IntervalGroup SlopeGrid GridLift GridRows GridTrade GridDraw GridLedger GridRedeem GridBalance GridExact GridPhase GridPin GridWindow GridSloped BlockLift BlockWord GridCircuit TopRow TopMoves TopBalance TopBand TopExact CrossBase CrossSmall CrossSplit CrossPair CrossHigh CrossLow CrossNeed CrossExact ReadMask ReadRow ReadLower ReadUpper RectLift RectTrade RectDraw RectFee RectLedger RectExact SharpFamily SharpWalk SharpGrid SharpRay SharpExtend SharpMin SharpPair SharpSets SharpAtom SharpExit SharpChain SharpHoles SharpCritical SharpBudget SharpStart SharpInverse SharpWitness SharpThreshold SharpSubsets MixedBase MixedFree MixedSaturation MixedModel MixedReplace MixedCharge MixedInverse MixedSharp FreeSharp LoneSharp AllLengths ShortWords BoundaryFree BoundaryRows Boundary BoundaryShape BoundarySharp BoundaryPair BoundaryThree BoundaryFamily BoundaryClass BoundaryExample BoundaryFibers BoundaryDescent BoundaryChain BoundarySingle BoundaryBlocks BoundaryExact GainStep GainMix AxisBase AxisPack AxisChart AxisLoad AxisWord AxisPeriod AxisPath AxisRoute AxisLine AxisDichotomy AxisBoundary BankScale BankReserve GainPairs GainPeak GainSlopes GainMoves GainMid GainChoice BankInput BankJoin ExponentSplit ExponentOrder ExponentUpper PlanBalance PlanPieces PlanFour ExponentLaw ExponentProduct ExponentBatch BoostPrice BoostFloor BoostBinary BoostWrap BoostHit BoostRare BoostLoops BoostTally BoostAnchor BoostPack BoostScale BoostJoin BoostRatio TwinOuter TwinInner TwinRate TwinBounds TwinLaw TwinGap MidFree MidSplit MidAchieve MidIndex ParityTrace ParityProduct ParityLayout UnaryPath LayoutOrder LayoutGap FlagRows FlagLift LayoutRank WeightBool WeightChain WeightRank WeightForce WeightDrop WeightCost WeightLane WeightMixed WeightThird WeightPanel WeightCut WeightWide WeightBest LayerRows LayerBands LayerSplit LayerByte QuadAxes QuadRank QuadCost QuadExact ReadRows ReadGain ReadScale ReadLift ReadPrice ReadPick ReadBound ReadSharp ReadBulk HalfMove HalfPair HalfShift HalfSwap HalfLift HalfPrice HalfOdd HalfCost HalfExact HalfDistance HalfCells ResidueMove ResidueFee ResidueBound ResidueByte ResidueScale ResidueRaw ResidueTest"
finish() {
  for src in $sources; do
    if test -f "$build/$src.olean"; then unlink "$build/$src.olean"; fi
  done
  if test -f "$build/register.json"; then unlink "$build/register.json"; fi
  if test -f "$build/band.json"; then unlink "$build/band.json"; fi
  if test -f "$build/phase.json"; then unlink "$build/phase.json"; fi
  rmdir "$build"
}
trap finish EXIT
export LEAN_PATH="$build"
python3 -B check_phases.py > "$build/phase.json"
diff -u phase_checks.json "$build/phase.json"
echo 'phase tests reproduced'
python3 -B check_intervals.py | diff -u interval_checks.json -
python3 -B check_encoders.py | diff -u encoder_checks.json -
echo 'optimal encoder counts reproduced'
python3 -B check_rectangles.py | diff -u rectangle_checks.json -
echo 'interval and affine tests reproduced'
python3 -B counter_tree.py | diff -u counter_checks.json -
python3 -B counter_tree.py --sweep | diff -u counter_sweep.json -
echo 'counter network checks reproduced'
python3 -B collision.py --check | diff -u collision_checks.json -
python3 -B check_exponent.py | diff -u exponent_checks.json -
echo 'exponent tests reproduced'
for src in $sources; do
  printf 'Checking %s.lean\n' "$src"
  "${LEAN:-lean}" -DwarningAsError=true -j1 -o "$build/$src.olean" "$src.lean"
done
python3 -B check_register.py > "$build/register.json"
diff -u register_checks.json "$build/register.json"
python3 -B check_bands.py > "$build/band.json"
diff -u band_checks.json "$build/band.json"
echo 'All core proofs compiled. Register data reproduced.'
