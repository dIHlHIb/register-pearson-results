# An exact error gap between groups of the same order

Let t = 2^k, k ≥ 8. There are t independently chosen bytes. Position i sends
an arbitrary function eᵢ of its byte into the **same** finite abelian group G.
The decoder observes only the sum of these group elements. The target S is the
ordinary integer sum. Tables may be different at every position. There is no
monotonicity, common gain, no-wrap or linearity assumption.

For fixed tables define the diameter B as the largest value of S(x)−S(y)
over pairs with the same group sum. This formulation eliminates the decoder.
In any occupied fiber, the midpoint of its two extreme sums realizes half
its diameter as real absolute error. Rounding gives the optimal integer error
⌈B/2⌉. The collision lower bound uses integer sums throughout, so allowing a
real-valued lookup cannot reduce the half-diameter bound. Lean proves the
collision and the integer statements. The real-valued consequence uses the
triangle inequality.

## Theorem

Among **noncyclic** abelian groups of order **exactly 8t** the minimum B
is **51t−2**. The minimum worst absolute error is **51t/2−1**. The only
attaining isomorphism type is **C(4t) × C(2)**, where C(m) denotes addition
modulo m. All other noncyclic types have integer error at least 85t/2−88.

| t | States | Best noncyclic split | Exact error | Lower bound for every other noncyclic type |
|---:|---:|:---|---:|---:|
| 256 | 2,048 | 10+1 | 6,527 | 10,792 |
| 512 | 4,096 | 11+1 | 13,055 | 21,672 |
| 1,024 | 8,192 | 12+1 | 26,111 | 43,432 |

The last column gives lower bounds. At 256 bytes the exact optimum for
[the 9+2 split](WEIGHTED.md) is still unknown, between 10,792 and 10,858
inclusive. The optimum for a single
11-bit cyclic lane is 3,596. Restricting the group changes the problem.
The theorem does not optimize over all noncyclic groups of order *at most* 8t.

[Global statements](FiberExact.lean) · [Classification at an error or diameter budget](FiberGroups.lean) · [256-byte instance](BinaryEleven.lean) · [Concrete input pairs](LookupBridge.lean)

### A construction to keep in mind

For the first byte write q = min(⌊x/52⌋,3) and b = [x−52q ≥ 50].
Each other byte sends q = ⌊x/52⌋ and zero in the bit lane. Then

    0 ≤ Σ q ≤ 3 + 4(t−1) = 4t−1
    0 ≤ S − 52 Σ q − 50 b ≤ 49 + 51(t−1) = 51t−2.

Add 51t/2−1 to the linear estimate. Both endpoints occur. The first
row ignores its lowest bit and the rest ignore their two lowest bits.
[Construction](LowWire.lean) · [Input support and circuits](SPLIT-HARDWARE.md)

## Guide to the converse

The following is a proof guide. In particular the base case has several
integer rounding and bit-compatibility arguments for which the linked Lean
files give the full case splits.

### 1. Restricting the group

A group of order 2^(k+3) splits into cyclic binary lanes. The proof selects
an element of largest order, constructs a projection onto its cyclic subgroup
and recurses on the smaller kernel. It also transports tables and collisions
through the group maps. This makes the use of the classification explicit
in the formal argument. [Projection](BinaryProject.lean) · [Splitting](BinarySplit.lean) · [Transport](BinaryTransport.lean)

If the largest width is k+2 then just one bit remains. If it is k+1 or k,
the remaining lanes have combined capacity at most 3 or 7 respectively.
The [weighted finite-difference bounds](WEIGHTED.md) apply in both cases.
For still smaller largest width the sum of capacities is at most t and the
[dense formula](LANES.md) suffices. This gives 2D ≥ 85t−176 for integer
error D outside the winning noncyclic type. [Details](FiberLanes.lean)

### 2. Getting structure from small fibers

Write M=4t for the main modulus and let a row change mean two byte choices.
A change has an ordinary signed difference v, a main displacement d modulo M
and an XOR difference in the bit. Changes on disjoint rows add, with XOR in
the last coordinate. A zero displacement with zero XOR forces B ≥ v.

The weighted argument allows a whole block of m rows to replace one row.
The key identity over the field of two elements is
(1+T)^(2^j) = 1+T^(2^j) for a translation T. A same-bit change with
2^j dividing d therefore consumes a large amount of the available difference
degree. Combining the block's actual separation with two alternative
weighted bounds on the block and a third on its complement gives the
following exclusion. [Power identity](GroupPower.lean) · [Block prices](GroupObstruction.lean)

* If B ≤ 51t+5, then v ≤ 99m+41 whenever 2^j ≥ 4m+14 or both m ≥ 2 and 2^j ≥ 8m.
* If B ≤ 51t−3, replace 41 by 33 and 14 by 11.

A second price bound gives 91t plus the number of rows failing a local test
at most B+10(M+4). The test, called [Thin](GroupCells.lean), requires a
Boolean function on residues modulo eight. Its value at zero is one, its
difference at step four is constant, and it vanishes on main differences for
all forward byte gaps of at least 52. A failure buys an extra unit of
separation in the rank argument. Thus at most 45 rows fail under the first
hypothesis, or 37 under the second. [Row bound](GroupRegular.lean)

For a passing row the displacement from 0 to 255 is 4 modulo eight. Pair
rows whose endpoint XOR changes agree. The pair displaces by a multiple of
eight, has zero XOR, and gains 510 in the true sum. The block exclusion
forces the sum of any 2^j disjoint such pairs, up to t/4 pairs, to be
8·2^j modulo 16·2^j. Induct on j by splitting in half and excluding the
next divisibility. Exchange one pair while retaining the other t/4−1 pairs.
All pair steps now agree modulo M. An odd rescaling makes this common step 8.
[Pair supply](PairedSupply.lean) · [Exchange](LiftSwap.lean) · [Normalization](LiftUnit.lean)

### 3. The 256-row base case

For the local estimates allow B ≤ 13,054, including the optimum.
The [block price](PairedRows.lean) here uses 99m+34 and the condition
2^j ≥ 4m+12 or (m ≥ 2 and 2^j ≥ 8m). At most 38 rows fail the
[local test](PairedSupply.lean). After normalization, a same-bit change on m ≤ 27 rows
whose displacement is divisible by eight has centered displacement at most
4m+10 in absolute value. To see why, choose its sign, then add disjoint
pairs to reach 512 or 1,024. If the original displacement was too large,
too few pairs suffice and the resulting ordinary separation violates the
block exclusion. [Local estimate](LocalAtom.lean)

A further change of coordinates and cancellation between short changes
put at least 255 rows on arcs of diameter 54. At least 230 fit on arcs
of diameter four. Intersect with the passing rows, then discard at most
two with the wrong endpoint orientation. This leaves at least 190 rows
with coordinates in 0…4, endpoints 0 and 4, and a strict increase across
any gap of at least 52. [Coordinates](LocalFrame.lean) · [Narrowing](LocalWidth.lean) · [Orientation](LocalShape.lean) · [Order](ShapeOrder.lean)

For the [minimum support theorem](EXACT-TAPS.md) we use these rows at
the optimum. For the rest of this error lower bound assume B ≤ 13,053.

First crossings of the four levels divide each selected row into five
intervals of lengths 52−aⱼ, with aⱼ ≥ 0 and Σaⱼ = 4. Only the two ends
of each interval have to carry the prescribed level. Their XOR changes
control whether a group of rows can cancel a displacement on the remaining
rows. The [case split](TopFill.lean) retains one of two kinds of blocks.

* **128 rows with a common bit rule.** After adding a fixed multiple of
  main parity to the bit, each row offers a fixed XOR for a collection
  of moves. The 128 chosen XORs sum to zero. Examples of guaranteed
  (displacement, gain) pairs are (0,51), (1,101), and at least one of
  (1,102), (2,153). [Row moves](ShapeLaw.lean) · [Selection](StackChoice.lean)
* **136 rows with flexible XOR.** A small group permits either XOR with
  little loss. Near the top possible displacement a separate choice of
  endpoint changes gives either XOR. The final unit in the bound uses
  a refinement. Either both XORs are available near the top on one row,
  or at most three rows allow both at displacement 0 or 1 with a loss
  of at most one relative to 51 per row plus 51 per step.
  [Choices](MixChoices.lean) · [Refinement](MixRegular.lean)

Use the selected block to cancel a prospective displacement on its
complement. One- and two-row comparisons control the lifts of the remaining
residues to integers. An induction excludes crossings of the allowed width
as the changes are added. The first case allows width 511 for equal XOR,
the second width 481 even after ignoring the complement's bit.
[Cancellation](StackRule.lean) · [Two-row constraints](StackPair.lean) · [Lifting](StackLift.lean)

In these integer coordinates a row of width c admits a change (v,d)
satisfying three simultaneous inequalities. For the applicable nonnegative
penalty h from [the cancellation argument](StackOdd.lean), put P=v−51d−h(d).

    P ≥ 55−c,     P ≥ 243−48c,     v−33d ≥ 199−37c.

Endpoint changes work for c ≤ 3. At c=4 look at the six multiples of 51.
For larger c use a near-constant interval or reverse across increases in the
label. The penalties are subadditive, so the bounds add. In the first case
one row is handled separately to match the required bit. In the flexible
case the displacement-one alternative needs a shifted inequality. In either
case cancellation now forces a gap above 13,053. [Summation](SharpPrice.lean) ·
[Matching the bit](SharpOffer.lean) · [Flexible case](MixBill.lean) · [Conclusion](LookupSharp.lean)

### 4. Doubling while keeping the additive constant

For t=4Q ≥ 512 set R=2Q=M/8. Under B ≤ 51t+5 the local estimate becomes
4m+13 for m ≤ 16. Call a row exceptional if an oriented displacement
has residue between 5 and Q inclusive modulo R. Sort these witnesses by
their residue modulo eight and their XOR.

For eight in one class, pairwise differences have centered magnitude at most
21. Their sum has magnitude at most 45 after centering. These bounds first
locate one witness near zero modulo R, then put all eight positive residues
on the same lift modulo M up to a common multiple of R. Their sum modulo M
must be 40, so their common residue modulo eight is 5. Sixteen in that
class would give 80, exceeding 4·16+13. The formal count allows up to 15
in class 5 and bounds the remainder for that XOR by 8·7, using all eight
indices in the pigeonhole step. This gives at most 142 in total. Counting
only the other seven indices would suffice for 128. We keep the looser
verified constant throughout.
[Clustering](LiftCluster.lean) · [Eight changes](LiftEight.lean) · [Count](LiftCount.lean)

At least t−187 rows pass both tests. Each uses at most five levels modulo
R. Among the six multiples of 51, two have the same level. Pair rows
matching both the XOR of this change and the endpoint XOR. The two
short changes together displace by zero modulo M by the local estimate.
The endpoint changes on the same pair displace by eight. Select Q such
pairs. On this half of the rows one can therefore choose displacement
0 or M/2, always with zero XOR and ordinary separation at least 51t/2.

On the complementary half invoke the induction hypothesis modulo **M/2**
and keep the bit lane. The collision has separation at least 51t/2−2.
Its displacement modulo M is either 0 or M/2. Choose the matching option
on the first half to complete a collision modulo M. This preserves the
constant −2 through every doubling. [Two choices](LiftHalf.lean) ·
[Induction](LiftInduction.lean) · [Original vectors](FiberPair.lean)

### 5. What near equality forces

For t ≥ 512 and integer error at most three units above optimum, a common
change of coordinates gives five levels on all but at most 190 rows. If
a row sends (m(x),b(x)), its projected coordinate is

    q(x) = r·(m(x)−m(0)) + w·(b(x) XOR b(0))   modulo 4t,

with r odd and 2w = 0 modulo 4t. On retained rows q(0)=0, q(255)=4,
0 ≤ q ≤ 4 and equal levels imply a byte gap at most 51. The projection
is common to the rows apart from the origin. To lift from R to M, compare
unit steps on disjoint rows, then use both signs of two changes to show
that the residual bit correction is a single element of order dividing two.
[Projection](StableProjection.lean)

At optimum at most 302 exceptions suffice for a **common gain**. For one
integer p between 612 and 624 the retained rows are nondecreasing and

    12(x−y) ≤ 612 + p(q(x)−q(y))     for all bytes x,y.

The residual x−(p/12)q(x) has range at most 51. To find p, use steps
of size 1…4. A lower bound on gain supported on at least eleven rows
cannot conflict with an upper bound supported on at least nineteen.
Otherwise select matched pairs to balance the main displacement using at
most sixteen rows, with zero XOR and strictly more than 51 per row in
aggregate. Complete the half-block as above, contradicting optimality.
The largest supported lower price leaves at most 4·10+4·18 additional
exceptions. The denominator twelve handles all four step sizes. An
adjacent increase bounds the gain above by 52.
[Balanced changes](StableTrade.lean) · [Prices](StablePrice.lean) ·
[Quantization](StableGrid.lean) · [Statements](StableTheorem.lean)

These are necessary conditions on most rows. They allow many different
tables. With few input connections they sharpen to [division by 52 with
two possible shifts on most rows](SPLIT-HARDWARE.md).

## Scope in relation to other work

[Deterministic approximate counting](https://arxiv.org/abs/2406.12149)
studies streaming space for multiple counters.
[Linear sketching under modular updates](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CCC.2019.13)
relates streaming and sketching with long sequences of updates.
[Distributed discrete Gaussian aggregation](https://proceedings.mlr.press/v139/kairouz21a.html)
analyzes quantization and modular summation in a randomized privacy mechanism.
The question here fixes one input per position, an exact group order and
a deterministic worst-case error on every tuple. For related methods using
finite group algebras see [Petrov](https://arxiv.org/abs/1606.03256).
These comparisons give context and do not establish priority.
