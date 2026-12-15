# All optimal encoders for 256 bytes

Fix a group of order M between 1,793 and 2,049. An encoder consists of 256 arbitrary maps from a byte to the group. A decoder sees only their sum. Optimal here means that *some* decoder attains the smallest worst-case absolute error among **all** abelian groups of that order, even allowing any smaller group. [The error frontier](FRONTIER.md) has a plateau and a sloping part. The two points where the earlier interior arguments lose strictness behave differently.

Every optimal encoder uses a cyclic group. Write its rows as

    eᵢ(x) = oᵢ + qᵢ(x) d,     0 ≤ x ≤ 255,

where d is one generator for the whole encoder, oᵢ is an arbitrary origin, and qᵢ(0)=0. Put K=2049−M. The following list is exhaustive. Every choice it allows is optimal.

* **Plateau, 1793 ≤ M ≤ 2016.** Each row is ⌊(x+h)/32⌋ with 0≤h≤31. At most M−1793 shifts h can be nonzero. [GridPhase.classification](GridPhase.lean)
* **Crossing, M=2017.** Either the same plateau rule holds, or choose **one** common c from {29,30,31} and use 32 short rows and 224 long rows as defined below. [CrossExact.crossByte](CrossExact.lean)
* **Slope, 2018 ≤ M ≤ 2048.** Use c=29, exactly K short rows and 256−K long rows. [GridSloped.slopeClassification](GridSloped.lean)
* **Endpoint, M=2049.** Either use all long rows at c=29, or use the half-integer rule below on every row. [TopExact.topByte](TopExact.lean)

For a **short row**, independently at each x choose any integer q in 0…7 with

    c q ≤ x ≤ c q + 255 − 7c.

For example x div 32 always works. With c=29 one may also set q(29)=1 and q(30)=0. For a **long row**, use ⌊(x+h)/c⌋ for any 0≤h≤9c−256. This upper limit makes the last value 8. For the **half-integer rule**, use labels 0…8. The range (maximum minus minimum) of 2x−57q(x) is at most 56, with a single optional exception where the range may be 57. An example of a genuine exception is ⌊2x/57⌋ with just q(57) lowered from 2 to 1.

The predicate [Window](GridPin.lean) used in both the slope and endpoint theorems has an upper label m. At m=8 its inequality reduces to 29q≤x+h≤29q+28 with 0≤h≤5, which gives exactly the six long rows at c=29. At m=7 the shift is zero and the allowance is 52. In [CrossRow](CrossHigh.lean), put c=ρ+1. The allowance is ρ+(8−m)(248−8ρ), giving c−1 and 255−7c respectively. For m=8 the constraint q(255)≤8 forces h≤9c−256.

The crossing proof works for t=8k, k≥14, M=63k+1, D=124k, with k short and 7k long rows in the mixed family. The other endpoint proof works for t≥96, M=8t+1, D=14t. The classification concerns **encoders** at the specified order. It leaves freedom in the decoder.

## Why extra families appear

Here are the main steps after the common integer coordinates in [GridLift](GridLift.lean) and [GridRows](GridRows.lean). A row has a baseline pair with ordinary difference r and group difference b. The b values sum to zero. Changing pairs with net group change zero cannot produce total ordinary difference above 2D. Width is the largest nonnegative index, in units of d, of an increment that beats that row's baseline. Uppercase W denotes total width and W≤M−1.

### At the crossing

1. [CrossSplit](CrossSplit.lean) separates the all-32 case from a partition into low rows (width ≤7), high rows (r≤30 and width exactly ⌊255/(r+1)⌋), and the rest. In the latter case there are at least as many high as low rows. For the opposite inequality the cost bound in [GridLedger](GridLedger.lean) keeps a term of six per high row. If the number of regular low rows used for compensation is at least k+2, [GridBalance](GridBalance.lean) applies directly. In the remaining case there are no high rows and the sum of positive excesses above width eight is at most two.
2. [CrossBase](CrossBase.lean) and [CrossSmall](CrossSmall.lean) settle this last possibility. Each width is at most ten and each r is at most 37. A baseline b is a signed multiple of d of magnitude bounded by the width. A positive coefficient i would force six consecutive jumps of length 38 to have combined index at least 6(i+1), although their total as one jump has index at most 10+i. To see why this suffices even for i=1, note that 12>11. All coefficients are thus nonpositive and sum to zero modulo an order larger than their total magnitude. They vanish. Full rows of width seven can balance the reverse moves from the rows with r<31. Any such improvement contradicts the budget. All r equal 31, and testing each row against full rows forces a translated 32-grid.
3. In the other partition, take the 255-to-0 moves in the low rows and balance them with reverse moves in the high rows. Equality forces exactly k low rows, 7k high rows of width eight and no remainder. Every high row can move back one unit at ordinary cost at most one. Equality makes this exact. If one moves back two units and another stays at its baseline, the cost of the former must be at least the latter's r plus two. The reverse-move bound gives cost at most the former's r plus two. Interchange the two rows. All high rows have the same r in {28,29,30}. [CrossPair](CrossPair.lean)
4. One- and two-unit tests now force the translated grid of step c=r+1. Compensating any low-row change j gives ordinary gain at most 255−c(7−j). Testing from both endpoints yields precisely the short-row inequalities. [CrossHigh](CrossHigh.lean) · [CrossLow](CrossLow.lean) · [CrossNeed](CrossNeed.lean)
5. For sufficiency, the label sum never wraps. The residual allowances on each set of one short and seven long rows sum to (255−7c)+7(c−1)=248. Subtract the long shifts from c times the label sum plus D, clipping at zero. [CrossExact](CrossExact.lean)

### At the right endpoint

All rows have width eight, r=28 and b=0. For a row move x versus y write Δ=q(x)−q(y). Each row permits Δ=−1 with x−y≥−1. Hence Δ=1 has x−y≤57. Sample at 0,85,170,255. Each successive label gain is at least two and the three gains sum to eight, so at least one is exactly two. This gives Δ=2 with gain at least 85. [TopRow](TopRow.lean) · [TopMoves](TopMoves.lean)

If a row fails the 29-grid rule, it supplies a move Δ=−2 with gain at least −29. Indeed, the opposite bound together with the one-step test would force the grid by [highPhase](GridWindow.lean). Two 29-grid rows could each supply Δ=1 with gain 57. Together with that reverse move their total would be at least 85 instead of the permitted 84. Thus if the encoder is not entirely on the 29-grid, at most one row is on it.

For the remaining alternative use doubled gains 2(x−y)−57Δ. Both two-unit moves give at least 56. The one-unit reverse move gives at least 55. Any move in one or two test rows can be offset by other rows, spending at most one unit in total for parity. The doubled residual range in a single row is thus at most 57, and the sum in any two rows is at most 113. Conversely, in a common fibre the label sums agree. The doubled ordinary difference is at most 56t+1 and is even. For a decoder one can take the minimum ordinary sum in the fibre plus 14t. [TopBalance](TopBalance.lean) · [TopBand](TopBand.lean) · [TopExact](TopExact.lean)

## A sharp change in input dependence

A set of input bits determines an estimate if any two inputs agreeing on those bits have equal final estimates. Minimize its cardinality subject to **first** attaining the optimal error at a budget of at most M states.

| M | Optimal error | Minimum number of determining bits |
|---|---:|---:|
| 1793…2017 | 3968 | 768 |
| 2018 | 3956 | 1893 |
| 2019…2047 | 3584+12K | 2048−5K |
| 2048 | 3596 | 2043 |
| 2049 | 3584 | 2048 |

The increase by **1,125 bits** at the first step down in error measures static Boolean dependence. It gives no corresponding jump in gates, energy, or running time. At 2018 states this statement requires error 3956. It does not by itself cover an error allowance of 3967.

For the lower bound, choose a representative byte for every pattern of selected bits in each position. Replace each row by its value on the representative. The output is unchanged, so the new rows must obey the classification. In every plateau or crossing shape the three pairs (21,53), (21,85), (21,149) force the three most significant bits. Short rows also need these bits. In a long row of step 29 each bit has a pair differing only in that bit across a forced label boundary. The same holds in the half-integer family, including the exceptional row. [ReadRow](ReadRow.lean) checks explicit witnesses for every bit and shift. The plateau bound is attained by shifts alone. On the slope use full bytes on the long rows and only their top three bits on the short ones. [ReadMask](ReadMask.lean) · [ReadLower](ReadLower.lean) · [ReadUpper](ReadUpper.lean)

## Counting the tables

The following enumeration is an elementary corollary, with a [Python cross-check](check_encoders.py) separate from the Lean proofs above. Fix t=256. Count ordered tables on the byte domain with origins and generator fixed. Define

    P(M) = Σ_{j=0}^{M−1793} binom(t,j) 31^j,
    A(c,k) = binom(t,k) (9c−255)^(t−k) 2^(7(256−8c)k).

The numbers of encoders in the four cases are respectively

    P(M)
    P(2017) + A(29,32) + A(30,32) + A(31,32)
    A(29,K)
    6^t + 3^t + 58 t 3^(t−1).

The short-row intervals have exactly seven adjacent overlaps of 256−8c inputs each, with two choices in each overlap and one elsewhere. The label at 255 distinguishes short and long rows. Distinct long rates, including the plateau on rows reaching eight, have distinct spacings of internal transitions. Every mixed family has more than half its rows long.

For a half-integer row put h=−min(2x−57q(x)). Since q(0)=0 and q(255)≤8, h lies in 0…3. Range ≤56 forces q(x)=⌊(2x+h)/57⌋ and h≤2. For range exactly 57, a label may be lowered by one at a tie (2x+h divisible by 57), with both extremes of the residual required. There are four internal ties. For h=0 the left endpoint already supplies the minimum and for h=3 the right endpoint must supply the maximum. These cases contribute 15 choices each. For h=1,2 both kinds of tie must occur, giving 14 each. The sum is 58. The term 3^t counts no exceptional row. The term 58 t 3^(t−1) counts exactly one row with range 57, chosen by its position and its table. An ordinary step-29 row with shift h has residuals 1−2h and 63−2h at 29−h and 231−h. It cannot be a half-integer row.

In a fixed cyclic group with the generator and origins allowed to vary, multiply the answer by φ(M) M^t. Origins are read at zero. All plateau, long and half-integer rows have label one at 32. Two descriptions must share at least one such row, so they have the same generator. Counting excludes decoder choices and values of the tables outside the byte domain.
