# Three exact costs for a split sum register

Take t = 2^k, k ≥ 8. Each row independently maps its unsigned byte to
C(4t) × C(2), the messages add in that group, and a single arbitrary
lookup of the sum produces a nonnegative integer. Row functions may differ.
The following minima hold **in order**, retaining equality in every earlier
objective. One implementation attains all three.

| Objective | Exact minimum | t = 256 | Lean |
|---|---:|---:|---|
| Worst absolute error on the ordinary sum | 51t/2−1 | 6,527 | [optimal split](WireExact.lean) |
| Number of input bits determining the output | 6t+1 | 1,537 | [exactTaps](TapByte.lean) |
| Sum of local alphabet sizes sufficient for the output | 5t+3 | 1,283 | [exactLabels](ByteCost.lean) |

A mask is fixed before seeing any input. At equality every row needs bits
2 through 7, and exactly one also needs bit 1, numbering from zero.
No adaptive query bound is asserted. For the last objective, two byte values
are equivalent in row i if replacing one with the other never changes the
final output, for **every** setting of the remaining bytes. This definition
allows the decoder to merge register messages. We add the numbers of
equivalence classes over rows. This is neither a bit count nor a bound
on the number of reachable group states.

For the construction send q = ⌊x/52⌋ on each ordinary row, with a zero
flag. On the distinguished row cap q at 3 and set the flag if x−52q ≥ 50.
The main sum lies in [0,4t−1]. Multiply by 52, add 50 times the flag
and add the optimal error. The residual before adding the bias lies in
[0,51] on ordinary rows and [0,49] on the distinguished row. There are
five and eight possible local messages respectively.
[Arithmetic](LowWire.lean) · [Masks](WireUpper.lean) · [Circuit tests](SPLIT-HARDWARE.md)

## Outline of the converse

Write M = 4t. A comparison between two settings of some rows has ordinary
difference x, main difference d, and XOR b. Comparisons on disjoint rows
add. At optimum every comparison on all rows with b = 0 and d = 0 mod M
has x ≤ 51t−2. Call this constraint sharpness. The proof makes many
comparisons that approach or would exceed this bound. Reordering rows,
scaling the main coordinate by a unit and adding main parity to the flag
preserve the relevant collision tests. Maps used only to transfer
distinguishability need preserve just equality of entries.
[Comparisons](CutDelta.lean) · [Coordinates](CutGauge.lean)

### 1. Find a large set of regular rows

Assume a mask of size at most 6t+1. Replace each input by a representative
of its mask class. The output is unchanged. The [initial rank charge](WireExact.lean)
allows at most 32 missing high bits, so at most 33 low bits are read.
In particular all but 33 rows have equal messages at 100 and 103.

For t ≥ 512 put Q = t/4. Begin with the common coordinates and difference
bounds from [dyadic stability](DYADIC.md). A useful sharpening is to
test *two* potentially bad rows at once. Let z(d) be the representative
in [−Q,Q) modulo 2Q. A passing row violates the desired price if some
comparison has x > 51+52z(d). Group such violations by three binary facts,
the XOR of this comparison, the XOR between the row endpoints, and main
parity. Two violations in the same class cannot coexist.

* The sum and difference of the two main steps both have even parity
  and zero XOR. Padding to a multiple of eight using unit steps and
  applying the short displacement bound writes each modulo 16Q as a
  multiple of the same odd A ≡ 1 mod 2Q, with coefficient of magnitude
  at most 51. Halving the sum and difference then identifies the
  coefficient for the sum as z(d₁)+z(d₂), an even integer.
  [Paired displacements](CutRuler.lean)
* There are at least 57 candidate rows for either signed unit step with
  ordinary difference at least 51 plus 52 times that step. Match them
  in pairs to cancel the coefficient while retaining an alternative
  endpoint comparison of main step eight per pair. In the first
  comparison the total main step vanishes and the ordinary difference
  exceeds 51 times the number of rows. Completing to t/2 rows with
  disjoint pairs violates the half-size bound.
  [Supply](CutAxis.lean) · [Completion](CutReserve.lean)

This costs at most eight additional rows. With at most 45 initial failures
and one more exception in translating back, at most **54** rows are lost.
The resulting main labels after the common coordinate change and removal
of row origins have the form ⌊(x+c)/52⌋ with 0 ≤ c ≤ 4. Equality at 100
and 103 gives c in {0,4} outside at most **87** rows.
[Eight classes](CutExceptions.lean) · [Prices](CutPrices.lean) · [Common coordinates](CutAxis.lean)

### 2. Obtain many choices of the main difference with zero XOR

Collect regular rows into a block of g rows, leaving b = t−g rows.
Here b denotes a count. The XOR of each block comparison below is zero
after one common parity change. For t ≥ 512, first take twelve rows in
matched pairs using six Boolean attributes. These provide small steps
and handle both parities. Add pairs with steps −6, 6 and 8. The result
has b ≤ 96. For every integer d from −(3g−28) through 4g, the block
can attain ordinary difference at least

    51g + 52d     if d ≤ 3g−28
    51g + 50d     otherwise.

[Initial pairs](CutPairs.lean) · [Parity](CutBank.lean) · [Extension](CutBroad.lean) · [Assembly](CutAssembly.lean)

**The 256-row case uses a different block.** Extend the local estimates
in the [base case](DYADIC.md) through diameter 13,054. At least 190
rows have five ordered levels. For the wider support budget of 1,578, at most 74 low bits are read.
At least 116 ordered rows still have equal entries at 100 and 103. For such a row, if the level at 103 is one, use
(103,0), (103,52), (255,0), (255,52) as the four comparisons.
Otherwise the level at 152 is three and use (255,152), (203,152),
(255,0), (203,0). Their main steps are 1,0,4,3 and the last XOR is
the XOR of the other three. Step −3 at ordinary difference −105 is
also available. Match four Boolean attributes to form 50 pairs, then
take 43 more pairs needing only steps 0 and 8 from the remaining
ordered rows. These 86 rows need not have equal entries at 100 and 103. This gives g = 186,
b = 70. The same lower prices hold from −280 through 744, with
breakpoint 90. The even-step induction starts with two pairs because
one pair alone need not supply step four.
[Levels](TinyRow.lean) · [Comparisons](TinyShape.lean) · [Even steps](TinyEven.lean) · [Prices](TinyPrice.lean) · [Selection](TinyJoin.lean)

### 3. Pass from modular to ordinary arithmetic

For any zero-XOR comparison (x,d) on the remaining b rows, pair it in
both directions with the large block. If both complementary nonnegative
steps mod M are at least 4b, they are both ≤ 4g. Adding the two price
bounds contradicts sharpness. Thus d has a representative z with
|z| < 4b. The price bounds in both directions give |x−52z| ≤ 59b.
When x ≥ −b−510 one has the stronger upper bound x−52z ≤ 51b−2.
This asymmetric condition lets the smaller block at t = 256 suffice.
[General case](CutSetup.lean) · [Finite case](TinyGroup.lean)

Subtract row origins and center the main coordinate modulo M/2. Same-flag
moves have short representatives. For an opposite-flag move, combine it
with an opposite-flag move in a different row using both signs and halve.
If only one row can change flags, use a separate origin for each flag in
that row. Zero-XOR comparisons still lift. Inductively remove one
same-flag move or a pair of opposite-flag moves. At each addition, the
coarse residual bounds and M ≥ 10b+128 ensure the representative is
unique. Thus the bounds hold for **ordinary** sums of the centered steps,
without losing a multiple of M/2.
[Small moves](CutFold.lean) · [Origins](CutTrace.lean) · [Lifting](CutReturn.lean) · [Induction](CutCarry.lean)

### 4. Force the distinguished row

Write R(i) = i−52q(i) using the centered labels. Some row must have
main width ≤ 3 within each flag class. Otherwise use same-flag steps
of at least four in every row and violate d < 4b. This row can earn
a residual difference of at least 49 without changing flags, and at
least 50 when changing flags if active. An inactive row of that width
would earn at least 99 and is excluded. Every other row can earn at
least 51 with some XOR, by checking adjacent indices and (51,0).
Those choices lose at most one unit per row in ordinary difference,
leaving room for two arbitrary comparisons in the sharper bound of §3.
[Same flag](CutLocal.lean) · [Opposite flags](CutCross.lean) · [Addition](CutResidual.lean)

Choose the distinguished row's XOR last. If its same-flag gain reached
50, the total could reach 51b−1. If any other row reached 52, even
49 would suffice on the distinguished row. Both are impossible.
Consequently every remaining ordinary row has residual range at most
51, so up to a translation its main label is ⌊(x+c)/52⌋ for some
0 ≤ c ≤ 51. Finite tests force all six high bits. The distinguished
row has a constant entry on 0…49 that cannot recur at any x ≥ 50.
Bit flips across this boundary force bits 1…7. Rows in the large block
also need the six high bits, using the five-level tests at t = 256.
[Residual bounds](CutGrade.lean) · [Bit witnesses](CutTaps.lean) · [Large case](TapExact.lean) · [All powers](TapByte.lean)

### 5. Count local classes after decoding

Replace every byte by the least representative of its output-equivalence
class, one position at a time. This preserves the output and still respects
the mask. Equal profiles now give equal table entries, and every later
change of coordinates used for separation preserves these equalities.

Equal entries in any row must be at distance at most 51. Thus
0,52,104,156,208 give five distinct profiles. On the distinguished row
the endpoint flag classes contain 0…49 and 206…255 respectively, each
with constant main label on the indicated interval. Residual differences
within either class are at most 49. Modulo 52 this forces 48+52j into
the first class and 50+52j into the second, for j = 0,1,2,3. Within
each set of four the entries are distinct. These eight profiles yield
5(t−1)+8. Distinguishing contexts can vary with the pair.
[Endpoint argument](CutAlphabet.lean) · [Profile reduction](ByteProfile.lean) · [Witnesses](ByteWitness.lean) · [Counting](ByteCover.lean) · [Upper bound and equality](ByteCost.lean)

The order of optimization matters. For 256 rows, minimizing the class
count at optimum error gives **1,282**. To attain that value the output
must depend on at least 1,766 input bits. A construction uses 1,794. The exact threshold is open.
[Unrestricted classes and support gap](FREE-LABELS.md)

## 6. What does the extra input bit buy?

Reducing support from 6t+1
to 6t raises the best worst-case error by **exactly one**. With that
larger error, the minimum sum of alphabet sizes is **5t** even with
no support constraint. At that alphabet budget, attaining this error
requires bits 2…7 on every row by `fiveBits` and `fiveCorner`. The
minimum support at this relaxed error **without** a class budget is
not determined here. At 256 bytes the two achievable triples
(error, support, local sum) are (6527,1537,1283) and (6528,1536,1280).

For the second point use q=⌊x/52⌋ on *every* row. Only row zero sets
the flag, indicating q=4. The ordinary sum of quotients lies in [0,4t].
The only alias is between the endpoints. At the lower endpoint row
zero necessarily sends zero, and at the upper endpoint it sends four,
so the flag repairs the wrap without an extra local class. Decode the
recovered quotient sum with gain 52 and bias 51t/2.
[Construction](ProfileWrap.lean) · [Both exact bounds](ProfileTrade.lean)

Here is a bound independent of register size. If row i is summarized
using nᵢ labels, some pair with the same label has distance at least
101−10nᵢ, with one more unit if nᵢ ≠ 5. For positive proposed distance d,
the nᵢ+1 inputs 0,d,…,nᵢd fit in a byte. Two must agree. Profile equality
allows these choices to be used simultaneously across rows. Hence

    2D + 10 Σ nᵢ ≥ 101t + #{ i : nᵢ ≠ 5 }.

At Σ nᵢ ≤ 5t and 2D ≤ 51t all rows must therefore use five labels and
equal profiles cannot be more than 51 apart. If any high bit were
absent, the [six paired inputs](WireCode.lean) for that bit would
require six labels, or a single toggle would span more than 51.
[Distance test](ProfileSpan.lean) · [Summation and equality](ProfileLimit.lean) · [Masks](ProfileTaps.lean)

At minimum error with unrestricted support, rounding the [sum bound](ProfileLimit.lean)
gives at least 5t+1 classes. The [gain-51 construction](Gain.lean) uses at
most 5t+2 for all these sizes. The [matching lower bound](UniformLabels.lean)
rules out 5t+1 for every power of two t ≥ 256. On C(4t) × C(2) at
error 51t/2−1 the [price of reaching 5t+2](CLASS-PRICE.md) lies
between t−27 and t+1 extra input bits above the minimum 6t+1.

### An additional tradeoff at the same relaxed error

With support budget **6t−1**, the best error is still exactly 51t/2.
The lower bound follows by relaxing the budget to 6t. For the upper
bound keep ordinary rows unchanged and use the top five bits of the
distinguished byte to select one of seven classes. The table gives the
start of each interval, with 256 as the exclusive end of the last one.

| Start | 0 | 48 | 96 | 104 | 152 | 200 | 208 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Main | 0 | 0 | 1 | 2 | 2 | 3 | 3 |
| Flag | 0 | 1 | 0 | 0 | 1 | 0 | 1 |

Multiply the main sum by 52, the flag by 48 and add the bias 51t/2.
Each residual lies in [0,51]. The main sum is at most 4t−1.
The local sum is at most 5t+2, and [fiveCorner](ProfileTrade.lean) rules out
all local sums ≤ 5t at this support. This does not settle either 5t+1 at
this support or the best error with support 6t−2.
[Construction and converse](ProfileCompact.lean)

## 7. Centering without losing any of the three optima

The three exact costs in the first table can hold together with zero
mean error. Number rows from zero. On row zero put

    q = min(3, max(0, ⌊(x−8)/52⌋)),     flag = [x ≥ 52q+50].

On every other row take c=4 for odd indices and c=0 for even indices.
Send ⌊(x+c)/52⌋ and no flag. The decoder multiplies the main sum by
52 and the flag by 50, then adds D−2t where D=51t/2−1. Row zero uses
bits 1…7 and has eight possible messages. The remaining rows still use
only bits 2…7 and have five messages each.

Write the residual as x−52q−50·flag on the first row and x+c−52q
on each ordinary row. The decoded error equals D minus the residual
sum. Each residual lies in [0,49] on the first row or [0,51] elsewhere.
The sums over all 256 byte values are 6176 on the first row, 6624 for
c=4 and 6432 for c=0. There are t/2 odd rows. Thus for uniform marginal
bytes the mean residual sum is

    (6176 + (t/2)·6624 + (t/2−1)·6432)/256 = D.

Linearity of expectation permits arbitrary dependence. [Lean](ZeroBias.lean)
verifies the costs, residual sums and exact cancellation on **any finite
batch with uniform marginals**. The general probability statement follows
from the displayed identity by taking expectations. No claim is made for
nonuniform byte marginals.

Under the additional assumption of independent uniform bytes, variances
add. For t=256 the [rational calculation](zero_bias.py) gives mean squared
error 449677/8, compared with 4190015/64 for the original unshifted
construction. The corresponding root mean squared errors are 237.09 and
255.87. These are analytical examples under a specified distribution.
The [hardware measurements](SPLIT-HARDWARE.md) do not include this
new combination of shifts.
