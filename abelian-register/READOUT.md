# Exact affine decoding with a 10-bit sum and a parity bit

Take 256 input bytes. Each row may store any integer and any bit as functions of that byte. Add the integers modulo 1024 to obtain z in 0,…,1023 and XOR the bits to obtain b. Decode by

    U z + V(b).

The common multiplier U and the two offsets are arbitrary signed integers. No clipping or other postprocessing is included. The **minimum worst-case absolute error is exactly 6,527**. This theorem allows a signed output. The attaining decoder always gives a nonnegative result. The [unrestricted optimum](DYADIC.md) is also 6,527. The separate argument below uses the form of the decoder. [Formal model](ReadRows.lean) · [Necessary and sufficient theorem](ReadSharp.lean) · [Arbitrary decoder bound](WEIGHTED.md)

## Encoder

Let q=⌊x/51⌋. The first row sends q modulo 3 and the bit [x≥153]. The second sends q and a zero bit. The other 254 send min(q,4) and a zero bit. The main sum is at most 2+5+254·4=1,023. Use U=51 and V(b)=6,527+153b.

The first two residuals are between 0 and 50. The others are between 0 and 51. The total residual range is exactly 13,054. All zeros and the vector (50,50,255,…,255) realize opposite errors of 6,527. No area, timing or energy advantage is assumed.

## Why other tables and wraparound cannot improve this decoder class

Suppose D≤6,526. A negative U can be replaced by −U after changing z to 1023−z and adjusting both offsets. The replacement is implemented by negating the tables and adding 1023 to one row. In the following take U≥0.

### 1. The gain cannot exceed 52

Fix an anchor row. If any bit varies, take a row with this property and use two inputs that flip the bit. Otherwise take the same input twice. For each assignment to the other 255 rows let T be the sum of the two resulting natural main readings. The two offsets sum to a constant. Thus the range of twice the ordinary sum on the 255 rows minus UT is at most 4D≤26,104.

Suppose U≥53. For a change to one row the change in T has absolute value at most (26,104+510)/53<512. Modulo 1024 it equals twice the change in the raw entry. This uniquely determines the change as an even integer independent of the other rows.

Look at each row on 0,…,52. If T increases at some step it increases by at least two, so the residual drops by at least 2U−2≥104. If it never increases, the residual rises by at least 104 from start to end. Background independence lets us combine one such pair per row. This gives range at least 255·104=26,520, a contradiction. [Averaging and independence](ReadGain.lean)

### 2. The main readings lift to an additive integer sum

Each reachable parity can occur with ordinary sum at most 255 and also with ordinary sum at least 65,025 by changing at most the anchor. Hence 65,025−D−1023U≤V(b)≤255+D, so U≥51. With U≤52 every reachable offset lies between 5,303 and 6,781.

Changing one row changes the natural main reading by at most (255+2D+1,478)/51<512 in absolute value. Its residue therefore determines it uniquely again. Taking differences from a fixed origin gives integer row tables whose sum, plus a constant, is the natural main reading on every input. The sum of the row ranges is at most 1,023. [Offset bounds](ReadScale.lean) · [Integer lifting](ReadLift.lean)

### 3. Isolating one exceptional row

Write c for the range of a lifted row table m and r for the range of x−Um(x). Endpoints imply r≥255−Uc. Also r≥U−1 since a single upward jump of m gives that much drop, and a table with no upward jump has r≥255. For integer c this gives the following prices.

| U | First bound | Second bound |
|---|---|---|
| 51 | r+c≥55 | r+51c≥255 |
| 52 | r≥51 | r+48c≥243 |

Take maximum and minimum residual inputs in every row. If their overall parities agree, summing the first bounds already contradicts 2D≤13,052. Otherwise choose one row where the two bits differ. The remaining rows now have equal overall parity between their chosen inputs. Denote their total residual difference by T and the removed row's range in the main coordinate by c. The other rows have combined main range at most 1023−c. On the exceptional row, any two inputs having equal bits must have residual difference at most R=13,052−T. [Selection proof](ReadPick.lean)

The following three constraints hold regardless of the bit table.

    R≥0,     2(R+Uc)≥254,     R≥U−1 or 2R+Uc≥254.

For the middle one, among 0,127,255 some two share the bit. For the last one assume R<U−1. The first R+2 inputs cannot all share the same bit. Otherwise the main table cannot change between adjacent inputs and the residuals would span R+1. Choose an input j≤R+1 with bit different from the bit at zero. The bit at 255 agrees with that at zero or that at j, proving the constraint. [Row bounds](ReadPrice.lean)

For U=51 the prices on the other rows give T≥13,002+c and T≥12,852+51c. For c≤1 the middle constraint contradicts the first price. For c=2 or 3 the last constraint gives R≥50, again too large. For c≥4 the second price alone is too large. For U=52 we have T≥13,005 and T≥12,861+48c. At c≤3 the last constraint gives R≥49. At c=4 it gives R≥23, while T≥13,053. Larger c only increase the latter lower bound. [Final contradiction](ReadBound.lean)

The [sparse obstruction](SPARSE.md) gives the same exact value for arbitrary lookup under explicit conditions on 518 encoder cells. With completely free row tables this proof leaves open decoders with different multipliers for the two bits, fractional or rounded rules and arbitrary lookup tables.
