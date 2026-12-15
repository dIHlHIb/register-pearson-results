# A smaller generator using one ramp per cell

[Implementation](golay_family.py) · [Recomputed data](golay_checks.json) · [General result and stronger construction](PEAKS.md)

This example generates actual integer signals in arithmetic runs. At **one trillion possible starts**, a single text uses 25,627 pieces. It supports one template with no matches and one template for each possible location of a single match. Every template uses 12,829 pieces. Counting starts as 0 through N−1, the following code constructs a passing position and checks the two neighbors.

```python
from golay_family import Family
from lag_two import Signal, dot

f = Family(4, 50, 64, 10**12, 9236880000000000, 10**6)
u = 10**11
x = Signal(f.text())
y = Signal(f.template(u))
assert [dot(x, y, i) > 0 for i in (u-1, u, u+1)] == [False, True, False]
assert dot(x, Signal(f.template()), u) < 0
```

The threshold is zero. Every correlation has absolute value at least 10⁻⁶ and the normalized ratio W/(2kG²) is exactly 9/25. The number of pieces can remain fixed while the window length W and the number N of candidate starts increase, provided there is room for the guards and G grows accordingly. The [test](check_golay.py) recomputes all 5,402 products of a smaller 73-start family including its null template, and independently samples 45 actual products in the large family.

## Why the peak is isolated

A cell has length 2h, signed text b equal to h positive ones followed by h negative ones, and template y(i)=2h−1−2i. Sign modulation and duplication use the [complementary pairs](GolayTrain.lean) and [cancellation identity](GolayBlocks.lean) in the [general construction](PEAKS.md#3-realizing-a-whole-set-of-hidden-positions). We need four trains per power-of-two summand here because reflection leaves the cell response unchanged. The energy of y is D_h=2h(4h²−1)/3. The signed within-cell product at a displacement of magnitude d is

    R_h(d) = 2h²−2hd−d²     if 0≤d≤h,
             d(d−2h)        if h≤d≤2h,
             0              thereafter.

Indeed the sum of the first n ramp samples is n(2h−n). Subtract the part against the negative signs. [GolayRamp](GolayRamp.lean) proves the formula at every displacement in both directions.

Use half-widths h=1,2,…,2^J in geometric progression with ratio two. At the largest scale set w_h=1. Going down set

    w_h = Σ_{t>h} w_t R_t(h) / h².

This gives positive weights, since R_t(h)≥3h² whenever t≥2h. The sum S(d)=Σ w_h R_h(d) vanishes at every scale h except the largest, where it is negative. On [h,2h] its quadratic coefficient is w_h−Σ_{t>h} w_t≥0. It is convex there, so S(d)≤0 at every positive integer. At d=0 the sum is 2Σ w_h h². [GolayScales](GolayScales.lean) verifies the discrete interpolation argument for lists of arbitrary length.

Assign positive integer counts m_h, let D be a common denominator clearing w_h/m_h, and give each ramp the multiplier D w_h/m_h. In the supplied examples the weights are integers. Multiply the counts by B, a power of two. Split each Bm_h into distinct powers of two, realizing four trains for each summand. The active products, aligned value, active energy and active budget are

    P(d) = 2BD S(d),              A = P(0),
    E = 4BD² Σ D_h w_h²/m_h,      k₀ = 4B Σ m_h.

The quantity A²/(2k₀E) is maximized over continuous count proportions by m_h proportional to w_h√D_h by Cauchy–Schwarz. Rounding the counts affects the price, while the zero and sign conditions stay exact. With J=4 and counts (32,12,4,1,1) the weights are (2376,276,32,3,1) and the active price is 49284/136489. [GolayProfile](GolayProfile.lean) also checks a different five-scale profile exceeding 0.36045 and a 23-scale profile exceeding 0.3622689366. The more general [62-tile certificate](PeakProof.lean) improves on these examples and makes every off-center product identical.

## Guards, calibration and query cost

Use guard length g=N+2·2^J before each text train and after the last. Advance all template trains by u sites, where u is the desired center or g−1 for no hit. At start i no train can interact with another, since |i−u|<g. After the last guard, put C+N zeros and C+N ones for C=W/8. Fill to W/2 ones and W/2 zeros, then append N−1 zeros. All windows have centered squared norm W/4. Multiply the active template by 2C and put +A and −A on the first C sites of the zero and one pads respectively. This preserves zero mean. The resulting product and template energy are

    C(2P(|i−u|)−A),             4C²E+2CA².

Thus the margin test is W(2CE+A²)≤2C A²G². The constructor checks this inequality and available space. The total template cost is k₀+T+5 for T trains. Even on the known text, determining existence takes N Boolean probes in the worst case. With exact numerical replies, a probe can differ from the null answer only at distance strictly less than 2·2^J from the hidden center. Hence at least ⌈N/(4·2^J−1)⌉ probes are needed on the null input by [GolayOracle](GolayOracle.lean). For the trillion-start family this is at least 15,873,015,874 queries. These bounds assume point access to scores. The example code has direct access to the compressed arrays.
