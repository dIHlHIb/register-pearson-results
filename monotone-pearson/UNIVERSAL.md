# A quarter is the sharp threshold for arbitrary decision words

[Direct construction](universal_words.py) · [Checks](check_universal.py) · [Upper proof](UniversalWord.lean) · [Lower proof](UniversalCommon.lean) · [Storage cost](STORAGE.md) · [Prescribing finite scores](PROFILES.md)

## 1. The threshold

Use a binary text, a length-W template with at most k disjoint arithmetic pieces, and N consecutive windows. Let M be the minimum centered window sum of squares in binary 0,1 units. All windows and templates are nonconstant. A decision is the sign of the Pearson score minus θ, with a promised distance at least γ=1/G. Fix −1<θ<1. Write

    ρ = 2γ² M / ((1−θ²) k).

In this note a text is **universal** if, by changing the template, every length-N decision word can be realized with these parameters. The actual text, W, k, θ and γ must be shared. We do not give the template to the decision oracle. No bound on text size is imposed here. Its cost is examined [separately](STORAGE.md).

* At every target 0<ρ<1/4, for every N, a single binary text can realize **all** words with integer templates and **the same two numerical scores**. The budgets k and G can be made arbitrarily large. At θ=0 only the window length and the margin scale need to grow with N once a sufficiently large k is chosen.
* For each fixed θ and ε>0 there are a word w and bounds k₀,G₀ depending only on θ and ε. If k≥k₀, G≥G₀ and ρ≥1/4+ε, **no** binary text and real arithmetic template can realize w. Under these same conditions the fraction of admissible length-N words decays exponentially in N. A different text for each word cannot evade this conclusion.
* For quantitative bounds at θ=0, one can prescribe a difficult word of length at most N with upper ratio **1/4+O(N^(−1/3)+1/k)**, with absolute constants and no condition on G. One explicit word of length **1,100,285,934,236** forces **ρ≤0.25106** at k=100,000,000. [Lean verifies the integer inequality for this size](UniversalTrillion.lean).

**Proof scope.** Lean verifies the finite construction for θ=0 and the integer signed-product obstructions, which allow a common offset. Conversion to correlations, the extension to nonzero θ and the limiting assertions are written arguments. Both k and G grow in the asymptotic obstruction. The quantitative θ=0 obstruction requires no limit in G.

Here and below a lower construction may exceed the target ratio by a fixed amount. Decreasing γ then gives the specified ratio. The theorem concerns freely chosen dimensions, with G possibly very large. A polynomial-length text cannot be universal at any fixed positive ratio in the large-budget regime.

For the exponential conclusion, if the prohibited word has length m, even disjoint blocks give an upper fraction (1−2^(−m))^floor(N/m). Any contiguous block in a valid instance inherits the margin and the lower bound on M. Its template and k remain the same. At the other extreme the presence of every word below 1/4 implies that no word can be inferred from the other decisions at its unknown bit, even if the known text and exact numerical answers are provided. The [isolated-pulse theorem](PEAKS.md) obtains full query complexity at still higher ratios by realizing a much smaller family.

In the language of [the finite-profile norm](PROFILES.md), the supremum of Q_I(p) over all finite intervals and real p with range at most one is exactly **√2**. Indeed a signed spike and a padded cyclic text give cost at most √2 for every indicator, and convex combinations cover the cube. The difficult decision words force the matching limit even after optimizing the heights separately on each class. This is a worst-case statement about amplitude. The [sample-level budget](CAPACITY.md) concerns a different quantity.

## 2. One exact text for all words

At θ=0 let p=N2^N. Write all N-bit words, least significant bit first, in increasing integer order. This makes a binary string of length p. Append its bitwise complement. Repeat the pair B times. Append p zeros and p ones. Use one period of length W=(B+1)2p as the window and append the first N−1 text bits cyclically. Each window has W/2 ones, so M=W/4.

For word index b, put q=bN. Put pulses (−1)^j at q+jp for j=0,…,2B−1 and zeros elsewhere. The integer template has zero sum, squared norm 2B and at most 4B+2 constant pieces. At displacement i its product with the text is B times the sign of bit i. Thus at the attained absolute score γ,

    γ²=B/(2M),           k=4B+2,           ρ=B/(4B+2).

The order of the quantifiers is verified by [UniversalCommon.common](UniversalCommon.lean), including the covariance of every window. The [implementation](universal_words.py) addresses any bit by division and a shift. The small examples expand all texts and templates. The 1,000-bit check reads an implicit window with 307 decimal digits in its length. This representation does not reduce the number of runs in the actual text.

For a fixed nonzero θ we give a written extension. Fix a target ρ₀ strictly below 1/4.

1. Keep the 2Bp active sites. Replace the final two plateaus by L zeros and L ones, with L>N. Append the first N−1 bits cyclically as before. All windows are balanced with W=2Bp+2L and M=W/4. The last pulse of every template lies at or before position 2Bp−N, so even at displacement N−1 it sees only active sites.
2. On the first L−N sites of each plateau put heights −1 and +1 respectively, and zero elsewhere. This vector is centered with squared norm D=2(L−N). Its support is disjoint from every pulse template. All displacements give product D/2 with the binary window. Thus after normalization it gives the common score β=√(D/W), which tends to one as L grows for fixed B,N.
3. For β>|θ| multiply this unit vector by θ/β and the unit pulse vector by c=√(1−θ²/β²), then add. The result is a centered unit vector with scores θ±c√(B/(2M)). Splitting at the four plateau endpoints adds at most four pieces. With k=4B+6 the attained ratio is c²B/((1−θ²)k). First take B large and then L large so this exceeds ρ₀ strictly. Increasing L further allows arbitrarily large G at the target.
4. Approximate the coefficients θ/(β√D) and c/√(2B) of the two unnormalized vectors by rationals and clear denominators together. The squared norm and both score levels are independent of the word since the support sizes and products are shared. By continuity and the strict slack, both levels retain the required distances from θ at the common margin γ=√(ρ₀(1−θ²)k/(2M)).

## 3. A sliding energy estimate

Write z=2x−1 for the signed text and y for a centered template of squared norm V. Use zero-based indices. For a filter f on m positions define

    u_i = Σ_d f_d z_{i+d},       S = Σ_i u_i y_i = Σ_d f_d Σ_i y_i z_{i+d}.

The signed product at each position equals twice the centered binary product. The following bound allows any intermediate signal u.

Suppose every length-2L block of u has squared norm at most P and every interval sum has absolute value at most A. Take T≥0 with L T≥48 A². Then

    2 S² ≤ [k(P+2T)+P] V.                                             (1)

For each position i let Φ(i) be the energy in the L entries starting there. For a template piece of length n starting at i, let v be its squared norm and s its contribution to S. We claim

    2s² ≤ [P+2T+Φ(i)−Φ(i+n)] v.

For n≤L, Cauchy–Schwarz charges the energy of the first n entries. Twice that energy minus the drop in Φ equals the energy in those n entries plus the n entries starting at i+L. Their union fits in 2L positions. For n>L, summation by parts bounds |s| by 2A times the sum of absolute endpoint heights. The [endpoint inequality](TraceAmplitude.lean) bounds its square by 48 A² v/n≤Tv. Also 0≤Φ≤P. Now sum by Cauchy–Schwarz and telescope. A one-sided finite input can always be extended by arbitrary bits to allow all the local tests used here.

[UniversalToll](UniversalToll.lean) proves the per-piece bounds and [UniversalBound](UniversalBound.lean) sums them over any arithmetic partition. [UniversalTest](UniversalTest.lean) also gives an alternative test for a single general zero-mass filter via the Gram matrix and its primitive. The next construction directly controls both terms of (1).

## 4. A family with a zero-correlation zone

Choose j≥0, h≥2 and L≥1. Define

    b = 2^j,        E = 2b,        D = 2L+2h,         n = E+D.
    P = E(n+D),    R = ceil(√(hP)),      T = ceil(192 R²/L).

Take a complementary pair of sign words a,c of length b. Concatenate a, D zeros, c to give a ternary vector w of length n. The aperiodic autocorrelation at zero is E, and it vanishes at lags 1 through D. The cross terms cannot reach across the zeros, and the within-word terms cancel. Complementary series are classical, see [Golay](https://doi.org/10.1109/TIT.1961.1057620). Ternary sequences with zero-correlation zones have also been studied in [communication systems](https://www.winlab.rutgers.edu/~diwu/Document/Papers/Di_04_CISS.pdf). Our use of the pair is to test all piecewise affine templates uniformly.

Put v_i=Σ_d w_d z_{i+d}. Every D consecutive values of v have energy at most P. Indeed the D shifts of w, extended by zeros inside n+D coordinates, are mutually orthogonal with squared norm E. Apply Bessel's inequality to that segment of the signed text. [The spaced pair](UniversalZone.lean), [isometry](UniversalOrthogonal.lean) and [local bound](UniversalMass.lean) use exact integer arithmetic.

### Centering without increasing local energy

For every doubly indexed input v (or every one-sided input here) put

    (Hv)_i = v_{i+h} − (1/h²) Σ_{0≤j,t<h} v_{i+h−j+t}.

On an interval of length m the energy of Hv is at most the energy of v in the interval with the same start and length m+2h. To see this, each new value averages h residuals. For each window of h entries containing the center, subtract that window's mean from the center. Jensen bounds each square by the average squared residual. After summation, group the terms by the window used for the mean. Complete each group to all h positions of its window. Centering reduces the squared norm, and each original site is counted at most h times. See [UniversalCenter](UniversalCenter.lean) and [UniversalHigh](UniversalHigh.lean). Thus 2L consecutive values of Hv have energy at most P.

Every interval sum of Hv has absolute value at most 2R. Compare the sum at the center with each of its translates by t−j. Subtracting leaves two end sums of length at most h. Each is bounded by √(hP). [UniversalTail](UniversalTail.lean) and [UniversalPrice](UniversalPrice.lean) verify this cancellation and (1) for h²Hv.

### The actual word

The decision word has length N₀=n+2h. The ternary vector w has length n. Use zero extension for w and set, for 0≤d<N₀,

    f_d = h² w_{d−h} − Σ_{0≤j,t<h} w_{d−h+j−t}.

This filter gives u=h²Hv. It has zero sum and its product with the copy of w shifted by h is (h²−h)E, by the zero-correlation zone. Since |w_i|≤1, its absolute sum is at least h(h−1)E. Prescribe a pass when f_d≥0 and a failure otherwise. Both occur. The word is fixed **before** choosing the input or its piece budget.

For a signed product margin Y around any common offset C, we have S≥Y h(h−1)E. Therefore

    2 [Y h(h−1)E]² ≤ h⁴ [k(P+2T)+P] V.                              (2)

[UniversalResponse](UniversalResponse.lean) and [UniversalMass](UniversalMass.lean) connect the filter to its product. [UniversalHard](UniversalHard.lean) combines the bounds. [UniversalWord.hardWord](UniversalWord.lean) states (2) for integer products and offsets, including the quantifier order. The inequalities extend to rational inputs by scaling. For real arithmetic pieces, (1) extends by continuity with the cuts fixed, and the lower bound on S is a direct sign comparison. This avoids any density assumption about an exact real equality.

At θ=0 take Y=2γ√(M V). The result becomes

    ρ ≤ [h²/(4(h−1)²)] (P+2T+P/k)/E².                               (3)

The example in §1 takes j=39, h=1420 and L=387150390. The [finite consequence](UniversalTrillion.lean) gives 100000 Y²≤5021200000000 V at k=10⁸. As a correlation corollary, assume binary windows with centered energy at least M>0 and a nonconstant template with at most 10⁸ arithmetic pieces. Centering preserves those cuts. For θ=0 and margin γ, take C=0 and Y=2γ√(MV) in the real form of (2). With the same numerical bounds this gives ρ=Y²/(2kV)≤5021200000000/(200000k)=0.25106. No array of this length is allocated. [The records](universal_checks.json) distinguish the small expanded calculations from parameter-only bounds.

Choose h of order E^(1/3) and L of order E^(2/3). Then P/E²=1+O(E^(−1/3)) and T/E²=O(E^(−1/3)). The word length is E+O(E^(2/3)). Given any sufficiently large length N, take a dyadic E between N/4 and N/2 and extend the prohibited prefix arbitrarily. This proves the finite error estimate. At a fixed nonzero θ first choose the finite word to obtain any desired fixed slack. Section 5 explains the limit for that word.

## 5. Passing to correlations

Use any zero-sum filter supported on a fixed number m of positions. Let y be a centered unit template, X_d the centered binary windows, M_d=‖X_d‖² and r_d the correlations. Put Z equal to the orthogonal projection of the signed filtered text u on the space of all piecewise affine vectors on the chosen template cuts, including those not centered. The upper estimate for S applies to every unit vector in this space, so

    ‖Z‖² ≤ h⁴[k(P+2T)+P]/2

for the filter above. The absolute sum of Z is O_f(k). In fact u has interval sums bounded independently of W, so summation by parts as in (1) bounds the projected norm on a length-l piece by O_f(1/√l).

Suppose the prescribed word occurs and ρ stays bounded away from zero as k,G→∞. Then M/k→∞. A pair of neighboring opposite decisions puts one score within O(√(k/M)) of θ by [the lag estimate](SHARP_LAG.md). The same holds at every fixed distance. Write e=X₀/√M₀. We have ⟨y,e⟩→θ and |⟨Z,e⟩|≤‖Z‖₁/√M=o(√k). Therefore

    ⟨y,Z⟩ ≤ √(1−θ²) ‖Z‖ + o(√k).

On the other hand the same quantity is 2Σ f_d √M_d r_d, at least 2γ√M ‖f‖₁−O_f(1/√M). Indeed the signed distances from θ give the main term, and the baseline contribution uses Σ f=0 and |M_d−M₀|≤m. This proves the limiting form of (3) for every fixed θ. No interchange between a limit in word length and one in k,G is needed for §1.

The projection, normalization and asymptotic quantifiers in this section use written proofs. The formal statements concern exact finite integer identities and inequalities. [Storage cost](STORAGE.md) gives the stronger typical-word bound and the price of sharing a text.
