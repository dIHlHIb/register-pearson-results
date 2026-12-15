# Algebraic values of the joint threshold

[Complete three-start formula](CURVE.md) · [Four starts and general degree bound](QUARTIC.md) · [Finite game](WORDS.md) · [Exact checker](check_algebraic.py) · [Rational data](algebraic_checks.json) · [Scalar proof](WordCrossover.lean)

In the notation of the fixed-word theorem, write ρ_b(κ)=V_b(κ)/2. The text budget is ⌊κk⌋ arithmetic pieces and the template budget is k arithmetic pieces. The limiting variable is 2γ²M/((1−θ²)k), with θ fixed in (−1,1), k→∞ and γ→0. All exact values on this page concern that limit.

## 1. Degree bound for every rational ratio

**Theorem.** For a nonconstant three-bit word b and any positive rational κ, ρ_b(κ) is either rational or quadratic irrational. As a function of positive real κ it is nondecreasing, concave and given on finitely many intervals by expressions using rational functions and square roots.

Take the graph of the fixed-word theorem, without any numerical pruning. Decompose a flow into simple cycles. For each cycle let rᵢ be its mean text charge per edge, and Fᵢ(p) its mean projected energy for mixture weights (1−p,p) on the two contrast labels. These are rational convex quadratics in p. Add an idle cycle of zero energy and charge, turning the inequality on total mass into equality. The feasible mixtures form the simplex cut by Σαᵢrᵢ≤κ. Its extreme points are single feasible cycles and mixtures of two cycles of charges straddling κ, with the latter weights determined by the cost equality. This follows by perturbing any three positive entries preserving both constraints, or two when the cost is slack.

Let H be the maximum of the corresponding extreme-point quadratics. Then V_b(κ)=min_{0≤p≤1} H(p). The inequality ≤ follows by evaluating every mixture at a minimizer p*. For ≥, if p* is interior there must be active quadratics with slopes bracketing zero. Otherwise a small move left or right strictly decreases all the active quadratics and keeps all others below the old maximum. A convex combination of two active options can therefore cancel the slope. Its quadratic is minimized at p* and attains H(p*) there. At a left or right endpoint take one active option with nonnegative or nonpositive slope respectively.

Thus it is enough to test 0, 1, the stationary points of nonconstant quadratics and the intersections of distinct quadratics. At rational κ each such p has degree at most two and so does its value. The two-cycle weights are affine in κ between the finitely many charge breakpoints. The same list of candidates with variable κ gives the asserted piecewise form. Degree drops, discriminant signs and pairwise comparisons split the domain into finitely many intervals and exceptional points, since clearing denominators and squaring with sign checks reduces them to polynomial sign conditions. Identical expressions can be merged. Monotonicity follows from feasible-set inclusion. Concavity follows by mixing feasible circulations for two budgets and then minimizing over p.

## 2. A new crossing at κ=3/2

For b=011 let

    p* = (√100317−267)/164.
    ρ_011(3/2) = (38−32p*+7p*²)/40 = 0.72351175484838…

Two distinct cycle shapes attain this value jointly. In the following tables the bit string includes two lookahead bits per piece. Adjacent pieces share them. A state is coded by three times the little-endian bit field plus the mode number (0 ready, 1 continuing constant, 2 closing pair). The edge records in the [integer file](algebraic_checks.json) use packed integers for these strings.

| Cycle | Consumed lengths | Packed words | Starting states | Text charges |
|---|---|---|---|---|
| A | 3, 4 | 9, 17 | 3, 5 | 2, 1 |
| B | 6, 3, 2, 3, 6, 3, 2, 3 | 188, 6, 4, 25, 67, 25, 11, 6 | 0, 6, 2, 5, 9, 3, 11, 8 | 2, 2, 1, 1, 2, 2, 1, 1 |

These charges are feasible allowances. The two mean costs are at most 3/2. Using the moment formula on each piece gives the mean projected energies

    F_A(p) = (38−32p+7p²)/20,
    F_B(p) = (621−138p+311p²)/420.

The checker evaluates the energies independently from the original three windows at p=0,1,2, determining the quadratics. The equality condition is 164p²+534p−177=0. At its unique root p* in (0,1), F_A′<0<F_B′. Mix A with weight F_B′/(F_B′−F_A′) and B with the rest. This is feasible, has zero slope and gives the claimed lower bound by Section 1. [Lean](WordCrossover.lean) checks the crossing, sign bracket and slope cancellation.

**Upper certificate.** For every edge with text charge d, show

    E_e(p*) ≤ T + P d + π(end) − π(start),      T + 3P/2 = F_A(p*).

Let p range over the rational endpoints 30322311/10⁸ and 30322312/10⁸. Put q=(177−534p)/164. Evaluate quadratic expressions by replacing p² with q, for example evaluating (a+bp)² as a²+2abp+b²q. Write C=(38−32p+7q)/20 and use

    P=6((344−92p+79q)/210−C),       T=C−3P/2.

Both coefficients are positive. The two potential vectors are in the [records](algebraic_checks.json). The checker derives them from the short inequalities and checks every short and long representative using the independent method in [Section 7 of the fixed-word proof](WORDS.md#7-independent-upper-bound-check-without-graph-pruning). It enumerates all bit strings for lengths one through seven. For longer pieces it uses every choice of the two boundary pairs and the three bits specifying the free interval. It verifies the resulting cubic for every integer length at least eight by nonnegative forward differences.

At both endpoints this is a test of **linear inequalities in the moments** on the representatives. The two moment vectors need not be positive semidefinite. Interpolate the two certificates to p*, where q=p*², including the potentials. Only now apply convexity to replace an arbitrary interior by the extreme-count representatives. This order avoids assuming a false convexity statement about the rational endpoints. Summing the resulting inequalities over any feasible circulation proves the upper bound.

### An entire interval with the same optimal contrast

The same certificate yields an affine segment of the joint boundary. Take two more cycles L and H, the third and fourth [packed sequences](algebraic_checks.json) in the record. Their mean charges and energies are

    r_L = 4/3,    F_L(p) = (72−48p+38p²)/45,
    r_H = 5/3,    F_H(p) = (344−92p+79p²)/210.

The same computations at 0, 1 and 2 check these polynomials. At p* they have energies C−P/6 and C+P/6 respectively, where C=F_B(p*) and P is the interpolated price. Both slopes are negative. Write d_i=F_i′(p*) and define

    κ₋ = 3/2 − d_B/(6(d_B−d_L)) ≈ 1.470251928,
    κ₊ = 3/2 + d_B/(6(d_B−d_H)) ≈ 1.560770631.

At the left endpoint mix L and B, giving L weight d_B/(d_B−d_L). At the right endpoint mix H and B in the analogous proportions. Each mixture has its required mean charge, zero derivative at p* and value T+Pκ there. Mixing those two endpoint flows realizes the whole interval without changing the minimizing contrast. The same dual inequalities hold at every budget. This proves

    ρ_011(κ) = (C+P(κ−3/2))/2     whenever κ₋ ≤ κ ≤ κ₊.

This argument does not require that the interval is maximal.

## 3. Four bits with a central pair of hits

**Theorem.** For b=0110 and every κ≥5/4, ρ_b(κ)=5/8. The [closed-path bound](QUARTIC.md#1-three-switches) completes the curve with ρ_b(κ)=κ/2 below this point.

For the upper bound take contrast (−1,1,1,−1)/2, text price zero and T=5/4. The potential depends only on the three-bit field. In increasing little-endian order it is

    (1/12, 0, 0, 3/4, 3/4, 0, 0, 1/12).

The independent upper check covers 4,080 short strings and 512 infinite families. For the lower bound repeat the length-ten binary word 1001101100. Use template pieces of lengths 3,2,3,2. The packed overlapping bit strings including three lookahead bits are 25,27,38,4. The state cycle is 3→11→20→12→3 and charges are 2,1,1,1. These give a text-to-template ratio of 5/4. Project the preceding contrast on these four pieces. Its dot product over the period with each of the four individual hit-minus-miss pairs is exactly 5, also its squared norm. The convex minimum per piece is therefore 5/4. The common baseline construction in [the general proof](WORDS.md#4-passing-from-the-graph-to-actual-pearson-scores) yields the required Pearson lower bound with the factor 1/2.

The certificate checks are exact integer or rational computations. The cycle-to-Pearson construction, reduction to representatives and interpolation argument are written proofs. The complete Python verifier is not formalized.
