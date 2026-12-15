# The complete three-start boundary

[Exact lookup](three_curve.py) · [Checker](check_curve.py) · [Witnesses](curve_checks.json) · [General word theorem](WORDS.md) · [Price tables](PRICES.md)

## 1. Results

Let x be the ratio of text to template piece budgets and v(x)=ρ₀₁₁(x) the limiting Pearson threshold in the [fixed-word model](WORDS.md). By reversal and complement this is also the boundary for breaking period two at three starts. Set V=2v for projected energies.

**Theorem.** On x>0 the function v has exactly **19 maximal pieces**, comprising eight strictly concave rational functions and eleven affine pieces. It has exactly two corners, at 1 and 5/3. On rational inputs its value is rational precisely on the eight curved intervals. Elsewhere it is quadratic irrational.

There is a single set of **eleven simple cycles** giving the exact value for every budget ratio. No smaller set suffices. Up to equality of mean charge and energy polynomial there are exactly **eight** minimum sets. For this count, a simple cycle has no repeated vertex except its closing vertex, in the 12-state graph of [the decision-word game](WORDS.md#2-the-game). The size counts distinct cycle profiles, excluding the free option of unused mass. This differs from counting affine upper bounds. No finite list of the latter gives the exact curve.

Evaluate the threshold at any rational x using a bounded number of rational operations and comparisons without an optimization solver. The output (u,v,D) denotes u+v√D. For example,

```python
from fractions import Fraction as F
from three_curve import boundary, below
print(boundary(F(5, 4)))
print(below(F(3, 2), F(724, 1000)))
```

The separate [three-start certificate](ALGEBRAIC.md) treats one of the affine intervals directly. The present calculation uses the full unpruned game for upper bounds, even though the eleven lower witnesses only use template lengths up to six.

## 2. Formula

In the [cycle data](curve_checks.json) number the paths starting at one. The contrast is (1−p) times the shift-one difference plus p times the shift-two difference, for 0≤p≤1. A profile (r,F) consists of mean charge and the quadratic giving mean projected energy. Mixtures have nonnegative masses with sum at most one and mean charge at most x. Minimize the mixed energy over p, then maximize over mixtures.

| Row | r | F(p) |
|---:|---:|---|
| 1 | 1 | 2−4p+2p² |
| 2 | 1 | 1+p² |
| 3 | 5/4 | 3/2−p+7p²/6 |
| 4 | 5/4 | 29/20−17p/20+139p²/120 |
| 5 | 3/2 | 10/7−5p/28+41p²/56 |
| 6 | 3/2 | 207/140−23p/70+311p²/420 |
| 7 | 4/3 | 8/5−16p/15+38p²/45 |
| 8 | 5/3 | 172/105−46p/105+79p²/210 |
| 9 | 5/3 | 11/7−5p/21+23p²/63 |
| 10 | 2 | 32(1+p)²/35 |
| 11 | 2 | 51/35+12p/35+11p²/35 |

Let A through G be the respective unique roots in (0,1) of the following quadratics, written as triples of ascending coefficients.

    A (   1,   −4,   1)       B (   6,   −18,   1)
    C ( 396,−1278, 491)       D (−135,   366, 227)
    E (−177,  534, 164)       F ( −19,    52,  21)
    G (  38, −164,  13)

For each pair i,j below put P=(Fⱼ−Fᵢ)/(rⱼ−rᵢ) and T=Fᵢ−rᵢP. A subscript on T or P denotes a coefficient, with index zero for the constant. The endpoints of each arc in budget space are **exactly** X(p)=−T′(p)/P′(p) at the two indicated roots. Decimal columns are rounded for orientation.

| Arc | i,j | p runs | x begins | x ends |
|---:|---|---|---:|---:|
| 1 | 2,3 | A → B | 1.147114317 | 1.191567774 |
| 2 | 2,4 | B → C | 1.228811730 | 1.244186550 |
| 3 | 4,5 | C → B | 1.261725448 | 1.291196955 |
| 4 | 3,6 | B → D | 1.385699389 | 1.420446489 |
| 5 | 7,6 | D → E | 1.467910637 | 1.470251928 |
| 6 | 6,8 | E → B | 1.560770631 | 1.581489376 |
| 7 | 8,10 | B → F | 1.689774087 | 1.691518665 |
| 8 | 8,11 | F → G | 1.754360101 | 1.782152314 |

On an arc write T+xP=c+bp+ap². Then

    p=−b/(2a),     V(x)=c−b²/(4a).

Between arcs use the affine extension T(p)+xP(p) at the adjacent endpoint. Both sides give the same line except between arcs 6 and 7. In that gap use the left line up to 5/3 and the right line thereafter. Before arc 1 use xF₂(A) up to 1, then the left endpoint line of arc 1. After arc 8 use the constant T(G) from that arc.

## 3. All-ratio proof

**Dual.** For every arc and every p in its closed span, every cycle of mean charge r and energy F satisfies

    F(p) ≤ T(p)+rP(p),     T(p),P(p) ≥ 0.

In fact there is a vertex potential π such that on every edge of cost d the energy is at most T+dP+π(end)−π(start). Its range is at most 1.0718. The same holds for the first through-origin line with p=A, T=0 and P=F₂(A). Here is the finite certificate covering two continuous variables, the contrast and all piece lengths.

For an edge replace p² by a moment coordinate q. All the inequalities, including those bounding the potential differences, are affine in p,q,π. At a root α of a₀+a₁p+a₂p² use two bracketing rational values of p with q=−(a₀+a₁p)/a₂. Interpolation gives the actual moment (α,α²). Split each arc span at the interior rational m in the records. For the part with endpoints α,m also use

    (m,m²),     ((α+m)/2, αm).

The second pair is affine in α, so its two rational bracket probes suffice. For 0≤u≤1 use weights (1−u)², 2u(1−u), u² on the root, middle control and rational endpoint. The resulting coordinates are p=(1−u)α+um and q=p². This requires nine probes per arc, plus two for the initial line. A split at 1/3 works for arcs 1 and 4.

Each probe checks all 1,016 short strings of lengths one through seven with lookahead, and 128 families covering every length from eight onward. It computes minimum mode costs and verifies the cubic inequalities by forward differences as in [the independent upper test](WORDS.md#7-independent-upper-bound-check-without-graph-pruning). At the probes this is only an affine inequality on representatives. Apply the convex replacement for arbitrary interiors **after** interpolation has restored q=p². The same weights interpolate the potentials, preserving their range bound. More explicitly, for a fixed-length edge e take the two bracketing representatives e₀,e₁ with the same endpoint states. Their costs are at most that of e. For the mixing weight u matching its free count, E(e)≤(1−u)E(e₀)+uE(e₁)≤T+d(e)P+π(end)−π(start). The second inequality uses P≥0.

**Primal.** On each arc the endpoint signs of P′ agree and are nonzero. The determinant Δ=T₁P₂−T₂P₁ is nonzero, so X is strictly monotone. The checker verifies the order of the two endpoints, their strict inclusion between the two cycle charges and the gaps between successive arcs. Mix the two cycles to mean cost x. Their energy at a variable contrast is T+xP, with a>0. Its derivative vanishes at the indicated p, proving equality with the upper bound. Differentiation gives

    v′(x)=P(p)/2,     v″(x)=−Δ²/(4a³)<0.

At x=1, rows 1 and 2 agree at A and their derivatives have opposite signs. Mix to zero derivative. At x=5/3 the same holds for rows 8 and 9 at B. On either side of each corner the two prices give the same value there and differ strictly in slope. Below 1 scale down the mixture. After the last arc keep its terminal mixture. For every other gap the endpoint upper lines coincide by the exact root checks. Interpolate the endpoint mixtures, using concavity of the minimum energy in the mixture. This reaches the upper line. Thus all nineteen pieces are attained, with matching derivatives except at the two specified corners.

**Arithmetic.** On each arc the formula is rational in x. All fourteen endpoint evaluations of the seven defining polynomials at 0 and 1 have opposite signs in their respective pairs, and each discriminant is positive and nonsquare. The endpoint transformation X has nonzero determinant and maps an irrational algebraic root to an irrational number. For each affine piece reduce the formula modulo its defining quadratic. The coefficient of the root is affine in x. In order of the eleven pieces, the possible zeros are

    0, 4, −5/4, 1069/430, 55/28, 915/514, 10192/5297,
    73/40, 374/251, 222/103, none.

Each lies outside its positive budget interval. This proves the rationality criterion. The code tests x−X(p) by the sign of (T′(p)+xP′(p))P′(p). Signs of expressions u+v√D use rational comparisons and one squaring after checking signs.

## 4. Why eleven is best possible

Fix a finite bank of actual cycles giving the exact value at every budget. This part even permits profiles obtained by convexly mixing cycles, since the inequalities hold for those profiles too.

Represent (r,F) as a point in four rational or real coordinates, using the three polynomial coefficients. For each arc form the line

    ℓ = { (r, T+rP) : r real }.

Throughout the interior of the arc both prices are strictly positive. Indeed T and P are nonnegative by the dual. The slope P/2 strictly decreases toward a nonnegative endpoint, and the intercept T/2=v−xv′ strictly increases from a positive endpoint. A bank optimum must use full mass, saturate the charge and be tight at the indicated p. Otherwise evaluating it at that p gives a strict upper bound below V. For a profile off ℓ the slack is a nonzero quadratic or lower degree polynomial and vanishes at most twice. Avoid the finitely many such p and the finitely many budgets equal to bank charges. The optimum then needs **at least two distinct points** on ℓ, one on either side of the budget.

There are eight lines. Comparing their rational coefficients, the only intersections are as follows. Numbers in the right column refer to arcs, numbered from one.

| Profile | Incident lines |
|---:|---|
| 2 | 1,2 |
| 3 | 1,4 |
| 4 | 2,3 |
| 6 | 4,5,6 |
| 8 | 6,7,8 |

The checker solves T−T′+r(P−P′)=0 coefficient by coefficient for different lines (primes here distinguish lines). Arcs 3 and 4 have the same P and different T, so their lines are parallel and disjoint. The maximum saving by sharing is 1+1+1+2+2=7. Thus the union needs at least 16−7=9 profiles. Equality forces all five intersection profiles and exactly two profiles per line.

At either corner take the mean of the two adjacent upper certificates. Its two prices are positive. Every used profile must be tight at **both** original prices at the common p. Subtraction forces charge exactly 1 or exactly 5/3, respectively. At those charges the only possible tight profile on the union of the eight lines is row 2 or row 8, respectively, by direct substitution. Each has nonzero derivative at that interior p. It cannot by itself minimize the mixed energy there. Each corner requires one further profile off all eight lines. Their charges differ, so at least eleven profiles are necessary.

## 5. All minimum banks of simple cycles

Identify simple cycles with equal mean charge and identical energy polynomial. The original table admits exactly two independent choices.

* Row 1 may be replaced at charge one by any of (6−4p+6p²)/5, (4−4p+4p²)/3 or (3−4p+3p²)/2.
* Row 7 may be replaced by the charge 10/7 profile (525−158p+577p²)/735.

All other rows are forced. These choices give exactly 4·2=8 banks.

To verify necessity, equality in §4 leaves only one unshared profile on each of arcs 3,5,7,8, and one additional profile at each corner. At one rational interior contrast on each of these four arcs the checker builds the graph of tight edges. A cycle whose profile belongs to the line must be tight at that contrast. For each corner use the averaged prices from §4 and intersect the tight graphs at the two rational moment probes of the common root. The root is strictly between the probes, so any tight cycle uses only edges tight at both.

At these six tests the long representatives have **strict** slack at every length, verified by the cubic method. The actual contrast is recovered before applying the replacement argument. No edge of length at least eight can be tight. The text price is positive, so only minimum mode costs need be considered. Enumerate all simple directed cycles of the remaining tight multigraph, starting at the least vertex and avoiding repeats until closure. The [records](curve_checks.json) include a path for every distinct profile. The four arc tests give respectively {4,5}, {7,6,the alternative of charge 10/7}, {8,10} and {8,11}. The corners give row 2 and the four choices for row 1, then rows 8 and 9.

For sufficiency each alternative at charge one ties at A and has derivative opposite to row 2. The charge 10/7 alternative lies on the line of arc 5 with charge strictly below the beginning of that arc. Mixing with row 6 therefore realizes exactly the same polynomial T+xP throughout that arc, including both endpoints. The gap argument still applies unchanged.

The size lower bound eleven also applies to finite banks of convex mixtures. The count of eight uses the vertex-simple restriction. For example rows 4 and 5 have a common vertex, 0. Concatenate one copy of row 4 with any positive number of copies of row 5. This gives infinitely many different closed-walk profiles on line 3, with charges tending to 3/2 from below. Whenever this charge exceeds the upper endpoint of arc 3, this walk can replace row 5 in the table. For arbitrary convex mixtures the same construction gives a continuum of choices.

## 6. Explicit price-table complexity

For the absolute error model of [price tables](PRICES.md), let N(e) count real lines. For arc j with endpoints l,r define

    Kⱼ = |Δ|(r−l) / (√(8 a(l) a(r)) (√a(l)+√a(r))),
    K = Σ Kⱼ,             0.085795274878 < K < 0.085795274879.

This interval follows from rational root brackets, interval products and integer square roots. For **every** e>0,

    Σ ceil(Kⱼ/√e) − 7 ≤ N(e) ≤ Σ ceil(Kⱼ/√e) + 11.

In particular N(e)=K/√e+O(1). The price count and the cycle count measure different things. Eleven cycles suffice for the whole curve even as the number of necessary affine upper prices tends to infinity.

To see this, on a single arc a(x)=T₂+xP₂ with P₂≠0. Polynomial division expresses v as an affine function minus Δ²/(8P₂² a(x)). For two ratios in this arc with a-values A,B, the maximum gap of v above their chord occurs at a=√(AB). The gap equals

    Δ²/(8P₂²) · (1/√A−1/√B)².

The [chord test](PRICES.md#3-an-exact-cover-and-packing-identity) therefore reduces to an interval of length √e in the coordinate |Δ|/(√8 |P₂|√a). The coordinate runs through length Kⱼ. Exactly ceil(Kⱼ/√e) lines are needed on this arc alone. Cover each arc separately and use one line per affine piece for the upper bound. For the lower bound order the success intervals of a minimal cover and assign consecutive blocks to them. Restrict to the eight arcs and cut at seven points separating them. This adds at most seven blocks in total.

## 7. A finite test using the curve

Write r,s for text and template piece counts. The path potential and the uniform range check in §3 give the squared projected norm bound

    U = 2s v(r/s)+1.0718.

For the finite margin test we can also sharpen the two linear terms. All selected contrasts have p≤9/25. Set H=1+p≤34/25. The squared norms of centered windows change by at most one per shift. Hence the weighted difference of centered norms used in the threshold term is at most H/(2√M) in absolute value, where M is the minimum centered squared norm after binary normalization. This follows by dividing each squared-norm difference by the sum of the two norms. In the [triple test](TRIPLES.md#2-a-finite-computable-criterion) it suffices to take

    Y=2γM−17|θ|/25,      L=17(3s+1)/25.

Indeed the contrast on each template piece is a first difference of a primitive taking values in [0,H], namely the binary bit plus p times the next bit. On a piece of length l≥2 with primitive endpoints a,b write S=b−a and let T be the centered first moment. Summation by parts gives

    (l−1)(a+b−2H) ≤ T ≤ (l−1)(a+b),
    |T| ≤ (l−1)(2H−|S|).

The fitted constant has absolute mass |S|. The fitted slope has mass at most 3l |T|/(2(l²−1)), since the sum of the absolute centered integer indices is at most l²/2. The total is at most |S|+(3/2)(2H−|S|)≤3H, also true at length one. The sum of the projected contrast telescopes globally to a difference of primitive values of magnitude at most H. Subtracting one half from each binary bit gives L. Reversal and sign changes preserve the estimates.

[The implementation](binary_cutoff.py) tries this test when the earlier price tables are inconclusive. It compares the exact quadratic expression with a rational target by sign tests. The same external margin promise as in the original search is required.

**One separating instance.** Let W=2⁴⁰, u=9998, n=1000, N=602783000, b=N−u. Use a wave 01. The text is n/2 waves, b−n ones, u+n/2 waves, W−b−2u−n zeros and n/2 waves. The template begins with b copies of 2A, then u copies of the pair A−B,A+B, and ends in zeros. The exact integer coefficients are specified by `finite_example` in [the checker](check_curve.py).

Every window contains N ones, as the first and last n text bits match. The first b bits at start i contain n/2−⌊i/2⌋ + b−n + ⌊i/2⌋ ones. The next 2u bits alternate with phase i. The centered numerator multiplied by W therefore takes just two integer values, one per parity. Direct comparison verifies the promise at θ=1/2, γ=1/512. Earlier separate tests and three-, four- and five-start tables are inconclusive. Even with the improved Y,L the old three-start price is 12183.058068, above the test target. The exact curve with its endpoint allowance gives less than 12182.890 and passes. Two comparisons determine 501 isolated hits among 1,001 starts. This is a synthetic separation instance, not a running-time benchmark.

## 8. What is verified

Run `python3 -B check_curve.py | diff -u curve_checks.json -` with assertions enabled, or run `sh verify_pearson.sh` to include Lean. [ThreeBasis](ThreeBasis.lean) checks the actual eight rational coefficient lines by a finite determinant test. It proves the eleven-row lower bound from two distinct charges per line and the two extra corner profiles, after clearing denominators. [CurveControl](CurveControl.lean) proves the interpolation identities and integer mass inequalities. Exact Python checks connect the line constants to the path data, check the dual probes and signs, enumerate the tight graphs, and certify the numerical example. The analytic arguments linking those steps and applying them to Pearson margins are written proofs. The complete theorem has not been formalized end to end.
