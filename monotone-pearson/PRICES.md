# How many price certificates are necessary?

[Exact three-start curve](CURVE.md) · [Finite game](WORDS.md) · [Curved five-start branches](TWELVE.md) · [Algorithm](price_table.py) · [Reproducer](check_prices.py) · [Exact tables](prices_checks.json) · [Integer lemmas](PriceRefine.lean)

## 1. Model and answer

Fix a nonconstant binary decision word. Write v(x)=ρ_b(x) for its limiting Pearson boundary at text-to-template budget ratio x>0. A table gives an upper estimate by taking the **minimum** of finitely many global affine upper bounds. For error ε>0 require

    v(x) ≤ min_j L_j(x) ≤ v(x)+ε W(x)    at every x>0.

Use W=1 for absolute error and W=v for relative error. Let N(ε) be the minimum number of lines with real coefficients. Rational price certificates have the additional requirement of rational contrast weights, prices and potentials on the finite game. For a fixed word the following hold.

* N(ε) equals the maximum number of ordered ratios such that each consecutive pair fails the chord test in §3. Restricting the real lines to prices attainable by the game costs nothing.
* With absolute error the **exact minimum** for the word 011 is 3, 8 and 14 at ε=10⁻², 10⁻³ and 10⁻⁴, respectively. Rational certificates attain all three minima. The check covers the continuum of positive ratios, including the tails.
* With either error convention, the number stays bounded as ε tends to zero exactly when v is piecewise affine with finitely many pieces. Otherwise

      lim_{ε↓0} √ε N(ε) = (1/√8) ∫ √(−v″(x)/W(x)) dx > 0.

  Integrate over the smooth pieces, ignoring their endpoints. The limit also holds for the minimum size of a rational price table. The word **00001** has a strictly positive constant. This uses both degree-twelve witnesses, though either one suffices.
* The bisection algorithm in §4 needs O(1+ε^(−1/2)) certified point queries even when both the returned values and the supporting prices are approximate. This bound counts queries. Solving a game, encoding large coefficients and evaluating a table have their own costs.

Piecewise linear approximation and the inverse-square error order have a long history. See [Rote's sandwich algorithm](https://page.mi.fu-berlin.de/rote/Papers/abstract/The%2Bconvergence%2Brate%2Bof%2Bthe%2BSandwich%2Balgorithm%2Bfor%2Bapproximating%2Bconvex%2Bfunctions.html) and [earlier minimax work](https://www.sciencedirect.com/science/article/pii/0022247X75900955). The points of interest here are the restrictions to realizable Pearson prices, certified finite minima and the existence of genuine curvature in this game. None of these results bounds the complexity of unrestricted Pearson search. Finite tests also need a margin promise and endpoint corrections.

## 2. Which lines are available?

Use all simple cycles of the finite graph. Let rᵢ and Fᵢ(w) be mean charge and mean projected energy. Add a null cycle of zero charge and energy for unused mass. Every zero-charge cycle has zero energy. The mode must continue a constant piece forever, so the periodic text is constant. For the positive charges take a=min rᵢ and b=max rᵢ. By the positive cycle construction in the [word theorem](WORDS.md), v(a)>0. For 0≤x≤a one has v(x)=x v(a)/a. Indeed the total positive-charge mass is at most x/a, so after discarding zero-charge cycles we can scale any such mixture up to budget a. Scaling down gives the converse. For x≥b the value is constant.

Concavity follows by mixing feasible flows. With slopes in units of v, put

    S = max_{i:rᵢ>0} max_w Fᵢ(w)/(2rᵢ),
    A(s) = min_w max_i (Fᵢ(w)/2 − s rᵢ),     0≤s≤S.

S is finite and rational since each convex quadratic attains a maximum at some simplex vertex. By compact convex minimax on the weight simplex and the cycle simplex,

    A(s) = max_{0≤x≤b} (v(x)−s x).

Indeed, a cycle mixture pays exactly for its mean charge and any feasible mixture at x pays at most s x. The null cycle makes A nonnegative, and A(S)=0. Minimizing A(s)+sx over [0,S] gives v(x) by the supporting-line property of a concave function with slopes in [0,S]. The extreme pieces use s=v(a)/a and s=0. Every such line is realized by a minimizing w. With edge weights E_e(w)−2A(s)−2s d_e there is no positive cycle, so longest paths from an added common source yield vertex potentials. Rational edge data give rational potentials.

Any global affine majorant has nonnegative intercept and slope by the two tails. Decrease its intercept to A(s), or replace it by Sx if its slope exceeds S. This only improves the bound. The canonical family is compact as A is continuous. It will also suffice to approximate a finite table by rational certificates. On [a,b] perturb w,s to rational points of the simplexes and interval, recomputing the intercept by the finite maximum. For the origin line use a rational w near an optimizer and s=max_{rᵢ>0} Fᵢ(w)/(2rᵢ), keeping intercept zero. For the last line keep slope zero. These approximations can be arbitrarily accurate on [a,b] and extend to the tails with no increase in maximum absolute or relative error if the two tail lines are included and accurate at a,b. We can add them for a cost of at most two rows.

## 3. An exact cover and packing identity

Write g=v+εW. For 0<x<y a single line can serve both ratios exactly when

    (y−x)v(z) ≤ (y−z)g(x)+(z−x)g(y)     for every x<z<y.

Necessity is affine interpolation. For sufficiency take the line through the two points on g. Concavity of g puts its extension above g outside [x,y], and inside the interval the test places it above v. Replace it by a canonical line as in §2. A line's success set {t : L(t)≤g(t)} is an interval, so it also covers the ratios in between.

On any finite ordered set, start at the leftmost uncovered point and cover the longest consecutive block beginning there whose endpoints pass the full continuum chord test. Each new starting point fails the test with its predecessor among the starting points. No line serves two of these points, even nonconsecutive ones, by the interval property. Thus the cover size equals the packing size. Now suppose at most m points can be packed on the whole domain. Every finite subset can be covered by m canonical lines, allowing duplicate lines. The subsets of [0,S]^m imposing coverage at individual ratios are closed and have the finite intersection property. Compactness gives a simultaneous cover. A finite bound on m follows from §4. This argument treats equality as success. Strict failure witnesses suffice for lower bounds.

## 4. Construction with inexact prices

Work on any closed subinterval of [a,b] of length L>0, with absolute tolerance e. At each requested x cache a lower certificate lₓ≤v(x) and a global upper line Uₓ with slope sₓ in [0,S] and Uₓ(x)−lₓ≤δ=e/8. Such rational data exist at rational queries. For a lower certificate take a nearby rational feasible mixture and minimize its convex quadratic over w. At a rational w near the minimizing point, the minimum of the tangent plane over simplex vertices is a rational lower bound converging to the optimum. Feasible mixtures are dense in their rational polytope when restricted to rational coordinates. Upper certificates follow from §2. One can enumerate rational candidates to any positive tolerance.

Begin at the endpoints. On [x,y], let d=y−x and form the sum of the two cross gaps

    B = Uₓ(y)−lᵧ + Uᵧ(x)−lₓ
      = (Uₓ(x)−lₓ)+(Uᵧ(y)−lᵧ)+d(sₓ−sᵧ).

If B≤e, Uₓ is within e of the chord of the lower certificates at both ends, hence everywhere above that chord with gap at most e. Concavity puts the chord below v. Otherwise query the midpoint and recurse.

At depth j the length is d=L/2ʲ. Splitting requires d(sₓ−sᵧ)>e−2δ. Approximate prices may increase, but for u<t the nonnegativity of the two cross gaps implies (t−u)(sₜ−sᵤ)≤2δ. Between consecutive split intervals the separation is zero, with shared data, or at least d. Hence the sum of the m positive scaled drops is at most dS+(m−1)2δ when m>0. Thus

    m ≤ min(2ʲ, 2LS/(e 2ʲ)).

There are finitely many splits. Summing on either side of 2ʲ=√(2LS/e) bounds their number by 4√(2LS/e). Two initial queries and one per split suffice. For the full domain handle both tails by §2. For relative accuracy use e=ε times any fixed positive rational lower bound for v(a). When a=b the two tails already suffice.

## 5. Sharp constant and dichotomy

The graph of v on [a,b] is semialgebraic. Its definition uses only a finite family of polynomial conditions and quantifiers over reals, by the word theorem. By quantifier elimination and [one-variable smooth decomposition](https://www.mat.univie.ac.at/~maschenbrenner/pdf/hf-survey.pdf#page=12) there is a finite partition into open C² pieces and singleton endpoints. Write q=−v″≥0 on the pieces. The integral of q is at most S since all derivative drops together are bounded by S. The integral in §1 is finite by Cauchy–Schwarz and the positive lower bound for W on [a,b].

First fix a compact interval I contained in one smooth piece. If q≥c>0 and W≤M on I, two points served by one line have distance d satisfying c d²/8≤ε M. Indeed the midpoint lies at least c d²/8 above the chord of v by concavity of v(x)+c x²/2. Apply §3 at this midpoint. Thus a cover restricted to I needs at least |I|√(c/(8ε M)) lines. Conversely, if q≤C and W≥m>0 on I, take a tangent at the center of each equal subinterval of length at most √(8ε m/C). Taylor's inequality gives gap at most C d²/8 on a subinterval of length d. A single line suffices when C=0. By §2 these tangents are canonical prices.

For the lower bound on a finite collection of disjoint compact subintervals, order the lines of a minimal cover by left ends of their success intervals, deleting redundant intervals. Right ends then increase. The cover can be cut into consecutive blocks, one per line. Subdividing these blocks at the finitely many subinterval boundaries adds at most twice the number of subintervals. Thus the lower counts add up to a bounded loss. The upper counts add directly. Multiply by √ε and let ε decrease to zero with the subdivision fixed. Refining on compact subsets gives the integral there by upper and lower sums. The omitted neighborhoods of the finitely many exceptional points have arbitrarily small total length. The cost after multiplication by √ε tends uniformly to zero with those lengths by §4, using the same positive lower bound for W. Their integral also tends to zero. The tails cost at most two extra lines. This proves the limit. To get the same limit for rational certificates, first approximate with budget (1−η)ε, include the two tail lines and rationalize within the remaining allowance using §2. Then send η to zero.

If the integral vanishes, continuity of q forces q=0 on every smooth piece. The finitely many affine pieces extend to global supporting lines and give an exact real table. Perturbing their certificates gives bounded rational table sizes at arbitrarily small positive error. Conversely, any nonaffine smooth piece gives a nonzero integral. This proves the dichotomy including possible corners and unbounded curvature near an endpoint.

## 6. Strict curvature at the five-start witnesses

Use the notation and analytic branches of [the degree-twelve proof](TWELVE.md#3-why-the-optimum-persists-locally), writing t for the three free weight coordinates and x for the ratio. Let H be the positive definite Hessian of the mass-weighted form on these coordinates. Differentiating the stationarity equation and the two ties gives

    H t′ + ∇f_D α′ + ∇f_E β′ + ∇f_P = 0,
    ∇f_D · t′ = ∇f_E · t′ = 0.

Here α,β denote the last two masses. At both witnesses the three gradient columns for D,E,P are independent. In [the exact checker](check_twelve.py) take the determinant of the three tangent differences for MZ, M=D,E,P. Its remainder modulo the irreducible parameter polynomial has nonzero constant coefficient, congruent to 7 and 1 modulo 13, respectively, with an invertible denominator. Thus this determinant does not vanish at the selected root. Actual gradients multiply each column by 2/C. It follows that t′≠0.

Along the branch, 2v=f_G, and ∇f_G is a combination of the two tie gradients. Hence

    2v′=f_P,       2v″=∇f_P · t′=−t′ᵀ H t′<0.

Strict negativity persists locally. In particular a finite list of exact affine price rules cannot describe the five-start boundary, even locally near either anchor. The [degree-eight interval](RADICALS.md) between them is affine.

## 7. Finite optimality records

Run `python3 -B check_prices.py | diff -u prices_checks.json -` with assertions enabled. Each table entry lists a query ratio followed by the intercept and slope of a line. The output is a compact summary. Replaying the check reconstructs the lower mixtures and upper vertex potentials. Running with `-O` or `PYTHONOPTIMIZE` disables required assertions.

| Absolute tolerance | Sampled ratios including endpoints | Incompatible points | Sufficient lines |
|---:|---:|---:|---:|
| 1/100 | 23 | 3 | 3 |
| 1/1000 | 60 | 8 | 8 |
| 1/10000 | 202 | 14 | 14 |

The proposal routine uses pieces of length at most twelve. Every proposed lower mixture is checked by reconstructing the mode transitions and Gram entries directly, then minimizing its scalar quadratic. The [independent upper check](check_complete.py) checks every length, including infinitely many long representatives. No conclusion relies on twelve being a sufficient search cutoff.

Sample within [1/2,2] by §4 at one quarter of the requested tolerance for the first two rows and one sixteenth for the last. Each returned slope is checked to lie in [0,1]. The extra refinement closes the last one-line gap between the upper and lower counts. We subsequently greedily cover the polygonal interpolation of the lower data using the returned upper lines. The checker independently tests the final minimum against every lower chord at all sample sites and all pairwise line crossings inside the domain. These suffice by affinity between successive cuts. The first selected line passes through the origin with sufficient accuracy at 1/2, and the last is horizontal with sufficient accuracy at 2. Scaling the lower mixture down on the left and keeping the right mixture fixed extends the guarantee to all positive ratios.

For the reverse bound, every consecutive pair x<y of stored incompatible points has a sampled z in between with

    (y−x)(l_z−ε) > (y−z)Uₓ(x)+(z−x)Uᵧ(y).

This strict inequality disproves the chord test even with the available uncertainty. Both the lower and upper counts therefore refer to the entire continuum. No assertion of optimality of the greedy compression on other inputs is needed.

[Lean](PriceRefine.lean) treats the integer inequalities behind the two cross gaps, level counts, interpolation and packing after denominators are cleared. The curve analysis, compactness argument and derivation from the game are written proofs. The table data and the determinant check use exact Python arithmetic.
