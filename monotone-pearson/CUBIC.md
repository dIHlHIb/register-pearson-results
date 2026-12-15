# Searching at the cube-root bound

[Exact integer implementation](cubic_grid.py) • [Certified prefix sums](prefix_grid.py) • [Checks](cubic_checks.json) • [Binary lower construction](BINARY.md)

The worst-case number of reported intervals can be smaller at a nonzero Pearson threshold. Can the search itself exploit the smaller exponent? This note proves that it can under a window-variance condition. The algorithm also applies to nonbinary inputs. It makes no independence or stationarity assumption.

## 1. Algorithm and scope

An integer text has length W+n with 0≤n≤W. An integer template has length W. They are concatenations of r and s arithmetic progressions respectively. They may jump between pieces. All windows and the template are nonconstant. Write σᵢ for the Euclidean norm of window i after centering, T=min σᵢ, and F for the zero-extended total variation of the text after subtracting its first value. At a rational threshold τ in [−1,1], assume all correlations have distance at least 1/G from τ, for integer G≥1. Report the maximal intervals of starts with correlation strictly greater than τ.

**Search theorem.** There is a zero-error randomized algorithm with expected arithmetic cost

    Õ(r+s+min{W,rs,(F²sG² W/T²)^(1/3)}).

As in [the earlier algorithm](BOX.md), Õ hides logarithms of W,G in the exact arithmetic model with quasi-linear integer convolution. Bit costs acquire a further factor quasi-linear in the maximum bit length of the inputs plus log W. The random draws affect work. Every returned answer can be certified even without the separation promise, using an exact fallback if necessary. No speed guarantee is claimed for that fallback. The certificate tests two entire interval lists for equality.

**Binary consequence.** After rescaling to 0 and 1, F≤2r. A binary window with fraction p of ones has σ²/W=p(1−p). If this quantity is bounded below by a positive constant, searching takes

    Õ(r+s+min{W,rs,(r²sG²)^(1/3)}).

In particular the balanced bound is Õ(R G^(2/3)) for r=s=R. This holds even at zero threshold. At zero, the order RG lower examples for unrestricted binary texts rely on windows with low variance.

## 2. A sharp joint law with a variance floor

Consider worst-case *explicit output* over the [binary model](BINARY.md). Retain the separation condition |ρᵢ−τ|≥1/G at every start. Allow W to vary up to a budget L. This distinction matters because an arbitrarily long window with a compulsory positive variance per sample can suppress switches. Fix ε in (0,1/2], D=⌈100/ε⌉, C=D¹⁰, c=1/C. Use a parameter 0≤η≤1. Require each window to satisfy

    σᵢ² ≥ c η² W.

Uniformly over |τ|≤1−ε, write α=max{|τ|,η}. For sufficiently large r,s,G,L depending only on ε, the maximum output size is

    Θ_ε min{ L, rs, rG², sG², G√(rs), rG/α, (r²sG²/α²)^(1/3) }.

Omit terms dividing by zero. In the diameter-A models of [the binary theorem](BINARY.md), use rA in place of r in just the last two terms. In those models the floor refers to the text after normalizing its minimum separation to at least one as in that theorem. The lower examples obey both the three-letter restriction and the constant-norm restriction.

**Upper bound.** Use the signed charge S from Section 1 of the binary theorem. The J switching edges have S≥J T≥√c η J^(3/2) because J≤W. Combine with S≤O(rAG min{√J,√s}). This gives the new caps with η in the denominator. The existing |τ| bounds and the other five caps complete the proof.

**Lower bound.** In Sections 3–4 of the binary theorem, make the parameter choices with window budget L and with

    λ=max{|τ|,(1−ε)η}

in place of the threshold magnitude. This changes the target size by at most a constant factor since α/2≤λ≤α. Once a,m have been selected set the actual window length W=Cam≤L. Choose d by the same even rounding using λ². Keep the signed calibration β=τ/C₀. The baseline bound holds with λ in place of |τ|, so 1−β²≥ε/16. In the denominator of the squared oscillation bound use m+λ²m²/U². The choice of j based on λ controls this expression even when the true threshold is zero. The window variance obeys

    σ² ≥ (1−TP/W) T(d+U²) ≥ (1−1/D)Da λ²·2D⁴m ≥ η²am.

Here T=a+Da denotes the period count of that construction only. The first inequality follows from (d+U)²≤P(d+U²). Thus the floor is met at the same output size. The integer approximation of the two template coefficients keeps the window norms fixed.

**When does time match this law?** For η>0 and |τ|≤O(η), the new algorithm combined with the [binary specialization of the box search](BOX.md) has expected cost within logarithmic factors of r+s plus the above worst output. In the minimum one can drop sG² at this precision. If sG²<G√(rs) then sG²<r, and G√(rs)<r too. One can also drop rG/α, since when it is below the cube-root term, s≥rG/α and the cube-root term is at most s. The remaining terms are available from the two algorithms. At η=τ=0 use the earlier box search. For a negative threshold and a separation promise one can negate the template and complement intervals, with equality ruled out by separation. Off promise require certification of strict separation before complementing or fall back. These comparisons concern worst-case output plus input size, with the input read in full. They give an unconditional lower bound on actual reporting time whenever output dominates. This does not imply instance-optimal time or matching time for η≪|τ|. See [the fixed-W analysis](FIXED.md) for the different output law under a fixed length.

For a concrete balanced example with 1≪G≤R, take L≥RG. At zero threshold both the worst output and the search bound, up to logs in time, change from RG to R G^(2/3) as η increases from zero to one. More generally the transition occurs at α of order G^(−1/2).

## 3. Certified prefix convolution

Given signed integer signals u,v represented by arithmetic pieces and absolute masses U,V, form a piecewise constant approximation to

    P(q) = Σ_{i+j≤q} uᵢ vⱼ

on integer coordinates in an interval. Every piece carries a certified radius at most integer B≥0. Expected cost is Õ(input pieces + 1 + UV/(B+1)) for polynomially bounded addresses in W. Zero masses are immediate. Coordinates can be translated to start at zero.

**Packet step.** Split at sign changes for prefix queries of absolute mass. Recursively halve an aligned interval until its mass is at most ⌊B/(8V)⌋ or it is a singleton. Move the signed sum to the left endpoint, discarding zeros. A prefix cuts at most one packet, with no error on singleton packets. The resulting mass does not increase. Do the same on the other side with U in place of V. Replacing one argument at a time gives uniform error at most

    V⌊B/(8V)⌋ + U⌊B/(8U)⌋ ≤ B/4.

At each depth, a nonterminal interval on the first side consumes at least ⌊B/(8V)⌋+1 units of mass. This bounds the number of nodes by Õ(1+UV/(B+1)) and likewise on the other side. Direct enumeration is allowed when the number of packet pairs fits this budget.

**Tree step.** Use the mass sketches from [Section 3 of the box algorithm](BOX.md#3-不枚举所有长段与包的配对), now with point masses and no slopes. At a cell of width h containing q, let t=⌊q/h⌋ and r=⌊i/h⌋+⌊j/h⌋. The readout counts pairs with r<t−1. Pairs with r>t are outside. Only r=t−1,t are pending. Start with a root wider than all addresses and query coordinates. The total pending absolute mass at the root is known.

For child e in {0,1} the cell index is 2t+e. Split the two parent diagonals by the two address bits b,d. Their new sum is 2r+b+d. Send every route strictly below 2t+e−1 into the readout. Keep only the two new pending diagonals. At child width one, add every route at or below 2t+e and leave nothing pending. The argument uses inclusive prefixes throughout.

The previously certified lower mass ℓ and observed sum A of all eight routes give a surplus bound Δ=A−ℓ. Signed pollution has absolute value at most Δ because signed weights are bounded by their absolute masses. A pending child reading M gets bounds [max(0,M−Δ),M]. The code conservatively uses the factor 5 from the box certificate. For depth d and unit ⌊B/(32d²)⌋ accept at split j only when Δ≤j units. Stop early when 20 times the upper pending mass is at most B. Total error is at most B/4 + 5B/32 + B/4 < B for B>0, and zero for B=0. All tests refer to observable numbers.

When B is below 32d² the unit is zero. Using UV slots up to constants then costs at most a logarithmic-square factor beyond UV/(B+1). Each address pair can be pending in at most two cells per level. A continuing cell has positive true integer mass greater than B/40 since its upper and lower estimates differ by at most B/32. Thus there are O(1+UV/(B+1)) continuing cells. With M slots the expected added mass per cell is at most 32UV/M, using the same [power-of-two hash probability](DyadicOdds.lean). With at least 64UV/(unit+1) slots the probability that new pollution exceeds one unit is at most 1/2. Inherited slack is already covered by the previous allowance. Repeating independently 3+bit_length(number of pending cells) times before doubling makes the chance of another doubling at most 1/8 by a union bound. An exact dense level is the last resort. Geometric summation gives the stated expected cost.

## 4. Two corrections to a coarse grid

Subtract the first text value. Center and reverse the template, multiplying by W for integer arithmetic. Call these arrays x,y and let Y=Σy². Their convolution at q=W−1+i is the exact numerator. The Pearson denominator in this scaling is σᵢ√Y. Extend arrays by zero. Partition into aligned blocks of h entries, padding the final blocks. Let Bₓ and Bᵧ repeat each **sum** for h entries and put Rₓ=h x−Bₓ, Rᵧ=h y−Bᵧ. With * denoting convolution, Δ the backward difference and P the inclusive prefix operator,

    h²(x*y) = Bₓ*Bᵧ + h P(Δx*Rᵧ) + P(Rₓ*ΔBᵧ).

This is an exact identity. PΔ is the identity on zero-extended causal inputs and Δ can act on either operand. For the first term convolve the two arrays of block sums once, producing c. At q=hj+t, 0≤t<h, the answer is (t+1)cⱼ+(h−1−t)cⱼ₋₁ with c₋₁=0. This supplies affine pieces in Õ(W/h) time. All the other arrays have O(r+s+W/h) arithmetic pieces.

### Mass estimate

Write V for zero-extended total variation and ‖·‖₁ for absolute mass. For any auxiliary signal z,

    ‖Rᵧ‖₁ ≤ 2h (‖y−z‖₁ + h V(z)),
    V(Bᵧ) ≤ 3 (‖y−z‖₁ + h V(z)).

Indeed measure y in each block against the value of z at its left endpoint. The discrepancies sum to at most ‖y−z‖₁+h V(z). The deviation around each block's mean costs at most twice the discrepancy. The sequence of block sums differs from h times the sampled z by at most the total discrepancy in absolute mass. Its variation therefore costs at most h V(z) plus twice that discrepancy. Repeating block sums does not change variation.

Use z=y clipped to [−b,b]. Its variation is at most 4sb by monotonicity on each piece, and ‖y−z‖₁≤Y/b for b>0. Taking b=√(Y/(hs)) proves

    ‖Rᵧ‖₁=O(h √(hsY)),      V(Bᵧ)=O(√(hsY)).

The actual algorithm never computes b. The [integer proof](GridMass.lean) uses an integral clip and the inequality (b+1)‖y−z‖₁≤Y. In that proof count the right padding as an extra monotone piece if needed. Choosing z=x for the text gives ‖Rₓ‖₁≤2h²F. Therefore the **sum of the two scaled mass products** is

    h F ‖Rᵧ‖₁ + ‖Rₓ‖₁ V(Bᵧ) = O(h² F √(hsY)).

### Error, work and exact decisions

The text variance X=W T² is the minimum of W times the centered squared norm. The entering and leaving knots give O(r) stretches. Within each stretch this quantity is quartic or simpler. Check endpoints and the left ends of runs of positive first differences, found by [integer polynomial sign search](pwl_variance.py). This costs Õ(r).

Give the two prefix computations integer budgets ⌊D/h⌋ and D where

    D=⌊h² √(XY/W)/(16G)⌋.

The total radius in the h² scaling is at most 2D. Even the farther endpoint differs from the true normalized score by at most 4D/(h² T√Y)≤1/(4G). The promised margin guarantees both endpoints give the right strict decision. Intersect the piece boundaries with the variance stretches. A linear estimated numerator and a quartic variance suffice for exact integer comparisons of signs and squares on each stretch. Negative thresholds use a union of signs, positive thresholds an intersection. Constant windows are excluded. Off promise compare the whole inner and outer lists and fall back to exact compressed matching if different.

The packet denominators ⌊D/h⌋+1 and D+1 exceed the corresponding unrounded real budgets, including when either integer budget is zero. Hence the total cost is

    Õ(r+s+W/h+FG√(hs)/T).

Choose the largest power of two h≤W satisfying F²sG² h³≤W X. The correction cost is then O(W/h) apart from logarithms. If doubling h fails, W/h is O(1+(F²sG² W/T²)^(1/3)). If no such h exists, set h=1, and both residuals vanish. The exact arithmetic-piece solver gives the rs cap by interleaving or by comparing the grid size with rs+r+s. For h=1 the general correction bound may be loose, so use the exact zero residuals in this case.

## 5. Implementation and verification

The Python entry points `cubic_grid.screen` and `cubic_grid.solve` take two lists of (length, first, step), G and a rational threshold. The first returns inner and outer answers. The second returns the exact list and a Boolean indicating whether it was certified before fallback. The optional width overrides automatic selection. The code limits table sizes and the grid length in solve. It does not implement parallel racing with the box algorithm. The code is a reference implementation with considerable constants in the hashing path.

* [PrefixSearch](PrefixSearch.lean) proves the two-input packet perturbation estimate, diagonal localization and a prefix certificate using the [accepted-path invariant](BoxCertificate.lean). The hypotheses include prefix control of the individual packets and a valid path with a bound on remaining mass.
* [GridTriangle](GridTriangle.lean) and [GridRepair](GridRepair.lean) prove exact interpolation, both correction identities, the radius bound and agreement at the integer threshold gate. The algebra permits arbitrary sequences of coarse coefficients. The specific block sums are used for work bounds.
* [GridAnchor](GridAnchor.lean), [GridResidual](GridResidual.lean), [GridClip](GridClip.lean) and [GridMass](GridMass.lean) derive both mass bounds for actual finite sequences, requiring only monotone pieces for the template. [GridWork](GridWork.lean) proves the joint mass-product inequality and the squared work balance. Its last lemma assumes the bound on the two mass-to-budget quotients.
* Transfer from the compressed piece representation to the finite-sequence assumptions, packet generation and the traversal of the full hash tree, expectation and complexity accounting, negative-threshold handling, the variance-floor adaptation of the lower construction and the equivalence of the Python program to the mathematical algorithm are written arguments or checked examples. There is no single end-to-end machine proof of runtime.
* [Reproducible tests](check_cubic.py) check exact dot and prefix radii on small examples, compare negative and positive thresholds against literal integer decisions, and include two inputs of length over a trillion. One contains exact equality at the threshold. The misaligned one separately forces hashed and direct packet paths. These checks establish correctness on those instances. They do not measure speed relative to optimized baselines.

## Related work

The [sparse nonnegative convolution algorithms of Bringmann, Fischer and Nakos](https://arxiv.org/abs/2107.07625) concern recovery with small output support. Here a dense convolution can induce a small piecewise approximation of its prefix sums. [Feng and Jin](https://arxiv.org/abs/2410.22267) use sum-approximation convolution for counting knapsack, with relative accuracy on cumulative nonnegative counts. Our primitive charges absolute error to a global mass budget and supports signs. [Recent sumset estimation for Hamming distances](https://arxiv.org/abs/2611.05725) and [colored additive convolution](https://arxiv.org/abs/2612.08411) concern individual coefficients and high-probability guarantees. These comparisons identify differences in guarantees and assumptions. They do not establish priority.
