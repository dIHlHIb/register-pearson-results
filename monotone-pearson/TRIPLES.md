# Three sharp thresholds for two-probe Pearson search

[Linear scan](binary_cutoff.py) · [Integer witnesses](check_triple.py) · [Proof index](#6-computational-checks-and-scope) · [Adjacent cutoff](CUTOFF.md) · [Alternative proof near the cutoff](RIGIDITY.md)

When does a binary text force the entire list of threshold decisions to be determined by its first two? The optimum constant depends on which side is compressed and on whether a template piece has to be arithmetic or can be any monotone sequence.

## 1. The limits

Normalize the text alphabet to 0 and 1. The text length is arbitrary, at least W+2. Use a nonconstant real template of length W, nonconstant windows, a fixed signed threshold θ strictly inside (−1,1), and separation |ρᵢ−θ|≥γ=1/G at every start. Write τ=|θ|, and M for a lower bound on every centered window squared norm. Define

    R = 2γ² M / ((1−τ²) k).

For each row take the supremum of R over all W, text lengths, texts and templates satisfying the indicated budget and having some pair of decisions two starts apart that differ. The limit of this supremum as k and G both tend to infinity is given below. The convergence does not prescribe a relation between k and G. Equivalently, one can use 2λM/k from [the finite cutoff](CUTOFF.md) since λ/γ² tends to 1/(1−τ²).

| Budget of k disjoint pieces | Limit | Approximate value |
|---|---|---|
| Binary text in arithmetic pieces, arbitrary template | 4−2√3 | 0.535898385 |
| Real template in arithmetic pieces, arbitrary binary text | (2−p)²/4 with p=(82−√6230)/13 | 0.777811993 |
| Real template in monotone pieces, arbitrary binary text | 15−10√2 | 0.857864376 |

The first row remains sharp when **both** the text and the template have at most k arithmetic pieces. All three limits are achieved asymptotically by three-window examples with exactly equal variance. The other two rows leave the text budget unrestricted. The [fixed-word game](WORDS.md) computes the joint arithmetic case for arbitrary fixed ratios of the budgets.

Above the appropriate limit by any fixed positive amount, every decision equals the decision two places earlier, for all sufficiently large k,G. The list must be all true, all false or one of two alternating lists. Conversely, fixing any positive amount below the limit admits inputs where this conclusion fails for all sufficiently large k,G. These are extremal statements. The first two scores alone need not reveal whether the margin promise is true.

## 2. A finite, computable criterion

Consider a triple with opposite decisions at its ends. Reverse the text segment and the template together if necessary so that start 0 is the exceptional decision. Write x₀,x₁,x₂ for the raw windows and y for the centered unit template, negated if necessary to make the exceptional decision the low one. This last sign change sends the threshold to its negative. For 0≤p≤1 set

    d = (1−p)x₁ + p x₂ − x₀.

The squared norms of the centered windows differ by at most 2, since replacing one bit changes the count by at most one. Hence

    ⟨d,y⟩ ≥ 2γ√M − τ/√M.

Since one score lies on each side of the threshold, at least one has magnitude at least τ+γ. Choose its sign to obtain a centered unit window v with ⟨v,y⟩≥A=τ+γ. This choice need not involve the exceptional window.

For each budget we produce z such that ⟨z,y⟩≥⟨d,y⟩, ‖z‖²≤U, and |⟨z,v⟩|≤L/√M. For the last inequality we use

    |⟨z, x−mean(x)⟩| ≤ (‖z‖₁+|Σz|)/2

for binary x, by subtracting 1/2 from each bit. Set Y=2γM−τ. For A<1, Y>0, Cauchy applied to √M z + t v gives, for every t≥0,

    (Y+t A)² ≤ M U + 2t L + t².

Taking t=max(0,YA−L)/(1−A²) proves that the following strict inequality excludes an offending triple:

    Y² + max(0,YA−L)²/(1−A²) > M U.                      (1)

The test uses rational arithmetic. For U=Ck+O(1), L=O(k), a triple first requires M=O(kG²) from Y²≤MU. Along sequences with R bounded below by a positive constant, L/Y=O(1/G), τ/Y=o(1), and (1) then forces limsup R≤C/2 for violating triples. Smaller M cannot increase that limsup.

For an input with r and s arithmetic pieces compute the number H of text sites incident to a change, and the minimum number m of monotone template pieces. The implementation uses the following finite bounds with exact decimals. Each row can independently exclude a triple.

| Method | p | U | L |
|---|---|---|---|
| Text | .267949 | .535899 H | 1.267949 (H+1)/2 |
| Arithmetic template | .236127 | 1.555624 s + .462962 | 1.236127 (2s+1/2) |
| Monotone template | .171573 | 1.715730 m + .313709 | 1.171573 (m+1/2) |

The [search](binary_cutoff.py) checks these bounds, the [joint finite certificates](WORDS.md#6-four-consecutive-decisions) and the earlier tests. Including minimum variance, incidence, segmentation and two exact merged dot products takes O(r+s) arithmetic operations. The return value is a compact description, with O(K) additional time to stream K intervals. If none of the tests apply, it returns None. The exact fallback in [the general search](CUBIC.md) is available separately.

## 3. Text and monotone template bounds

### Text

Take z=d. Put eⱼ=xⱼ₊₁−xⱼ for scalar bits of the triple's length-W+2 text. Then dⱼ=eⱼ+p eⱼ₊₁. If J is the number of nonzero e in the segment and B the number of consecutive pairs of nonzero e, then 2J−B counts the incident sites there. It is at most H in the full text. Since two adjacent nonzero jumps have opposite signs,

    ‖d‖² ≤ (1+p²)J − 2pB.

At p=2−√3 the right side is 2p(2J−B). Each binary arithmetic piece has at most two incident sites, since length three or greater forces a constant piece. Hence U≤4pk. Also ‖d‖₁≤(1+p)J and |Σd|≤1+p. For the finite test p=.267949 the additional (1+p²−4p)J is at most .000001 H. The [integer proof](TripleText.lean) uses a local potential instead.

### Monotone template

Let p=3−2√2. On a length-l piece let a,b and c,d be the bit pairs starting at the left end and just after the right end. In local coordinates define Fⱼ=xⱼ+p xⱼ₊₁. The contrast vector on the piece is Fⱼ₊₁−Fⱼ. First suppose that y is nondecreasing there. Summation by parts gives

    F_l y_{l−1} − F₀ y₀ + Σ_{j=1}^{l−1} Fⱼ(yⱼ₋₁−yⱼ).

Setting every free interior bit to zero can only raise this expression. For l≥2 this gives a front pair (−a+(1−p)b,−b) and a back pair (pc,(1−p)c+pd) placed at the corresponding ends. When b=1 replace the two front entries by their average. This can only increase the dot product with nondecreasing y. The resulting front pair is nonpositive and the back pair nonnegative. Where they overlap, add them. Overlap can only decrease the sum of squares. For a nonincreasing piece apply the argument to complemented bits and negated y, then negate the replacement vector.

The following separate squared costs hold according as the state is constant or mixed.

| State | Front at left | Back at right |
|---|---|---|
| Equal bits | (1+p)²/2 | 1+p² |
| Unequal bits | 1 | p²+(1−p)² |

At either state the two columns sum to 10p, by p²−6p+1=0. Thus the cost is at most 10p plus the front cost at the left state minus that at the right state. For a singleton keep the original coordinate. Its squared cost is at most 1, below even the smallest sum of two table entries. The state corrections telescope over consecutive pieces, including changes of orientation, for U≤10pk+1−(1+p)²/2. At p=.171573 take the larger row sum and round both constants up as in the table. The construction preserves the sum on each piece and uses absolute mass at most 2(1+p) per piece. This proves the claimed L.

## 4. Arithmetic template bound

Set p=(82−√6230)/13, C=(2−p)²/2 and h=2+p²/3−C. Project the contrast orthogonally onto the vector space of sequences affine on each template piece. The projection z has the same dot product with y and the same sum as the contrast. For a piece of length l≥2 with states ab, cd as in Section 3 put

    S = F_l−F₀,
    T = Σ_{j=0}^{l−1} (2j−l+1)(Fⱼ₊₁−Fⱼ)
      = (l−1)(F₀+F_l) − 2 Σ_{j=1}^{l−1} Fⱼ.

The constant and centered slope are orthogonal. The projected energy on the piece is

    E = S²/l + 3T²/(l(l²−1)).

We claim E≤C+h([a≠b]−[c≠d]). Complementing every bit negates S,T and preserves the state types. We can choose the sign T≥0. The free interior bits can then all be set to zero to maximize T. Thus only the 16 state pairs need be considered, with

    T ≤ (l−1)(a+pb+c+pd) − 2(b+pc).

Here is a finite certificate for every length. Subtract E with this last value of T from the claimed bound and multiply by 6l(l²−1). The result is a cubic in l. Check its values at 2 through 8, and its three nonconstant coefficients in powers of l−8. All ten quantities are nonnegative in every case. For l=1 check S² directly with b=c. For exact verification, every expression is linear in the three moments (1,p,p²). The desired point lies on the chord between

    (1,u,(164u−38)/13),     u=23612/100000 or 23613/100000,

since 13p²−164p+38=0. The [Lean certificate](TripleCubic.lean) proves nonnegativity at both vertices and for the separately rounded finite bound. For the latter it uses p=.236127, C=1.555624, h=2+p²/3−C≤.462962. The state corrections telescope. The result is U≤Ck+h.

For absolute mass use |S|≤1+p, |T|≤2(l−1)(1+p), and Σ|2j−l+1|≤l²/2. The fitted constant has absolute mass |S| and the fitted slope has mass at most 3(1+p). The same total bound holds at length one. This proves the remaining estimate on L.

## 5. Attaining the constants

The following constructions use two short cycles in each row. A cycle word includes its final state of two bits, which coincides with the initial state. Adjacent words with matching states share those two bits. One can join distinct states by consuming two additional bits and assigning zero template there. The cost in each budget is O(1). For the arithmetic template pair the first three coordinates and the remaining six form separate pieces.

| Budget | First word | Energy per piece E₁(p) | Second word | Energy per piece E₂(p) |
|---|---|---|---|---|
| Text | 1010 | 2(1−p)² | 110011 | 1+p² |
| Arithmetic template | 10010 | (2−p)²/2 | 10011000010 | (51+12p+11p²)/35 |
| Monotone template | 10010 | 2−2p+2p² | 110011 | 3/2+p+3p²/2 |

For text use the contrast itself. Both the text and template fit in length-two pieces, one per copy of the first word and two per copy of the second. For arithmetic templates use the projection from Section 4. Its second cycle uses energies 2+p²/3 and p²/6+(8+3p)²/70 on the two pieces. For monotone templates use respectively (−1,p,1−p) and (−(1+p)/2,−(1+p)/2,p,1). The latter averages the first two contrast entries. These are nondecreasing at the selected p. Each cycle's template sums to zero. The three operations are orthogonal projections onto fixed subspaces for the specific cycles, so the table follows by squaring.

In each row the energies coincide at the selected p, with E₁′<0<E₂′. Write C for their common value. Allocate fraction E₂′/(E₂′−E₁′) of the active **pieces** to the first cycle. Round the counts so the total is k−O(1), reserving room for the constant number of extra pieces. Let z be the constructed template on the trains, zero elsewhere. Write B=‖z‖ and aᵢ=⟨z,xᵢ⟩. Then

    B²=Ck+O(1),    a₂−a₁=O(1),
    (1−p)a₁ + p a₂ − a₀ = B².

Indeed twice a₂−a₁ is the derivative of the sum of projected energies, since d′=x₂−x₁. The chosen proportions make this derivative zero before rounding. Thus min(a₁,a₂)−a₀=Ck+O(1). Each |aᵢ|=O(k).

Fix 0<δ<C/2. Take W a multiple of four within O(1) of 2(C/2−δ)(1−τ²)kG². Close the train at state 10. Fill the rest of the first W bits with one 1, a zero block, and a one block, choosing the counts to make W/2 ones. Append the initial two bits 10. The three windows have identical counts and M=W/4. Both long blocks have length W/2−O(k) or greater. Take a unit baseline b supported in their common interiors, with equal numbers of equal-magnitude positive and negative entries on the one and zero blocks respectively. It is centered, orthogonal to z, and has the same normalized dot product β=1−O(k/W) with every window. Only O(1) additional pieces are needed on either side.

Use the centered unit template √(1−u²) z/B + u b. The midpoint of score zero and the smaller of scores one and two is

    uβ + √(1−u²) (a₀+min(a₁,a₂))/(2B√M).

The second term is uniformly O(1/G), so a choice u=θ+O(1/G) makes this midpoint exactly θ by continuity at the fixed interior threshold. The squared half-gap is

    (1−u²)(min(a₁,a₂)−a₀)² / (4B²M)
       = γ² (C/(C−2δ)+o(1)).

It strictly exceeds γ². Rational approximation of the coefficients within the specified piece spaces followed by clearing denominators gives integer inputs. The equalities needed for monotonicity can be kept by preserving pooled entries. This completes the lower bound, including negative thresholds and arbitrarily large independent k and G.

## 6. Computational checks and scope

[check_triple.py](check_triple.py) recomputes all three correlations directly on compressed integer runs and compares signed expressions by integer squaring. The [records](triple_checks.json) include θ=0, 1/2, −2/3. For k=16000, G=131072, all three thresholds exhibit the following finite separation. Values of R in the example column are rounded, with the exact fractions in the records.

| Budget | Witness for false, true, true | All such triples ruled out at |
|---|---|---|
| Text, also equal budgets | .5355 | .536 |
| Arithmetic template | .7775 | .778 |
| Monotone template | .8574 | .858 |

The suite also checks all 16,376 binary words of lengths 3 through 13 against the finite arithmetic projection and mass bounds. The proof uses arbitrary lengths.

* [TripleText](TripleText.lean) proves the rational weighted energy from actual bits and the incidence count under the stated interior coverage condition.
* [TripleMonotone](TripleMonotone.lean) proves the rising-piece replacement by summation by parts, pooled coefficients, sign and squared bounds, and singleton cost.
* [TripleCubic](TripleCubic.lean), [TripleMoments](TripleMoments.lean), [TripleBits](TripleBits.lean) and [TripleProjection](TripleProjection.lean) prove the all-length certificates, the actual bit moments and complementary orientation, and the telescoping integer projection bound using a common denominator.
* [TripleDual](TripleDual.lean) proves the scaled scalar optimization and several identities for the crossing and slopes of the two arithmetic cycles.

These are machine-checked integer kernels. Interpolation to the irrational points, Hilbert space projection and normalization, the complete asymptotic construction and the link from the program to the mathematical objects use the written proof. The limits describe when period two is forced. They do not prove a lower bound against all possible algorithms using two comparisons, nor a running-time improvement without a margin assumption.
