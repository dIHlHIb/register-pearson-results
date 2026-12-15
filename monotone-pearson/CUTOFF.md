# A finite cutoff for binary Pearson switches

[Selector proof](BinaryPick.lean) · [Piece bound](BinaryRetain.lean) · [Quadratic identity](BinaryDual.lean) · [Rational test and witnesses](binary_cutoff.py)

How much variance can two adjacent binary windows have while giving opposite decisions with a prescribed margin? The necessary and sufficient tests for existence of a switching pair differ by **three pieces** before rounding the variance, even for unequal text and template budgets. Both the upper and lower bounds use the actual margin, including its non-asymptotic dependence on the threshold.

## 1. Statement

Use binary text normalized to 0 and 1, a real template, and disjoint arithmetic pieces as in [the binary matching theorem](BINARY.md). Put k=min(r,s), where the budgets r and s count pieces of the text and template respectively. A piece of length two can have an arbitrary step. Every window of length W and the template must be nonconstant. Every score has distance at least γ=1/G from the threshold. Write τ for the **magnitude** of the threshold. Assume τ+γ<1. Set

    B = 1−τ²+γ²,      λ = (B−√(B²−4γ²))/2,      t = γτ/(1−τ²−λ).

Take γ≤1/16 and t≤1/16. These conditions hold for all sufficiently large G at any fixed interior threshold. The smaller root λ is positive. The denominator for t is positive since γ<1−τ, as also follows by evaluating the quadratic at γ and 1−τ². When τ=0 we have λ=γ² and t=0.

**Necessary condition.** If consecutive starts have different decisions and their centered squared norms are M₀ and M₁, then

    2 λ min(M₀,M₁) ≤ k.

In particular if the minimum centered squared norm M over *all* windows is strictly greater than k/(2λ), the list is empty or the entire interval. One exact comparison suffices after computing M. There is no upper bound on text length for this conclusion. For the necessary condition one can even count monotone pieces on both sides. The proof below uses binary values and the piece budgets. It does not assume equal window norms.

**Sufficiency up to three pieces and rounding.** Let w=k−3≥1. Choose a minority count w≤N≤W/2 and put V=N(W−N)/W. If

    λ < w/(2V) ≤ B/2,

then there are two consecutive windows with squared norm V, opposite decisions and the required margin, with integer-valued input and at most r and s arithmetic pieces. More generally one can replace B/2 by any strict upper bound below the larger root. The smallness conditions on γ and t enter the necessary direction only. This is a local statement about whether even one switch is possible. [The counting theorem](STABILITY.md) treats many switches in one text. It does not give a large number of switches arbitrarily close to the cutoff.

At fixed τ and large G, the critical variance scale is (1−τ²)kG²/2 to first order. For any feasible floor M near this scale with M+1<(k−3)/(2λ), take the smallest integer N≤W/2 with N(W−N)/W≥M. Such N exists when M≤⌊W²/4⌋/W and the overshoot is less than one. The conditions above hold for sufficiently large k,G. Thus the remaining discrepancy in the piece budget is bounded independently of G. No exact characterization inside these last few pieces is claimed.

## 2. Cancelling binary jumps

It suffices to use a nonnegative threshold, since negating the template reverses all decisions at a separated negative threshold. Normalize the centered template y to norm one. Denote the raw passing and failing windows by a,b and put d=a−b, Δ=Σd. Since the starts are adjacent, the nonzero values of d alternate between +1 and −1 and Δ∈{−1,0,1}. Let D=Σd².

We construct a vector z by retaining some entries of d and zeroing the rest. It satisfies

    ⟨z,y⟩ ≥ ⟨d,y⟩,      Σz = Δ,      ℓ = Σz² ≤ min(D,2k−|Δ|).

If r≤s, use z=d. On W+1 consecutive text samples there is at most one internal change per monotone binary piece, plus at most r−1 between pieces. Thus D≤2r−1.

Otherwise work independently in each template piece. On a nondecreasing piece delete every consecutive pair +1,−1 in the list of nonzero entries. Each deletion removes a nonpositive contribution. The pairs are disjoint and there is at most an initial −1 and a final +1 left. On a nonincreasing piece use the reverse pair. At most 2s jumps remain, their sum is unchanged, and their number has the parity of Δ. If |Δ|=1 the upper bound improves to 2s−1. The same argument applies to either orientation of the passing window. [Lean verification](BinaryRetain.lean) uses the forward orientation. Complementing the underlying bits negates every jump while preserving the piece counts.

## 3. The sharp inequality

Use u and v for the centered a and b, m=(u+v)/2, c=(mean(a)+mean(b))/2, and δ=|Δ|. Let σ and σ′ be the norms of u and v, and write V=min(σ²,σ′²). Replacing one sample changes the count of ones by Δ, hence |σ²−σ′²|≤δ. Every retained jump has aⱼ+bⱼ=1. Consequently

    ⟨z,m⟩=(1/2−c) Δ,
    4‖m‖²=2σ²+2σ′²−D+Δ²/W ≤ 4V+3δ−ℓ.

Using the selector and the bound on t,

    ‖z+2tm‖² ≤ (1−t²)ℓ + 4t² V + (2t+3t²)δ
              ≤ 2k(1−t²) + 4t² V − (1−2t−4t²)δ.

The loss of one retained jump when the counts differ pays for the change in normalization. To see this, put h=(1+t)(τ+γ), l=(1−t)(τ−γ), q=h−l=2(γ+tτ). Taking the dot product with y and using the two gap inequalities gives

    ‖z+2tm‖ ≥ (1+t)⟨u,y⟩−(1−t)⟨v,y⟩ ≥ hσ−lσ′.

If l≤0 the last term is at least q√V. If l>0, use hσ≤‖z+2tm‖+lσ′ and weighted Cauchy with weights q and l summing to h. This gives hV≤‖z+2tm‖²/q+l(V+δ). In either case

    ‖z+2tm‖² ≥ q²V−q max(l,0)δ.

Since q≤1/4 and max(l,0)≤1, the cost of δ is absorbed. Therefore

    4((γ+tτ)²−t²) V ≤ 2k(1−t²).

The defining quadratic λ(B−λ)=γ² gives (λ−γ²)(1−τ²−λ)=γ²τ². Substitution gives (γ+tτ)²−t²=λ(1−t²), proving the necessary condition. Keeping the inner product with the common part m is essential for the threshold dependence.

## 4. A two-window witness

Write exponents for repetitions. Use the text

    (10)^(w−1)  1^(N−w+1)  0^(W−N−w+1)  1.

The first W entries and last W entries are rotations. They both have N ones and there are 2w jumps. Let a be the second window and b the first. Put x=w/(2V). The centered sum u+v and raw difference a−b=u−v are orthogonal, with squared norms 4V(1−x) and 4Vx.

Take the raw template A(a+b)+C(a−b), C>0. It needs w−1 arithmetic pairs, then at most four more pieces. The two scores are

    ( A(1−x) ± C x ) / √( A²(1−x)+C²x ).

Choose the signed ratio A/C with square τ² x/((1−x)(1−x−τ²)) and the sign of the actual threshold. This makes the score midpoint the desired threshold, and the squared half-separation is x(1−x−τ²)/(1−x). It exceeds γ² exactly when x(B−x)>γ². This also ensures the ratio is defined. By strictness, rational approximation and clearing denominators give an integer template. The implementation doubles the bit precision until the two integer comparisons certify the required margin.

## 5. Implementation boundaries

[Integer tests](check_cutoff.py) verify [6,120 selected-jump and midpoint identities](cutoff_checks.json) and the actual compressed dot products of four witnesses. At W=2⁴², G=4096, τ=1/2 and k=65536, one example has minority count 460,518,838,697 in both windows. At any switching edge the smaller of the two minority counts is at most 460,542,712,930 by the necessary test. These are minority counts, not numbers of hits.

The fast test in [binary_cutoff.py](binary_cutoff.py) uses an **external margin promise**. It cannot establish that promise from a single comparison. It tests a slightly stronger rational sufficient condition for t≤1/16, using λ≤2γ²/B, and compares k/(2M) to the smaller root without computing a square root. With compressed integer input, a pass over the moving variance polynomials, followed by one merged dot product if conclusive, takes Õ(r+s) arithmetic operations. A None result means the test is inconclusive. The unconditional [certificate search](CUBIC.md) remains separate.

[BinaryPick](BinaryPick.lean) and [BinaryRetain](BinaryRetain.lean) prove the deletion and count for actual binary strings, including the saving from an unbalanced endpoint. [BinaryDual](BinaryDual.lean) proves the weighted squared bound by Cauchy, the exact cross term of the retained jumps, and the centered parallelogram identity in integer scaling. [BinaryUniform](BinaryUniform.lean) independently verifies a weaker sufficient test for uniformity under a margin using the actual variance and jump bounds. The square-root normalization, optimization of the weight, real-valued theorem and the general two-window witness above require the accompanying written derivation.
