# When random signs overestimate universal performance

[Two source laws](RATE-GAME.md) · [Single transition](SWITCH.md) · [Periodic tests](TestPeriod.lean) · [Constants](TestPrice.lean) · [Moment bound](FIFTH.md) · [Two-site threshold](TWO-TAP.md) · [Low-rate limit](SLOPE.md)

Write D(R)=√2 C(R) for the normalized universal value and S(R)=sup_H S_H(R) for the **independent fair sign benchmark** of [the transition theorem](SWITCH.md#2-testing-pulse-optimality-on-independent-signs). In the latter, the input consists of independent uniform signs, the channel has mutual information at most R bits per site, and one common filter v has (l+1)‖v‖₂²≤2. We use the limiting score with any fixed filter length bound H before taking the supremum. This is an average signed product. It does not require every bit of a random target to be decoded correctly.

**Theorem.** Put t=J⁻¹(R), 0<R≤1, and use the same τ as in the transition theorem. There is an exact dichotomy,

    t < D(R) < S(R)       for t<τ,
    t = D(R) = S(R)       for t≥τ.                                            (1)

Thus throughout the range where the pulse construction can be improved, solving the fair-sign problem alone gives too large an answer. The uniform test still detects the exact boundary of that range. Moreover

    lim_{R↓0} S(R)=√(2/π),               D(R)/S(R) ∼ √(2πα ln(2) R).            (2)

For every R>0 we have S(R)>√(2/π). The fair-sign benchmark can be computed to arbitrary accuracy using only single affine pieces. For example, for any target t≤√(2/π) its infimum required positive rate is zero, while the universal problem needs strictly positive rate for t>0.

## 1. A long moving majority

Use the constant unit filter on m=2k+1 sites, and let each output sign be the majority of the m inputs ending there. Fill the boundary by fixed signs, losing o(1) for fixed m. The score tends to

    E|B₁+…+Bₘ|/√m = √(2k+1) binom(2k,k) / 4ᵏ

for independent fair signs B. Indeed the correlation of the majority with one input is the probability that the other signs tie. The right side tends to √(2/π) by Stirling's formula and decreases strictly by comparing squared consecutive terms. Two consecutive majorities can change only when the 2k shared signs tie, and then change with probability one half. Encode the first sign and all changes. The entropy rate is at most H₂(binom(2k,k)/(2·4ᵏ)), tending to zero. For every R>0 a sufficiently large **fixed** odd m therefore beats √(2/π)>0.797 at that rate. At exactly zero information the signs and output are independent and every fixed-length value is zero.

## 2. A gap for filters with multiple pieces

We first prove that for

    r=max(t,0.796),

the uniform score is at most r for all filters except single affine pieces of length at least three. For lengths one and two this follows from [the two-site threshold](TWO-TAP.md) and monotonicity below it. For l≥2 the norm is at most √(2/3)<0.817, so the claim follows for t≥0.817 by regrouping the product by output position and using Cauchy–Schwarz. Consider t<0.817.

Normalize the filter temporarily to unit norm and let a be its largest coefficient magnitude. In a random interior output position let B denote the independent input bits paired with this sign X. The score is bounded above by E|Σ vⱼBⱼ| up to vanishing boundary terms.

* If a≤0.6, the [sixth moment estimate](FIFTH.md#2-large-mean-absolute-value-forces-an-endpoint) gives at most 223/250, since Σ vⱼ⁶ ≤ (2/5) Σ vⱼ⁴. No affine restriction is needed for this use of the polynomial.
* For 0.6≤a≤0.94, average first over the corresponding sign. The result is E max(a,|Z|) for the remaining sum Z. Since max(a,u)≤a+u²/(4a), the bound is a+(1−a²)/(4a)≤0.972 by convexity and evaluation at the two endpoints.
* For a≥0.94, let cⱼ=E[X Bⱼ]. Then Σ cⱼ²≤1 by orthogonality. Each |cⱼ|≤t+o(1). For fixed lag j take n−O(H) pairs (Bᵢ,Xᵢ₊ⱼ) of distinct inputs with distinct output signs. By independence, Σᵢ I(Bᵢ;Xᵢ₊ⱼ) ≤ Σᵢ I(Bᵢ;X) ≤ I(B;X) ≤ nR, where X in the last three terms is the entire output. The second inequality is conditional entropy subadditivity. Averaging the pair law lowers information by convexity in the channel. A fair sign estimated by a sign at correlation c needs at least J(|c|) bits, by conditioning on the error bit after an optional flip. Consequently the score is at most

      0.94·0.817 + √((1−0.94²)(1−0.817²)) + o(1) < 0.972 + o(1).

  This uses Cauchy–Schwarz on the remaining coordinates. The scalar product of unit vectors with first components a≥0.94 and |c|≤0.817 is largest at the closest endpoints, as seen by writing the components as cosines.

Returning to the original norm gives the claim since 0.972√(2/3)<0.796. As S(R)>0.797 and pulses can attain t, only single affine pieces are needed for S(R), and the pulse suffices if t≥τ. Here and below the endpoint R=1 follows also by maximizing the mean absolute signed product.

## 3. Two periodic directions penalize the remaining filters

Use two directions normalized to ℓ₁ norm one on n sites, with n divisible by six. The law μ puts weight 3/4 on the alternating signs and 1/4 on repeats of (1,0,−1). For a fixed filter an upper bound on its μ-score, **at any information cost**, is the corresponding weighted mean absolute response to the periodic inputs, each divided by its own mean absolute value. This follows by collecting coefficients of each output sign. End effects cost o(1) at fixed H.

On one unit affine piece of length m≥3 write vᵢ=c+s(2i+1−m), so mc²+m(m²−1)s²/3=1. The two periodic tests together give at most **0.783**. Here is the calculation. For the alternating test the magnitude equals |c| at odd m and m|s| at even m. For the other test, the three intercept and slope sums are

| m | Intercept sums | Slope sums |
|---|---|---|
| 3k | (0,0,0) | (−4k,2k,2k) |
| 3k+1 | (1,0,−1) | (−k,2k,−k) |
| 3k+2 | (1,−1,0) | (−k−1,−k−1,2k+2) |

Thus the second test contributes half the sum of the three absolute products before weighting. For m=3,…,7 choose signs for all four absolute values and use the dual quadratic norm. The largest bound over these lengths is 3.5/√20 at length four. For m≥8 the second test is bounded by |c|+(4m/3)|s|, so the combined bound is at most |c|+(13m/12)|s|. Its square is at most

    1/m + 3(13/12)² m/(m²−1) ≤ 1/8 + 3(13/12)²·8/63 < 0.783².

At lengths one and two the bound √2 holds by the triangle inequality on the mean absolute response. Hence for any number l of pieces the μ-score is bounded by √(2l)‖v‖₂≤2, by summing the per-piece estimates. Translation along the input leaves each periodic mean unchanged.

## 4. Strict separation and a rate consequence

Take even game blocks divisible by six. Include all normalized sign directions and both periodic directions in each net. Let P be uniform over the normalized sign inputs, and Q=(1−δ)P+δμ. Write S=S(R). By the previous sections each fixed H gives, after taking the limit,

    D_H(R) ≤ max{(1−δ)r+2δ, (1−δ)S+0.783δ}.

If t<τ the [transition theorem](SWITCH.md) implies S≥D>t. Section 1 therefore gives S>r. Set δ=(S−r)/(2−0.783+S−r). Taking the supremum over H yields

    D(R) ≤ S − (S−r)(S−0.783)/(2−0.783+S−r) < S.

For t≥τ, [the uniform-source criterion](SWITCH.md#2-testing-pulse-optimality-on-independent-signs) already gives equality, proving (1).

For any fixed 0<t<τ, let E be the optimal universal exponent for target t in these normalized units. Then 0<E<J(t) by the spectral lower bound and the transition theorem. Continuity of D implies D(E)≥t by approaching the infimum over feasible exponents. Hence S(E)>t, so by continuity at positive rates the fair-sign benchmark reaches t at a strictly smaller rate. Rate scaling by mixing with independent signs gives continuity as in the transition proof.

## 5. The small-rate limit and effective approximation

For bounded lengths H the uniform score is at most √H J⁻¹(R) by the per-coordinate information bound in §2. For a unit affine piece of length m, the largest coefficient is at most 2/√m by the affine endpoint estimate. Uniformly over these pieces,

    E|Σ vⱼBⱼ| ≤ √(2/π) + 4m^(−1/6).

For a direct bound replace the signs successively by independent standard normals. Smooth absolute value by √(x²+η²), which changes it by at most η and has third derivative bounded by 3/η². Taylor expansion to order two cancels the matched moments. Since the third absolute normal moment is below two, the total Taylor error is at most (1+2)Σ|vⱼ|³/(2η²)≤3/(√m η²). Take η=m^(−1/6). Only one additive η is needed for the upper bound.

This gives an explicit tail estimate. Combine it with §1 and the bounded-length test to obtain the first limit of (2), then use [the quadratic limit](SLOPE.md) to obtain the second. To approximate S(R) at positive computable R, choose a length cutoff by this estimate, keep √(2/π) as an additional lower candidate, and approximate the finitely many remaining lengths by [the finite channel method](SWITCH.md#2-testing-pulse-optimality-on-independent-signs).

[TestPeriod](TestPeriod.lean) proves the period-three identities. [TestPrice](TestPrice.lean) checks the short dual cuts and the numerical inequalities, and [TestGap](TestGap.lean) proves an integer form of the mixing comparison after clearing denominators and the consecutive-term inequality. The information, trigonometric and limiting arguments are written proofs.
