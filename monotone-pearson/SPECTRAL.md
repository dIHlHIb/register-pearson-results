# Two converse certificates for storage

[Operational coding theorem](RATE-GAME.md) · [Quadratic game](SLOPE.md) · [Integer arithmetic](spectral.py)

For every fixed 0<ρ<1/4 a universal sequence as in [the storage problem](STORAGE.md) satisfies

    liminf log₂(r)/N ≥ J(√(3ρ/4)),                                             (1)

where J(v)=1−H₂((1−v)/2). This improves the earlier J(√ρ)/2 bound. For the [small-rate coefficient](SLOPE.md) we also have α≤247/100. The [exact result near saturation](SWITCH.md) still applies.

The [shared-endpoint refinement](PHASE-BOUND.md) improves these to J(√(2ρ/1.999)) and α≤1.999. The simpler certificates here use only polynomial positivity for the short filters.

## 1. Frequency estimates with integer data

For a positive weight sum W and nonnegative coefficients w₁,…,w_d summing to W, put

    A(ω) = 1 − Σⱼ wⱼ cos(jω)/W.

Use two choices of q.

| q | Weights from lag one upward | C | Last short length |
|---|---|---:|---:|
| A² | 3426, 2124, 617, 811, 488, 290, 463, 287, 145, 268, 217, 106, 149, 156, 110, 91, 52, 41, 78, 64, 17 | 8/3 | 42 |
| A | 5379, 2822, 89, 751, 240, 0, 336, 99, 0, 176, 107 | 247/100 | 45 |

For every real piecewise affine y with l pieces and Y(ω)=Σ yⱼ exp(ijω),

    q(ω) |Y(ω)|² ≤ C l ‖y‖₂².                                                  (2)

For a single piece of length m the constant and centered linear vectors are orthogonal. After the same phase rotation, one transform is real and the other purely imaginary. It therefore suffices to check v=(1,…,1) or vⱼ=2j+1−m for j=0,…,m−1, omitting the zero vector. For several pieces Cauchy–Schwarz gives (2) by summing the individual squared bounds and multiplying by l.

Put X=cos ω, s=|sin(ω/2)|. For both rows the integer checks verify q≤9(1−X)=18s² on [−1,1]. For all short lengths they also verify

    q (‖v‖₂² + 2 Σ_{j≥1} Tⱼ(X) Σᵢ vᵢ vᵢ₊ⱼ) ≤ C ‖v‖₂²,

using the Chebyshev recurrence T₀=1, T₁=X, Tⱼ₊₁=2X Tⱼ−Tⱼ₋₁ and zero extension. For longer pieces with ms≤5/2, the trivial bound |Y|²/‖y‖₂²≤m gives q |Y|²/‖y‖₂²≤18·25/(4m). Otherwise the geometric sum has magnitude ≤1/s. Differentiating the centered sum sin(mω/2)/sin(ω/2) shows that the unnormalized linear transform has magnitude at most (m+1/s)/s. Since the squared linear norm is m(m²−1)/3, both normalized products with q are at most

    18 · 3 · 49m / (25(m²−1)).

Both tail estimates decrease in m and are at most C at the first long length for each row.

**How the interval certificates work.** After clearing denominators take the polynomial p of the difference, in ascending powers. For degree n write H(x,y)=xⁿ p(y/x). Nonnegativity of H(a+b,a−b) for a,b≥0 suffices. When the homogeneous coefficients are nonnegative this is immediate. Otherwise replace (a,b) by (2u+v,v) and (u,u+2v) and prove both child inequalities. These cover the two halves after positive scaling. Six levels suffice.

[The Lean checker](ConeCheck.lean) proves this implication at every rational argument by homogeneous evaluation, and continuity gives the real interval. [ConeData](ConeData.lean) specifies the polynomials and checks the tail constants. [ConeRun](ConeRun.lean) **runs** the checker on 84 and 90 polynomials with Lean evaluation. The individual 174 Boolean outcomes are executable checks, not 174 kernel normalizations. [A separate Python implementation](spectral.py) uses binomial substitutions, reversing the variable order on one child, with arbitrary precision integers. The Fourier interpretation and the following probability arguments are written proofs.

## 2. A direction with a small support function

Use the first row. For n large let ξᵢ be independent uniform signs on sites d,…,n−1−d, zero elsewhere. Convolve with the symmetric filter with central value 1 and values −wⱼ/(2W) at ±j to obtain f on n sites. Away from the ends E|fᵢ|=1 since the absolute sum of the off-center coefficients is one and ξᵢ is independent of its neighbors. The variables |fᵢ| are bounded by two with a fixed dependence range. Thus ‖f‖₁/n tends to one in probability.

For fixed H and any dictionary word z of length n+H and admissible y with (l+1)‖y‖₂²≤1, write

    ⟨f,T(y,z)⟩ = Σ ξᵢ aᵢ.

The coefficients are a restriction of the product filter on zero-extended z with multiplier A times the transform of reversed y, up to translation. Parseval and (2) give Σ aᵢ²≤C(n+H). Pad with zero coefficients to n. For any λ≥0 the logarithmic moment generating function is at most

    n log cosh(λ √(C(1+H/n))).

Indeed x↦log cosh(λ√x) is concave on x≥0 since tanh(t)/t decreases for t>0. Optimizing the exponential bound gives probability at most 2^(−n J(v)) of a product at least nv√(C(1+H/n)), 0<v<1. A union bound over a dictionary at rate R<J(v) and a fixed finite ℓ₁-net of filters leaves a test of mass n(1−o(1)) failing every such high product. Refine the filter net to conclude C_H(R)≤v√C. Taking the supremum over H gives C(R)≤√C J⁻¹(R) for 0<R<1. Apply this along a subsequence attaining the liminf rate, using C(0)=0 for the endpoint, to obtain (1).

## 3. Random pairs for the smaller slope bound

Use the second row. For any finite list of motifs take a cycle longer than twice the largest coefficient support plus 2d, with length a multiple of all 2j, 1≤j≤d. Draw j with probabilities wⱼ/W. In each block of 2j sites pair the first half with the second at distance j, placing independent opposite fair signs on each pair. Rotate by a uniform offset. The input has mean absolute value exactly one. For fixed j, distinct sites have covariance −1/2 at lags ±j and zero at the other nonzero lags modulo the cycle. Hence for a motif with coefficients v=x * reverse(y), the expected mean of (Lᵣ f)² is

    Σᵢ vᵢ² − Σⱼ (wⱼ/W) Σᵢ vᵢ vᵢ₊ⱼ
      = (1/(2π)) ∫ q(ω) |Y(ω)|² |X(ω)|² dω,

where X is the transform of the t signs and the integral is over one full period. By (2) and Parseval this is at most C t l ‖y‖₂²≤C t D. Thus every finite probability mixture has a deterministic periodic test at price ≤C. Taking the supremum proves the claim.
