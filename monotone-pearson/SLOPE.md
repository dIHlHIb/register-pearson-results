# The small-rate coefficient is a quadratic game

[Operational coding theorem](RATE-GAME.md) · [Filter certificates](FILTER-BANKS.md) · [Numerical converse bounds](SPECTRAL.md)

Let R denote bits per decision and C(R) the best asymptotic contrast. Use the motifs of [the filter construction](FILTER-BANKS.md#1-a-certificate), now with arbitrary finite sign strings x and nonzero **real** piecewise affine y. The row cost is D=(l+1)‖y‖₂², t is the sign length, and L is the cyclic forward operator with coefficients x * reverse(y). Let av denote the mean over a period. Define

    α = sup_π inf_f  Σᵣ πᵣ av[(Lᵣ f)²] / (tᵣ Dᵣ).                           (1)

The supremum is over **finite** probability mixtures of rows. The infimum uses all real periodic sequences, of any positive period, with av|f|=1. Neither input distributions nor entropy constraints occur in (1).

**Theorem.** The following limit exists and equals (1).

    lim_{R↓0} C(R)² / (2 ln(2) R) = α,                1.333725 < α ≤ 1.999.     (2)

Consequently the infimum exponent for fixed ratio ρ is asymptotic to ρ/(α ln(2)) as ρ↓0. This follows by bracketing the target contrast √(2ρ) between values at rates a fixed relative amount below and above that expression, then decreasing the relative slack. No global strict monotonicity is needed.

[The block dual](BLOCK-DUAL.md) proves that α is computable from both sides. [An adaptive partition of sinusoids](OSCILLATION.md) proves the lower bound in (2), in particular 1/(2α)<3/8 for the limiting ratio to the pulse exponent. [A simultaneous limit](MODERATE.md) covers ρ varying with the number of decisions.

Taking πᵣ=λᵣ tᵣ Dᵣ/P₀ in the [36-row identity](FILTER-BANKS.md) gives α≥1/P₀>1.072 by av(f²)≥1. For a uniform finiteness bound use the following stationary test. Pair adjacent sites, with independent opposite fair signs per pair on a large even cycle, and randomize the origin. For any **fixed finite** list take the cycle longer than all supports plus two. The expected price of a row is

    Σᵢ (vᵢ−vᵢ₋₁)² / (2tD),           v=x * reverse(y), extended by zeros.

By the ℓ₂–ℓ₁ convolution inequality this is ≤TV(y)²/(2D), where TV includes jumps to zero outside the support. An affine piece of length m and norm a has TV≤8a/√m by the endpoint bound. Hence TV(y)≤8√D and α≤32. [A Fourier estimate](SPECTRAL.md) improves 32 to 2.47. [Accounting for the shared endpoints](PHASE-BOUND.md) gives the upper bound in (2).

## 1. A mixture gives a coding scheme

Fix any 0<d<α. Pick a finite mixture with infimum greater than d. Add a small positive weight on the one-site sign and one-site filter, preserving this strict inequality. On every period B let

    K = Σᵣ πᵣ Lᵣ* Lᵣ / (tᵣ Dᵣ).

There are constants 0<a≤A independent of B with aI≤K≤AI. The lower estimate follows from the added row, the upper from the sum of absolute coefficients. Its inverse has uniformly bounded ℓ∞ norm. Indeed I−K/A has Euclidean operator norm ≤1−a/A and a fixed cyclic bandwidth w. Row sums of absolute values of its j-th power are at most √(2jw+1)(1−a/A)^j by Cauchy–Schwarz. Sum the geometric inverse series.

Use the [coding game](RATE-GAME.md) with B a multiple of every t, and write f=B u for each input direction u. Thus av|f|=1. **For that same input**, set b=sgn f and g=K⁻¹ b. Then

    av(f Kg) = 1,      d (av|g|)² ≤ av(g Kg) = av(g b) ≤ av|g|,

so av(g Kg)≤1/d. For every row and residue p modulo t set

    G = E_Q Σ_{i≡p} (L f)ᵢ (L g)ᵢ / (B√D),      E = E_P Σ_{i≡p} (L g)ᵢ² / B.

With weights wᵣₚ=πᵣ/tᵣ summing to one this gives Σ w G/√D=1 and Σ w E/D≤1/d. Each row has a finite B-independent bound M>0 on |(L g)ᵢ| by the inverse estimate. The conditional free signs of [the filter proof](FILTER-BANKS.md#3-paying-for-information) with biases ±(L g)ᵢ/√(E/κ+M²), κ=2 ln(2) R, have information cost at most BR. Periodic extension realizes all B positions. The payoff is |G|/√(E/κ+M²). If its maximum over rows and phases is s, then

    1 ≤ s Σ w √((E/κ+M²)/D) ≤ s √(1/(κd)+Σ w M²/D).

This is uniform in the two laws and in B. Let B tend to infinity and use (1) of the game proof. Now take R down to zero and d up to α. This proves the lower limit.

## 2. A finite distribution of hard input blocks

The converse must be uniform in filter length. An expansion for fixed H alone would not justify taking the supremum over H in (1) of the game proof. We prove the following stronger statement.

For every small ε>0 there are B and a symmetric, finite-valued random vector F on sites 0,…,B with sum zero, such that

    E‖F‖₁ ≥ (1−ε)(B+1),
    E⟨F,T(y,z)⟩² ≤ (α+ε)(B+1) D(y)                                      (3)

for **every** sign string z and piecewise affine filter y, irrespective of their lengths. Moreover |⟨F,T(y,z)⟩|≤K₀√D(y) for a constant depending only on this distribution.

**Finite separation.** For any finite list of rows and any A>α there is a distribution of finite support on periodic f with av|f|=1 such that every listed expected price is ≤A. Otherwise the convex hull of the vectors of prices misses the open orthant with each coordinate <A. Separation gives nonnegative weights, normalized to sum one, whose weighted price is at least A for every f, contradicting (1). Randomize the sign and cyclic shift of each sequence, preserving finite support and making the law stationary. All norms of random scalars below are in L². The list will be specified before taking the distribution.

**Remove the mean at a fixed scale.** Include the one-site row and the row x=(1), y a string of h ones. Thus ‖fᵢ‖₂≤√(2A), E|fᵢ|=1, and the running h-site average U f has norm ≤√(2A/h) at each site. Define

    g = (I−U*U) f,              gᵢ=pᵢ−pᵢ₊₁.

The second representation exists because the finite Laurent polynomial of I−U*U vanishes at one. The sum of absolute coefficients of the polynomial giving p from f is ≤h, by writing each difference from a shift as a telescoping sum. In particular ‖pᵢ‖₂≤h√(2A). Also E|gᵢ|≥1−√(2A/h), and every listed test holds for g. Indeed I−U*U is a Euclidean contraction on each cycle and commutes with every L. Truncate p to sites 1,…,B and take its difference F. This has sum zero and agrees with g on 1,…,B−1, so E‖F‖₁≥(B−1)(1−√(2A/h)).

**Short filters.** Fix a length bound L. Include all rows with arbitrary B signs x and a 1/B-net in ℓ₁ for the filters of D=1 of every length ≤L **within each partition**. Include also y=(1) for every such x. For a net filter y the random variable

    Σ_{i=0}^{B−1} zᵢ Σⱼ yⱼ gᵢ₋ⱼ

has norm ≤√(BA) by using x equal to this prefix of z. It is Lᵣ g evaluated at index 1−length(y). It differs from ⟨F,T(y,z)⟩ by O_{L,h,A}(1) in norm. For each j the shifted intervals differ at ≤2L+2 sites, and the endpoints of F have bounded norm. Approximation in the net costs at most (1/B)Σᵢ ‖Fᵢ‖₂=O_{h,A}(1). Scaling gives the uniform bound

    ‖⟨F,T(y,z)⟩‖₂ ≤ (√(BA)+O_{L,h,A}(1)) √D(y).                              (4)

**Long pieces.** For any deterministic B signs e the single-site filters give ‖Σ_{i=1}^B eᵢ pᵢ‖₂≤h√(2BA) by stationarity and the coefficient bound on p. With u=T(y,z), the product equals Σ_{i=1}^B pᵢ(uᵢ−uᵢ₋₁). Each difference of u is a sum of shifted signs with coefficients the differences of the zero-extended filter. For a single affine piece of length m and norm a this gives

    ‖⟨F,u⟩‖₂ ≤ 8h√(2BA) a/√m.                                               (5)

The estimate follows from monotonicity and the endpoint bound. For m≥2 the squared norm of endpoint evaluation on the affine subspace is 1/m+3(m−1)/(m(m+1))≤4/m by the orthogonal basis of constant and centered linear vectors. For m=1 the bound is immediate. The same identity gives the deterministic bound in (3) with K₀=8 max Σ|pᵢ| over the finite support, using TV(y)≤8√D.

**Combine.** Call lengths ≥m₀ long. Form consecutive chunks of at most T short pieces between long pieces, so L=T m₀ suffices in (4). If y has l pieces the sum of j+1 for the short chunks with j pieces is ≤l+1+l/T. Apply the triangle inequality then Cauchy–Schwarz to (4) across short chunks, and to (5) across long pieces. After division by √(BD), the bound is

    (√A + O_{L,h,A}(1/√B)) √(1+1/T) + 8h√(2A/m₀).

Choose A sufficiently close to α, then h sufficiently large, then T and m₀ sufficiently large, then B sufficiently large. All choices precede finite separation. This proves (3).

## 3. A dictionary cannot cover these tests cheaply

Fix R>0 and H. Concatenate m=floor(n/(B+1)) independent copies of F and append zeros. For a fixed word and D≤1 filter the product is a sum of independent centered random variables bounded by K₀ with sum of variances ≤n(α+ε). The text blocks may overlap, since the text is fixed. For t=n(R+η)ln(2), Bernstein's inequality gives an upper tail of at most exp(−t) above

    √(2n(α+ε)t) + 2K₀ t/3.

A union bound covers all dictionary words at rate ≤R+o(1) and a fixed finite filter net for H. With probability tending to one the test mass is at least n(1−ε−o(1)) by the law of large numbers. Normalize it, let n grow, refine the net, and take η down to zero. This proves

    (1−ε) C_H(R) ≤ √(2(α+ε)R ln(2)) + 2K₀ R ln(2)/3.

The right side is independent of H. Take the supremum, then R down to zero, then ε down to zero. Together with §1 this proves (2).

The limiting theorem is a written proof. Its finite ingredients use the cyclic adjoints, weighted selection and decomposition techniques of the linked Lean developments. The analytic inverse, convex separation and probabilistic estimates are not machine-checked.
