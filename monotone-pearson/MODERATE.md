# When the target ratio vanishes with the length

[Setup](UNIVERSAL.md) · [The quadratic constant](SLOPE.md) · [Adaptive projection estimate](RateAdaptive.lean)

The small-rate limit first takes the number of decisions to infinity at **fixed** rate. Here is a simultaneous limit. All logarithms in this note are natural.

**Theorem.** Let ρ=ρₙ tend to zero with nρ/log n→∞. Fix −1<θ<1. For one binary text supporting all n-bit decision words at ratio at least ρ, with piece budget k→∞, the optimal logarithmic storage satisfies

    liminf (ln r)/(nρ) ≥ 1/α,                   α as in (1) of SLOPE.md.

One can simultaneously achieve limsup (ln W)/(nρ)≤1/α and the same bound for runs r, using integer templates and two common numerical scores. For example, ρ=n^(−1/2) gives a sharp leading term √n/α in the logarithm. This is a growing-text result, not a latency estimate. The proof also permits varying θ when (1−θ²)nρ/log n→∞. No assumption of balanced input windows is needed for necessity.

## 1. Every universal text pays the leading cost

Write z for the signed text extended to the right by its final sign. Suppose along a subsequence ln r≤a nρ with a<1/α. Choose a<a′<1/α. For small fixed ε>0 take the finite symmetric random block F on b sites from [the hard-block lemma](SLOPE.md#2-a-finite-distribution-of-hard-input-blocks). It has sum zero and E‖F‖₁≥(1−ε)b. For every deterministic signed string and every filter y of squared norm E on j affine pieces, the corresponding block product has variance at most b(α+ε)(j+1)E and absolute value at most K√((j+1)E). Constants can depend on ε and the finite distribution.

Reserve the first test position 0. Fill the remaining n−1 positions with independent copies of F, zero on any remainder, and divide by n to get f. With probability tending to one ‖f‖₁≥1−ε−o(1). The sum of absolute partial sums is bounded by a fixed constant. Therefore

    wᵢ = Σ_d f_d zᵢ₊d

has uniformly bounded interval sums by differencing this primitive, independently of the text and its length.

**Short groups.** Fix T. With probability tending to one, for every contiguous interval of at most Tn text sites and every partition into j≤T affine pieces, the squared norm of the projection of w to that piece space is at most

    2a′(α+ε)(j+1)ρ.                                                          (1)

Indeed fix a Euclidean unit test in that space. Its product with nw is a sum of independent centered terms of variance sum ≤n(α+ε)(j+1) and magnitude ≤K√(j+1) each. Bernstein's inequality at threshold n√(2a″(α+ε)(j+1)ρ), with a<a″<a′, gives probability ≤2 exp(−(a″−o(1))nρ). Use a fixed unit net of mesh η in dimension at most 2T. For any nonzero projected vector v a net point within η of v/‖v‖ has inner product at least (1−η)‖v‖. Take (1−η)²a′>a″. The number of partitions by lengths is polynomial in n. For fixed lengths only the signed substring matters. It has at most 1+O_T(nr) possibilities by counting run-boundary crossings. The union bound works precisely because log n=o(nρ).

On any actual partition into at most k pieces, group consecutive pieces of length ≤n into chunks of at most T, breaking at longer pieces. The sum of j+1 over the chunks is ≤k(1+1/T)+1. Each long piece has squared projection O(1/n) by the interval sum and affine endpoint inequalities. Thus for the full projection P on that partition,

    ‖Pw‖/√k ≤ √(2a′(α+ε)ρ(1+1/T+1/k)) + O(1/√n).                             (2)

The finite cut argument is in [shortChunks](ScaleChunks.lean) and [rateReduction](RateChunks.lean). It uses only tests on at most T pieces.

**The offset.** We need a smaller estimate in one fixed direction. Let e be the centered, unit binary window at the reserved position 0, chosen before f. At each text site i let Hᵢ be the maximum squared projection of w on a **single affine interval containing i**, also allowing intervals longer than n. For every i,

    E Hᵢ = O(log n/n).                                                         (3)

There are ≤n² candidate short intervals containing i. Each needs at most two orthonormal tests. For a fixed test, Hoeffding's bound using the uniform block bound gives a tail ≤2 exp(−c₀ n u²) for magnitude above u with c₀>0 independent of the interval. Integrate the union bound capped at one. Long intervals contribute O(1/n) deterministically. This argument has no factor depending on W.

For **every partition at once**,

    |⟨e,Pw⟩|² ≤ k Σᵢ eᵢ² Hᵢ.

Indeed apply Cauchy–Schwarz first across pieces and then within each piece. [RateAdaptive.adaptive](RateAdaptive.lean) verifies the finite inequality and fixedAverage interchanges the two sums for any finite sample space with equal weights. By (3) the expectation of the weighted sum is O(log n/n), since e is fixed and unit. Markov's inequality gives |⟨e,Pw⟩|=o(√((1−θ²)kρ)) with probability tending to one, uniformly even if the cuts depend on f. Choose a realization satisfying this, (2) and the mass bound.

Let M_d be the centered binary energy of window d and M its minimum. Pick the sign σ for which θΣ σ f_d √M_d≥0. Request the sign of σ f on its support and the side at 0 that forces |r₀|≥|θ| for the correlation r₀. The remaining decisions are arbitrary. Let y be the centered unit template realizing these decisions and P the projection on its piece space. Then

    ⟨y,P(σw)⟩ = 2Σ σ f_d √M_d r_d ≥ 2γ√M ‖f‖₁
              ≥ √(2(1−θ²)kρ)(1−ε−o(1)).

On the other hand |⟨e,y⟩|=|r₀|≥|θ|, so orthogonal decomposition gives an upper bound √(1−θ²)‖Pw‖+|⟨e,Pw⟩|. Divide by √(2(1−θ²)kρ), let n grow, then take T large and ε small. Equation (2) would imply 1≤√(a′α), a contradiction.

## 2. Achieving the leading cost without a fixed-rate limit

Take A>1/α. Choose a finite mixture and d<α with Ad>1 as in [the mixture proof](SLOPE.md#1-a-mixture-gives-a-coding-scheme). Pad n up to a common multiple m=n+O(1) of the sign lengths. The filter bound H and the mixture are **fixed**. For any test direction f of ℓ₁ norm one on m sites, apply the same construction with both input laws concentrated on that direction, scaling the input by m in the quadratic identity. Set κ=2Aρ. It gives a row and phase and a law P of independent tilted free signs relative to uniform free signs Q, such that

    KL(P||Q) ≤ mAρ,              E_P score ≥ √(κ/(1/d+O(κ))) ≥ (1+δ)√(2ρ)

for some δ>0 uniformly in f for large n. For the first inequality use [the divergence bound](FILTER-BANKS.md#3-paying-for-information) in nats. Each bias v costs at most v²/(2(1−v²)). For E>0 the choice β²=M²+E/κ gives Σ v²/(1−v²)≤mκ. Zero energy costs nothing here. The bound on divergence is essential since mutual information would be zero for a constant input. Sign choices realizing a periodic block are extended with its first H bits. The filter has (l+1)‖y‖₂²=1 as in the coding theorem.

Since scores are bounded by √H, an event of P-probability at least c₁√ρ has score ≥(1+δ/2)√(2ρ). The log-likelihood under P is a sum of independent terms ln(1+vX) for signs X with conditional mean v. Each term is bounded above by ln 2 and has nonnegative mean. Its second moment is at most C v² by continuity of

    [(1+v) ln²(1+v)+(1−v) ln²(1−v)]/(2v²),

with limits at zero and the endpoints. The squared biases sum to at most 2mAρ since the individual divergences dominate v²/2. The one-sided Bernstein inequality therefore makes the P-probability of log-likelihood above m(A+η)ρ at most exp(−c₂ mρ) for fixed η>0. Only the upper bound on centered summands is needed (the exponential quadratic remainder divided by its squared argument is increasing). This probability is o(√ρ) since ln(1/ρ)≤ln n=o(nρ) eventually. Changing measure on the remaining event gives Q-probability at least exp(−m(A+2η)ρ) of the required score.

Draw ceil(exp(m(A+3η)ρ)) uniform strings per row and phase. Failure for a fixed direction is at most exp(−exp(mηρ)). An ℓ₁ net of radius c₃√ρ has size exp(O(n log n)), with c₃ sufficiently small to retain a strict relative score advantage. A union bound gives one dictionary covering all directions, including tests padded by zeros beyond the first n positions. This argument uses no growing-dimensional type estimates.

Apply [the common-text construction](RATE-GAME.md#2-turning-a-dictionary-into-a-common-text) with rational cube radius still strictly above √(2ρ) by a fixed factor. Finite rational filter approximation needs no extra text copies since filters are selected by the template. With n² repetitions the relative piece overhead tends to zero. For varying θ the plateau length can be n² times the active length, since 1−θ²≫1/n and the relative loss after calibration is then o(1). In detail, with A=n² and cube radius c the product Ac is exact, the energy is exactly 2A, and k=2A+O(nH). Before rational approximation the ratio is

    (c²/2) · (2A/k) · (1−θ²/β₀²)/(1−θ²),

where the baseline score β₀ satisfies 1−β₀²=O(n⁻²). This is a relative estimate even as c→0. The real score levels are θ±c√(A/(2M))√(1−θ²/β₀²). At each n approximate both coefficients closely enough that **each** level changes by at most 1/n times its distance to θ. This is possible by continuity with unrestricted integer heights. The levels stay common across all words. The logarithmic overhead in W is O(log n), and r≤W+n−1 transfers the upper bound to runs and the lower bound to window length. Let A approach 1/α and η approach zero by a diagonal sequence. This proves the simultaneous limit.

The projection estimates and finite algebra used here have the linked Lean certificates. Distributional existence, concentration, real normalization and the simultaneous limits are written proofs.
