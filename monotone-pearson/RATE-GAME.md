# A coding formula for universal sliding correlations

[Problem and threshold](UNIVERSAL.md) · [Earlier bounds](STORAGE.md) · [Explicit improvements](FILTER-BANKS.md) · [Small-rate limit](SLOPE.md)

## 1. The two equivalent optimizations

Fix −1<θ<1. A binary text of length W+N−1 must realize all sign words of length N by varying a template on W sites, affine on at most k intervals. Each normalized correlation must be on the requested side of θ at distance at least γ=1/G. The text, k and γ are common. Put M equal to the minimum centered binary window energy. Use

    ρ = 2γ²M/((1−θ²)k),              c = √(2ρ).

Let C(R) be the supremum of limsup c over such sequences with N,k,G→∞ and limsup log₂(r)/N≤R, where r counts constant text runs. Subsequences are allowed. Changing to log₂(W)/N, requiring integer templates, requiring the same two numerical scores for all words, and requiring a construction at every sufficiently large N give **the same answer**, even together.

For H≥1, allow one real filter y of length h≤H, affine on l consecutive nonempty pieces, with

    D(y) = (l+1)‖y‖₂² ≤ 1.

The partition is part of the choice. For a sign string X define T(y,X)ᵢ=Σⱼ yⱼ Xᵢ₊ⱼ, on the requested number of sites. Let a dictionary consist of sign strings of length n+H. Its width is

    min over ‖f‖₁=1   max over y and dictionary X   ⟨f,T(y,X)⟩.

Equivalently this is the largest c such that the hull of the outputs contains [−c,c]ⁿ, by separation. Define C_H(R) using the same supremum of limsups for widths with n→∞ and limsup log₂(dictionary size)/n≤R.

Here is a finite-dimensional game. Fix B>H. Choose any finite δ-net U of the unit ℓ₁ sphere in B dimensions, in ℓ₁ distance. Write

    V(H,B,δ,R) = min over P,Q   max over y and K   Σᵤ Q(u) E[⟨u,T(y,X)⟩ | u].

P and Q are independent choices of probability vectors on U. K is a channel from U to sign strings X of length B+H. The mutual information with input law **P** must satisfy I_P(U;X)≤BR bits. The output uses the same y across all u. The payoff uses **Q**. In particular a direction can have positive payoff weight and zero limiting frequency. The notation suppresses the choice of net.

**Theorem.** For every R>0,

    C(R) = sup_H C_H(R),        C_H(R) = lim_{B→∞} V(H,B,1/B,R).           (1)

In fact, with L=√H and V=V(H,B,δ,R),

    V − 2L(δ+H/B) ≤ C_H(R) ≤ (1+H/B)V.                                    (2)

Section 3 gives C(R)≤C_H(R)+ε for an explicit choice of H. These are finite approximations with potentially very large dimensions. No polynomial complexity claim is implied. The limit is continuous at positive rates, since reducing a rate by a factor λ∈[0,1] retains at least λ times the value. Mix the channel with input-independent uniform signs, using the original channel with probability λ. Revealing the independent switch only increases information. This also proves continuity of the inner optimum as a function of P,Q at R>0 by using strict slack for the lower limit and compactness for the upper limit. All maxima and minima exist.

By the [threshold](UNIVERSAL.md) and [storage bounds](STORAGE.md), C(0)=0, C(R)=1/√2 for R≥1, and by the [single-transition theorem](SWITCH.md), C(R)=J⁻¹(R)/√2 precisely on J(τ)≤R≤1 among positive rates up to one, with 0.827<τ<0.842, where J(a)=1−H₂((1−a)/2). The rate for a fixed positive target c lies between the generalized inverses using C≥c and C>c. Formula (1) by itself does not exclude a plateau.

## 2. Turning a dictionary into a common text

For fixed H take any positive rational c strictly below the width. A finite rational net of admissible filters still gives the cube of radius c, by uniform approximation within each partition (shrink first). For each target b express cb using ≤n+1 outputs T(yⱼ,Xⱼ) and positive rational weights λⱼ summing to one. Indeed, one can remove affine dependencies and solve the remaining rational system.

Set A=n². For each selected atom use mⱼ=ceil(Aλⱼ/(lⱼ+1)) copies of the filter scaled by Aλⱼ/mⱼ. One copy uses the binary version of Xⱼ followed by its complement, with opposite filters at the two starts. The two contributions to the ordinary binary product give one signed product. The template sum vanishes. Unused positions are zero. Reserve A pairs per dictionary string **before** the target is known. Copies can use different filters. For sufficiently large n their total multiplicity at one string is ≤A/2+n+1≤A. Reserve four further pairs on constant strings.

The product is Acb, the energy is at most Σⱼ 2A²λⱼ²/(mⱼ(lⱼ+1))≤2A, and the number of pieces including gaps is at most 1+2Σⱼ mⱼ(lⱼ+1)≤2A+O(nH). Fill the missing energy with four pairs using (a,−a) as filter on a constant string. Each contributes 4a² and zero response. A nonnegative rational is a sum of four rational squares by clearing a square denominator and using the four-square theorem. This adds only a constant to the piece count.

Repeat cyclically for n−1 more bits. Every window is balanced. For θ=0 the attained margin is Ac/√(2AM), hence the ratio converges to c²/2. For general θ use the two equal-length constant plateaus of [the threshold construction, §2](UNIVERSAL.md#2-one-exact-text-for-all-words), making their length n times the active length. The added baseline unit vector has score tending to one. The active coefficient tends to √(1−θ²). All programs have common energy and the same two prescribed levels, so rational approximation with vanishing relative loss of margin and then clearing denominators work simultaneously. Polynomial overhead suffices, G→∞ and k→∞. The resulting log-length rate is no higher than the dictionary rate. Let the slack decrease along a diagonal sequence.

[BankTheorem.commonText](BankTheorem.lean) proves the finite, integer paired construction including the order of the quantifiers, the balanced windows and the piece count. The hull argument and calibration are written above.

## 3. Turning any universal text into a bounded dictionary

Fix R>0 and 0<ε<c≤1/√2. Suppose the contrast is at least c along a sequence at rate ≤R in runs. Select a>0 with J(a)<R and an integer C₀>√2/a. Take integers J₀,T≥2 and square lengths h₁,…,h_{J₀} with hⱼ₊₁≥J₀⁴ hⱼ. Write h* for their maximum, H=T h*. Choose them so that

    C₀/√h₁ + √768 C₀/J₀ + 1/T < ε.                                         (3)

For n=N−h* take all length n+H substrings of the signed text z=2x−1 extended to the right by its final sign. There are at most 1+(n+H−1)(r−1) distinct strings by counting crossings of a run boundary. Include a second catalogue whose hull contains [−a,a]^(n+H), of log-size at most (J(a)+o(1))(n+H) by [the sign cube argument](STORAGE.md#4-a-text-attaining-the-upper-rate). The union has rate at most R.

If width is less than c−ε, take a separating f of ℓ₁ norm one. Write wᵢ=Σ_d f_d z_{i+d}. For any m≤H the constant filter of height 1/√(2m) and the second catalogue imply

    ‖1_[0,m) * f‖₁ ≤ C₀√m,

using zero extension of f and ordinary convolution. In particular any length m sum of w has absolute value at most C₀√m. Let A_h denote convolution with the uniform probability on 0,…,h−1. Set

    g = f − (1/J₀) Σⱼ A_{hⱼ} f.

This fits in N sites, has sum zero, ℓ₁ norm between 1−C₀/√h₁ and 2, and the absolute sum of its partial sums is ≤h* by averaging differences of translates. Ask for the sign word of g, choosing either sign at zeros. It is nonconstant. On the actual template partition, [the uniform projection estimate (3)](STORAGE.md#2-what-a-contrast-forces-uniformly-in-n) gives projection norm at least

    √k (c(1−C₀/√h₁) − o(1))

for the signal wᵢ−(1/J₀)Σⱼ (wᵢ+…+w_{i+hⱼ−1})/hⱼ. All auxiliary constants are fixed before N grows.

Here is the opposing upper estimate. On a piece of length m retain w with coefficient equal to the fraction of scales h>m. For these scales the subtracted average has norm ≤C₀√(m/h). For h≤m the entire residual has interval sums bounded by 2C₀√h by telescoping differences of translates. Its projection on the affine space has norm ≤√192 C₀√(h/m) by summation by parts and the affine endpoint bound. At most one scale fails to gain a factor 1/J₀ in these estimates. Thus the residual contributes at most √768 C₀/J₀ per piece, or √(768k) C₀/J₀ in norm.

The retained part vanishes on all pieces of length ≥h*. Group the remaining consecutive pieces into chunks of at most T pieces, breaking at every discarded piece. Each chunk with j pieces has length ≤H. Its projected w has squared norm at most (c−ε)²(j+1) by the substring tests and the definition of D. The piecewise factors between zero and one cannot increase this norm. There are at most 1 plus the number of discarded pieces plus k/T chunks. The sum of j+1 over them is at most k(1+1/T)+1. In total, after division by √k, the upper estimate is

    (c−ε)√(1+1/T+1/k) + √768 C₀/J₀.

This contradicts (3) for large k. The same H works for every c>ε, giving C(R)≤C_H(R)+ε. This converse is uniform in the uncompressed text length.

[ScaleTheorem.reduction](ScaleTheorem.lean) proves the finite inner-product decomposition for every arithmetic partition, including the chunk fee and the 768 error term. Its integer scale weights are a common multiple divided by hⱼ. For rational f and test vectors clear denominators. The local squared bound A can be rounded up after additional scaling of w by a factor tending to infinity, and C₀√hⱼ is integral. Rational separators suffice by strictness. Rational affine tests are dense on each partition. Projection duality and the limits are written arguments.

## 4. Computing a bounded dictionary width by types

An output payoff has magnitude at most L. Entropies in this section are in bits. For fixed finite alphabets a type of length m has size 2^(mH+O(log(m+1))) by the factorial formula. The conditional version follows by multiplying one such formula per symbol. The constants below may depend on H,B and the chosen net.

**Upper estimate.** Fix any P,Q. Take m=floor(n/(B+H)) and approximate P by types Pₘ with every symbol present. For each permutation of this multiset, concatenate the direction u at each occurrence, scaled by Q(u)/(mPₘ(u)), with H zeros after each block and any leftover zeros. These tests have norm one. Each is served at the width by some dictionary word and a single filter. Approximate the filter within η in ℓ₁ by a fixed finite net. The word supplies a sequence of m disjoint output blocks of length B+H.

Group the permutations by word, net filter and joint type of input and output blocks. One group contains at least the whole type size divided by the dictionary size times a polynomial factor in the denominator. Within this group the sequence of outputs is fixed. Conditional type counting bounds its size by 2^(mH(U|X)+O(log(m+1))). Consequently the joint type has I≤(B+H)R+o(1), and its conditional payoff under Q is at least the width minus η. Take a subsequential limit of the channels, retaining their rows even at P(u)=0. Use the rate scaling of §1 and let η decrease to zero. Minimize over P,Q to obtain the right inequality of (2).

**Lower estimate.** Cover the ℓ₁ unit sphere in dimension n by a δ-net of size exp(O(n log n)). For each test vector pad by zeros on both ends and partition into B-blocks. Choose the phase for which the total absolute mass in the last H positions of the blocks is at most H/B, by averaging over phases. Use only the blocks meeting the original interval, so m=n/B+O(1). Round each nonzero block's direction to U and keep its exact mass. Give zero blocks any direction. P is the frequency of the rounded directions, Q their total masses. Take an optimizing y and channel.

Within each direction class of size s round the s conditional counts down and assign every leftover occurrence to the output with largest score for that direction. The unweighted mean for that class cannot decrease. The joint distribution changes by O(1/m) in ℓ₁, uniformly even for small classes. Entropy continuity gives information at most BR+o(1).

For each possible marginal output type, draw independent words uniformly in that type. The probability of the desired joint type with a particular input is at least 2^(−m(BR+o(1))). Given this event, outputs within a class are exchangeable. Each occurrence has the same expected score, so **arbitrary individual masses** yield expected weighted score at least V. Since the score is ≤L, a fraction at least η/(2L+η) has score ≥V−η. [TypeRounding.roundUp](TypeRounding.lean) and [TypeExchange](TypeExchange.lean) verify the rounding, equal-column averaging and fraction bounds in integer arithmetic. The same inequalities for real values follow directly by linearity or rational approximation.

With 2^(m(BR+ξ)) draws per type for any fixed ξ>0, failure for a given test is doubly exponentially small. There are polynomially many types and finitely many phases for fixed B. A union bound gives a simultaneous dictionary. Keep the first B signs from each output block except the last. Keep all B+H signs of the last block. Concatenate and crop to the chosen interval plus H more sites on the right, which are present because the final block covers the last original position. Only the final H positions per block can have a changed response, costing at most 2LH/B. Rounding directions and extending from the test net cost at most 2Lδ in total. Now let η and ξ decrease on a diagonal sequence for all n. This proves (2), the limit in (1), and the claimed all-length attainment.

## 5. Relation to coding theory and proof scope

Pattern matching and lossy coding have a long connection, for example [Dembo and Kontoyiannis](https://arxiv.org/abs/math/0103007). Worst-source optimization and type coverings occur in the [source coding game literature](https://arxiv.org/abs/cs/0701027). The distinction relevant here is the common sliding text, one adjustable piecewise affine filter per test, and two independent source weights for frequency and payoff. The multiscale reduction explains why unbounded templates can be replaced at positive rates. The Lean files certify named finite lemmas. Entropy, compactness, probability, real normalization and the asymptotic equivalences in this note are mathematical proofs in prose.
