# A single transition for the optimality of sign dictionaries

[Operational coding theorem](RATE-GAME.md) · [Two coefficients](TWO-TAP.md) · [Finite inequalities](switch_bounds.py) · [Affine moments](affine_moments.py)

## 1. Statement

Use the common-text Pearson model of [the coding theorem](RATE-GAME.md#1-the-two-equivalent-optimizations). The pulse construction gives storage exponent J(t), where t=2√ρ and J(t)=1−H₂((1−t)/2). Exponents are in bits per decision. Let E(ρ) be the infimum of limsup log₂(r)/N for a fixed target ratio at least ρ with N,k,G→∞. One can also use length W and impose the integer and common-score requirements on the constructions below.

**Theorem.** There is a unique τ in (0.827,0.842) such that, for 0<t<1,

    E(t²/4) < J(t)     if  t<τ,
    E(t²/4) = J(t)     if  t≥τ.

In particular the critical ratio lies strictly between **0.17098225 and 0.177241**. The equality side includes the endpoint and is a lower bound even for the liminf rate. The number τ is computable by finite approximations involving only **four fixed lengths, 3 through 6**, and independent uniform inputs. This gives a characterization, not a simple closed form. The finite optimizations grow rapidly. There is no claim that the improved side of the theorem gives the optimal numerical exponent there.

The proof first replaces the worst direction by a uniform source **only for deciding pulse optimality**. The general rate formula still has two independently chosen source laws. In fact, [the uniform-source gap](UNIFORM-GAP.md) is strictly positive at every rate below J(τ). A binary entropy contraction gives a single transition. Short-filter estimates then isolate the finite search and certify both ends of the interval.

## 2. Testing pulse optimality on independent signs

Use normalized units D_H(R)=√2 C_H(R) and D(R)=√2 C(R). Here the filters v=√2 y have (l+1)‖v‖₂²≤2. For a compact family of these filters of length at most H let S(R) be the limiting **uniform-source** value. On n independent fair signs B generate an arbitrary string X of n+H signs with I(B;X)≤nR bits. Maximize

    (1/n) E Σᵢ Bᵢ T(v,X)ᵢ

over channels and one fixed v from the family. Write S_H for all such filters, S_* for the single-piece unit filters of lengths 3 through 6.

The limit exists. For fixed m, repeating independent m-block codes and keeping only the first m output signs per block loses at most 2H√H/m in payoff. One may supply the final H signs from the last block. For the other direction, split a long code into m-blocks of inputs and take their m+H output segments. The sum of the mutual informations is at most the full information by independence of input blocks and data processing, even though output segments overlap. Mix the resulting channels with uniform block index, which can only decrease the average information. Ignore a bounded remainder with o(1) change and use continuity at R>0 by mixing with an input-independent fair output. Thus the limsup is at most the m-block optimum, and the liminf is at least that optimum minus 2H√H/m. The same argument works along multiples of m. For fixed H these finite optima admit ordinary compact approximations. For example quantize filters in each partition and channel rows, and adjust a small information excess by mixing with the independent output. Finite-alphabet entropy continuity gives effective error bounds.

For 0<R<1 write t=J⁻¹(R). We claim

    t ≤ D_H(R) ≤ S_H(R),                    D_H(R)=t  iff  S_H(R)=t.           (1)

The lower bound uses just one site with an independent binary symmetric channel of mean t times the input sign. For the upper bound include all directions B/n in the net of the [finite game](RATE-GAME.md) and choose both laws uniform on them. The limit does not depend on the choice of net.

Suppose D_H(R)=t. Choose minimizing laws P,Q of the n-dimensional game on a 1/n-net. Their best payoff tends to t. For each direction f let bᵢ=sgn(fᵢ), choosing +1 at zero. The following two probability laws on (f,i) must approach each other in total variation.

    A(f,i)=P(f)/n,                 U(f,i)=Q(f)|fᵢ|.

Otherwise choose a test g bounded by one with A-mean zero and U-mean bounded positively away from zero on a subsequence (center the indicator of the positive difference set). Use independent output signs given f, with means bᵢ(t+δg(f,i)−Kδ²). For K large enough depending on t and fixed sufficiently small δ>0, the mean under A of J(t+δg−Kδ²) is ≤R by Taylor's theorem and J′(t)>0. This bounds the per-site information by comparison to uniform output, while the U-mean gives a strictly higher payoff. This is impossible.

Next fix a tile length m and take n tending to infinity through multiples of m. Under P the sign pattern on a uniformly chosen disjoint m-tile must tend to the uniform law. Otherwise applying independent binary noise of mean t to these patterns produces an output law bounded away from uniform because the binary transition matrix is invertible. Output entropy on a random tile is then bounded below m by a fixed positive gap. It bounds average tile entropy from above by concavity, while conditional entropy given f is exactly m(1−J(t)). This leaves fixed information slack, permitting a small increase in the pulse mean by continuity, again impossible.

If S_H(R)>t, choose a large fixed m and a uniform-source m-code with strict information slack and payoff still above t after subtracting 2H√H/m. Run its channel independently on each sign tile. Total information is at most the sum of tile informations, bounded in turn by the number of tiles times the information under their average law by concavity in the input. This is admissible for large n. The payoff under U can be evaluated under A with vanishing error since responses are bounded by √H. Under A it tends to the uniform-source value of that code up to the seam loss. This contradicts the minimizing laws and proves (1).

## 3. Noise and the location of ties

Here is the entropy contraction used below, a form of [Wyner and Ziv's binary entropy theorem](https://doi.org/10.1109/TIT.1973.1055107), often called Mrs. Gerber's lemma. Let 0<z<1. Multiply independent fair signs B by independent noise signs of mean z, independent also of X, to give B′. Then

    I(B′;X)/n ≤ g(I(B;X)/n),               g(s)=J(z J⁻¹(s)).                    (2)

The function g is strictly increasing and strictly concave. Its derivative at s=J(a) is z atanh(za)/atanh(a), strictly decreasing in a>0 since the positive power series ratio is an average of z^(2j+1) with relative weights shifting to larger j as a increases. Equivalently cross-multiply derivatives and pair the terms j<k. Continuity includes the endpoints.

For any distribution μ of a k-bit sign vector let d(μ)=1−H(μ)/k, and N_z μ its law after this noise. The entropy chain rule gives d(N_z μ)≤g(d(μ)). In each conditional entropy replace the noisy past by the true past, which can only decrease entropy. For each fixed past the one-bit deficit changes by g exactly. Average and apply Jensen's inequality. Equality forces the conditional biases at every site and past of positive probability to have one common magnitude, by strict concavity. It also forces the bias at each site to be independent of the past, since every noisy past has positive likelihood from every true past, and the binary entropy is strictly concave. Hence μ is a product with identical bias magnitudes. Applying the inequality to the conditional laws given X and using Jensen again proves (2).

Noise multiplies the payoff by z because E[B′ᵢ | B,X]=zBᵢ. Therefore if S_H(J(t))>t for any H then strict improvement holds at every smaller positive t. By (1) the same is true for D= sup_H D_H. Rate scaling and the universal bound give continuity at positive rates. The lower and upper tests in §§5–6 imply a single boundary τ in the stated bracket, with D(J(τ))=τ. The strict upper endpoint follows from §6 and continuity of the restricted value in §7.

**Strictness for lengths 3 through 6.** If S_*(J(t))=t at 0<t<1 then S_*(J(zt))>zt for every 0<z<1. To see this take codes approaching the given value and apply (2). A fixed amount of slack below J(zt) permits mixing the noisy and original channels for the same filter (both input laws are uniform), giving strict improvement. Thus assume the noisy information approaches J(zt) per site. Pass to convergent filters of one length m and take n through multiples of a fixed K≥6.

For a uniformly selected K-block consider its conditional law μ given X and the true input blocks before it, including the block index. Then E d(μ)=I(B;X)/n by the chain rule, and

    I(B′;X)/n ≤ E d(N_z μ) ≤ E g(d(μ)) ≤ g(E d(μ)) ≤ J(zt).

The first inequality supplies the true past to the noisy entropy calculation. Take a subsequential limit of the distributions of μ on the compact probability simplex. Every inequality becomes equality. The limiting conditional laws are products with biases of magnitude t at every site, by the equality case just proved. Their mixture is the uniform K-block law, so the signs of the biases are themselves uniformly distributed by invertibility of the noise matrix. For outputs entirely inside a block, condition first on X and the true past. Regroup the score by output position. At each interior position it is bounded in the limit by

    t E|Σⱼ vⱼ Bⱼ|,

since the conditional input means converge in law to t times uniform signs and |Xᵢ|=1. Boundary terms cost O(1/K) uniformly. For unit affine v of lengths 3 through 6 the displayed expectation without t is bounded strictly below one uniformly by §4. Taking K large contradicts the original payoff t. This proves strictness without requiring a stability estimate for the entropy theorem.

## 4. Which filters can compete?

A normalized filter with at least two pieces has uniform-source score at most √(2/3)+o(1). Indeed regroup the score by Xᵢ and use E|Σ vⱼ Bᵢ₋ⱼ|≤‖v‖₂. For single-piece filters take unit norm. Define F=Σ vⱼ Bⱼ. We use

| Length | Upper bound on E abs(F) |
|---|---:|
| 3 | √(5/6) |
| 4–6 | 0.841 |
| ≥7 | 0.827 |

At length three use the exact expression max(‖v‖∞,‖v‖₁/2) from [the elementary proof](FIFTH.md#2-large-mean-absolute-value-forces-an-endpoint). At lengths 4 through 19 use the same finite cuts as in that proof, with the sharper target values in the table. [The exact evaluator](affine_moments.py) computes the histogram by appending a sign at a time, grouping equal pairs of sums. The largest squared values of the cut bounds for lengths 4,5,6,7 are respectively 7/10, 113/160, 4651/6720, 175/256.

For all lengths n≥20 the following polynomial certificate gives the last entry. Use

    r ∈ {390,1175,1973,2800,3673,4628,5752}.

Choose coefficients p₀,…,p₁₃ and q>0 so Σ pⱼ x^(2j)−q x has double zeros at r/1000. The evaluator solves these rational equations and verifies that division by ∏(1000x−r)² leaves a polynomial with positive coefficients. Thus P(s)=Σ pⱼ sʲ/q majorizes √s for s≥0.

For the unnormalized sum Z=Σᵢ (a+b(2i+1−n)) Bᵢ write Mⱼ=E Z^(2j). The sign cumulants kⱼ of orders 2j follow by solving 1=Σ_{i=1}^j binom(2j−1,2i−1) kᵢ, since all even moments are one. Equivalently compare coefficients in the derivative of the exponential moment generating function and its logarithm. Independence adds the cumulants of the scaled signs, giving

    Kⱼ = kⱼ Σᵢ (a+b(2i+1−n))^(2j),
    M₀ = 1,     Mⱼ = Σ_{i=1}^j binom(2j−1,2i−1) Kᵢ M_{j−i}.

Odd powers of b cancel by reflection. In Mⱼ the coefficient of a^(2j−2i)b^(2i) is a polynomial in n of degree at most j+2i, by induction since sums of centered powers of order 2i have degree at most 1+2i. Apply this to

    827 q M₁^13 − 1000 Σ_{j=0}^{13} pⱼ Mⱼ M₁^(13−j).

For each of the 14 coefficients, all forward differences at n=20 through order 13+2i are nonnegative. The evaluator checks these 378 integers exactly. Newton's forward formula gives nonnegativity for every n≥20, since the basis values binom(n−20,j) are nonnegative. Divide by 1000 q M₁^13 to obtain E|Z|/√M₁≤0.827 for nonzero filters.

For length two the [two-coefficient bound](TWO-TAP.md) gives score at most t at rate J(t) for t≥0.827. A pulse gives exactly t by the one-bit entropy bound. Thus in our bracket only S_* can improve on t.

## 5. A strict improvement at 0.827

Use a unit constant filter of length five. For output position i let Z be the sum of the five independent input signs ending there. Start with its sign. If |Z|=1, count how many of the two neighboring five-site majorities disagree with this one. For counts 0,1,2 flip the output with probabilities 1,19,150 divided by 1000, respectively. Use independent randomizations given the input. On long finite words use this rule in the interior and fixed signs at the ends. Boundary contributions are o(1).

The mean score is 236756/(128000√5)>0.827 from the 128 seven-bit strings. The information per site is bounded above, up to o(1), by

    H(X₁₀ | X₁,…,X₉) − E H₂(flip probability) < 0.575 < J(0.827).

The entropy bound follows by the chain rule and conditional independence. [The integer check](switch_bounds.py) propagates the joint masses of output prefixes and the last six input signs. Start with each six-bit string at unit mass. Each arriving bit fixes a seven-bit string. Branch to the two outputs with integer weights p and 1000−p from the rule. After k steps the denominator is 64·2000ᵏ. The entropies at steps nine and ten give the inequality. Equation (1) now implies strict improvement for universal texts.

## 6. No improvement at 0.842

Put t=0.842 and consider three sites. Suppose a sequence of codes has limiting payoff at least t at rate ≤J(t). Pass to a limiting unit affine filter. If its largest coefficient magnitude a is at least t, place that endpoint first and absorb its sign into the corresponding bit. By the entropy chain rule as in [the endpoint argument](FIFTH.md#1-reduction-to-an-affine-sum-of-independent-signs), the mean information of this input bit with the matching output sign given the other two bits is ≤J(t)+o(1). For random channels this follows by retaining that output coordinate from the entire output in each chain-rule term. Use the traversal that exposes the other two bits first. Boundary terms vanish.

Write h for the rest of the affine sum. Now E h²=1−a² and |h|≤√(2(1−a²))<a. Apply [the vertex inequality](FIFTH.md#3-the-price-of-one-dominant-bit) at the **fixed** tilt λ=3. By convex interpolation in h² the conditional log-partition bound averaged over the two side bits is at most

    ln cosh(3a) − (1/4) ln(1−[sinh(3√(2−2a²))/sinh(3a)]²)
       < 2.109 < 3t−J(t) ln 2.

This contradicts the assumed score. For the numerical comparison cover [0.842,0.913] by intervals of width 0.002 starting at 0.842, extending the last to 0.914. Bound the first term at the right endpoint and the ratio at the left. [The evaluator](switch_bounds.py) rounds the square root up and uses positive series with an additional copy of the last term for each upper tail.

Otherwise ‖v‖₁/2≥t by the three-sign formula. Mixed coefficient signs are impossible, since the projection of a nonconstant sign triple onto the affine space has squared norm at most 1/3+2, giving half-norm below t. After reversal and change of common sign write v=(a−b,a,a+b), a,b≥0, 3a²+2b²=1 and 3a/2≥t. Then a>2b. The best response is the moving majority M of three signs. Each mismatch loses at least 2(a−2b). The mean error rate is at most 0.023+o(1), since

    (3/2−2·0.023)²/3 + (4·0.023)²/2 < t²

and Cauchy–Schwarz gives (3a/2−t)/(2(a−2b))<0.023. Entropy of the error pattern is at most n H₂(0.023)+o(n). Hence the majority process has entropy per site at most J(t)+H₂(0.023)<0.760. On the other hand its entropy per site is at least

    H(M₇ | M₁,…,M₆, B₁,B₂) > 0.761,

where Mⱼ is the majority of Bⱼ,Bⱼ₊₁,Bⱼ₊₂. Indeed condition on the first two bits of the seven-window segment as well as all prior majorities. Earlier majorities then provide no further information by independence. The last inequality enumerates 512 input words. This contradiction proves S_*(J(0.842))<0.842 by compactness and passage to a subsequence.

All logarithms in the evaluator are bounded with integer arithmetic. Scale arguments by powers of two to [1,2], then use 22 terms of 2 atanh((x−1)/(x+1)), with ratio at most 1/9 and outward rounding.

## 7. The critical point and the exponent at equality

On [0.827,0.842], (1) and §4 show that D(J(t))>t exactly when S_*(J(t))>t. The difference S_*(J(t))−t is continuous. Indeed mixing the output with independent fair signs at probability 1−λ gives S_*(λR)≥λ S_*(R) for 0<λ<1, and S_* is bounded and nondecreasing. Sections 5 and 6 give strict opposite signs. The strict tie argument in §3 shows that there is exactly one zero. Thus τ is computable to any prescribed accuracy by finding two rational test points of opposite strict signs with the desired separation. Dovetail the finite approximations rather than requiring a decision at a possible exact zero. At and above τ there is equality with the pulse value, by (2).

To infer the exponent at the endpoint itself we must exclude a flat part of D just below J(τ). Fix R<J(τ), increasing it if necessary so that 0.827<J⁻¹(R)<τ. In each game take even blocks and let P be uniform on normalized sign words. Let Q be a mixture of P with a small fixed fraction δ of the normalized alternating word. These words can be included in every net. For fixed H the P-score is at most τ+o(1) by §2 at rate J(τ). The following estimates give a deficit independent of H.

* For one and two sites the P-score is at most J⁻¹(R)+o(1). For at least two pieces it is at most √(2/3)+o(1), and for one piece of length at least seven it is at most 0.827+o(1).
* On alternating inputs any single affine piece of length m and unit norm has absolute response at most 1/√m for odd m and √(3m/(m²−1)) for even m, by projecting the alternating signs on the constant and centered linear basis. Thus any filter in the game has alternating score at most 2+o(1) by Cauchy–Schwarz across pieces. For lengths 3, 5 and 6 with one piece the bound is less than 0.82.
* For length four write vⱼ=c+s(2j−3) with c,s≥0 after symmetries. If 4s>0.82 then 4c²+20s²=1 implies c<s. The four-site sign sum then has mean absolute value (8c+56s)/16≤√0.675<0.827 by enumeration and Cauchy–Schwarz. Otherwise the alternating score is at most 0.82+o(1).

One may always use unit norm on a single piece when maximizing. All o(1) terms here are for fixed H before taking the supremum. Choosing δ small enough retains a fixed gap below τ in the first group and gains one in all remaining cases. This proves D(R)<τ. It follows that for any t≥τ, no sequence at rate strictly less than J(t) can reach contrast t/√2, including along a subsequence. For t<τ strict improvement in D and continuity at J(t)>0 permit a slightly smaller rate still attaining the target with slack. The [text construction](RATE-GAME.md#2-turning-a-dictionary-into-a-common-text) completes the proof.

## Verification scope

The operational reductions and entropy arguments are written proofs. The following checks isolate the finite parts.

* [GameSeparation](GameSeparation.lean), [GameNoise](GameNoise.lean) and [GameRatio](GameRatio.lean) prove the centered test, binary noise inversion and the finite strict ratio comparison by pairing terms.
* [MomentMajorant](MomentMajorant.lean) proves the degree-26 factorization and positivity on integer-scaled inputs. [MomentNewton](MomentNewton.lean), [MomentCheck](MomentCheck.lean) and [MomentMiddle](MomentMiddle.lean) prove extrapolation and the support implications given the degree and table hypotheses. [MomentRun](MomentRun.lean) executes the 378 differences and the cuts for 9–19, using a subset polynomial for the latter. The [Python evaluator](affine_moments.py) builds the small-length tables by counting signs.
* [MajorityScore](MajorityScore.lean) verifies the payoff and mismatch algebra. [MajorityMass](MajorityMass.lean) and [MajorityLog](MajorityLog.lean) give the branching and log bounds with integer comparisons. [MajorityRun](MajorityRun.lean) executes the two entropy tables with 16 terms and scale 10¹². The largest total mass is 64·2000¹⁰<2¹²⁸. The [Python evaluator](switch_bounds.py) uses 22 terms and scale 10¹⁸ and also checks the 36 vertex intervals.

The Run files use Lean `#eval` and rely on the compiler and runtime. They do not discharge table hypotheses by kernel reduction. The 36-interval bound uses Python only. [check_bank.py](check_bank.py) runs the independent integer checks. The [simpler proof from one fifth](FIFTH.md) gives additional direct kernel certificates independently of the longer moment and entropy computations here. No numerical approximation of a channel optimum is used as a proof.
