# The exact storage exponent from one fifth up to saturation

[Setup](UNIVERSAL.md) · [Bounded dictionary reduction](RATE-GAME.md) · [Earlier near-saturation argument](STORAGE.md)

**Theorem.** Fix any −1<θ<1 and **1/5 ≤ ρ < 1/4**. For a common binary text realizing every length-N word of threshold decisions at ratio at least ρ, as N,k,G→∞,

    liminf log₂(r)/N ≥ J(2√ρ),                 J(t)=1−H₂((1−t)/2).

Here r counts constant text runs. Equality in the rate is achievable even for log₂(W)/N using integer templates and a common pair of numerical scores. In particular the exact interval has width 0.05. The earlier width 0.002 in [the positive-fraction theorem](STORAGE.md#6-why-counting-just-the-nearest-substring-would-lose-information) comes with a weaker hypothesis on the number of words. This proof uses universality. It does not locate the transition.

## 1. Reduction to an affine sum of independent signs

Achievability is the [sign cube construction](STORAGE.md#4-a-text-attaining-the-upper-rate). For necessity take a subsequence attaining the liminf rate R. Assume R<1, since otherwise we are done. R>0 by the earlier elementary lower bound. Write c=√(2ρ), and fix ε>0 small enough that t=√2(c−ε)≥447/500=0.894. This leaves slack even at ρ=1/5. By [the multiscale reduction](RATE-GAME.md#3-turning-any-universal-text-into-a-bounded-dictionary), there are dictionaries of sign strings of length n+H at rate at most R+o(1) with width at least c−ε. H is fixed and n tends to infinity.

Test all directions b/n with b a sign word having nearly uniform cyclic frequencies of length-H blocks (deviation ≤n^(−1/4) per block). These words have proportion tending to one by the variance bound for overlapping blocks. Each has a dictionary string X and a unit Euclidean filter v of length m≤H, affine on l pieces, such that

    (1/n) Σᵢ bᵢ Σ_{j=0}^{m−1} vⱼ Xᵢ₊ⱼ ≥ √(l+1)(c−ε).

This uses the normalization D=(l+1)‖y‖₂²≤1. Group the words by X, m, partition and empirical table of (Xᵢ,bᵢ,bᵢ₋₁,…,bᵢ₋ₘ₊₁), using cyclic b. For fixed H the extra group count beyond the dictionary size is polynomial. Some class has size ≥2^((1−R−o(1))n). Take a subsequence with fixed partition and a limiting table (X,B₀,…,Bₘ₋₁). Choose a representative filter from each selected class and pass to a convergent subsequence. The product depends on the table up to O_H(1/n) from the ends. The B variables are independent uniform signs. Therefore

    E[X F] ≥ √(l+1)(c−ε),             F=Σ vⱼ Bⱼ,             E F²=1.

This excludes l≥2 since √(3/2) t>1. Hence v is one affine piece and E|F|≥E[XF]≥t.

At either endpoint j=0 or m−1 we also have, in natural units,

    I(Bⱼ;X | other B variables) ≤ R ln 2.                                    (1)

Indeed put the uniform law on words in the class. Read them in forward order for j=0 and reverse order for j=m−1. In the entropy chain rule retain only the indicated neighboring bits and the fixed bit of X, omitting at most H boundary terms at a cost of H ln 2. Dropping the position from the conditioning after averaging can only increase entropy. This gives conditional entropy at least (1−R)ln 2 in the limit. Independence gives (1).

## 2. Large mean absolute value forces an endpoint

We prove that m≤3 and some endpoint coefficient has magnitude at least t.

**Lengths at least nine.** In the orthogonal basis 1 and 2j+1−m the maximum squared norm of coordinate evaluation is (4m−2)/(m(m+1))≤2/5. Put a=Σ vⱼ⁴, b=Σ vⱼ⁶, so 5b≤2a. Independence gives fourth and sixth moments 3−2a and 15−30a+16b by expanding even multiplicities. For x≥0,

    18465128233300 x ≤ 5978599552511 + 15575060737500 x²
                          − 2946800000000 x⁴ + 250000000000 x⁶.

In fact the difference is one quarter of

    (100x−73)²(100x−214)² ((100x)²+574(100x)+287²+73·214).

At x=|F| the expected right side is at most 16463260290011, so E|F|≤223/250<t. [SexticRay](SexticRay.lean) proves the polynomial inequality on three cones and [SexticTable](SexticTable.lean) proves the finite moment implication. [SexticMoment](SexticMoment.lean) gives the moment algebra. The finite implication uses explicit moment hypotheses.

**Lengths four through eight.** Write the filter as u+w(2j+1−m), taking u,w nonnegative by sign and reversal. For each of the 2^m sign choices let A=|Σ Bⱼ| and D=|Σ(2j+1−m) Bⱼ|. Pairing with reversal gives

    2^m E|F| = Σ max(uA,wD).

For the largest available ratio D/A≤u/w with A>0, including a dummy threshold zero, let U be the sum of A on the lower side including ties, V the sum of D on the upper side. Entries with A=0 can always go to the upper side. For w=0 use the largest finite threshold. Thus the sum is Uu+Vw. For each possible cut the finite inequalities are

    U²/m + V²/(m(m²−1)/3) ≤ (17/20)² 2^(2m).

Cauchy–Schwarz and unit norm give E|F|≤17/20<t. [ShortCut](ShortCut.lean) verifies cut selection, [ShortBill](ShortBill.lean) proves the support inequality, and [ShortTable](ShortTable.lean) checks all five lengths by kernel reduction with the stronger bounds 0.841 for lengths 4–6 and 0.827 for lengths 7 and 8 and concludes the bound for arbitrary nonnegative integer u,w. Homogeneity and continuity extend it to real u,w.

**Lengths one through three.** For two summands the mean absolute value is the larger coefficient magnitude. For three it is the larger of the maximum coefficient magnitude and half the sum of magnitudes, by averaging four choices up to sign. The latter term is ≤√3/2<t. Absolute values of affine sequences reach their maximum at an endpoint. The one-site case is immediate.

## 3. The price of one dominant bit

Relabel the distinguished bit B, reversing its sign if needed. Write F=aB+h where a≥t is the chosen magnitude and h depends on the remaining signs Z. Then

    E h² = 1−a²,               |h|≤√(2(1−a²))<d=317/500.

Here the bound on |h| uses at most two remaining terms since m≤3. Take λ=atanh t. We claim

    λ E[XF] − I(B;X | Z) ≤ ln cosh λ.                                           (2)

This gives R ln 2≥λt−ln cosh λ=J(t) ln 2 by (1), as required on letting ε decrease to zero.

Fix Z and let μ be the conditional mean of X given Z alone. Comparing the conditional law of X given each B with the exponential tilt of its marginal law given Z yields

    λ E[XF | Z] − I(B;X | Z fixed)
        ≤ (1/2) Σ_{±} ln(cosh(λ(h±a)) + μ sinh(λ(h±a))).

This is the Gibbs variational inequality applied to each of the two equally likely bit values. Both factors are positive since |μ|≤1. Put A=sinh²(λa), D=sinh²(λh), S=sinh(λh)cosh(λh). The product inside the two logs is

    1+A+D+2μS−(A−D)μ² ≤ (1+A) A/(A−D)

since |h|<d<a gives A>D and S²=D(1+D). Completing the square gives the bound. [ChannelVertex](ChannelVertex.lean) proves the cleared polynomial inequality. The conditional contribution is thus at most

    ln cosh(λa) − (1/2) ln(1−sinh²(λh)/sinh²(λa)).

As a function of h², the negative logarithm is convex and vanishes at zero by the positive power series. Its value at d² is below 1/2. Indeed λ≥36/25, and sinh(λd)/sinh(λa) decreases in λ since x coth x increases for x>0. The ratio also decreases in a by monotonicity of sinh. The following loose bounds suffice.

    exp(72/25) < 947/53,           sinh(0.913) < 1.046,
    sinh(1.287) > 1.672,            exp(1/2) > 1000/608.

The first gives tanh(36/25)<447/500. At λ=36/25 the two arguments at d and 447/500 are respectively below 0.913 and above 1.287. The squared ratio is <0.392. [ChannelNumbers](ChannelNumbers.lean) checks the integer comparisons. For the upper bounds use the exponential series through degree 13 and the odd series through degree 9, respectively, adding a second copy of the final term for each tail (successive ratios below 1/2). Lower bounds use the positive partial sums through degrees 7 and 4.

By convex interpolation the expected penalty beyond ln cosh(λa) is at most (1−a²)/(4d²). This is ≤λt(1−a²)/2 by the stated constants. Finally x↦ln cosh(λ√x) is concave with derivative λt/2 at one. Its tangent at one gives (2).

The entropy chain rule, hyperbolic function bounds, analytic extensions and asymptotic argument are written proofs. The linked Lean modules certify the finite algebra and enumeration.
