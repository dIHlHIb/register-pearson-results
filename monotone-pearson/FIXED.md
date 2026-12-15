# Holding the window length fixed

[Threshold theorem](BINARY.md) · [Finite switch cutoff](CUTOFF.md) · [Integer parameters](BinaryFloorChoice.lean) · [Insertion proof](BinaryInsert.lean) · [Two-profile certificate](BinaryRaised.lean)

The variance can impose two additional output bounds even when all sliding windows have exactly the same multiset. For binary text we obtain a matching order up to any fixed fractional distance below the switch cutoff. The counting result and the search-time result have different scopes. In particular the [search result](CUBIC.md) does not give matching time in every fixed-length regime below.

## 1. Binary theorem

Use the [binary matching model](BINARY.md) with the **exact** window length W, margin at least γ=1/G, and at most r and s disjoint arithmetic pieces of the text and template. The text has length W+n for some 0≤n≤W. Normalize the text to 0 and 1, require nonconstant windows and a nonconstant template, and prescribe a lower bound M≥0 on every centered squared window norm. It must satisfy M≤⌊W²/4⌋/W. Fix 0<ε≤1/2 and require the threshold magnitude τ≤1−ε. The signed threshold can be either positive or negative. Put k=min(r,s), B=1−τ²+γ², and λ=(B−√(B²−4γ²))/2.

Define the following quantity for A≥1, dropping terms with a zero denominator.

    F(A) = min{ W, rs, rG², sG², G√(rs),
                rAG/τ, (r²sA²G²/τ²)^(1/3),
                rAG√(s/M), r²A²G²/M }.

**Claim.** For sufficiently large r,s,G,W depending only on ε, the maximum number of maximal passing intervals is

* Θ_ε(F(1)) if 2λM≤(1−ε)k.
* Exactly one if 2λM>k.

For all feasible M the upper bound O(1+F(1)) holds. The lower examples in the first regime have constant window multiset. The statement is uniform over all the allowed thresholds. [The stability theorem](STABILITY.md) controls the interval count inside this strip, including the full range for r≤s. For the existence of a single switch, the bounds in [the cutoff theorem](CUTOFF.md) differ by only three pieces and the rounding of the number of ones.

For example, take r=s=R, a fixed interior nonzero threshold and 1≪G≤R. Impose M=θW with fixed 0<θ<1/4. Up to constants depending on θ and the threshold, the maximum in the first regime is

    min{ W, R G^(2/3), R^(3/2)G/√W, R²G²/W }.

It first grows with W. Around W=R G^(2/3) it reaches its largest order. Beyond this scale, still below the cutoff, the third term decreases as W grows. At lengths above the cutoff there is no switch at all. Comparing across W by using only a maximum allowed length conceals this decrease.

### Upper bound

For J switches the signed cost in [Sections 1–2 of the threshold proof](BINARY.md#1-cancellation-across-switches) gives

    J√M ≤ S ≤ O(rAG min{√s,√J}).

Solving both inequalities adds exactly the final two caps. All the other upper terms are unchanged. The [finite cutoff](CUTOFF.md) applies uniformly once G is sufficiently large. A constant decision with one passing interval is attained with n=0 and identical balanced binary inputs, which have the maximum feasible variance and correlation 1.

## 2. Low and intermediate floors

We first work with M≤c k G² for a sufficiently small constant c depending only on ε. Use D=⌈1000/ε⌉, C=D¹², c=C⁻⁶. The large constants keep rounding separate from the exponents. Put

    r′=⌊r/C⌋,  s′=⌊s/C⌋,  w=⌊W/C⌋,  g=⌊G/C²⌋,  M′=max{1,⌈M/C⌉}.

For the binary theorem A=1. The parameter description also allows an integer diameter A≥1 for Section 4. Let j=⌊min{G,A/τ}⌋, with j=G at zero. Assume M′≤min{w,r′g²A²,s′g²A²}, as holds under the stated binary restrictions once the budgets are sufficiently large. Choose

    a=min{r′,w,s′g²},
    m as large as possible with m≤min{s′,g²,jg,w/a},
    a m²≤s′g²,   a m³≤s′g²j²,   M′m≤ag²A²,   M′m²≤s′g²A²,
    q=⌈max{am, am²/j², M′m/A²}/g²⌉.

Then m=1 is feasible, 1≤q≤a and qm≤2s′. We have am=Ω_ε(F(A)). Indeed, if a=w or a=s′g² use the corresponding cap. Otherwise a=r′. Substitute m+1≤2m into a failed constraint or use m=s′. The two new constraints give (2am)M′≥r′²g²A² or (2am)²M′≥r′²s′g²A². The older constraints work just as in the threshold proof. If M′=1 the two extra constraints are redundant, since m≤g² and m≤s′. Otherwise M′≤2M/C. All changes of scale cost only constants depending on ε. [Lean proof of the scaled selection](BinaryFloorChoice.lean)

### Inserting ones inside the baseline

Use the notation of the earlier [periodic construction](BINARY.md#4-a-constant-multiset-construction). Set P=2D⁴m, L=Da, T=a+L. In the binary case the first letter of each period is 1 and the last d letters are ones, where d is the smallest even integer at least

    (1+ε/4)τ²P + D².

All other letters are zero. Set N₀=T(d+1). Let N be the larger of N₀ and the smallest feasible minority count with N(W−N)/W≥M. Since TP≤W/D, we have N≤⌊W/2⌋. Also N≤N₀+2M+1 by taking the next integer above the smaller root of the variance equation. Put H=N−N₀, W₀=W−H and pad=W₀−TP.

Start with the old text of window length W₀, with aP starts indexed from zero. Insert H copies of 1 immediately before text coordinate 2aP+pad. In the template lengthen the baseline tail from LP to R=LP+H. Keep the alternating ripple on the last qP positions. At every start i<aP, the inserted block lies entirely in the baseline tail and strictly before the ripple, since a+q≤L. Removing those H entries recovers the old sums. This adds H to the text sum, square sum and baseline dot product, and leaves the alternating dot product unchanged. It introduces at most two text changes. [Insertion identities](BinaryInsert.lean) · [Integer calibration test](BinaryRaised.lean)

All windows have N ones and σ²=N(1−N/W)≥M. The correlation with the centered unit baseline is

    C₀ = [L(d+1)+H−NR/W] / √(N(1−N/W) R(1−R/W)).

To control the mean correction even at N near W/2, put Z=L(d+1)+H. Then Z/N≥L/T, Z/R≥d/P, and R≤N+LP. Thus

    C₀ ≥ √(L/T) √(d/P) [1−(T/L) R/W] / √((1−N/W)(1−R/W))
       ≥ (1−12/D) √(d/P) ≥ τ(1+ε/16).

For the middle inequality use |N−R|≤TP≤W/D, 1−N/W≥1/2 and 1−R/W≥1/2−1/D. The baseline is positive even when τ=0. Mix it with the orthogonal unit ripple as before, giving the baseline coefficient equal to the signed threshold divided by C₀. The squared oscillation about the threshold is

    (1−τ²/C₀²) q/(P σ²) ≥ ε q/[16 P(N₀+2M+1)].

As N₀≤10D⁵a(1+τ²m), the denominator P(N₀+2M+1) is at most 40D⁹ times

    a(m+τ²m²) + C M′m.

Each term without the factor C is bounded by qg². In this binary calculation j≤1/τ when τ>0. Hence the squared oscillation is greater than 4/G² by the choice of C and g. Rational approximation on the raw baseline and ripple coefficients and clearing denominators yield integer templates with the required margin. The piece counts fit, since the text needs at most 6(T+a)+5 pieces and the template at most qP+2. There are aP/2 isolated hits.

## 3. Many switches near the cutoff

Assume now c k G²<M≤(1−ε)k/(2λ). In this range F(1)=O_ε(min(r,M)). If k=r, use r²G²/M and M≥crG². If k=s, use both rG√(s/M) and sG². We construct Ω_ε(min(r,M)) alternating starts.

Take N minimal with V=N(1−N/W)≥M, N≤W/2. Thus M≤V<M+1. Put

    t=⌊(1−ε/4)k⌋,
    n=largest even integer ≤ (ε³/1000) min{r,M},
    H=N−t−n/2,    b=H−n.

For sufficiently large parameters t/M≤1/(cG²) is arbitrarily small and b>0. Use this binary text of length W+n.

    (01)^(n/2)   1^H   0^(W−2t−n−H)   (01)^(t+n/2)

The zero-run length is nonnegative since N≤W/2 and t+n/2=o_G(M)+O(ε³M/1000). The first n entries are copied at positions W through W+n−1. All n+1 windows have exactly N ones. All have ones at relative positions [n,H), and their final 2t samples alternate. Use a centered unit indicator of [n,H) and an orthogonal ripple of alternating signs with last sign positive on the final 2t samples. Their correlations are respectively

    C₀=√(b(1−N/W)/(N(1−b/W))),      (−1)ⁱ √(t/(2V)).

In particular 1−C₀²=(N−b)/(N(1−b/W))≤2(t+3n/2)/M≤ε³/100 for sufficiently large G. Use the same two-coefficient calibration. The squared half-separation is at least

    (1−ε/10)(1−τ²) · (1−ε/3) k / (2(M+1)) > γ².

Indeed 1−τ²≥ε, γ²=λ(B−λ)≤λ(1−τ²+γ²), and 2λM≤(1−ε)k. The strict inequality follows uniformly as G and M grow. There are n/2+1 isolated hits with a positive final ripple sign. There is room to clear the template denominators. The alternating samples count as one arithmetic piece per pair. The budgets are met since the text uses at most t+n+2 pieces and the template at most t+3. This proves the many-switch lower bound up to every fixed fractional slack below the cutoff, including at the maximum feasible binary variance when the other parameters allow it.

## 4. A bounded-diameter extension

In either [diameter-A model](BINARY.md), the maximum is Θ_ε(F(A)) in the regime

    M ≤ c₁ A² min{W,rG²,sG²}

for a sufficiently small positive c₁ depending only on ε. Here M is measured in the actual text units with minimum spacing at least one. A can be taken integral by rounding down for the lower bound. There is no assertion about the sharp constant of the switch cutoff for general A.

First take M≤c min{W,A²rG²,A²sG²}. Use the general parameters of Section 2 and let

    U=min{A,⌈√(m+M′/a)⌉},   Z=min{A²,m},
    H=D⁵⌈M⌉,      d=smallest even integer ≥ (1+ε/4)τ²P + D² Z.

If 0≤M<1, use H=D⁵ instead. This extra padding fits for sufficiently large W. The period has a spike U instead of 1. The inequalities d≤P−2, U²≤4(Z+M′/a) hold. Repeat the same insertion construction. The sum and raw square sum of every window are

    N=T(d+U)+H,     Q=T(d+U²)+H.

The number of nonzeros is at most TP+H≤2W/D. Cauchy gives (1−2/D)Q≤σ²≤Q, so the floor holds. The baseline covers L(d+U)+H mass and R=LP+H positions. Its correlation is at least

    (1−4/D) [L(d+U)+H] / √(Q R)
      ≥ (1−12/D) √(d/P).

For the first inequality use N≤(T/L)(L(d+U)+H) and R/W≤2/D. For the second use L U²≤(4/D)(Ld+H), Q≤(T/L)(Ld+H+LU²) and (Ld+H)/R≥d/P. Therefore C₀≥τ(1+ε/16). The alternating component is now (−1)ⁱ qU/(σ√(qP)). The squared oscillation after calibration is at least ε q U²/(16 P Q).

To see that this suffices, Q≤40 D⁵ (a(τ²m+Z)+C M′), and

    Z≤U²,   τ²m²/U²≤max{m,m²/j²},   m M′/U²≤max{am,m M′/A²}.

Consequently P Q/U²≤320 D⁹ C qg². The same calibration and rounding give the desired gap. The construction uses at most three letters and the window multiset is constant.

For M>cW take u=⌈√(M/(cW))⌉ and apply the preceding case with A′=⌊A/u⌋ and M/u². Multiply the text *values* by u. For instance c₁=c/64 suffices for integral A, because u≤2√(M/(cW))≤A/4, A′≥A/(2u) and M≤c₁A² min(r,s)G². The two M-dependent caps change by at most constant factors. The new linear threshold cap is at least a constant times √(W r²A²G²/M). The new cubic threshold cap is at least a constant times (W (rAG√(s/M))²)^(1/3). Both are at least a constant times the old minimum. All other terms are unchanged. This proves the stated extension with an adjusted constant for nonintegral A.

For comparison, if M exceeds a sufficiently large constant times A² min(r,s)G² no switch is possible. For a single edge, the unnormalized dot difference is at most A√(2r) by Cauchy and the squared variation of the text. It is also at most 2A√s by moving the difference to the zero-extended unit template of variation at most 4√s and measuring text values from the midpoint of their range. Adjacent norms differ by at most A. A switch would require 2√M/G to be at most the smaller dot bound plus A.

## Proof scope

The integer parameter proof, the insertion and exact profiles under rational threshold guards, the two signed estimates, and the binary jump selection and weighted quadratic bound have Lean certificates. The asymptotic choices of constants, real calibration, conversion of the formulas into uniform bounds, the near-cutoff construction and value scaling use the written arguments above. The cutoff and this result concern explicit interval counts. A matching search-time theorem for each individual fixed W and M is open.
