# A threshold transition for binary Pearson matching

With R arithmetic pieces on each side, when does moving the correlation threshold away from zero reduce the worst possible number of output intervals? On a binary text the change takes place when the threshold magnitude is of order the **square root of the margin**. A third letter can restore the zero-threshold order when its separation from the first two can grow like √G in units of their spacing. The examples work even when all sliding windows have exactly the same multiset.

## Theorem

Take a text of length W+n and template of length W, 0≤n≤W. Both are real sequences, concatenations of at most r and s arithmetic progressions respectively. Jumps are allowed. All windows and the template are nonconstant. At each start i let ρᵢ be the Pearson correlation. Require |ρᵢ−τ|≥1/G. Report the maximal integer intervals of starts with ρᵢ>τ. Maximize their number K over the inputs and n.

Fix 0<ε≤1/2. The following estimates hold **uniformly in |τ|≤1−ε**, even when τ depends on the other parameters. Take W≥4 and r,s,G sufficiently large depending only on ε. All budgets are positive integers. The threshold is real. Omit terms dividing by |τ| when τ=0.

**Binary text.** With at most two different text values, the maximum is

    Θ_ε min{ W, rs, rG², sG², G√(rs), rG/|τ|, (r²sG²/τ²)^(1/3) }.

In particular when r=s=R, G≤R and W≥RG this becomes

    Θ_ε (R min{G, (G/|τ|)^(2/3)}).

| Threshold magnitude | Worst order under these budgets |
|---|---|
| 0 or at most G^(−1/2) | RG |
| G^(−1/4) | R G^(5/6) |
| A fixed number in (0,1) | R G^(2/3) |

**Text with bounded diameter.** More generally require that the distance between distinct text values be at least 1 and the diameter be at most A≥1. Thus integer text of range at most A is included. Put

    D(A) = min{ W, rs, rG², sG², G√(rs), rAG/|τ|, (r²sA²G²/τ²)^(1/3) }.

The maximum is Θ_ε(D(A)) under either one of the following restrictions.

* The text has at most three distinct letters.
* All windows have the same centered norm.

The lower construction satisfies **both** restrictions simultaneously. Both sequences can be required to be integer step signals. For A=1 the normalized text is binary. Positive affine rescaling preserves all its correlations, so the binary result covers any two real values. With A≥⌈√G⌉ and r=s=R, G≤R, W≥RG, three letters suffice for order RG at every threshold in the stated range. At a fixed nonzero threshold this exceeds the binary maximum by a factor of order G^(1/3).

The two new upper terms involving A apply even without either restriction. The [amplitude theorem](ALPHABET.md) gives the other terms under the first restriction and the [energy theorem](ASYMMETRIC.md) supplies them under the second. There is no claim that the unrestricted-diameter binary formula applies to general many-letter text.

## 1. Cancellation across switches

Let y be the centered unit template, extended by zero. Let σᵢ denote the norm of the centered window and aᵢ=σᵢρᵢ its dot product with y. Let bᵢ be the 0 or 1 outcome. Write J for the number of switches, Δ for forward difference, and Mᵢ=max(σᵢ,σᵢ₊₁). When J=0 there is at most one interval. Otherwise K≤J+1. The gap gives

    S/G ≤ Σᵢ Δbᵢ Δaᵢ − τ Σᵢ Δbᵢ Δσᵢ,     S = Σ_{switch i} Mᵢ.

Indeed the signed difference of σ(ρ−τ) on a switching edge is at least the sum of the two endpoint norms divided by G. Non-switching edges vanish.

Let F=Σ|Δx| over internal text edges. Then F≤2rA since every piece is monotone and every jump is at most A. Write V for zero-extended total variation. We have V(y)≤4√s. Moving one difference to the text and, for the variation estimate, the other to the template gives

    ‖Δa‖₂ ≤ F,      Σ|Δ²a| ≤ F V(y).

For the first bound each text increment multiplies a reversed shift of y of norm at most one on the relevant starts. For the second, difference those shifts and use their total variation. Cauchy gives |Σ Δb Δa|≤√J F. Summation by parts gives the other bound. For any v on all the edges,

    |Σ Δbᵢ vᵢ| ≤ |v₀| + 2 Σ |Δvᵢ|.

To see this, expand vᵢ from its first value and its previous differences. The coefficient of each difference is a difference of two bits and has magnitude at most one. Applying this to Δa and using |Δa₀|≤F gives O(F√s). Keeping the signs of switches matters here.

### The normalizer

Every |Δσ|≤A by contraction of centering after aligning the common samples. For binary text one can also write σ=√(c(W−c)/W) after rescaling to {0,1}, where c counts the ones. On any stretch with constant outgoing and incoming values, c is affine and this function is concave.

For general arithmetic pieces, cut the edges whenever the outgoing or incoming sample changes piece. There are O(r) stretches. Within one stretch the sliding sum changes by an affine function of the start and the raw square sum changes by a quadratic. Thus on its **vertices**, σ² agrees with a polynomial p of degree at most four, including the square of the sliding sum in the mean correction. The real interpolation can pass through zero between positive integer samples. Split at the real roots of p and of 2pp″−(p′)², omitting identically zero polynomials. On each positive open part the derivative of √p is monotone, so its unit first differences are monotone. Charge separately the O(1) unit edges per stretch touching a split point. This yields O(r) monotone stretches of the actual Δσ values. Each contributes at most 2A to Σ|Δ²σ| because its values lie in [−A,A]. Each join contributes at most 2A as well. Hence the variation of the **first differences** is O(rA). The range of σ itself can grow like √W even for binary data. The same summation by parts gives |Σ Δb Δσ|=O(rA). Consequently

    S ≤ O(r A G min{√s,√J}).

## 2. Counting low-norm windows with substantial correlation

Suppose τ≠0. Each switch has an endpoint with |ρ|≥|τ|. Choose the higher endpoint for positive τ and the lower one for negative τ. Here higher and lower refer to the correlations.

Cut starts into at most two groups of span at most W/2 as in [the amplitude proof](ALPHABET.md#1-group-geometry). Subtract a common sample c, the lower median on the shared overlap. For each dyadic level U consider starts with U/2<σ≤U. The hull of those starts is covered in text coordinates by the two endpoint windows. Thus z=x−c on this text fragment satisfies

    ‖z‖₁ ≤ ‖z‖₂² ≤ 10U².

The first inequality uses the minimum spacing of one and the fact that c is an actual letter. In the binary case this uses the positive affine normalization to 0 and 1. No upper bound on W is needed. Extend the fragment by zeros. Young's inequality, now with the text in ℓ¹, gives Σ aᵢ²≤‖z‖₁²‖y‖₂²≤100U⁴ on the hull. Each selected endpoint at this level contributes at least τ²U²/4. There are O(U²/τ²) such starts. Each can represent at most two edges.

Summing the geometric series up to the next dyadic level shows that at most O(T²/τ²) switches have Mᵢ≤T. At least J/2 have Mᵢ≤2S/J. Hence

    τ² J³ ≤ O(S²).

Combining with Section 1 gives J=O(rAG/|τ|) and J=O((r²sA²G²/τ²)^(1/3)). This step needs no energy-ratio hypothesis. In particular a large number of switches near a nonzero threshold forces a lower bound on the sum of their window norms.

## 3. Allocate periods and template oscillations

Take D=⌈100/ε⌉, C=D¹⁰. If W<C one hit with n=0 and identical nonconstant two-piece inputs suffices within a constant depending only on ε. Otherwise put

    r′=⌊r/C⌋,   s′=⌊s/C⌋,   w=⌊W/C⌋,   g=⌊G/C⌋,
    j=⌊min{G,A/|τ|}⌋   (j=G at zero).

Assume r,s,G≥2C. Replacing A/|τ| by j in the last two terms costs at most a constant in the minimum. Indeed when clipped at G the linear term becomes rG², and the cube-root term becomes (r²sG⁴)^(1/3). This equals the weighted geometric mean of rG² and G√(rs), with weights 1/3 and 2/3. It is at least their minimum. Flooring a number ≥1 loses at most a factor of two.

Use the following positive integers.

    a = min{r′, w, s′g²}
    m = largest integer ≤ min{s′, g², jg, w/a}
        with a m² ≤ s′g² and a m³ ≤ s′g² j²
    q = ⌈max{a m, a m²/j²}/g²⌉.

The choice m=1 is available. Then q≤a, qm≤2s′ and

    √(q/a) ≥ max{√m, m/j}/g.

We claim am≥c_ε D(A) for some c_ε>0. If a=w or a=s′g² use the corresponding term. Otherwise a=r′ and either m=s′ or m+1 violates one of the remaining constraints. Inserting m+1≤2m into that constraint gives one of the seven scaled terms at most 2am. Restoring the budgets loses a factor depending only on ε. [Integer parameter proof](BinaryChoice.lean)

## 4. A constant-multiset construction

Set

    U=min{A,⌈√m⌉},   P=2D⁴m,   L=Da,   T=a+L,
    d=smallest even integer ≥ (1+ε/4)τ²P + D²U².

Here A is an integer budget. We have U²≤4m and d≤P−2, since (1+ε/4)τ²≤1−3ε/4 and D²U²≤2P/D². Also W≥Cam≥DTP.

One period of length P, indexed from 0, has U at residue 0, ones at the last d positions and zeros elsewhere. Repeat it from residue **1**, taking aP samples. Insert W−TP zeros and continue the same periodic stream for TP−1 samples. The resulting length is W+aP−1. At each of the aP starts the window contains the pad and exactly T periods up to rotation. In particular

    σ² = T(d+U²) − T²(d+U)²/W.

Its last LP samples form a pure periodic fragment since their earliest possible text position is W−LP=aP+(W−TP), just past the pad. Define h to be the centered unit vector of the indicator of the last LP positions of the template. Let v have alternating signs on the last qP positions, with the last position positive and nonzeros of magnitude 1/√(qP). Both are centered unit vectors and they are orthogonal because q≤L and P is even.

At every start, the correlation with h equals

    C₀ = L(d+U)(1−TP/W) / (σ√(LP(1−LP/W))).

The correlation with v equals (−1)ⁱ qU/(σ√(qP)). The d consecutive ones cancel, and every spike contributes the same sign. At start zero each spike in the final q periods is aligned with a positive sign. [Finite sum identities](BinaryRotation.lean) · [Moments and cut counts](BinaryMix.lean)

By dropping the mean correction from the upper bound on σ² and using d≥D²U²,

    C₀ ≥ √(L/T) (1−1/D) √(d/P) / √(1+1/D²)
       ≥ |τ| (1+ε/16).

For the second inequality use √(1+ε/4)≥1+ε/10 and bound the product of the other factors below by 1−3/D. Choose the unit template

    β h + √(1−β²) v,        β=τ/C₀.

The scores are exactly τ+(−1)ⁱδ. Since 1−β²≥ε/16, T≤2Da and d+U²≤4D⁴(τ²m+U²),

    δ² = (1−β²) q U²/(P σ²)
       ≥ ε q / (256 D⁹ a (m + τ²m²/U²))
       ≥ ε / (512 D⁹ g²) ≥ 4/G².

Indeed τ²m²/U²≤max{m,m²/j²} by the two cases in the choice of U and the definition of j. The bound on q now applies. Exactly aP/2 starts pass, each isolated. The text needs at most 6(T+a)+3 pieces and the template at most qP+2. These fit r and s by the scaling and qm≤2s′. The Lean predicate counts changes, so its two upper limits are smaller by one. For integer-valued signals approximate the two coefficients on the raw indicator and raw alternating sequence by rationals and clear denominators. Centering automatically removes the constant offset of h. By continuity and the factor-two slack the required gap remains, and the cut budgets are unchanged. The integer text and all its window norms stay unchanged. This is an existence proof without a bound on template precision.

## 5. Finite certificates with trillions of starts

[BinaryExamples.lean](BinaryExamples.lean) instantiates the two-score proof using W=2⁴⁸, r=s=G=2²⁴ and integer coefficients. Every even start passes, every odd start fails and the centered window norm is constant. Each row uses its own signals and number of starts under the same budgets.

| Text values allowed | Threshold | Starts | Output intervals |
|---|---:|---:|---:|
| 0, 1 | 1/4096 | 5,864,056,422,400 | 2,932,028,211,200 |
| 0, 1 | 1/2 | 45,812,940,800 | 22,906,470,400 |
| 0, 1, 512 | 1/2 | 2,932,028,211,200 | 1,466,014,105,600 |

These are achieved counts. Optimality for those exact finite budgets is open. Checking the two profiles and their reduction to all windows does not require listing trillions of answers. No runtime claim for writing them is implied.

## Verification scope

* [BinaryYoung](BinaryYoung.lean) proves the reversed Young estimate and a one-level count on the actual integer text. [BinaryCubic](BinaryCubic.lean) proves the cubic inequality on marked windows. In the proof above use a mark for each distinct chosen endpoint in its level, with g=⌈1/|τ|⌉ in the Lean counting lemma. This g is independent of the scaling parameter in Section 3. The factor of two for shared endpoints and cutting into groups only changes constants.
* [BinaryAlternation](BinaryAlternation.lean) checks both signed numerator estimates on arbitrary finite integer sequences and Boolean outcomes. The shared-median argument, polynomial analysis of the normalizer, passage to real thresholds and the bounds from text compression in [the earlier variation proof](VARIATION.md) are written arguments. The integer counting proof uses a shared sample nearest the common mean.
* [BinaryChoice](BinaryChoice.lean) verifies the integer optimization after scaling. [BinaryMix](BinaryMix.lean) proves the window and template identities from the constructed samples. Its `Layout.certify` takes the two integer profile tests for a nonnegative rational threshold and proves all margin tests, output count and piece limits. Negative thresholds in the real construction use signed β. Clipping and restoring the budgets, real calibration, approximation by rationals and asymptotic constants are written proofs. The [build log](verification.log) lists the checked dependencies.
* [Independent integer checks](check_binary.py) cover 960 parameter choices, 1,200 signed estimates, 74 constructed signals (the `carriers` field) and 2,976 literal windows, including negative and zero thresholds. The short instances use directly calibrated coefficients and tractable sizes. Regenerate [the record](binary_checks.json) with `python3 -B check_binary.py`. The one-command verifier also includes it.
