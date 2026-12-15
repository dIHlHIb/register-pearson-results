# How many intervals can a compressed template match?

For finite alphabets, bounded integer magnitudes and occupied amplitude scales, see [The number of amplitudes in sliding Pearson matching](ALPHABET.md). These restrictions can reduce the worst-case count even without restricting the window energy ratio.

## Independent budgets

Slide a template of W samples over a text of length W+n, 0≤n≤W. Both sequences are integer valued. Adjacent arithmetic pieces may have arbitrary jumps. Give the text a budget of r pieces and the template a separate budget of s pieces. All windows and the template are nonconstant. For start i let σᵢ be the Euclidean norm of the centered window and ρᵢ its Pearson correlation with the template. Assume

    max σᵢ / min σᵢ ≤ 2^(H−1),       |ρᵢ−τ| ≥ 1/G  at every start.

We report the maximal consecutive intervals of integer starts with ρᵢ>τ. The worst case is over the sequences **and n**. All five budgets r,s,W,H,G are integers.

**Theorem.** At τ=0, for r≥8, s≥9, W≥4, H≥1 and G≥5 the maximum number of output intervals is

    Θ(min{ W, rs, rG², sHG², G√(rsH) }).

For each fixed real −1<τ<1 the same order holds for r,s,G above constants depending only on τ, with W≥4, H≥1. Lower-bound constants may depend on τ. Piecewise constant integer sequences already suffice for the lower bounds. There is no bound on their amplitudes.

**A bound with no text compression at all.** For an arbitrary integer text and a template composed of s monotone pieces, under the same length, energy and gap conditions, the number is O(sHG²). The pieces can be nonlinear and can have different orientations. This sharpening is relevant when r exceeds sHG². With a single budget on r+s it is invisible. For example, at fixed H,G the worst-case number stays bounded as the text complexity and W grow if s remains bounded. This controls output volume, not the time needed to read an uncompressed text.

### Scope of the formal proofs

* [AsymmetricUpper](AsymmetricUpper.lean) proves the template-only bound directly from the finite sequences, including centering, energy levels, endpoint transitions and both signs of a rational threshold. [PatternPieces](PatternPieces.lean) defines monotonicity on each piece. The TV version also works without specifying pieces.
* [SeparateLower](SeparateLower.lean) proves an existential lower bound within a factor 10,000 at zero, for all five integer budgets in the stated ranges. It supplies actual sequences, cut limits, a squared gap certificate, a norm-ratio bound and the interval count for the given W. [SeparateScale](SeparateScale.lean) expresses the square-root comparison by squaring nonnegative quantities.
* The other upper bounds use the earlier polynomial and variation arguments. The extension to arbitrary fixed nonzero thresholds uses the estimates below and [finite integer certificates](GroupedCarrier.lean). The real-valued parameter and calibration argument is a written proof. There is no single Lean proof of the full asymptotic statement.

## 1. An upper bound from the template alone

The argument below also explains why counting threshold switches rather than summing the scores matters. Write y for the centered unit-norm template in this section, extended by zero. Put

    T(y) = Σ_j |yⱼ−yⱼ₋₁|.

The sum includes both outer boundaries. A monotone piece has zero-extended total variation at most twice the sum of its two endpoint magnitudes, hence at most four times its Euclidean norm, even for a singleton. Extending pieces separately and adding cannot decrease this upper bound. Cauchy–Schwarz gives T(y)²≤16s.

### A local estimate

Take any interval of starts [l,r′] of span at most W/2 with both endpoint norms at most 2A. Center all text samples used there by the mean of the **first** window. Call this text z. The first and last windows share at least W/2 positions. On the shared positions the squared difference of their means is at most twice the sum of the two squared centered deviations, point by point. Consequently W times the squared mean difference is at most 4(σₗ²+σᵣ′²). The last window, now centered by the first mean, has squared norm at most 2σᵣ′²+8(σₗ²+σᵣ′²). Together the two windows cover all the needed samples. Thus

    F = Σ zⱼ² ≤ 10(σₗ²+σᵣ′²) ≤ 80A².

Consider **any subinterval** of these starts on which σᵢ≥A. Set aᵢ=σᵢρᵢ. This is the dot product of the shifted z with y. The first difference of a is the correlation with the signed first difference of the zero-extended template. For dⱼ=yⱼ₋₁−yⱼ,

    Σᵢ (Δaᵢ)² = Σᵢ (Σⱼ dⱼ zᵢ₊ⱼ)² ≤ T(y)² F.

Indeed, in each square use Cauchy–Schwarz with weights |dⱼ|. Summing over shifts charges each shifted copy at most F. This is the ℓ¹ by ℓ² case of Young's convolution inequality. It uses the energy of the whole text fragment once. Splitting it into r pieces and adding their norms would lose the desired independence from r.

Also Σᵢ |Δσᵢ²|≤6F. For a single slide with departing sample u, arriving sample v and window sums S,S′, the raw square sums differ by at most u²+v². The change in the mean correction has magnitude |(u−v)(S+S′)|/W. Each term satisfies 2|uS|≤Wu²+F by summing 2|uz|≤u²+z², and likewise for the other three products. This gives 2(u²+v²)+2F/W per slide. Each sample departs at most once and arrives at most once, and there are at most W slides.

For τ≥0, at a switch call the high window h and the low window l′. If σₗ′²−σₕ²≤σₕ²/G, then aₗ′≤τσₕ. This holds immediately for nonpositive aₗ′. Otherwise use aₗ′≤(τ−1/G)σₗ′ and (τ−1/G)√(1+1/G)≤τ for 1/G≤τ≤1. Thus aₕ−aₗ′≥σₕ/G. At every switch we therefore have

    A² ≤ G |Δσ²| + G² (Δa)².

For τ<0 negate the template and exchange the two outcomes. The margin excludes equality. Summing gives at most B=80(6G+G²T(y)²) switches in this subinterval. In particular, the argument still works when the low side is only known to have nonpositive covariance. In fact when 0≤τ<1/G it suffices to have ρ≤0 or ρ≥τ+1/G. At τ=0 only the positive side then needs any separation. In the integer proof the numerator and denominator are both scaled by six, so this relaxed condition follows directly from `Gap` or nonpositive covariance.

### Energy levels without assuming contiguous sublevel sets

Cut the starts into two pieces of span at most W/2, leaving at most one connecting edge. Let A₀=min σᵢ. Consider a piece with endpoint norms at most 2ᵏ A₀ and all norms at least A₀, initially k=H−1. **No upper bound on interior norms is needed for the recursion.**

For k=0 the local estimate applies. Otherwise find the first and last starts with norm at most 2ᵏ⁻¹ A₀. If there are none, apply the local estimate to the whole piece with A=2ᵏ⁻¹ A₀. If there are such starts, apply it separately to the remaining prefix and suffix, using the outer endpoints for F and the lower bound A on each subinterval. Charge at most two boundary edges. Recurse only on the interval from the first to the last of these low starts, decreasing k by one. Interior excursions to very high norms do not affect the induction.

The result is at most 4H(B+1)+1 switches. There are at most 2H(B+1)+1 high intervals for the nonnegative comparison. The corresponding complement may add one. [YoungSum](YoungSum.lean) · [TemplateTV](TemplateTV.lean) · [WindowTV](WindowTV.lean) · [MarginChange](MarginChange.lean) · [TemplateBound](TemplateBound.lean) · [BlockCenter](BlockCenter.lean) · [SubBlock](SubBlock.lean) · [NormLayers](NormLayers.lean)

The other terms are immediate from the length bound, [the local polynomial decomposition](MONOTONE.md) and [the two variation estimates](VARIATION.md). In the last estimate the additional term H√s is at most √(rsH) when H≤r. When H>r use min{rs,rG²}≤rG√s≤G√(rsH).

## 2. The zero-threshold construction

The coherence construction in [JOINT](JOINT.md) admits a different allocation of the two piece budgets. Put

    t=⌊s/9⌋,   h=max(1,H−3),   g=⌊G/5⌋,
    a=min{⌊r/8⌋,⌊W/4⌋,t h g²},     b=⌈a/h⌉,
    m=min{t,g²,⌊√(tg²/b)⌋,⌊W/(4a)⌋},     q=⌈bm/g²⌉.

The cap thg² ensures b≤tg² even if the text budget is huge. Thus m≥1. Also 1≤q≤b≤a and qm≤bm²/g²+m≤2t. Write P=2m, n=aP−1. We have W≥4am≥(a+q)P.

Use a template whose final qP samples alternate +1,−1 reading backwards from the last sample. All other entries are zero. The text is zero except at these positions, indexed from zero.

| Position | Value | Range |
|---|---:|---|
| jP−1 | 1 | 1≤j<b |
| W−1+jP | 2^⌊max(j,0)/b⌋ | 1−q≤j<a |

At most 6a+1 text pieces and 4qm+1 template pieces are needed, within the budgets. At a start i=jP+u, 0≤u<P, exactly the last q pulses of the second train meet the template. They have the same sign in the dot product, with magnitude at least qA/2 for A=2^⌊j/b⌋. The sign is positive for even i. The template sums to zero. The output consists of am singletons.

For j<b the window contains b+q−1 unit pulses. For j≥b it contains the complete previous group of b pulses of height A/2. Summing backwards by groups gives raw squared norm at most 3bA², including at most q−1 preliminary pulses. A partially filled final group can only decrease that upper bound. At most a+q≤W/2 entries are nonzero, so centering preserves at least half the energy. Hence

    bA²/8 ≤ σᵢ² ≤ 3bA²,       ρᵢ² ≥ q/(24bm) ≥ 1/(24g²) ≥ 1/G².

If b=a every window has the same multiset. Otherwise h>1, and the largest exponent is at most h−1. The squared norm ratio is at most 24·4^(h−1)≤4^(H−1). [CoherentMass](CoherentMass.lean) · [CoherentGap](CoherentGap.lean) · [CoherentSharp](CoherentSharp.lean) · [SeparatePower](SeparatePower.lean)

To check the minimum, put K=am. Always s≤18t, H≤4h and G≤10g. A width constraint attaining either minimum gives W≤8K. If a=thg² we have sHG²≤7200K. Otherwise take r≤16a. If m=t or m=g² this gives rs≤288K or rG²≤1600K respectively. The remaining case has tg²<b(m+1)². For b=1 this contradicts m<t and m<g². For b≥2 the ceiling gives Hb≤8a. Thus Htg²≤32am². Multiplying by the remaining factors gives rsHG²≤921600K². The larger uniform constant in the formal theorem is convenient. [SeparateChoice](SeparateChoice.lean) selects the largest feasible m directly, avoiding real square roots.

## 3. A fixed nonzero threshold

We describe the changes needed in the [carrier construction](POSITIVE.md), whose ungrouped base may use too many template pieces when the text has a much larger budget. First take 0<τ<1. All constants below are deliberately generous. Set

    D=⌈1024/(τ(1−τ))⌉,   C=100(D²+1)³.

Require r≥8C, s≥9C, G≥⌈2000D⁴/τ⌉. For W<4C a single hit suffices up to a constant. Take n=0 and identical nonconstant two-piece signals. Otherwise use Section 2 on the scaled budgets

    ⌊r/C⌋,   ⌊s/C⌋,   ⌊W/C⌋,   H,   ⌊τG/(200D⁴)⌋.

Write a,b,m,q,g for the resulting parameters. These scalings reduce each term of the minimum by at most a factor depending only on τ. Use a rounds in the notation of [POSITIVE](POSITIVE.md), with

    A=2m,  B=D²A,  P=A+B,  U=⌈√(DA)⌉,  α=⌈√(b/q)⌉,
    L=D²b,  T=a+L,  Z=D²LP,   λ=1 if b=a and 1+1/(Db) otherwise.

In particular W≥4Cam covers (T+a)P+Z. Use exactly the spike, plateau and inserted-zero layout of that construction. On the template side the last L blocks each have a base height, with a ripple α(−1)ᵏ on the first A positions of each of the q most recent blocks in reverse order. Replace the geometric base by

    vₗ = λ^(−b⌊l/b⌋),   0≤l<L.

In the two equal-length tuning sections use −PΣvₗ/Z plus and minus the tuning parameter. The template is still centered. Every group of b consecutive blocks has the same base height. The base therefore costs at most D² pieces. The formal `Pieces` predicate counts changes, so k allowed changes give at most k+1 constant pieces. The text uses at most 6(T+a)+3 pieces and the template at most 6+D²+qP pieces, within r and s by 6a+1≤⌊r/C⌋ and 4qm+1≤⌊s/C⌋. [CarrierCuts](CarrierCuts.lean) and [GroupedCarrier](GroupedCarrier.lean) use the changes of the base sequence as a separate cut budget.

### Rechecking calibration

Let Qⱼ=Σₗ₌₀…ⱼ₋₁ λ^(−2l) and Sⱼ=Σₗ₌₀…ⱼ₋₁ λ^(−l). As in the original construction, divide each window by its current spike scale before computing its moments. For phase parameter d between 0 and B, the age-l block contributes

    λ^(−l) (U+B/λ+d(1−1/λ)) vₗ

to the base dot product. Thus the old base dot product C(d) is multiplied by the same factor at every phase,

    (Σₗ λ^(−l)vₗ) / Q_L ∈ [1, 1+2/D].

Indeed 1≤vₗ/λ^(−l)≤λᵇ≤exp(1/D)≤1+2/D. The text variance X(d), the ripple term and the ratio C′(0)/C(0) are unchanged. In particular the tangent inequality that rules out false valleys in the late phases is unchanged. Here C(d) denotes the dot product, distinct from the fixed budget multiplier C.

At zero tuning the template energy is

    Y₀ = PΣvₗ² + α²qA + (PΣvₗ)²/Z.

It is at most (1+2/D)² times the ungrouped value. The baseline correlation is therefore at least (1−10/D)/(1+2/D)≥1−12/D. With the grouped C(0), the relative dip Γ=α U S_q/C(0) lies between √(q/(bm))/(16D⁴) and 1/D. Choose the tuning parameter so the new baseline is τ/(1−δ) for some Γ/3<δ<2Γ/3. The untuned lower bound exceeds this target by the choice of D. The energy changes continuously and strictly increases with positive tuning, so a rational tuning in this open range exists.

The early even phases and all late phases lie at least τΓ/3 above the threshold. The odd early phases have relative decrement Γ and lie at least τΓ/3 below. Since bm≤qg² and g≤τG/(1000D⁴), this margin exceeds 1/G. The text norm bound is unchanged. Clear denominators separately in the two signals. This yields am+1 output intervals. Negating the template yields am intervals at threshold −τ. The upper bound for the negative comparison uses the same sign reversal, with no equality ambiguities under the gap assumption.

## 4. Search complexity and checks

For nonnegative rational thresholds the existing [gap-sensitive search](BOX.md) has expected work within logarithmic factors of the input term plus the five-term bound, in its stated arithmetic model. Indeed when sHG² is the new minimum, comparison with G√(rsH) implies sHG²≤r. Then G√(rsH)≤r as well. Thus the new term matters for actual output volume even where it does not reduce the total bound including the input. The examples give lower bounds for writing the output explicitly. They give no corresponding decision lower bound.

Run `python3 -B check_separate.py` to regenerate the [test record](separate_checks.json). The tests cover 13,750 budget choices, 184 zero-threshold signals with 31,506 window checks and 20 grouped examples with both signs of the threshold. The small grouped instances also check 960 windows literally. The grouped tests use tractable choices satisfying the integer guards. They do not expand the large sufficient constants of Section 3. The one-command verifier at the repository root includes these tests.
