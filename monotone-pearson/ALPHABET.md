# The number of amplitudes in sliding Pearson matching

[The threshold transition](BINARY.md) sharpens the nonzero-threshold bound on binary text. It also resolves the bounded-diameter case at equal window norms and when at most three text letters are available.

A binary text can have widely different window energies. This does not force an extra logarithm in the worst number of output intervals. In fact the template can use arbitrary real amplitudes, and even the spacing between text letters can be arbitrary.

## Main result

Use real sequences in the [separate-budget problem](ASYMMETRIC.md). The text has length W+n with 0≤n≤W, the template length W. Each is the concatenation of at most r and s arithmetic progressions respectively, with arbitrary jumps. Every window and the template are nonconstant. Let σᵢ be the norm of the centered window, ρᵢ its Pearson correlation, and K the number of maximal integer intervals of starts with ρᵢ>τ. Assume |ρᵢ−τ|≥1/G for every start and optionally max σᵢ/min σᵢ≤2^(H−1). Take all budgets to be positive integers. Omit H from a minimum if the ratio is unrestricted. Write

    F(d) = min{ W, rs, rG², sdG², G√(rsd) }.

**Finite alphabet.** With at most k+1 different text values,

    K = O(F(min{k,H})).

The bound is uniform in the real threshold. At τ=0 the maximum over signals and n is Θ(F(min{k,H})) for r≥8, s≥9, W≥4, G≥5. A ternary template suffices.

**Integer magnitude.** For integer text with |xⱼ|≤2^(B−1), use B in place of k. The same zero-threshold conclusion holds even if both sequences must be integers with this magnitude bound. If both the alphabet and magnitude limits apply, take d=min{k,B,H}. At fixed 0<|τ|<1 the magnitude result without the alphabet restriction remains sharp for B≥C_τ+4 log₂ G and sufficiently large r,s,G depending on τ.

**Occupied scales.** Divide the starts into consecutive groups of ⌊W/2⌋+1 starts, allowing a shorter final group. There are at most two. For each group take the lower median c of the samples shared by all its windows. Count the nonempty bins

    2ʲ ≤ |xₚ−c| < 2ʲ⁺¹,     j any integer,

over the union of the windows in this group. Zero distances are omitted. Let Q be an upper budget on the larger of the two counts. Then K=O(F(min{Q,H})). This is sharp at zero for Q≥1 under the ranges above. For **every fixed** 0<|τ|<1 it is sharp for Q≥2, W≥4 and r,s,G sufficiently large depending on τ. These are worst cases under a budget, without a requirement to use every bin. The fixed-threshold lower constants can depend on τ. The bounds on Q and on the alphabet have different meanings at nonzero thresholds. The construction with many occupied scales can use many letters per scale.

**Without text compression.** Even if the text is arbitrary and the s template pieces are only monotone, K=O(1+sG² min{Q,H}). The alphabet and integer magnitude corollaries still apply. In particular, neither the template amplitudes nor W enter the alphabet bound.

For instance take r=s=R, G=√R for square R, W=R², with no energy-ratio limit. The unrestricted maximum at zero is Θ(R²). On a binary text the maximum is Θ(R^(3/2)) for the same budgets. Arbitrarily increasing the separation of the letters cannot make up the difference.

## 1. Group geometry

Fix a group. Put z=x−c and let y be the centered, unit-norm template, zero outside its support. Write V(y) for its total variation including the two outer jumps, and aᵢ=σᵢρᵢ for its dot product with z at start i. At least W/4 samples of each window are on each weak side of c. If a window mean μ is at least c, the samples at or below c each contribute at least (μ−c)² to its centered energy. Use the samples at or above c in the other case. Thus W(μ−c)²≤4σᵢ². Its z energy lies between σᵢ² and 5σᵢ².

Assign a switching edge to the dyadic T with T/2 < max(σᵢ,σᵢ₊₁) ≤ T. For each used T take the interval hull of all starts in the group with σ≤T. The two endpoint windows overlap and cover **all** samples used by that hull. Thus their union has z energy at most 10T². In what follows we use the looser 72T². We never need all interior norms to be ≤T.

For M=max(σᵢ,σᵢ₊₁), the gap gives

    T/G < M |Δρ| ≤ |Δa| + |Δσ|.

The right inequality expands the difference with the denominator M and uses |ρ|≤1 on the smaller side. Consequently |Δa|≥T/(2G) or |Δσ|≥T/(2G). At zero the two dot products have opposite signs and |Δa|≥M/G, so the first test alone suffices.

## 2. One-sided bound by a single amplitude per level

For nonnegative fixed weights w₀,…,w_W of sum V>0, consider edges at level T on which

    Σⱼ wⱼ |zᵢ₊ⱼ| ≥ T/(2G).

Take the least magnitude u in the group satisfying 4GVu≥T. Such a sample must exist if any edge qualifies. Replacing every |z|<u by zero loses at most T/(4G) per edge. The ℓ¹ mass of the remaining samples in the hull is at most 72T²/u. By summing the weighted contributions over shifts, the number f(T) of qualifying edges satisfies

    f(T) u ≤ 288 G V T,      T ≤ 4 G V u.

Tag the level by the bin of u. For each tag take its largest **level** U, and write u(T) for the magnitude chosen at level T. For any level T with that tag we have U≤4GVu(U)≤8GVu(T), hence f(T) U ≤ 2304 G² V² T. The ratios T/U are distinct nonpositive powers of two for that tag and sum to at most two, independently of the gaps between occupied bins. The total is O(QG²V²).

For numerator edges take the absolute increments of the zero-extended template as weights. Indeed the forward difference of a sliding dot product is a dot product with this difference kernel up to sign. A monotone piece has zero-extended variation at most four times its norm. Adding over pieces and using Cauchy gives V≤4√s. For norm edges take unit weights at 0 and W only. Permute the outgoing coordinate to align the common samples, then use the contraction of orthogonal projection onto the mean-zero space. This gives |Δσ|≤|zᵢ−zᵢ₊W|. We obtain O(QsG²) numerator edges and **O(QG²)** norm edges.

This also proves the arbitrary-text assertion after taking the minimum with the [template-only energy bound](ASYMMETRIC.md). Its written proof uses just real inequalities.

## 3. The mixed bound

Now both inputs have arithmetic pieces. Let h be a single piece of y, zero extended, with length L and norm e. An arithmetic piece v of length l satisfies l‖v‖∞²≤4‖v‖₂² by the endpoint estimate in [the variation proof](VARIATION.md). In particular

    V(h) ≤ 8e/√L,      ‖h‖₁ ≤ √L e,      V(h) ‖h‖₁ ≤ 8e².

Intersect every text piece with the text covered by the level hull. Ignore empty and identically zero intersections. Group the resulting pieces v according to the bin [A,2A) of **their own** maximum absolute values. Since c is fixed across the group, there are at most Q possible bins. Let m_A count original text pieces entirely inside the group's text whose maximum has that bin. On every hull there are at most m_A+2 intersections in the bin, since at most two pieces are clipped. Also Σ_A m_A≤r. Using the endpoint estimate and V(v)≤4‖v‖∞ gives

    Σᵥ ‖v‖₁ ≤ Σᵥ 4‖v‖₂²/A ≤ 288 T²/A,
    Σᵥ V(v) ≤ 8A(m_A+2).

For this h and bin let f(T) be the sum of the variations of the pairwise correlations over the entire shift line, divided by T. Using only the hull edges can also suffice. Move the first difference to either factor of a correlation and sum absolute values. The two bounds are

    A f(T) ≤ 288 T V(h),       T f(T) ≤ 8 A(m_A+2) ‖h‖₁.

Their minimum sums geometrically, growing like T before the crossing and decaying like 1/T after it. Equivalently for U≥T,

    U f(T) f(U) ≤ 18432 T (m_A+2) e².

The [dyadic concentration lemma](BitConcentration.lean) at width zero gives (Σ_T f(T))²≤32·18432(m_A+2)e². To see the general lemma, suppose U f(T)f(U)≤P·2^a T for dyadic U≥T. Every prefix of levels times a tail starting a+1 steps past the last prefix level has product of masses ≤2P by two geometric series. Stop the prefix as soon as its mass exceeds a quarter of the total. Unless the total squared is ≤32P, the next tail has mass below a quarter. Thus a window of a+1 levels starting at the crossing contains at least half the total. For a=0 the diagonal product bound finishes the estimate.

Sum first over bins, then template pieces. Cauchy gives Σ_A √(m_A+2)≤√(Q(r+2Q)) and Σ_h e≤√s. Each numerator edge contributes at least 1/(2G) to the total normalized variation, so their count is

    O(G√(sQ(r+2Q))).

When Q≤r this is O(G√(rsQ)). The norm edges fit this last bound if rs≥QG². Otherwise use the [polynomial bound](MONOTONE.md) O(rs) on the entire output. When Q>r use min{rs,rG²}≤rG√s≤G√(rsQ). The [squared variation estimate](VARIATION.md) supplies O(rG²) independently of Q. The real-variable polynomial argument only needs a constant number of sign intervals per polynomial, using separate numerator signs before squaring. The arithmetic costs for finding those intervals are a separate matter.

Adding groups introduces at most one connecting edge. Taking the minimum with W and the [H-based estimates](ASYMMETRIC.md) proves the upper bounds. A (k+1)-letter text has Q≤k because c is a letter. For integer data of the stated magnitude all positive distances are between 1 and 2^B, so Q≤B+1≤2B.

## 4. Sharpness

At zero apply [the separate construction](ASYMMETRIC.md#2-the-zero-threshold-construction) with H replaced by the minimum of all imposed budgets H,k,B,Q. Call it d. The only possible text values are

    0, 1, 2, …, 2^(d−1)   (powers of two and zero).

The template uses −1,0,1. Since c belongs to the alphabet there are at most d distinct positive distances from c, regardless of which sample is selected. In particular the construction respects all imposed budgets simultaneously. The lower bound [in Lean](SeparateLower.lean) controls all five terms at once, within a factor 10000.

### Nonzero thresholds and occupied scales

Use [the grouped carrier](ASYMMETRIC.md#3-a-fixed-nonzero-threshold) with D₀=⌈1024/(|τ|(1−|τ|))⌉, the constant called D there. Let H′=min{H,Q} when Q≥8D₀. For 2≤Q<8D₀ set H′=1. Replace H by H′ in the construction. This loses only a threshold-dependent constant. The small-W single-hit case has at most two letters. Otherwise the text support has size at most (T+a)P<W/4 by the choice of C and W≥4Cam in that construction. Every shared set has a strict majority of zeros, so c=0.

Before integer rescaling the nonzero text values lie in two geometric ranges with endpoints λʲ and Uλʲ for 0≤j<T+a. The ratio in either range is bounded by

    λ^(T+a) ≤ exp(D₀+2H′/D₀)

because T=a+D₀²b and a≤H′b. Multiplying all values by a common positive number preserves ratios. Each range of ratio R meets at most 2+log₂ R bins. Thus there are at most 4+2(D₀+2H′/D₀)/ln 2 bins, at most Q when Q≥8D₀. For the other case H′=1 gives b=a, λ=1 and at most two bins. This proves the nonzero-threshold lower bound under Q. The number of distinct letters need not be this small.

### Nonzero thresholds and integer precision

Now impose B instead of Q. Use the same grouped carrier at H′=min{B,H}. Retain the open tuning interval of that proof. The gap before rounding is at least |τ|Γ/3≥|τ|/(48D₀⁴g)≥20/G. Here and below constants in O and Ω may depend on τ. Use the unscaled rational samples and round each to the nearest multiple of 1/N for an integer N=⌈C′_τ G⌉. Multiply through by N after rounding. The same value is rounded the same way everywhere, so no new cuts occur.

Each window has at most TP nonzeros and contains T blocks with D₀²A plateau samples per block of height at least 1 in the unscaled signal. Its squared centered norm is Ω(TP), since its support occupies less than half the window. The centered template has at most LP+Z=O(LP) nonzeros and squared norm at least PΣvₗ²=Ω(LP), since vₗ≥exp(−D₀). Consequently **both relative norm errors are O(1/N)** by contraction of centering. The distance between two normalized vectors is at most twice the relative perturbation of the original vector. Increasing C′_τ makes the score error at most 1/G. If λ=1 the text is exactly integral before rounding and all windows still have the same norm. Otherwise H′≥2 and the original ratio is at most √2 exp(H′/D₀) by the [carrier estimate](POSITIVE.md). It stays below 2^(H′−1) with sufficiently small relative error.

The spike and ripple multipliers U,α are O(G) because m≤g² and bm≤qg². The tuning amplitude is O(1). Indeed the untuned template energy Y₀ is O(LP) by α²q=O(b), and its tuned energy is at most Y₀/τ² by Cauchy applied to the unchanged baseline numerator. The added energy is Z times the tuning amplitude squared. Thus after scaling, all absolute sample values are

    O_τ(G² exp(2H′/D₀)) ≤ 2^(B−1)

for B≥C_τ+4 log₂ G with a sufficiently large constant. This removes a dependence on the total number of pieces from the required precision. Negative thresholds follow by negating the template.

## 5. Search work

The [exact search](BOX.md) for integer inputs and nonnegative rational thresholds already admits the corresponding expected work estimate Õ(r+s+F(min{Q,H})) in its exact arithmetic model. Q is used in the analysis and is not supplied to the algorithm. The search bound retains logarithmic factors even though the output bound removes them. To see this, let E be the energy used by that algorithm before its fixed per-group integer scaling. It uses the mean of the common samples, hence σ²≤E≤3σ². For each nonconstant window let M be its largest distance from the shared median. Then

    M²/5 ≤ E ≤ 3W M².

The maxima occupy at most Q bins. Each bin contributes O(1+log W) energy levels. Thus the number J of positive layers in the algorithm is O(min{H,Q(1+log W)}) even when the text amplitudes are arbitrarily far apart. Substituting this in the same Cauchy estimate for the packet costs gives the claimed work bound up to logarithmic factors. If sdG² is the smallest term then comparing with G√(rsd) gives that both terms are at most r, already covered by reading the input. The result concerns work in the stated model and explicit output. It provides no decision lower bound or measured speedup.

## Verification map

* [AlphabetAnchor](AlphabetAnchor.lean), [AlphabetSplit](AlphabetSplit.lean) and [AlphabetUpper](AlphabetUpper.lean) prove the zero-threshold template-only theorem for integer sequences. `outputsByAlphabet` takes m=k+1 text letters, s monotone pieces and the squared margin. It bounds the output by 1+851968 msG², with no energy or amplitude assumption. The formal proof picks a shared sample nearest the shared mean. It proves the required energy estimate with factor 26. The short-span `byBands` also accepts any supplied center satisfying that estimate and a partition of the nonzero distances into factor-two groups.
* [BitUpper](BitUpper.lean) gives a separate direct integer magnitude proof with 1+5632(a+2)sG² for |x|≤2^a. Its `localizeSwitches` gives a reduction to a+b+1 consecutive levels for two explicit variation budgets incorporating text and template exponents a,b. [BitFees](BitFees.lean) checks an alternative accounting for pieces first included in full, where their normalized cost halves on each subsequent level.
* [AlphabetCost](AlphabetCost.lean) checks the mixed summation from the two per-band inequalities through concentration and both Cauchy estimates. For rational inputs one can rescale the text by a power of two to make all used levels and bins integral, and clear denominators in the template and normalized variation costs together. Use the unnormalized centered template, with D its squared norm and E its piece energies. The certificate takes the local variation, energy and switch inequalities as hypotheses. Their derivation from arbitrary real arithmetic pieces is the written argument in Sections 1–3.
* [SeparateLower](SeparateLower.lean) proves the bounded-alphabet, bounded-magnitude lower construction at zero from the actual sequences. Nonzero calibration, extension to real data, the remaining variation arguments and the search analysis include written proofs. No single Lean statement certifies the entire asymptotic theorem.
* Run `python3 -B check_alphabet.py` to regenerate the [integer test record](alphabet_checks.json). It checks 5,494 signal pairs with thresholds, 33,780 windows, hulls, clipped pieces and repeated tags. Of the within-group switches, three require more than the numerator test. There are also 36 parameter checks and six grouped carrier examples. These finite checks use tractable constants and supplement the proofs.
