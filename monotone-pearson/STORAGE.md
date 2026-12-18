# How large must a universal binary text be?

[Universal threshold](UNIVERSAL.md) · [Finite construction](UniversalCommon.lean) · [Energy inequality](UniversalBound.lean) · [Rate calculator](storage_rate.py)

For the all-word problem, [the single-transition theorem](SWITCH.md) now gives the full optimality range of the upper construction, including every ρ≥0.177241 below 1/4. See also [the direct proof from one fifth](FIFTH.md) and [updated bounds](bank_rate.py). This note retains the near-saturation argument for a positive fraction of the words.

## 1. Exponential cost in the number of runs

For N consecutive Pearson decisions, count the constant runs r in the common binary text of length W+N−1. Let the template have at most k disjoint arithmetic pieces. No constraint on the values within each arithmetic piece is used for lower bounds. Fix θ strictly between −1 and 1. Use the [same parameters](UNIVERSAL.md) and require that the text realize every word at a ratio at least ρ. That is, for each word there is a template giving the requested decisions with margin at least γ=1/G, with common θ, k, W, text, γ and binary window energy lower bound M.

Write H₂(d)=−d log₂ d−(1−d) log₂(1−d), with zero terms defined by continuity, and set

    J(a) = 1−H₂((1−a)/2),             0≤a≤1.

For any fixed 0<ρ<1/4 and any such sequence with N,k,G→∞,

    liminf (log₂ r)/N ≥ J(√ρ)/2.                                      (1)

There exist sequences with

    limsup (log₂ r)/N ≤ limsup (log₂ W)/N ≤ J(2√ρ).                   (2)

The upper construction uses integer templates, W/2 ones in every window, and just two common numerical scores. Both bounds are of order ρ for small fixed ρ. The first controls the number of runs even if the uncompressed length is unrestricted. Since r≤W+N−1, a lower exponential bound on r also holds for W.

**Exact exponent near saturation.** At every fixed

    0.248 ≤ ρ < 1/4,

the right side of (1) can be replaced by **J(2√ρ)**. Thus the cost in (2) is optimal in the exponential rate, both for runs and for length. The interval is a sufficient range of this proof. No change of behavior at 0.248 is asserted. The lower bounds still hold if a text need only realize a positive fraction of the 2^N words in the near-saturation result, as explained in §6. The all-word requirement in the proof of (1) includes a specific subfamily.

The limits here allow the budgets and W to grow with N. For (2) the construction is given for every sufficiently large N, and one may first keep any strictly positive rate slack and then let it decrease along a diagonal sequence. The bounds are for the number of explicit runs and sites. A short program can describe a very long text, as the [implicit dictionary](universal_words.py) illustrates.

## 2. What a contrast forces, uniformly in N

Let x be the binary text and z=2x−1. Extend by its endpoint values in both directions. For a prescribed nonconstant word b of signs and a filter f on its N positions with Σ f=0 and b_d f_d≥0, put

    u_i=Σ_d f_d z_{i+d},            Z=projection of u on the template piece space.

Only the coordinates in the template interval are projected. Suppose ‖f‖₁ and the sum of absolute partial sums of f are bounded by constants independent of N. The constants may depend on an auxiliary scale fixed before taking limits. Then u has bounded interval sums by differencing f's primitive. If y is the centered unit template, summation by parts on each piece gives ‖Z‖₁=O(k) as in [the threshold proof](UNIVERSAL.md#5-passing-to-correlations).

Under the hypotheses of (1), M/k→∞. At a change of decision one of the scores tends to θ by the one-step bound. Use **that** window's centered unit vector for the orthogonal decomposition of y. Its entries are bounded by 1/√M. The baseline error in the lower estimate for ⟨y,Z⟩ is O(1/√M), since each change of the square root of a window's centered energy has magnitude at most 1/√M, and summation by parts uses the absolute partial sums of f. This gives, uniformly in the word and its length,

    ‖Z‖ ≥ √(2ρ k) ‖f‖₁ − o(√k).                                       (3)

Indeed ⟨y,Z⟩ is bounded above by (√(1−θ²)+o(1))‖Z‖+o(√k) and below by 2γ√M ‖f‖₁−O(1/√M). There is no need to place all N scores near θ.

## 3. A lower bound for every positive ratio

Use n=floor(N/2) and independent uniform signs s_i. Ask for decisions (s_i,−s_i) on the successive pairs, extending arbitrarily if necessary. Use f=(s_i,−s_i)/n and zero on a leftover site. Its absolute mass is two and the absolute partial sums total one. By (3) at least one unit affine piece must have filtered product at least 2√(2ρ)−o(1) in absolute value.

The piece length is bounded by a constant depending only on ρ. Each interval sum of u has magnitude at most two, hence the norm of the projection on a length-l piece is at most √(192/l) by summation by parts. For any fixed such length there are at most 1+(N+l)(r−1) candidate input blocks. Sliding the block by one changes the contents only if one of its sites crosses a run boundary. For each length take a finite ε-net for the unit sphere of affine vectors, independently of N. The projection norm is uniformly bounded, so using this net loses O(ε).

For a fixed block and unit vector the output is the mean of n signed independent terms s_i c_i, |c_i|≤2√2 by the [sharp lag-one theorem](SHARP_LAG.md) applied to a signed text. For any 0<a<√ρ the probability of reaching 2√2 a in absolute value is at most 2·2^(−n J(a)). Indeed the moment generating function of each term after division by 2√2 is at most cosh(t). Optimizing exp(−nta)cosh(t)^n gives this bound for either sign. A union bound over lengths, candidate blocks and the net gives (1) by taking ε sufficiently small and a up to √ρ.

## 4. A text attaining the upper rate

Choose a rational a with 2√ρ<a<1. For every ε>0 there is a dictionary C of at most 2^((J(a)+ε)N) sign words whose convex hull contains the entire cube [−a,a]^N.

Here is an elementary proof. Fix a'>a close enough that J(a')<J(a)+ε/2. For a vector v of absolute sum one, flip exactly floor(N(1−a')/2) coordinates of its sign vector, chosen uniformly. The expected flipped absolute weight is at most (1−a')/2. Markov's inequality leaves a fixed positive probability that the resulting dot product is at least (a+a')/2. Thus a uniform random sign word has probability at least 2^(−(J(a')+o(1))N) of doing so, by the binomial coefficient estimate. With floor(2^((J(a)+ε)N)) independent choices, the failure probability in that direction is doubly exponentially small. Take a fixed-radius net of the absolute-sum unit sphere with radius below (a'−a)/2. A grid of exp(O(N log N)) points suffices. The union bound and continuity give support at least a in all directions. Separation gives the cube inclusion.

For each target b, express ab as a convex combination of at most N+1 members c_j of C with rational weights λ_j. This follows by eliminating affine dependencies, since the resulting independent system is rational. Choose B=N². For each c_j in the combination set m_j=ceil(Bλ_j), omitting zero weights. Use m_j separate pairs of opposite pulses, each of height Bλ_j/m_j in magnitude. There are at most B+N+1 pairs, their summed response is Ba b, and their total energy is at most 2B. The text need only contain B copies of the N-bit block for each dictionary member together with B copies of its complement, converted to 0,1. Put the plus pulse at the start of a copy and the minus pulse at the start of its complement. A length-N sequence of probes reads the two blocks at matching offsets.

Make the energy exactly 2B by adding up to four pairs of opposite pulses on constant zero text with N sites of clearance. Half the missing energy is a nonnegative rational and is a sum of four rational squares by clearing a squared denominator and using [Lagrange's theorem](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/SumFourSquares.html). All active templates are centered. The piece budget including zero gaps is at most 4B+O(N). Balance and calibrate with plateaus as in [the universal construction](UNIVERSAL.md#2-one-exact-text-for-all-words), enlarging W by at most a polynomial factor. The required active coefficient is shared because the norms and the two scores are shared. Rational approximation of the common coefficients followed by clearing denominators preserves both score levels. The achieved ratio approaches a²/4. Take a down to 2√ρ and ε to zero. This proves (2).

## 5. A near-optimal template forces a large block of correlations

Take a fixed h≥2 and a much larger fixed L. A uniformly chosen length-N sign word b has asymptotically uniform empirical frequencies for every fixed block size, with cyclic indexing. For each specified block the variance of its frequency is O(1/N), by counting overlapping pairs. For the following argument restrict to words with deviation at most N^(−1/4) in all frequencies up to a fixed size larger than 4L+4h+4. The proportion tends to one.

On the cyclic word define the filter

    f_d = [b_d − (1/h²) Σ_{0≤j,t<h} b_{d+j−t}]/N.

Its signs are compatible with b, its mass is zero and ‖f‖₁=1−1/h+o(1) by the frequency condition. Its partial sums have absolute sum at most 2h, since any partial interval compared with a cyclic shift by less than h has at most 2h differing sites. Consequently the u of §2 has interval sums bounded by 4h.

Let P be the largest energy of any block of 2L sites of u on the extended text. Apply [the sliding energy bound](UNIVERSAL.md#3-a-sliding-energy-estimate) to the projection direction, with A=4h and T=48A²/L. Together with (3), this implies

    P ≥ 4ρ(1−1/h)² − 1536 h²/L − o(1).                              (4)

Define unfiltered correlations v_i=Σ_d b_d z_{i+d}/N. Up to an error O(h/N) at each position, u_i equals the centered average difference of §4 of [the threshold proof](UNIVERSAL.md) applied to v at i−h. Indeed wrapping an index on the cyclic b changes at most h terms of each translated sum. By contraction, some block of D=2L+2h consecutive values of v has energy at least the right side of (4), with another o(1) error. All constants are fixed as N increases.

Choose a position of maximum absolute v in this block, and let X be the corresponding length-N signed text substring, negated if needed to give positive correlation. Each block entry at relative displacement j now equals, up to the common sign and O(D/N),

    (1/N) Σ_i X_i b_{i−j}.

Thus a single substring has a whole vector of correlations with neighboring shifts of the target. There are at most 2(1+(N−1)(r−1)) choices of X, including the two signs and allowing extension past both ends. There are D choices for the position of the maximum within the block.

## 6. Why counting just the nearest substring would lose information

Suppose the text realizes at least a fixed positive fraction of all words. Restrict to the high-frequency-accuracy words of §5. Group them by their associated X, the position of the maximum, and the empirical table of

    (X_i, b_{i−D}, …, b_i, …, b_{i+D}).

For fixed D the number of tables is polynomial in N. If a subsequence has (log₂ r)/N→R<1, some class has size at least 2^((1−R−o(1))N). Choose a further subsequence whose table converges. Write (X,B_{−D},…,B_D) for the limiting distribution. The B variables alone are independent uniform signs. X is a sign with an otherwise arbitrary joint distribution with them.

Let J₀ be the set of D relative indices used in the table for the correlations, including zero, and put

    u_j = E[X B_j],      q=u₀=max_{j∈J₀} |u_j|,      t²=Σ_{j∈J₀} u_j².

Here J₀ can be fixed along the subsequence, reversing the relative indices in §5. We have t≤1 by orthogonality and t²≥4ρ(1−1/h)²−1536 h²/L by (4).

Write H for entropy with natural logarithms. Both conditional entropies

    H(B₀ | X, B_j for j∈J₀, j<0),        H(B₀ | X, B_j for j∈J₀, j>0)

are at least (1−R) ln 2. Indeed, take the uniform distribution on the class, apply the entropy chain rule to its word from left to right, retain only the displayed past coordinates, and supply the fixed substring bit X_i. At most D boundary positions need the crude ln 2 bound. Averaging over i and dropping the index from the conditioning can only increase entropy. The class table is exactly the resulting empirical law. Pass to the limit. Reading in the other direction proves the second assertion.

The following finite lemma shows that if t≥1991/2000, at least one of these two entropies is at most

    Hbin((1−t)/2),            Hbin(d)=−d ln d−(1−d)ln(1−d).

This would follow from ordinary Hamming ball counting with q in place of t. That weaker result would leave a gap because the other correlations might be small individually but useful together. The proof charges the extra correlations against the entropy of the errors.

### Locating a dominant coordinate

Put a_j=u_j/t, F=Σ a_j B_j, α=q/t and b₄=Σ a_j⁴. Then E[XF]=t and E|F|≥t. Expanding moments of independent signs gives

    E F²=1,      E F⁴=3−2b₄,      E F⁶=15−30b₄+16Σ a_j⁶ ≤15−14b₄.

Use Cauchy–Schwarz with the two factors |F|−1 and (|F|+1)(F²−1). The expected square of the first is at most 2(1−t). For the second it is at most 2 E[(F²+1)(F²−1)²]≤24(1−b₄). The expected product is 2(1−b₄). Hence α²≥b₄≥1−12(1−t). This is a quantitative first-level concentration argument. For the classical theory see [Friedgut, Kalai and Naor](https://www.ma.huji.ac.il/~kalai/fkn.pdf).

Write F=α B₀+Z. Averaging over B₀ gives E|F|=α+E[(|Z|−α)₊]. Since (x−α)₊≤x²/(4α) for x≥0, we get t≤(3α²+1)/(4α). This last function is increasing for α>1/√3. Its value at 0.99 is less than 1991/2000. Thus α>0.99. Sharpen once using

    (x−α)₊ ≤ 27 x⁴/(256 α³),       E Z⁴≤3(1−α²)².

The pointwise bound follows by maximizing (x−α)/x⁴. Therefore α≥t−1/5000 and q=tα>0.99.

### Entropy loss from the other coordinates

Set d=(1−q)/2≤1/200 and s=t²−q². If d=0 or s=0 the claim follows immediately by conditioning on X. Otherwise choose the past or future side with larger squared sum s'≥s/2 and write

    Z = Σ_{j on this side} u_j B_j / √s',        e = 1_{X≠B₀}.

Then E Z²=1, E Z⁴≤3, E[XZ]=√s' and E[B₀Z]=0. Given X and the bits on this side, write p for the conditional probability of e=1. Since 2eX=X−B₀,

    E[(p−d) XZ] = q√s'/2.

The deficit in the corresponding conditional entropy from Hbin(d) equals E KL(p||d) for Bernoulli variables. The second derivative of KL at u is 1/[u(1−u)]≥1/u. Integrating the second derivative and using Jensen with weight 2(1−v) on 0≤v≤1 gives

    KL(p||d) ≥ 3(p−d)²/[2(2d+p)].

This remains valid at endpoints by continuity. Weighted Cauchy–Schwarz, and then the covariance bound E[p Z²]≤d+√(2d(1−d)), yield

    E KL(p||d) ≥ 3 q² s / [16(3d+√(2d(1−d)))].                     (5)

For 0<d≤1/200 this is at least s Hbin(d)/[4d(1−d)]. To check the constants, Hbin(d)≤d(1+ln(1/d)) and both d and √d times 1+ln(1/d) increase on this interval. Accordingly

    4(3d+√(2d))(1+ln(1/d)) ≤ 4(3/200+1/10)(1+ln 200)
                            < 3(99/100)²(199/200) ≤ 3q²(1−d).

Finally the function u↦Hbin((1−√u)/2) is concave on [0,1]. Its derivative is −atanh(√u)/(2√u), decreasing by the positive power series for atanh. Interpolating between u=q² and u=1 shows

    Hbin((1−t)/2) ≥ Hbin(d) [1−s/(1−q²)].

Combining this with (5) proves the conditional entropy lemma.

### Conclusion

For fixed ρ≥0.248, choose h large and L sufficiently large relative to h² so that the lower bound on t exceeds 1991/2000. This is possible because √(4·0.248)>1991/2000. We obtain R≥J(t). Taking h→∞ and L/h²→∞ proves R≥J(2√ρ). This use of arbitrarily large fixed auxiliary parameters requires no control of tables of growing dimension at a single N.

The argument proves an asymptotic storage cost for the explicit input. It does not bound the bit length of a succinct generation rule or the time required to process a compressed description. The probabilistic, entropy and rate arguments use written proofs. The discrete sliding estimate and the finite score construction are formalized separately.

### What is machine-checked

[EntropyMoment](EntropyMoment.lean) proves the finite second-order concentration inequality used in §6. Equivalently one may use F−X and (F+X)(F²−1) in the Cauchy–Schwarz step, since E[XF]=t. Its hypothesis is the upper bound on the sixth-order expression, obtained in the text by expanding the independent signs. [EntropyCharge](EntropyCharge.lean), [EntropyVariance](EntropyVariance.lean) and [EntropyDeficit](EntropyDeficit.lean) prove the weighted sum and covariance steps of (5) on finite tables after clearing denominators. In that statement the predictor includes the sign X. Its second moment need not be one. One may therefore use the unnormalized sum of the signed predictors. The hypotheses include the pointwise divergence bound and fourth-moment inequality. They are justified by the written Jensen and sign-moment arguments. Rational inputs and rational upper or lower approximations give the displayed versions by continuity, or one may use the same polynomial inequalities directly over the reals.

[The independent checker](check_storage.py) uses rational inequalities for the cutoff, a finite exponential sum for ln 200<5.3, 625 small moment expansions and rational enclosures of the reported decimal exponents. [Example results](storage_checks.json). It does not enumerate all texts or verify the entropy chain rule in Lean.
