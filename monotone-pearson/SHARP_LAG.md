# Exact change over any lag, and rigidity of the whole path

[Universal Lean upper bound](SharpBound.lean) · [Equality family](SharpExact.lean) · [Integer checks](check_sharp_lag.py) · [Prescribed curves](TRACES.md)

## The answer

Let x be a binary text, with no limit on its number of runs. Let y have k consecutive arithmetic pieces and squared norm E. Put F(i)=Σ_j y(j)x(i+j). For every positive integer h and every valid pair of starts,

    |F(i+h)−F(i)|² ≤ k E K(h)²,       K(h)² = 16h³/(9h²−1).        (1)

This is sharp for **each k≥1 and each h≥1**. The same upper bound holds for text entries in [0,1]. At h=1 it gives 2, at h=2 it gives 128/35, and K(h)²/h decreases to 16/9. The window length is free. The bound holds simultaneously for all lags in an input.

For a centered template and equal centered window energies M, divide (1) by ME to get the corresponding bound on Pearson scores. If the window energies vary, [the normalization estimate](TRACES.md) adds at most min(√M,h/√M) to K(h)√k in the bound for √M times the absolute score change, where M is now the minimum of the two window energies.

**All intermediate shifts are fixed at equality.** For h≥2, equality with positive energy requires length 3h on each piece. The two signals are forced up to the symmetries described in §3. More generally, for R=K(h)√(kE)>0, let

    D = R−|F(i+h)−F(i)|,
    g(t) = F(i+t)−(1−t/h)F(i)−(t/h)F(i+h),       0≤t≤h.

Then

    max |g| ≤ 128 D,                  B(g) ≤ 128 √(D R)/K(h).       (2)

Here B is the multiscale difference sum of [the trace theorem](TRACES.md). Both exponents of D are best possible uniformly in the lag, as shown below. The constants 128 are convenient. Their optimality is open. The path estimates apply directly to the unnormalized profile, and to correlations after the common scaling when the window energies agree.

## 1. An attaining family

Repeat k times the integer template ramp y(j)=2j+1−3h for j=0,…,3h−1. Use the repeated binary text consisting of h zeros followed by 2h ones per cell and append h zeros. Then W=3hk, each window has 2hk ones, the template has sum zero, and

    V = 2kh/3,     E = kh(9h²−1),     F(t) = 2kh(h−2t),    0≤t≤h.

Indeed the ones in each cell select the 2h template sites starting at h−t. This gives the claimed arithmetic progression by summation. Its endpoints give equality in (1), and the correlation curve is exactly

    √6 h (1−2t/h) / √(9h²−1).

In the equal-energy model this settles the normalized cost of the prescribed samples p(t)=t/h. Among realizations r=a+λp with λ>0, the largest λ√M/√k is exactly K(h), using a sign reversal if needed. This is a statement about the full trace even though the upper bound uses just its two endpoints.

## 2. Upper bound

Translate i to zero. Work first with one affine piece of length n and norm e. Write A for its contribution to F(h)−F(0). For 2n≤3h, Cauchy–Schwarz gives A²≤ne², strictly below the proposed coefficient for nonzero e. Assume 2n≥3h, so n≥2. By replacing y or complementing the text if necessary, we may take y nondecreasing and A nonnegative.

### Only two partial sums are needed

Expand A. The first h coefficients of the text are the negatives of the first h template entries. The middle n−h coefficients are −h times the template slope and are nonpositive. The last h coefficients are the final h template entries. Dropping the nonpositive middle, and placing any selected entries at the favorable end of each boundary, shows

    A ≤ sum of the last v entries of y − sum of the first u entries of y,

for some integers u,v between 0 and h. This remains valid if the two parts of the **template** overlap. For bounded real text one can first maximize over all bit choices. Put

    d=v−u,       Y=u(n−u)+v(n−v).

The signed endpoint test has mass d and centered moment Y with weights 2j+1−n. Projection onto constants and linear functions, followed by Cauchy–Schwarz, gives

    A² ≤ e² · [(n²−1)d²+3Y²]/[n(n²−1)].                            (3)

For example write y(j)=a+sj and c=2a+(n−1)s. Twice the endpoint test equals cd+sY and 12e²=n[3c²+(n²−1)s²]. The difference after clearing the resulting quadratic inequality is a square.

### Intermediate lengths

For 3h≤2n≤4h, we have 2Y≤n²−d² by (n−u−v)²≥0. Also d²≤h²≤4n²/9. Hence

    4[(n²−1)d²+3Y²] ≤ 4n²d²+3(n²−d²)² ≤ 3n⁴.

The coefficient in (3) is at most 3n³/[4(n²−1)]. This is increasing for n≥2, so it is at most 6h³/(4h²−1)≤K(h)². For h≥2 this last ratio to K(h)² is at most 7/8.

### Long lengths

For n≥2h write b=h−u, c'=h−v, w=|d| and Y₀=2h(n−h). Then

    Y₀−Y = (n−2h)(b+c') + b²+c'² ≥ (n−2h)w + w².

Since w≤h, we get h(Y₀−Y)≥(n−h)w². Consequently

    3(Y₀²−Y²) ≥ 6(n−h)² w² ≥ n²w².

Thus the largest coefficient in (3) occurs at u=v=h, and it equals

    L(n,h)² = 12h²(n−h)² / [n(n²−1)].

For n≥2h the comparison with K(h) reduces to the following integer factorization.

    4hn(n²−1)−3(9h²−1)(n−h)²
      = (n−3h)[(n−3h)(4hn−3h²+3)+8h].                             (4)

For n>3h both factors are positive. For n<3h the **integer** difference is at most −1, and 4hn−3h²+3≥5h²+3≥8h. Equality holds only at n=3h or at h=1,n=2. Optimizing over a real-valued n would miss the integer answer.

This proves the one-piece bound. Summing the absolute values and using Σe≤√(kE) proves (1).

## 3. Equality and stability

For h≥2 and e>0, equality in §2 forces n=3h and u=v=h. Equality in projection forces a centered ramp. In the orientation A≥0 with positive slope, the first and last h coefficients in the expansion of A are strictly positive, the middle coefficients strictly negative. Thus the text in the length-(n+h) field is h ones, then n−h zeros, then h ones. A negative slope interchanges zeros and ones. Adjacent pieces share the same h boundary bits, so their orientations agree. Equality in the final Cauchy–Schwarz step forces all piece norms equal and nonzero and all increments to have the same sign. This recovers precisely §1 up to complementing the text and changing the sign and magnitude of the template. If a template was centered first, its original mean is also free. Nothing is required of text outside the relevant two windows and their intervening sites.

We now prove the stronger uniform statement (2). The case h=1 has no interior samples. Assume h≥2. Choose the overall sign of F so its endpoint change is nonnegative. On each nonzero piece let R₀=K(h)e and D₀=R₀−A, where A is the **signed** contribution in this overall orientation. Put g₀ equal to that piece's residual from its chord.

### Pieces losing at least 1/128

If D₀≥R₀/128, (1) applied separately from each endpoint gives |g₀|≤R₀. Here K(t) is increasing on the positive integers, by the increase of t³/(t²−1/9). The trace bound gives B≤6e for the original piece. The straight chord contributes at most 3|A|/√h by the geometric estimate for its modulus min(1,d/h)|A| at distance d. Thus

    max |g₀| ≤ 128D₀,       B(g₀) ≤ (6+3√2)e ≤ 128√(D₀ R₀)/K(h).

### A good piece must have length near 3h

Suppose A>127R₀/128. In particular A²>(63/64)R₀². The short and intermediate bounds already rule out n≤2h. For n≥4h, (4) divided by 4hn(n²−1) gives a fractional loss in squared coefficient at least 3/64, using n−3h≥n/4 and 4hn−3h²+3≥3hn. If 2h<n<5h/2 then h≥3. Put m=3h−n>h/2. The bracket after extracting m² is

    4hn−3h²+3−8h/m ≥ 4hn−3h²−13 ≥ (16/9)hn.

Thus the loss is at least 4m²/(9n²)>4/225>1/64. We have proved 5h/2≤n≤4h.

### At a good length the sign pattern has slack

Negating both the template piece and the centered text x−1/2 locally preserves A and g₀. We may take nonnegative slope s. Write the piece as μ+s(j−(n−1)/2), and set

    a = √n |μ|/e,    b = s√(n(n²−1)/12)/e,       a²+b²=1.

The upper test of §2 gives A≤|μ|w+sY/2, w=|v−u|≤h. The maximum slope term sY₀/2 equals b e L(n,h). If b≤1/2 then

    A/R₀ ≤ 1/2 + h/(√n K(h)) ≤ 1/2+3/(4√(5/2)) < 127/128.

So b>1/2. The stronger Y₀−Y≥w² gives

    A ≤ b e L(n,h) + μ²/(2s),
    A/R₀ ≤ b + (a²/b) · (n²−1)/(24h(n−h)) ≤ b + 2a²/(9b).

For the last step use n/h between 5/2 and 4. Therefore

    D₀/R₀ ≥ a² [1/(1+b)−2/(9b)].

The bracket is at least 1/18, so b²>1−18/128 and b>8/9. The bracket is now at least 1/4, whence a²<1/32. This implies |μ|<ns/19 since a²/b²<1/31. In the first and last h template entries the centered linear part has magnitude at least (n−2h)s/2, so all those entries have the expected signs and magnitude at least hs/10. All entries have magnitude at most 9hs/4.

### From wrong text entries to the residual

In the length-(n+h) field let x* have h leading and h trailing ones and only zeros in between. The coefficient signs established above make it a maximizer of A for this piece. With H the sum of the absolute differences from x*, we have

    (hs/10) H ≤ A(x*)−A ≤ D₀.

For x* the entire product curve is affine in the shift from 0 to h. At each step one selected template site is exchanged for another exactly n−h sites away. At each shift the actual product differs from this affine curve by at most (9hs/4)H. Subtracting its chord thus costs at most 45D₀ in maximum norm.

The unit-step variation of the piece's product is at most √12 e/√n by the endpoint estimate in [the trace proof](TRACES.md), and the same bound holds for the absolute slope of its chord. Apply the geometric inequality there to the modulus of g₀ with unit-step bound 2√12 e/√n and global bound 90D₀. Since K(h)/√n≤1,

    B(g₀) ≤ 3√(180√12 e D₀/√n) ≤ 128√(D₀ R₀)/K(h).

Finally ΣR₀≤R and ΣD₀≤D. Sum the pointwise bounds and apply Cauchy–Schwarz to Σ√(D₀R₀) to prove (2). Zero-energy pieces contribute zero throughout.

### Sharp dependence on the loss

Take one cell of §1. Change just the initial text zero to one. This changes only F(0), decreasing it by 3h−1. For h≥2 the endpoint difference remains of the same sign. Here R=4h² and D=3h−1. The residual is zero at 0 and (1−t/h)D at 1≤t≤h. Its maximum is at least D/2, and so is its unit-step modulus. As h grows, D/R tends to zero while √(D R)/K(h) is of order D. Thus neither exponent in (2) can be increased after normalizing the two sides by R and R/K(h), respectively. This example concerns raw products. The changed bit also alters one window count.

## 4. Proof coverage

The kernel-checked Lean [upper bound](SharpBound.lean) is for binary text, integer arithmetic templates and all values of the discrete parameters. [SharpSegments](SharpSegments.lean) handles the boundary reduction, [SharpProjection](SharpProjection.lean) the affine sums and quadratic projection, [SharpMoment](SharpMoment.lean) the combined moment bound, [SharpPrice](SharpPrice.lean) the three length ranges and [SharpLength](SharpLength.lean) the integer maximization. [SharpGlue](SharpGlue.lean) proves the aggregation across arbitrary disjoint pieces. [SharpCell](SharpCell.lean) and [SharpExact](SharpExact.lean) check the attaining family including all intermediate products, counts, energy and equality. The extension to real data, normalized score statements, uniqueness and stability also use the written arguments.

The [integer tests](sharp_lag_checks.json) independently enumerate short cases, evaluate the full-period construction and check the single-bit perturbation. They do not substitute a finite cutoff for the proof on arbitrary lengths.
