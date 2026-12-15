# From local scores to exact signals on a common text

[Finite curve theorem](PROFILES.md) · [Multiscale bounds](TRACES.md) · [One-point certificates](PEAKS.md)

## 1. What must be preserved?

Suppose a nonzero profile p on the integers is zero outside [−r,r]. One optimization asks for agreement on a finite interval, modulo a constant. Another requires each score outside the support, **at every lag**, to equal the baseline. We show their limits agree, with a quantitative estimate. In particular, in the asymptotic contrast problem, a single binary text can host any translated copy of the prescribed signal, with the same baseline and norms, at arbitrarily small additional relative cost.

Use Q_I of [the cyclic problem](PROFILES.md). Define P_L on profiles supported in [−L+1,L−1]. A term has a text vector x with entries ±1/2 and a real template y of the same length m≤L with l arithmetic pieces. Here both fields are zero outside their common interval. The response and cost are

    s(d) = Σ_i y(i) x(i+d),                cost = √l ‖y‖₂.

P_L(p) is the least sum of costs realizing p **exactly**, and P(p)=inf_L P_L(p). In particular no implicit shift of p or additive constant is built into P_L. The response sets of cost at most one are a finite union of compact ellipsoids, allowing degeneracies. The convex hull is compact and contains positive multiples of all signed coordinate vectors, by varying one text sign at a time and using one-site template pulses. Thus P_L is a norm. Its dual is the maximum projected filter norm divided by √l over the finite set of signs and partitions. This gives finite computation for each L just as in the cyclic problem. The length restriction can be relaxed by allowing a larger L. View all such vectors as zero extended.

**Theorem.** Choose a power of four T₀≥64(r+1), let J≥1, T_j=4^j T₀ for 0≤j<J, T*=T_{J−1}, I=[−T*,T*] and L=4T*. Then

    Q_I(p) ≤ P(p) ≤ P_L(p) ≤ (1+104/J) Q_I(p).                       (1)

Consequently P(p)=sup_I Q_I(p) for finite intervals increasing to the integer line. In particular P is translation invariant. Its value is computable to arbitrary relative accuracy for nonzero rational profiles. The estimate is uniform over the samples inside the specified support. The scale sizes in this proof grow rapidly. The bound is primarily a convergence guarantee.

There is also a decision version. Let the nonempty finite hit set S contain 0 and lie in [−r,r]. Minimize Q_I over profiles on I with values at least one on S and at most zero elsewhere. Denote this minimum by d_I. Define d_L^0 by minimizing P_L over compact profiles under the same conditions on the whole line, and d^0=inf_L d_L^0. Then

    d_I ≤ d^0 ≤ d_L^0 ≤ (1+110/J)d_I.                                (2)

A common translation puts any nonempty finite S in this form. For exact two-level profiles use (1) with p the indicator of S. Neither theorem requires connected support or reflection symmetry.

## 2. Two basic comparisons

**Cyclic restriction.** Each compact term gives a cyclic mixture of no higher cost on any fixed I. Concatenate sufficiently many copies around a circle, with total length exceeding twice the maximum queried displacement plus twice the cell length. Multiply both fields in each copy by the same independent uniform sign, and divide the template by the copy count. Take the finite average over signs. Every product crossing to a different copy vanishes. A product in one copy contributes exactly the zero-extended response after summing over copies. The cost is at most the original cost since the piece count grows at most linearly and the squared norm drops by the reciprocal factor. This proves Q_I(p)≤P(p). The argument also proves the first inequalities in (2).

**Compact synthesis by boxes.** For a finitely supported z use B∞(z)=Σ_{j≥0} ω_z(4^j)/2^j with the modulus taken on the whole integer line. For T a power of four and z supported on [−T,T],

    P_{4T}(z) ≤ 2√3 B∞(z).
    P_{4T}(z) ≤ 4√3 √T b  if |z(i+1)−z(i)|≤b.                         (3)

Use the averaging identity (1) of [the trace proof](TRACES.md#3-building-an-exact-trace) at H=T, directly on the zero-extended z. A shifted average A_h f costs at most 2√3 ‖f‖∞/√h. Indeed take a template box of height 2‖f‖∞/h for h sites and zero elsewhere, using at most three pieces. Use the desired shifted text f/(2‖f‖∞) as the mean of sign vectors by independent rounding, omitting zero terms. Place the two supports in their smallest common interval and translate both together. For h≤T/4 the band before its spatial shift has support in [−T−2h,T+h]. After shifting by (h−1)/3 this interval still includes the template positions 0,…,h−1, and has length at most 4T. The final box at h=T uses [−T+(T−1)/3,T+(T−1)/3], also sufficient.

Thus the cost is at most 2√3 times the sum of the normalized moduli at h<T plus ‖z‖∞/√T. The tail h>T alone pays this last term since a shift of length 4T can reach zero. If z has unit-step bound b, the finer scales contribute at most (√T−1)b and ‖z‖∞≤(T+1)b, giving (3). In the other direction the one-piece proof of [necessity](TRACES.md#2-necessity) applies with text in [−1/2,1/2] extended by zeros. In particular B∞(p)≤6P(p). Whenever I contains both zero neighbors of [−r,r], B∞(p)≤6Q_I(p) as well. All moduli, including the large ones, are attained within I. Apply the same proof to cyclic responses on the whole line and restrict to I.

## 3. Cutting a cyclic atom

Let τ_T(d)=max(0,1−|d|/T). This profile costs at most 2/√T, using a length-T constant text of 1/2 and a constant template of 2/T. For any cyclic response s from a k-piece template y, we claim

    (1/J) Σ_T P_L(τ_T (s−s(0))) ≤ (1+99/J) √k ‖y‖₂,                 (4)

where the sum is over the J prescribed scales. Products by τ are pointwise. We give the counting details since a fixed loss per boundary would not imply the result.

### Short pieces

At scale T keep the pieces of length at most T and set the others to zero. Let y_s be this template, s_s its response, and l_T the total kept length. Then

    P_L(τ_T s_s) ≤ ‖y_s‖₂ √(k+l_T/T+(k+l_T/T)T/L).                  (5)

First repeat B full periods and use zero extension. Cut the whole line into length-T cells with uniform random alignment. For sites at displacement d the probability of remaining in the same cell is τ_T(d). Keep cells meeting a kept piece. There are at most Bk+z of them, where z counts cell boundaries strictly inside a kept piece. We have E z≤B l_T/T.

Concatenate retained cells in order. Split into groups of L/T cells, allowing a short last group. Multiply both fields in each cell by one common independent random sign. The expected sum of the resulting compact responses, including the average over grid alignment, is the original zero-extended response times τ_T. Cross-cell products vanish and within-cell displacements remain unchanged. Text zeros outside the original periods may be filled by independent unbiased rounding within each group. This preserves the expected products. Before grouping, the template costs at most Bk+z+2 pieces. Kept fragments cost one per piece plus the cuts. Each internal zero gap can use a discarded piece, and there are at most two new exterior zero gaps. Deleting all-zero cells cannot create a gap. Multiplication by signs preserves the zero gaps. Grouping adds at most (Bk+z)T/L cuts.

Apply Cauchy–Schwarz to the sum of the group costs, then average over the grid using concavity of square root. Divide the resulting response and cost by B. The total squared norm before division is B‖y_s‖₂². As B→∞ the response converges to τ_T s_s, since there are only finitely many relevant displacements and the two exterior boundaries contribute O(1/B) at each. Continuity of the finite norm P_L removes the two exterior pieces and proves (5).

For each piece of length m, Σ_{T≥m} m/T≤4/3. Also l_T/T≤k and Σ_T T/L≤1/3. Thus averaging (5) over the scales gives at most √k ‖y‖₂√(1+2/J), which is at most (1+1/J)√k ‖y‖₂.

### Corrections and long pieces

For a kept piece of length m and norm e, the constant s_piece(0) has magnitude at most √m e/2. Subtracting its product with τ_T costs at most √(m/T)e. For m>T the response changes by at most √12 e/√m per unit shift, by the affine endpoint inequality in [the trace proof](TRACES.md). Multiplying the difference from s_piece(0) by τ_T at most doubles this unit-step bound. Indeed the untapered difference has magnitude at most T times the unit bound inside the support, and τ_T changes by at most 1/T. By (3) the compact cost is at most 48√(T/m)e.

Each of the sums of √(m/T) over T≥m and √(T/m) over T<m is at most two. The two corrections cost at most (2+96)Σ e before averaging. Since Σ e≤√k ‖y‖₂, (4) follows.

## 4. Recovering the prescribed samples

Apply (4) to a decomposition approaching Q_I, subtracting the value at zero in every term. This removes the additive constant in the cyclic problem. The averaged compact profile now equals the average of τ_T(p−p(0)) everywhere, with no information required outside I. To add back τ_T p(0) costs at most 4|p(0)|/(J√T₀). For a prescribed compact profile,

    ‖p‖∞ ≤ √(r+1) B∞(p) ≤ 6√(r+1) Q_I(p).

For the first inequality, a distance at most r+1 takes a maximum absolute entry to a zero. Sum the normalized moduli starting at the first power of four at least r+1. Thus the added cost is at most 3Q_I(p)/J.

For the remaining missing profile (1−τ_T)p use δ(d)=min(|d|,r)/T. It agrees with the missing multiplier on the support. The product estimate for first differences and the geometric inequality in [the trace proof](TRACES.md) give

    B∞(δp) ≤ (r/T)B∞(p) + (3√r/T)‖p‖∞ ≤ 4(r+1) B∞(p)/T.

The bound holds also for r=0. Apply (3) to δp and use Σ 1/T≤4/(3T₀). Averaged over T this costs at most 2Q_I(p)/J. Adding the three estimates gives (1).

For the decision version subtract the largest failure from an optimizing local vector p first. Then p(0)≥1 is at most p(0)−p(r+1), which is bounded by K(r+1)d_I≤6√(r+1)d_I. Use (4) and add back τ_T p(0) as before. No exact profile correction is needed. The averaged tapered response is nonpositive outside S, and on S is at least 1−4r/(3T₀J)≥1−1/(48J). Dividing by this last bound gives (2), since (1+102/J)/(1−1/(48J))≤1+110/J. A minimum exists after fixing the largest failure to zero, by finite-dimensional norm compactness.

## 5. Asymptotic contrast and point queries

For a fixed compact nonzero p, impose the scores a+λp(d) on |d|≤D as D→∞. Let k,M/k→∞ and a→θ for a fixed θ in (−1,1). The sharp asymptotic value of λ√(M/((1−θ²)k)) is **1/P(p)**. The upper bound follows by restricting to one finite I at a time and using (1) and the [finite trace upper bound](PROFILES.md). For a nonempty finite hit pattern S with all other starts required to fail and margin 1/G, the corresponding sharp ratio

    ρ=2M/((1−θ²)kG²)

as D,k,G→∞ is **1/(2(d^0)²)**. Requiring identical pass scores and identical failure scores changes this to **1/(2P(1_S)²)**. For the upper bounds use the finite decision result and (2), or the finite profile bound for the indicator, taking the interval fixed before the limiting argument. If ρ stays positive along a subsequence then M/k tends to infinity and a neighboring change of decision forces all the scores on that fixed interval to tend to θ. The two-level case includes S consisting of a single site.

### Lower bound on a common text

Choose a finite sum of compact tiles approaching the relevant optimum. For rational p the templates may be chosen rational, as the finite linear equations have rational coefficients. For decision inequalities a rational approximation within the same polyhedron also suffices. For unrestricted real p one can use real templates directly. Choose copy counts m_j as in [finite synthesis](PROFILES.md), distributing y_j/m_j over the copies. Denote the total piece count by K and the sum of squared norms by E. Thus √(KE) approaches the cost and the total raw response is exactly p. The decision case uses a compact p with a unit separation.

Use the [complementary trains](PEAKS.md#3-realizing-a-whole-set-of-hidden-positions) **without the reflected trains**, since the target can be asymmetric. For a multiplier B write each Bm_j as a sum of powers of two. For a term of size b form four trains using a complementary pair and their two negatives. Each signed cell with sign σ has binary text 1/2+σx and template σy_j/m_j. Pairing with the negative string cancels the offset. Complementarity cancels all products between distinct cells, including those due to a partial final cell at a nonintegral number of periods. For negative displacements exchange the roles of the two factors in the aperiodic correlation identity. Thus the active fields have

    pieces 4BK,       energy 4BE,       raw product at lag d equal to 4B p(d).

Their template sums vanish and exactly half their text sites are ones. [GolayTrain](GolayTrain.lean) and [GolayBlocks](GolayBlocks.lean) verify the cancellation identities. Take B along integers t·2^j, with t ranging from a large fixed R through 2R−1. This bounds the number of trains independently of k and allows the active fraction 4BK/k to approach one to arbitrary fixed accuracy for all large k.

For N starts separate the trains by zero guards of length N+L, including the two exterior guards. Shift every template train left by the same u relative to its text train. For 0≤u<N the raw profile at start i is 4B p(i−u). For u=N+L−1 it vanishes at every queried position. Norms and total counts do not change with u. The calibration plateaus and padding in [the original construction](PEAKS.md#3-realizing-a-whole-set-of-hidden-positions) apply without change. In particular one may use W a multiple of eight, W/k sufficiently large and N≤cW for sufficiently small fixed c>0. Each instance has M=W/4. A centered baseline can be chosen with correlation arbitrarily close to one. Combining its unit vector with the active unit vector as in the finite construction gives a common baseline tending to θ, and normalized contrast approaching 1/√(KE) as the active fraction and plateau correlation approach one.

For a margin problem, at any target ρ strictly below the stated value take W within a bounded distance of 2ρ(1−θ²)kG². Adjust the two common coefficients to place the midpoint between the worst pass and worst failure at θ as in [the peak proof](PEAKS.md). The fixed slack ensures a strict margin. For integer templates approximate the two coefficients on the unnormalized rational fields and clear denominators. This preserves every equality of profile values and the common norms, since the same scalars are used for every translation. For each fixed tolerance the text uses O(k) constant pieces. The construction gives the limsup lower bound by taking the tolerance to zero, and the fixed-slack decision result for all sufficiently large k,G.

### Query consequence

Fix a nonempty S containing zero. At any strictly smaller ratio than the two-level threshold, the null template and each translated, possibly clipped, indicator of S can share one text. On the null transcript any one queried position can exclude at most |S| candidate translations. Even deciding whether **any** position passes needs at least ceil(N/|S|) point probes for deterministic algorithms with exact numerical replies. Coupling randomized runs on the same coins gives the lower bound (1−2δ)N/|S| in expectation on the null input for worst-case error δ<1/2. Under the decision-only threshold the identical argument works with Boolean replies. These are bounds for point access, with the text known. A direct representation of the template gives other options.

The constants in (1) and (2) are quantitative localization estimates. They do not by themselves close the numerical gap in the [single-point search problem](PEAKS.md). The localization, compactness and normalization steps here are written proofs, using the formal discrete ingredients linked above.
