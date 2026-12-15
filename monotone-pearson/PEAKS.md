# When even exact scores can require every query

[Integer data and theorem](PeakProof.lean) · [Independent verifier](check_peaks.py) · [Smaller executable example](TRAINS.md) · [Five-query regime](BULK.md)

## 1. Result and scope

Suppose a known binary text is compared with an unknown template of length W, with at most k disjoint arithmetic pieces. At each of N consecutive starts one can request the exact Pearson correlation. Does **any** start exceed a given fixed threshold θ in (−1,1)? The template and all windows are nonconstant. Assume the correlations have distance at least 1/G from θ. Write M for the minimum centered squared norm of the windows, with text values normalized to 0 and 1, and use

    ρ = 2 M / ((1−θ²) k G²).

**All N queries can be necessary, even with exact real replies.** Fix any 0 < ρ₀ < 0.4782312. For all sufficiently large k and G there are integer inputs with ρ approaching ρ₀, W of order kG², and any number of starts 1 ≤ N ≤ cW, where c > 0 depends only on θ and ρ₀. On one known text there is a null template and, for each of the N positions, a template passing at just that position. Every reply at every failing position is the very same real number across the whole family. Passing replies are also identical. All windows have M=W/4, all templates have the same norm, and every template is centered. The text uses O(k) constant pieces. In particular one may first fix a sufficiently large k and then let N grow in proportion to W with G growing. The description lengths measured in pieces can stay fixed.

On the null input a deterministic algorithm must request every position. Otherwise the alternative at any unseen position follows the same query path. A randomized algorithm with worst-case error δ < 1/2 must make at least (1−2δ)N queries in expectation on that input. Couple the executions by the same random coins. For each position the two outputs must differ with probability at least 1−2δ, forcing that position to be visited with at least this probability on the null input. Sum over positions. This is a lower bound for point queries. Access to the template itself would allow completely different algorithms.

**Sharp characterization.** Two related constants are computable by finite optimization, with a uniform convergence bound proved below. Neither numerical value is claimed to be known exactly.

* Let C_bit be the limiting maximum ρ for an isolated pass at the center of 2D+1 decisions. Other decisions must all fail.
* For C_flat also require every failing correlation to be identical, with no constraint on its value beyond the margin.

Take the limsup as k, G and D tend independently to infinity, allowing the length and binary text to vary. Equivalently take the limit of the suprema with all three parameters at least t as t tends to infinity. There is no budget on text segments for the upper bound. For each fixed θ the constants are identical to the ones at θ=0. We prove

    0.4782312 < C_flat ≤ C_bit ≤ 0.509.

The first strict inequality is an integer certificate. The last follows from a twenty-one-position filter in §7. Sections 2–6 show that each constant is the limit of a specified finite game. Below either constant the corresponding family exists on a common text with the quantifiers above. For the bit version all failing **decisions** coincide. Their numerical values can vary.

Consequently C_bit is the sharp asymptotic transition for needing all N Boolean queries for existence. Above C_bit by a fixed positive amount, some fixed radius D suffices to prohibit an isolated interior pass for all sufficiently large k,G. Query all starts except a regularly spaced set of interior positions at distance D+1 from one another and at least D from the ends. A positive reply settles existence. If every reply is negative, a pass at a skipped site would be isolated in its radius-D neighborhood. This saves a positive fraction of queries for large N. This argument gives no constant query bound in the intermediate regime. For numerical queries the matching characterization concerns the specified flat families. A more general adversary might have a nonconstant transcript.

## 2. The finite games

A tile consists of a sign vector b of length n between 1 and L and a partition into l nonempty consecutive pieces. The sign vector is zero outside its interval. Write x=b/2. Let P be orthogonal projection on the space of real vectors affine separately on the chosen pieces. For 0 ≤ d < L define

    v₀(i)=x(i),        v_d(i)=(x(i−d)+x(i+d))/2   for d>0,
    G_ij = ⟨P v_i, P v_j⟩ / l.

Each tile gives one rational positive semidefinite Gram matrix. In particular a length-h piece contributes the product of the two sums divided by h, plus three times the product of the centered moments divided by h(h²−1), omitting that second term for h=1. Moment weights are 2j+1−h from j=0.

For a vector a of length L put a₀=1. In the flat game all other coefficients are unrestricted. In the bit game a_d≤0 for d>0 and Σ a_d≥0. Define

    e_L² = min_a max_tiles aᵀ G a,             c_L = e_L²/2.

We use these symbols separately for the two games. Equivalently the symmetric filter f on the integers has f(0)=1, f(±d)=a_d/2 and vanishes outside radius L−1. The projected output on any tile has norm at most e_L √l for a minimizing filter.

The minimum exists. A length-L tile with a one-site first piece and arbitrary signs there and on the remainder bounds the absolute sum of the coefficients on every objective sublevel set. Indeed the sign choice can make the first output (1+Σ_{d>0}|a_d|/2)/2. This also gives a finite search box from the objective at a=(1,0,…,0). The optimization involves finitely many quadratic inequalities with rational coefficients. One can use real quantifier elimination or rational grids with a uniform gradient bound on this box to compute c_L to any requested accuracy. Monotonicity in L follows by restricting to the old tiles, whose new columns vanish.

### A mixture and its physical interpretation

There is a probability distribution λ on the tiles attaining

    e_L² = max_λ min_a aᵀ (Σ λ_j G_j) a.

For clarity, at a minimizing a take the convex hull of the gradients of the active quadratics. Some convex combination is nonnegative on every feasible displacement, by first-order optimality of a finite maximum over a polyhedron. Otherwise separation gives a feasible direction decreasing every active quadratic strictly, contradicting minimality. The associated mixture has a as a minimizer and achieves the displayed value. The converse inequality holds for every mixture.

Choose nonnegative integer copy counts m_j approximating the proportions λ_j/l_j. Equivalently approximate λ by the fractions m_j l_j/K with K=Σ m_j l_j. Keep the positive support unchanged. The approximating fractions can all be at least (1−ε) times the original weights, so the optimum of this fixed mixture is at least (1−ε)e_L² by positive semidefiniteness, even in the unrestricted game. For such a rational mixture one can choose a rational minimizer. In the unrestricted case this follows by solving the normal equations, which are consistent also for singular matrices. In the constrained case restrict to the face containing an optimum in its relative interior, solve the linear stationarity equations there and impose the linear face and multiplier inequalities. A feasible rational linear system has a rational solution.

For this minimizer take y_j=P_j Σ a_d v_{j,d} and define

    A_d = Σ m_j ⟨y_j,v_{j,d}⟩,     E = Σ m_j ‖y_j‖².

Thus Σ a_d A_d=E. In the flat case the gradient gives A_d=0 for all d>0. In the bit case first-order optimality says a minimizes the linear functional Σ a_d A_d on its polytope, so

    A₀ − max(0, max_{d>0} A_d) = E.

For length one take the maximum with zero to be zero. Write Δ for the gap on the left in either game. Clearing denominators in all the y_j preserves Δ²/(2KE). In this way one can approach c_L by integer families of tiles. Conversely Cauchy–Schwarz against the minimizing filter bounds this quotient by c_L for every such family with positive gap and the stated sidelobe condition. This explains why the number of pieces enters the optimization through λ_j/l_j.

## 3. Realizing a whole set of hidden positions

We give details because a finite signal with a single peak at a prespecified location does not by itself give a query lower bound.

### Cancelling interactions between cells

Use the classical [Golay–Rudin–Shapiro recursion](https://arxiv.org/pdf/2108.07318). Starting from two one-letter signs +1,+1, replace (a,b) by the two concatenations (a b, a (−b)). At each positive displacement the sum of their zero-extended autocorrelations doubles, since the two cross terms cancel. It stays zero. This supplies signs of every power-of-two length, with a proof in [GolayTrain](GolayTrain.lean).

Multiply each copy count by a common integer B. Decompose Bm_j into distinct powers of two. For each summand p and its tile, let a,b' be a complementary pair of length p. For each of the four strings a,−a,b',−b' form one train by replacing a sign σ by an entire cell

    text = (1+σ b)/2,             template = σ y.

Add four more trains using the same signs and reversing both vectors within every cell. Outside each train the text seen by it is zero. The total template sum is zero by pairing each sign string with its negative. Precisely half the active text sites are ones. The active template uses 8BK pieces, with energy 8BE.

Consider a shift d≥0. Pairing opposite strings cancels the offset 1/2, leaving the signed product for one string without a factor 1/2. In each cell coordinate the target cell differs from the source cell by a nonnegative integer independent of the cell number. For a nonzero difference, summation over the two complementary strings cancels exactly, also at the boundaries. For zero difference the two strings give 2p copies of the same product. The mirrored trains add its opposite direction. Thus the active raw dot product at either sign of d is

    2B Σ_j m_j Σ_i (b_j(i) y_j(i+d)+y_j(i) b_j(i+d)) = 8B A_d.

Here A_d=0 for d≥L. The relevant arbitrary-sequence identities are in [GolayBlocks](GolayBlocks.lean).

### Segment counts and layout

The number T of trains is eight times the sum of the numbers of set bits in the Bm_j. It can stay bounded while 8BK approaches k from below to any prescribed relative accuracy. For example fix a large integer R. Use B=t 2^a with R≤t<2R and a≥0. Successive B have ratio at most 1+1/R and each t m_j belongs to a fixed finite set. Reserve the maximum T+10 pieces for zeros and calibration, then take the largest admissible B. This works for all sufficiently large k. The active length and the number of text pieces are O(k), with constants depending on the fixed tiles.

Put a zero guard of length g=N+L before every train and after the last one. The text is common to all templates. For a desired pass at u, 0≤u<N, start every template train u sites to the left of the corresponding text train. For the null template take u=g−1. At start i the displacement i−u has absolute value less than g, so no train sees another. For the null template its magnitude is at least L. The template trains do not overlap, and each intervening zero interval costs one piece.

Take W a multiple of eight within a constant of 2ρ₀(1−θ²)kG². Fill the remainder after the guards with a long zero plateau and a long one plateau giving W/2 ones. Append N−1 zeros. Every window contains exactly W/2 ones since the leading guard is at least N sites long. Two equal subintervals of length C, one on each plateau, remain on those plateaus throughout all shifts. Here C can be chosen at least W/2−O(k+(T+1)g). Given any small ε>0 choose c>0 small enough and G large enough that N≤cW ensures C≥(1−ε)W/2.

### Normalization and exact equality

Let z be the active unit template. Its common hit and largest failure correlations differ by

    D = 8B Δ / √(8BE M),            M=W/4.

Include the null case in the failures. The largest failure value used in this formula can be an upper bound if some displacements do not occur. Both extreme values are O(1/G). Use a centered unit baseline on the two plateau subintervals, with opposite constant values and positive sign on the ones. It is orthogonal to z and has the common correlation β=√(2C/W). For an active correlation midpoint m, mix z and this baseline with coefficients √(1−v²) and v. The new midpoint is √(1−v²)m+vβ. By continuity it equals θ for v=θ/β+O(1/G), since β can be taken strictly above |θ|. The squared half-gap in units of the required margin is

    (1−v²) G² D²/4 = [(1−v²)/(1−θ²)] · [8BK/k] · [Δ²/(2KE)] / ρ.

Whenever ρ₀<Δ²/(2KE), choose the segment slack and plateau loss sufficiently small. The right side exceeds one by a fixed amount for large k,G. Approximate the two coefficients on the original integer template and unnormalized signed plateau indicator by rationals and clear denominators. The strict inequalities persist. This common change preserves the identical norms across templates and all exact score equalities because the two supports are disjoint and the same two scalars are used everywhere. In particular the flat construction needs no approximation of a zero sidelobe.

This proves the lower direction for every fixed finite game. The following argument shows that using unbounded text and template lengths cannot increase either limiting constant beyond the corresponding supremum of the c_L.

## 4. From finite tiles to filters on unbounded inputs

Here is a quantitative form of the upper direction. For L=2^(J−1), J≥1, in each game,

    c_L ≤ C ≤ c_L (1+300/J)².                                      (1)

The constant in the error term is deliberately loose. It gives an effective convergence theorem. For the small sizes used in the numerical lower bound, the twenty-one-position exclusion is a much better upper bound.

Use a minimizing finite filter f and write e=e_L. For each T in 1,2,4,…,L set

    g_T(d) = f(d) max(0,1−|d|/T),     u_T = Σ_d g_T(d),
    r_T = g_T − u_T (δ_{−1}+δ_1)/2.

All r_T have coefficient 1 at zero and sum zero. In the bit game u_T≥0, so the off-center coefficients remain nonpositive. Using an all-positive sign vector and a constant test template on a single length-T tile gives

    |u_T| ≤ 2e/√T.

We write (f*x)(i)=Σ_d f(d)x(i+d). The input x now extends arbitrarily on the integers with |x(i)|≤1/2. The finite tile inequality applies also to a vector in this cube by convexity or independent rounding. Cutting the integers into cells of length T with uniformly random alignment, a pair of sites distance |d| apart remains together with probability max(0,1−|d|/T). Hence the expected within-cell convolution against f is exactly g_T*x.

### Short pieces and the number of cuts

Fix a finitely supported test vector y on a consecutive interval with a partition into k affine pieces. At scale T let y_s keep just the pieces of lengths at most T and write l_T for their total length. All other entries are set to zero. We claim

    |⟨y_s,g_T*x⟩| ≤ e ‖y_s‖ √(k+2+l_T/T+(k+l_T/T)T/L).            (2)

For each alignment retain only the length-T cells meeting a kept piece. Let z be the number of grid boundaries strictly inside kept pieces. There are at most k+z retained cells since every retained cell contains at least one of the fragments of kept pieces. The expected z is at most l_T/T. Concatenate the retained cells in order and split the result into groups of L/T cells, allowing a shorter final group. On each cell multiply both x and y_s by a common independent uniform sign. In expectation all products between different cells vanish. The expected group dot products therefore sum to the within-cell dot product before the signs were applied.

Before splitting into groups the concatenated template costs at most k+2+z pieces. Each kept piece costs one plus its interior cuts. The zero runs between these fragments can use the discarded original pieces, with at most two additional zero runs at the outer ends. Deleting a cell that meets no kept piece removes only zeros. A zero gap remains constant through sign changes, and cutting a kept piece has already been charged to z. Splitting into groups adds at most (k+z)T/L pieces. Apply the finite tile inequality on each group, sum by Cauchy–Schwarz, and take expectations using concavity of the square root. This proves (2), including the empty case.

The reassembly of disjoint cells is important. Charging two extra pieces independently for every short fragment would yield a fixed loss even as L tends to infinity.

### Long pieces

First consider the sum of g_T*x over any interval of length m≤2T. In a random grid the interval meets at most three cells. On each cell a test vector equal to one on the intersection and zero elsewhere costs at most three pieces. The finite tile bound and Cauchy–Schwarz give an absolute sum at most 3e√m. The correction from g_T to r_T has absolute sum at most me/√T on the same interval. For m=2T the two bounds sum to less than 7e√T.

For a half-line starting at a, the formal coefficient of x(j) in the sum of r_T*x on that half-line is Σ_{d≤j−a} r_T(d). It is zero outside [a−T,a+T−1] by support and zero total. Its pairing with x equals the sum over [a,a+2T−1] against x masked to [a−T,a+T−1]. Indeed for j in that mask the indices beyond a+2T−1 cannot reach j. Thus the half-line coefficient vector has pairing bounded by 7e√T. This argument uses only finite sums, including when x is not summable. Taking a difference of two such vectors bounds the sum of r_T*x over **every** finite interval by 14e√T.

On an affine piece of length n the largest absolute endpoint value is at most 2‖y_piece‖/√n and the total absolute change is at most √12 ‖y_piece‖/√n. Both follow by resolving an affine vector into its constant and centered-linear parts. For n=1 the change is zero. Summation by parts with the preceding interval bound gives, for n>T,

    |⟨y_piece,r_T*x⟩| ≤ 84e √(T/n) ‖y_piece‖.                      (3)

For n≤T the correction alone contributes at most e √(n/T) ‖y_piece‖.

### Averaging the scales

Let r be the average of the J filters r_T. For each piece length n, the sum of n/T over the scales T≥n is at most 2. Consequently Σ_T l_T/T≤2k and Σ_T (k+l_T/T)T/L≤4k. Averaging (2) costs at most

    e ‖y‖ √(k+2+6k/J).

The geometric sums of √(n/T) for T≥n and √(T/n) for T<n are each at most 2+√2. Summing (3) and the short-piece corrections first over T and then over the pieces costs at most

    85(2+√2) e √k ‖y‖ / J.

Using √(1+t)≤1+t/2, we have proved for this single filter, simultaneously on every length and partition,

    |⟨y,r*x⟩| ≤ e √k ‖y‖ (1+300/J+1/k).                            (4)

No bound on the ratio of text length to piece count was used.

## 5. Returning to normalized Pearson scores

Fix J and take the central window of an isolated pass with radius D≥L. Write x for the text minus 1/2, X_d for the centered window at signed displacement d, V_d=‖X_d‖², and y for the centered unit template. Then |V_d−V₀|≤|d|, since the number of ones changes by at most |d| and t−t²/W has derivative in [−1,1] for 0≤t≤W. On any subsequence with ρ bounded away from zero, V₀≥M is at least a constant times kG². In this section constants with subscript L can depend on the fixed filter.

Let z be the projection of r*x on the template piece space in the central window. The input outside the available text may be extended arbitrarily. All the relevant windows are available. Since y is centered, replacing x by the centered window in each dot product with y has no effect. The bit filter subtracts a convex combination of failing positions from the central pass. The flat filter may use signed coefficients but the failing correlations are identical and the off-center coefficients sum to −1. Replacing each window norm by √V₀ thus gives in both cases

    ⟨y,z⟩ ≥ 2√V₀/G − O_L(1/√V₀).

For any fixed zero-sum filter the raw filtered output has absolute interval sums O_L(1) by telescoping. Summation by parts on each affine piece as in §4 bounds its projected norm there by O_L(1/√n), and hence its projected absolute sum by O_L(1). Thus ‖z‖₁=O_L(k). The same argument for the difference of two adjacent windows shows that the central and neighboring correlations differ by O_L(√(k/V₀)+1/V₀). Since they straddle θ, the central correlation tends to θ.

The unit vector w=X₀/√V₀ has entries of magnitude at most 1/√V₀. Therefore |⟨w,z⟩|=O_L(k/√V₀)=o(√k). Decomposing y along w, the remaining component has norm tending to √(1−θ²). Inequality (4), applied to all vectors in the projected space, bounds ‖z‖. Combining,

    2√M/G ≤ √(1−θ²) e √k (1+300/J) + o(√k).

This proves (1) on taking the limsup, including sequences for which ρ tends to zero. Taking J to infinity gives C=sup_L c_L, for either game. The proof takes L fixed before passing to the asymptotic problem. There is no exchange of an unbounded-size optimizer with a finite input.

## 6. The exact certificate

The [Lean data](PeakProof.lean) give 62 tiles of length at most 60. The chronological text bits are stored least-significant first, and each ramp is a triple of length, initial value and increment. Put S_d=4A_d. Direct integer arithmetic gives

| Quantity | Value |
| --- | ---: |
| K | 1,074,720,828 |
| Σ m_j n_j | 6,153,113,720 |
| A₀ | 205,586,016,980,224,274,591,744 |
| E | 41,117,203,396,044,868,945,168,032,558,003,142,656 |
| S_d, all d>0 | 0 |

Hence A₀²/(2KE)>0.4782312. These are weighted sums. None of the billion copies need to be expanded. A useful way to construct integer zeros is to round the first 60 templates to even coefficients. For each d≥1 let h_d be half the negative residual Σ_j m_j Σ_{|s−t|=d} b_j(s)y_j(t), and set h₀=0. Add two text sign vectors differing only at index zero, from −1 to +1. Pair the +1 version with h and the −1 version with −h. Their difference of text signs is twice a point mass, so the correction is exact at every positive lag and the aligned product is unchanged. Consecutive pairs of correction samples fit one ramp each. All of their energy and pieces are charged.

### A finite example at ρ=0.4782

Take θ=0, G=10⁷, N=10¹⁸, B=1, W=822290555716920000000000 and C=W/8. The certificate uses T=1624 trains, with 8K active template pieces. The integer template budget is k=8K+T+5=8597768253. Start each train after a guard of N+60 zeros, include a final guard and use u=N+59 for the null center. After the final guard put C+N zeros then C+N ones, and add the remaining ones and zeros to reach W/2 each before appending N−1 zeros. Both pads fit by the space inequality in [PeakFinite](PeakFinite.lean).

With P=8A₀ multiply all active template entries by 2C and put +P then −P on the first C sites of the two calibration runs. The template has T gaps before the active trains and at most five pieces after them, including the last guard and the two calibration pads. Its squared norm is

    F=(2C)²·8E+2C P².

The raw products are exactly +CP and −CP. Every correlation therefore has magnitude 2CP/√(WF)≥1/G, and W/(2kG²)=2391/5000. The Lean file checks these finite budget and margin inequalities, the two product levels from the score identity, and the resulting query demand. This example counts queries in an oracle model. There is no need to execute 10¹⁸ queries to verify it.

**Two ways to check.** [The Python checker](check_peaks.py) reads the certificate, recomputes every lag by direct summation and checks the quotient by cross multiplication. [PeakPack](PeakPack.lean), [PeakDecode](PeakDecode.lean) and [PeakBound](PeakBound.lean) instead use signed Kronecker substitution. Encode the two vectors with exponents i and 59−i in base 10³⁹, multiply, add the swapped product and sum with multiplicities. The coefficients below exponent 59 are the positive-lag scores in reverse order. Each has absolute value at most 2E since sign entries have magnitude one and an integer t satisfies |t|≤t². This is strictly smaller than the base. Divisibility by the base to power 59 therefore forces every one of those coefficients to vanish, working up from the lowest digit. Higher lags are zero by support. [PeakProof](PeakProof.lean) checks the data, energy, price, modulus and the adaptive decision lower bound for any encoding of these scores. It uses kernel reduction, with no native decision shortcut.

The integer certificate, the complementary-pair identities and the decision-tree argument are checked in Lean. The placement of the fields in windows, the real normalization, randomized argument, optimization and passage to the limit also rely on the written proofs. The complementary recursion, polynomial encoding and indistinguishability argument are standard tools. The question addressed here is the extremal separation per arithmetic template piece under the common-text constraint.

## 7. The explicit upper bound 0.509

In the [zero-based decision word](WORDS.md) with radius ten, take the twenty-one coefficients of the [verifier](check_peak_cap.py) divided by 200002. They are symmetric. The center is one, all other coefficients are negative and the sum is zero. On every arithmetic piece of length n this contrast has projected energy at most

    1.018 + π(end)−π(start),                0 ≤ π ≤ 0.3586.

States are twenty consecutive bits at each end of the piece, with the chronologically first bit least significant. The [potential](peak_potential.txt) is stored in units of 1/10000 for the first half of the states. Negative entries denote lengths of zero runs. Complementing all bits preserves the potential and both squared moments. This defines the second half by reversal of the table.

**Short lengths.** Use signed bits ±1 instead of zero and one and put the factor two into the denominator. Let S and T be the integer mass and centered moment and put q=max(1,n²−1). The energy is

    (qS²+3T²)/(n q (2·200002)²).

Each bit has known coefficients in the two linear forms. Assign bits in decreasing order of the squared weighted lengths of these coefficient pairs. At any partial assignment, bound each absolute linear form by its current magnitude plus the absolute sum of the remaining coefficients. Also bound the source potential by the largest value over its still possible bit patterns and the destination potential below by zero. If the inequality holds with these bounds, every completion is covered. Otherwise descend, using both actual potentials at leaves. The first assigned bit can be fixed by complement. Every index in either boundary has a nonzero pair of coefficients, as checked separately for each length. Any omitted index is irrelevant to both the potentials and the energy. For n=1,…,39 the [integer record](peak_cap_checks.json) covers 1,048,576 states and 5,568,011 visited nodes, with 2,141,543 leaves requiring both potentials.

**Infinite tail.** For n≥40 the zero total and first moment of the filter leave only the two twenty-bit boundaries in S and T. At fixed offset within either boundary the mass coefficient is constant, and the moment coefficient t(n) is affine in n, by the displayed centered-moment definition in §2. Therefore 40|t(n)|/n is bounded by the larger of |t(40)| and 40|t(41)−t(40)|. Summing the coefficient bounds gives |S|≤909492 and 40|T|/n≤38235106. Since n²/(n²−1) and 1/n decrease, the check at 40 bounds the energy by 1.018−0.3586 on this whole tail, regardless of the states.

The potential telescopes, giving squared projected norm at most 1.018k+0.3586. The argument of §5 now gives C_bit≤0.509. There is also a finite implication. At zero threshold, if

    4M/G² > 1.018k+0.3586,

then no interior pass can have ten failing positions on each side. The same applies with pass and failure exchanged. Indeed the contrast against the unit template would be at least 2√M/G. For existence one can skip every eleventh site after keeping the first and last ten. If all other replies are negative, no skipped site can pass. The proof of the numerical upper bound uses the integer branch verifier and the written argument.
