# Separated copies and the cost of a library of signals

[Finite prices](PROFILES.md) · [Compact localization](LOCALIZATION.md) · [Finite sparse dictionary](SPARSE_BOOK.md) · [Separated scales in Lean](JointBound.lean) · [Multiple placements in Lean](JointBinary.lean)

## 1. What can be shared?

Fix a finite list of nonzero real signals p₁,…,p_m on the integers, supported on [−r,r]. At each chosen location place a copy of one signal. We may reuse a signal any number of times and leave arbitrarily long gaps. The positions and labels can be chosen in any order. We determine the limiting cost of the resulting profile as the minimum distance between centers grows.

* Reusing the same signal any number of times costs asymptotically the same as one copy.
* For different signals it is the cost of **sharing the template** which matters. It is always between the largest individual cost and the sum. Both extremes are sharp. At any fixed library size m one can make all the individual costs one and the shared cost as close to m as desired.
* The approximation error is uniform in the number of copies, the distances above the cutoff and even the size of the library. The explicit bound below is meant for convergence.
* With adequate separation, every collection of such placements can be offered on **one known binary text** by changing just the template, to any fixed accuracy in the asymptotic normalized contrast. The scores are exactly affine in the requested signal. The text may be exponentially long. A finite example with only 109 template pieces admits every set of positions at least twelve apart.

### Joint prices

Use [the finite norm Q](PROFILES.md) and [the compact norms P_L and P](LOCALIZATION.md). In each term use the **same** template y of length n on l consecutive arithmetic pieces, and m individually selectable words x_j of length n with entries ±1/2. The term gives m responses

    s_j(d) = Σ_i y(i)x_j(i+d),             single charge √l ‖y‖₂.

For the cyclic problem the words are periodic. For the compact problem both fields are extended by zeros. As before sum the charges and take the infimum over all exact decompositions. A separate additive constant in each coordinate is allowed in the cyclic problem only. Write Q_I(p), P_L(p) and P(p) also for these joint prices, distinguishing a tuple p from a single signal by context. Averaging over sign choices within a term allows any x_j in the interval [−1/2,1/2], without extra charge. In particular a term can be switched off independently for any set of labels. This proves

    max_j P(p_j) ≤ P(p) ≤ Σ_j P(p_j).

The left equality holds for scalar multiples of one signal. The zero signal can be added to any library at no cost. A simultaneous change of sign is unnecessary since each word may be complemented separately.

For decision masks take nonempty hit sets S_j⊂[−r,r], all containing zero. Minimize the respective norm under values at least one on S_j and at most zero elsewhere in each coordinate. Denote the resulting local and compact prices by d_I, d_L^0 and d^0. For a scalar union of placed masks the same definition applies directly to its hit set.

## 2. Localization remains uniform

Choose T₀ a power of four at least 64(r+1), J≥1, T*=4^(J−1)T₀, I=[−T*,T*] and L=4T*. Then

    Q_I(p) ≤ P(p) ≤ P_L(p) ≤ (1+104/J) Q_I(p),
    d_I ≤ d^0 ≤ d_L^0 ≤ (1+110/J) d_I.                              (1)

Here are the changes needed in the [scalar proof](LOCALIZATION.md).

1. Use the modulus of continuity in the maximum norm over coordinates, taking the maximum **before** summing scales. For a single piece both change bounds, its area and the step bound from the endpoints, are uniform over text choices. They therefore bound the maximum over channels simultaneously. The necessity and compact synthesis estimates hold with the same constants. In the box construction use the largest absolute height across all channels to set the common box height, then realize the separate bounded words as averages of signs.
2. In cyclic restriction and random cutting use the same grid, the same groups and the same cell signs for every channel. Only the template determines which cells are retained and how many pieces they need. Averaging still cancels every unwanted product in each component. Use independent unbiased bits for padding when necessary.
3. In the taper corrections a vector of constants times the tent costs at most 2/√T times the maximum absolute constant, by scaling the constant text independently in each channel. The long-piece Lipschitz bound is uniform in the channel, so use the vector box estimate. All geometric sums multiply only the common template norm.
4. For exact recovery, estimate the product with the missing taper in that same maximum norm. For decisions subtract each channel's largest failure individually. Its center value is bounded by the lag inequality against the failure at r+1. The loss at hits is bounded uniformly, so the final rescaling is common.

This proves (1). For each fixed L the joint unit ball is the convex hull of finitely many compact ellipsoids. It spans the whole space by isolating one coordinate and one lag. Thus the infima defining P_L and d_L^0 are attained. The finite cyclic optimization likewise uses the [graph reduction](PROFILES.md#1-the-finite-trace-norm) with one boundary word per channel. The filter in the dual is now a tuple with zero total in every coordinate. The vector projected on one edge is the sum of the filtered words. For a long edge the free interior contributes zero to its mass. Its first moment depends affinely on the vector of interior counts. Convexity permits each count to be taken at an endpoint. With each interior constant, the shortening argument applies to this summed vector. The number of states grows with the number of labels, but the length cutoff does not.

## 3. A uniform placement theorem

Let u₁,…,u_q be distinct integer centers, with labels a₁,…,a_q in {1,…,m}. Suppose every label appears. For B≥2 suppose the distance between any two centers is at least BL. Put

    z(d)=Σ_v p_{a_v}(d−u_v).

Then

    P(p)/(1+104/J) ≤ Q_I(p) ≤ P(z) ≤ √(1+2/B) P_L(p)
                                  ≤ √(1+2/B)(1+104/J) P(p).          (2)

The corresponding bounds hold for the compact decision price of the union of translated masks, with Q_I, P, P_L replaced by d_I, d^0, d_L^0 and 104 by 110. If labels are missing the upper bound still holds, and for the lower bound use only those present.

**Lower bound.** Choose one center per label. Restrict a compact realization of z to a finite interval containing the translates of I by these centers, using cyclic restriction without increasing cost. On each cyclic term rotate the text separately by each chosen center and retain the same template. The resulting tuple gives p on I up to constants. The neighborhoods have no contribution from other copies. The same restriction proves the decision bound.

**Upper bound.** For a joint compact term of length n≤L, concatenate B copies of y/B, each multiplied by an independent uniform sign σ_t, 0≤t<B. For the text, at each center u_v write B copies of x_{a_v} with the same respective signs σ_t. The length-Bn strings do not overlap. Extend the template by zeros to cover the common interval of all fields. Fill blank text sites with independent unbiased signs of amplitude 1/2. Average over these finitely many sign choices.

The expected response is exactly the sum of the desired translates. Products involving a blank have expectation zero. A product from template copy t and text copy w has sign factor of mean zero unless t=w. With equal indices the relative displacement is independent of t, so the B copies restore the response after division by B. The cost of each realization is at most

    √(B l+2) ‖y‖₂/√B ≤ √(1+2/B) √l ‖y‖₂.

The two possible end pieces do not depend on q. Adding the decompositions proves (2). For masks, each compact optimizer vanishes outside [−L+1,L−1]. Distinct copies have disjoint supports since the spacing is at least 2L. In particular no negative tail can destroy another hit.

For fixed support, B and J may be taken to infinity. For example for minimum spacing S large relative to r+1, take B=J and J of order log(S/(r+1)) small enough that BL≤S. This gives relative error O(1/log(S/(r+1))) independent of how many centers are used.

## 4. The two extremes are sharp

The upper extreme of the joint price requires a family of very different scales. Fix an integer b≥2. For increasing lags h_i choose positive weights w_i satisfying

    w_i K(h_i) ≤ 1,        w_i² h_i ≤ 1,         K(h)²=16 h³/(9h²−1),
    b² w_j ≤ w_i,          b² w_i h_i ≤ w_j h_j       for i<j.

For any k-piece arithmetic template of squared norm E, and arbitrary starts t_i in a binary text, the raw products F satisfy

    Σ_i w_i |F(t_i+h_i)−F(t_i)| ≤ (1+8/b) √(kE).                     (3)

Each comparison may even use its own text, with values in [0,1]. Indeed the finite text segments used in the separate comparisons may be placed in disjoint ranges of one longer text with arbitrary starts. An interval-valued text follows by averaging or maximizing each signed functional at a vertex. In particular (3) applies to joint terms after shifting each signed text by 1/2.

For one piece of norm R, write x_i for its weighted absolute difference, U for the sum of its absolute endpoint heights, and V for its absolute sum. By [the lag theorem](SHARP_LAG.md) and [the amplitude estimates](TRACES.md),

    x_i ≤ min(R,u_i,v_i),      u_i=w_i h_i U,       v_i=w_i V,
    u_i v_i ≤ 4R².

The u_i increase by at least a factor b² and the v_i decrease by at least that factor, allowing zero values. Take the first index with b u_i≥2R. Its contribution is at most R. The entries before it contribute at most 4R/b by summing the geometric bound on u_i. At the distinguished index v_i≤2bR, so the later entries contribute at most 4R/b as well. If no such index exists use just the first geometric bound. Sum over the pieces by Cauchy–Schwarz.

[JointSum](JointSum.lean) proves the central and tail estimates and [JointSquare](JointSquare.lean) clears the square roots by a tangent inequality. [JointBound](JointBound.lean) proves the weighted sum bound for arbitrary integer templates, binary inputs and unequal starts after clearing a common denominator on the weights. For the absolute values the per-piece step [JointAtom](JointAtom.lean) already uses magnitudes. Equivalently complement each separate text when its total difference is negative. The real version follows directly by the argument above.

Now take w_i=1/K(h_i). For example h_{i+1}≥4 b⁴ h_i suffices by substitution. For each h use the [attaining ramp](SHARP_LAG.md) with unit template norm, on a period of length 3h. Up to sign its response s has s(0)=−K(h)/2 and s(h)=K(h)/2. Let t be a positive integer and T=3th. Use the compact profile

    p_h(d) = max(0,1−|d|/T) s(d).

Its cost is at most √(1+1/t). Indeed cut t periods of both fields starting at a uniformly chosen phase, scale the template by 1/t and extend by zero. There are at most t+1 arithmetic pieces and the squared norm is 1/t. The expected product at d is exactly p_h(d), by counting overlapping sites and averaging the phase. The endpoint difference gives the individual lower bound 1−1/(6t).

Normalize each profile to have price one. By (3) the joint price is at least

    m (1−1/(6t)) / [√(1+1/t)(1+8/b)].

Thus it approaches m, the trivial upper bound. Rational examples with arbitrarily close individual prices follow by finite-dimensional continuity. Combining this with (2) shows a real distinction between reusing one shape and placing separately optimized shapes. It concerns **one scalar output curve** as well as the tuple norm. In the worst case the squared cost is nearly m² times the price squared of one signal.

## 5. Transferring the result to actual Pearson scores

Consider placements with fixed finite library, θ∈(−1,1), minimum window energy M in 0,1 units and template budget k. For an exact profile require scores a+λz(d) with a→θ. As k,M/k and the minimum spacing tend to infinity, the sharp upper value of λ√(M/((1−θ²)k)) is **1/P(p)**, provided that each label has a representative center whose distance from either endpoint tends to infinity. For masks with margin 1/G the sharp limiting ρ=2M/((1−θ²)kG²) is **1/(2(d^0)²)** as k,G and these distances and spacings grow. For two shared numerical levels use **1/(2P(p)²)** with the indicator profiles. Below the thresholds with fixed slack a sufficiently large fixed separation already suffices in the lower constructions.

### Upper bound with different window energies

Take one full neighborhood I per label. Apply a fixed tuple of dual filters f_j, each of zero sum. If the centered energy at the j-th center is V_j, weight that channel's signed text in ±1/2 units by √(M/V_j)≤1. These attenuated words are allowed by convexity. Project the sum of the filtered uncentered windows onto the common template piece space. As in [the finite trace proof](PROFILES.md#2-transfer-to-actual-pearson-inputs), padding by the width of I and periodizing gives norm at most √(k+1) Q_I*(f), and absolute sum O_f(k). Subtracting the constant text value 1/2 causes no change.

Within each neighborhood the energy differs from V_j by O_I(1). After multiplying the channel by √(M/V_j), its filtered product against the centered unit template therefore equals √M times its filtered score, up to O_f(1/√M). A centered unit window at **one** location whose score tends to θ gives the same orthogonal decomposition as in the finite proof, since the absolute-sum bound makes its inner product with the projection o(√k). For an exact profile the lag bound forces λ→0. For a positive limiting margin ratio the neighboring change of decision in each full mask forces the local scores to tend to θ and M/k→∞.

Consequently the limits of the local score tuples, after subtracting separate reference scores and scaling by √(M/((1−θ²)k)), belong to the joint Q_I unit ball. This follows by duality for each fixed f, with boundedness from the lag bound. Use the minimum separation of the two classes in the decision problem. Taking larger fixed neighborhoods now gives the stated upper bounds by (1).

### One text for every admissible message

Fix an accuracy and a finite compact decomposition for the library approaching the price. Use common multiplicities m_j for its terms and heights divided by m_j, as in [the synthesis proof](LOCALIZATION.md#5-asymptotic-contrast-and-point-queries). Here j indexes decomposition terms. Write K for the resulting active piece count and E for its energy, so √(KE) approaches the joint price.

Use a large **fixed** replication factor B. Decompose each Bm_j into powers of two. For every summand n and tile length p form four signed trains of n cells using a complementary pair and their negatives. Choose the separation at least the largest np, and at least twice the support radius of the compact profiles including any negative tails. Inside one text field, write the n-cell string for each occurrence using the same train signs but the word for the desired label. The string starts at the occurrence's center. Blank text entries are binary zeros. The plus and minus fields at occupied entries are complementary bits. They are read by opposite template signs.

For a fixed occurrence the two opposite trains cancel the constant offset. The complementary pair cancels all terms between different cells. Negative offsets exchange the order of the factors in the aperiodic correlation. For multiple occurrences the signed text is the sum of the placed strings because their supports are disjoint. Linearity then gives the **sum of all responses** at every query, including positions within a cell length of either end. [JointSlide](JointSlide.lean) checks both directions, [JointMessage](JointMessage.lean) checks nonoverlap and additivity, and [JointBinary](JointBinary.lean) proves the identity for four binary fields and any list of admissible occurrences.

For N starts the text string of a field fits in N+np−1 sites. Store one such string for each allowed message, including the empty message, for every field. A template reads its selected string by placing its corresponding train at the beginning of that slot. All other locations are zero in that field's template. Changing the number or positions of the hits changes neither the train's norm nor its total, and each train needs only a bounded allowance for zero gaps. The template is selected independently of the queried start. In particular all messages use one and the same text.

Per copy of this construction the active piece allowance is 4BK plus at most one gap per train and a bounded end cost, the active energy is 4BE, and the product at each position is 4B times the requested signal. The train count is O(log B) for a fixed decomposition. Choose B large before fixing the separation, then repeat the entire construction to reach any sufficiently large k up to a vanishing relative rounding loss. The extra piece fraction can be made arbitrarily small. Pad and calibrate as in [the universal text construction](UNIVERSAL.md#2-one-exact-text-for-all-words). If necessary add an initial zero guard and enough ones or zeros to reach exactly half ones before taking two long equal plateaus. This makes all window norms shared. The baseline component is orthogonal to every active template. Since the total text size can be chosen freely, G may need to be very large relative to N. For rational target profiles common rational approximations of the two mixing coefficients followed by integer scaling preserve the exact shape. For decision inequalities choose rational solutions in the same rational polyhedron first. Calibrate relative to the most demanding hit and failure levels over the library and the zero background. The prescribed strict slack absorbs all rounding.

### Independent sites

Take just one label, a pulse at zero. At every ratio below the [flat isolation constant](PEAKS.md), some fixed spacing S allows **every** subset of an S-spaced grid to be selected independently, with all other scores at the identical failure level. In fact the same text can realize any set with pairwise distances at least S. The analogous threshold with merely Boolean guarantees is the ordinary isolation constant. Necessity follows already by asking for one interior hit. Thus requiring exponentially many such words costs no asymptotic ratio beyond the corresponding isolated-hit requirement when the spacing can grow. The text-size and spacing requirements are significant. This result is consistent with the [1/4 threshold for all 2^N words](UNIVERSAL.md).

The norm comparisons, convergence, calibration and storage layout above use written proofs. The formal and computational checks for the explicit 12-spaced example are listed [separately](SPARSE_BOOK.md).
