# How the exponent controls approximate summation

There are t independent inputs in {0,…,N}. Each position may use its own arbitrary table into a finite abelian group G. The decoder sees the sum in G and returns a natural number. Write D* for the least possible maximum absolute error relative to the ordinary integer sum. Write M for the order of G and E for its exponent, the least positive integer that annihilates every element.

The prose explains the argument. The precise finite statements are in [ExponentLaw.lean](ExponentLaw.lean) and [TwinLaw.lean](TwinLaw.lean). The asymptotic readings are separate deductions.

## Two finite guarantees

The integer B(t,A) below has a four-candidate formula, where A is a budget in code units and the alphabet parameter N is implicit. For every such group, t≥1 and N≥0,

    ⌈B(t,E)/2⌉ − N⌊40√M⌋ ≤ D* ≤ ⌈B(t,E−1)/2⌉,
    B(t,E−1) ≤ B(t,E) + N.

For any positive integer R with M≤Rt and M≤RE we also have

    ⌈B(t,E)/2⌉ − 12,800,000 NR ≤ D*.

Both bounds hold for completely arbitrary deterministic tables and decoder, including wraparound. The second constant is deliberately conservative. See the [linear remainder theorem](BOUNDED.md). The upper construction uses one cyclic subgroup of order E, a common integer gain and at most two types of truncated integer division.

* When M=o(t²), the error normalized by Nt differs from B(t,E)/(2Nt) by a quantity tending to zero, uniformly for N≥1. If M/min(t,E) stays bounded, the unnormalized discrepancy between D* and B(t,E)/2 is O(N).
* Optimizing over all groups with at most M states gives the first bound with E replaced by M since B is nonincreasing in its budget and the cyclic group attains the upper bound.
* Both orders are necessary even for arbitrary predictors using N,t,M,E, as shown by [two layouts sharing all four parameters](LANES.md). A simpler example shows why the leading term B/2 needs the square-root correction. For G=C_b×C_b, b≥2, t=2(b−1) and N=1, two independent counters recover the exact sum. Yet B(t,b)=b−2=√M−2. This also prevents the first asymptotic statement from extending to all M=O(t²). [Lean family](ExponentBatch.lean)

The results are additive. They give no small relative error guarantee near zero. At small sizes use the [exact byte and rectangular results](FRONTIER.md) when applicable.

### What Lean checks

[finiteLaw](ExponentLaw.lean) proves the first pair of inequalities in feasibility form, with an integer r satisfying r²≤1600M. [linearLaw](TwinLaw.lean) proves the second converse. [Achieves](ExponentLaw.lean) quantifies directly over the original [Register.Works](Register.lean). [frontierIff](PlanFour.lean) identifies the executable integer formula with an optimization over lists of arbitrary nonnegative caps. The estimates of D* follow by taking the least achievable integer error. The discussion of limits and the equivalent real-variable interpretation below are mathematical consequences, outside the Lean statements.

For a numerical check run `python3 -B exponent.py 255 256 2048`. The default assumes a cyclic group. Use `--exponent 1024` for a group of order 2048 and exponent 1024. The program takes the maximum of the lower bounds above, the [two-step bound](LANES.md) with D(G)≤max(E,⌊M/2⌋+1), and the byte and rectangular converses where applicable. It reports this bound and the constructive upper bound, together with the gain, short cap and number of rows taking one extra code unit. For [dyadic byte instances](DYADIC.md) with exponent 4t and order 8t, the output gives the exact split result in `upper` using `split_design`. The scalar construction in `design` retains its own `one_lane_upper`. [Tests](check_exponent.py) include exact dynamic programming for rational gains, enumeration of small groups and full raw-input checks of the decoder. [Data](exponent_checks.json)

## Calculation

Write A=ct+r with 0≤r<t. For h between 1 and N+1 put

    f_h(j) = max(h−1, N−hj),
    B(t,A) = min_h ((t−r) f_h(c) + r f_h(c+1)).

Use B(0,A)=0. The only gains needed are the floors and ceilings of (N+1)/(c+1) and (N+1)/(c+2), replacing zero by one. These are the breakpoints of a piecewise linear function of h that is nonincreasing before both and increasing after both. [Proof of the reduction](PlanPieces.lean)

Use budget A=E−1. Take r rows of cap c+1 and the rest of cap c. Encode x as min(⌊x/h⌋,cap) times a fixed element of order E. Such an element exists since one can combine elements of coprime orders. The [formal proof](ExponentOrder.lean) uses only gcd and maximality. There is no wrap, so the integer code sum z can be read. Each residual lies between 0 and f_h(cap). Decode by hz+⌊B(t,A)/2⌋. The error is at most ⌈B(t,A)/2⌉. [Full construction](ExponentUpper.lean)

The endpoint difference forces residual range at least N−h·cap, and the h successive residues of 0,…,h−1 force at least h−1. The floor construction attains both requirements simultaneously. Each f_h is convex and nonincreasing in the cap. Thus the best total range at fixed h and total cap ≤A is attained by adjacent caps. [Supporting-line proof](PlanBalance.lean) Lowering a positive budget by one costs at most N by replacing a positive cap by zero.

For real p≥0 write p=c+θ with c=⌊p⌋. Set F_N(p)=min_h ((1−θ)f_h(c)+θ f_h(c+1)), so B(t,A)=t F_N(A/t). Equivalently F_N is the minimum over real slopes a≥0 of the lower convex envelope, at mean cap at most p, of the costs

    w(a,j) = min over q : {0,…,N} → {0,…,j} of range_x (x−a q(x)).

This last assertion follows by the simultaneous comparison below. It is important to take the envelope with a *single* common slope.

### Why fractional slopes cannot help

For 0≤a≤1 the endpoints give w(a,j)≥max(0,N−j)=f_1(j). Take 1≤h≤N, write a=h+δ with 0≤δ≤1, and set k=⌊N/h⌋, λ=min(1,kδ). For *every* cap j simultaneously,

    w(a,j) ≥ (1−λ) f_h(j) + λ f_{h+1}(j).

To see this, suppose a row has residual range W<h. Two inputs h apart must differ in code by exactly one. A smaller code difference gives a residual difference at least h, and a larger difference at most −h. Thus the cap must be at least k. There is an upward adjacent step from x to x+1 among the first h increments. Its residual drops by at least h−1+δ. Advancing the latter input by (k−1)h decreases the residual by exactly another (k−1)δ. Hence W≥h−1+kδ. This proves the displayed inequality for j≥k, including the case W≥h.

For j<k one has W≥h and also W≥N−hj−jδ. Here f_h(j)=N−hj≥h and f_{h+1}(j)≤f_h(j). If the two integer costs are equal or λ=1, these bounds suffice directly. Otherwise their difference is at least one, so λ times the difference is at least jδ. This proves the assertion. For a≥N+1 a nonconstant table has an adjacent change costing at least N and a constant table costs N. Averaging the displayed inequality with the same λ in all rows excludes improvement over the best integer gain.

## Proof of the lower bound

### 1. Reserve a few rows for corrections

Subtract the zero-input value on each row. T is the set of attainable sums on the reserved rows, initially {0}. Put v=|T| and let u be the least positive integer with v≤6u². Reserve an additional row whenever some value s in that row has boundary b=|(T+s)∖T| satisfying 8b≥u. Then v increases by at least b. After r selections the invariant r²≤1600v holds. Indeed r≤98u by the invariant, so 2r+1≤197u≤1576b. In particular r≤40√M. [Reserve procedure](BankReserve.lean)

Let S consist of zero and all values on the remaining rows with both signs. Write B_j for all sums of at most j elements of S. The boundary size is unchanged by sign and subadditive under addition. Each remaining boundary is at most d=⌊(u−1)/8⌋. We have 40ud<v since for d≥1 we have u≥9 and 40ud≤5u(u−1)≤6(u−1)². For every y in B_{20u}, more than v/2 ordered pairs of elements of T have difference y. Double counting gives

    B_{20u} ⊆ T−T,                  |B_{20u}| ≤ 2v ≤ 12u².

[Counting proof](AxisBoundary.lean) If the subgroup generated by S lies in this ball, give every letter load zero. Otherwise there is a shortest word of length 20u, by taking a prefix of a longer shortest word. Length always means word length in S.

### 2. A long straight segment

Rank the letters by distinct integers. Among shortest words for the chosen endpoint maximize the sum of ranks. If no letter occurs at least 12u times, sort by rank and split at a rank change with at least 4u letters on each side. The first rank block reaching 4u ends before 16u. Sums formed by adding one prefix from each side are all distinct. Equality at different total lengths would shorten the word since every subword is shortest. Equality at equal lengths would allow replacement of lower ranks by equally many higher ranks. This puts at least (4u+1)² elements in B_{20u}, a contradiction. Thus some g has multiples of length exactly |j| for |j|≤12u. Its order is at least 24u. [Grid](AxisRoute.lean) · [Extraction](AxisLine.lean)

### 3. Integer coordinates from short words

Build a list of representatives starting with zero. If for some representative x and letter s the element s+x cannot be written as y+zg with y already on the list and |z|≤12u, add s+x. The translates of {0,g,…,12ug} by distinct representatives are disjoint. Up to the first u+1 representatives all lie in B_{20u}. Hence we stop at m≤u representatives, each reachable in at most u−1 steps. [Packing](AxisPack.lean)

For any a in B_u and any representative v, write

    a+v = P_a(v)+D_a(v)g,           |D_a(v)| ≤ 3u.

To see existence, read a letter by letter. A one-step offset bounded by 12u must in fact have magnitude at most 2u+1 by geodesicity. If the previous offset has magnitude at most 3u, the new one still lies within 12u, so geodesicity bounds it by the distance between the partial sum plus v and its new representative, at most 3u. Uniqueness follows from separation and the order of g. The map P_a is a permutation, with inverse P_{−a}. [Local coordinates](AxisChart.lean)

Set Q(a)=Σ_v D_a(v). If s+x=y+zg with x,y representatives, s a letter and |z|≤3u, compare v+s+x evaluated first by v+s and first by s+x. The resulting offsets differ by at most 12u. Separation and geodesicity force identical final representatives and offsets. Summing over v and using the permutation property yields

    Q(s)+Q(x)=Q(y)+mz.

Consequently Q(0)=0, Q(g)=m, and Q(−s)=−Q(s). Any word of letters with group sum y has a representation y=x+zg such that the sum of its letter loads equals Q(x)+mz. We make no assumption that different words with the same group sum have equal load. [Additivity](AxisLoad.lean) · [Arbitrary words](AxisWord.lean)

Let h be the smallest positive total load of any word. It divides every load because signs are available. Set q=Q/h on letters and b=⌊3um/h⌋. Then |q|≤b, and a word of load one exists. If a word's new load differs from kE by at most 2b, subtract kE copies of a unit-load word. The group total is unchanged because E annihilates G. The remaining unscaled load has magnitude at most 6um. Since |Q(x)|≤3um, we have |z|≤9u, so the group sum lies in B_{10u}⊆T−T. The correction statement works for any word, regardless of length or repetitions. Only the final difference of two attainable reserve sums uses real input positions. [Period argument](AxisPeriod.lean) · [Both cases](AxisDichotomy.lean)

### 4. The ordinary sum and possible wraps

Let l=t−r be the number of remaining rows. Write q_i(x) for the integer load of the letter in row i. Its absolute value is at most b. A pair of inputs on these rows gives horizontal coordinate z=Σ(q_i(x_i)−q_i(y_i)) and vertical coordinate V=Σ(x_i−y_i). If z is within 2b of a multiple of E, the correction lemma makes the messages equal at a cost of at most rN in vertical separation. We show directly that one can attain

    V ≥ l F_N(E/l)

under this condition when l>0. The claim for l=0 needs no proof. Reversing the signs of all loads if necessary, suppose H=Σ q_i(N)≥0. Set e=Σ max(0,q_i(N)).

**When e≤E**, minimize W(a)=Σ range_x (x−a q_i(x)) over a≥0. A minimizer exists by piecewise linearity and nonnegativity. For each row choose an ordered pair attaining its range. At an interior minimum the active choices include both nonnegative and nonpositive total horizontal coordinates, by the two one-sided derivatives. At zero the endpoint choice gives H≥0, and the right derivative gives the nonpositive choice. For a maximizing pair the inputs attaining the maximum and minimum residual can be varied independently. Change *one input* at a time. Each change moves the coordinate by at most 2b. Take the last nonnegative coordinate before crossing (or an exact zero). Then 0≤z≤2b and V=W(a)+az≥W(a).

For 0≤a≤1, set c_i=min(N,max(0,q_i(N))). The endpoint range is at least N−c_i for q_i(N)≤N and the claim is trivial otherwise. Slope 1 and the code min(x,c_i) attain N−c_i. For a≥1 clip each table to [0,c_i]. Clipping negative values lowers the residual to x≥0, while clipping a large value raises it to at most N−a q_i(N) when 0≤q_i(N)≤N, or at most zero when q_i(N)>N. When q_i(N)<0 the endpoint range already exceeds N. Hence no clipped range increases. For a>2N any nonconstant integer table costs more than N and may instead be replaced by a constant. As Σ c_i≤E, these bounds imply W(a)≥l F_N(E/l).

**When e>E**, it suffices to find pairs giving at least the larger of

    lN − ⌈N/2⌉E,                 l⌊N/2⌋.

Indeed the constant table and the binary table splitting the alphabet into two nearly equal consecutive intervals at slope ⌊N/2⌋+1 give F_N(p)≤N−⌈N/2⌉ min(p,1). In particular F_N(p)≤N/2 for p≥1.

Start at (H,lN) using all endpoint pairs. If H≥E, take the largest multiple kE≤H. The desired drop δ=H−kE satisfies δ<E and 2δ≤H≤e. On any row with positive load c=q_i(N) the two midpoint pairs (N,⌊N/2⌋) and (⌊N/2⌋,0) have loads summing to c. Pick the smaller load. This drops the horizontal coordinate by at least c/2 and at least 1, by at most 2b, and costs at most ⌈N/2⌉ vertically. There is enough total drop. Stop as soon as the target is reached or crossed. The first bound follows since at most δ changes suffice. At most l rows change and each retains at least ⌊N/2⌋, giving the second bound.

If H<E, zero can be reached or crossed by erasing positive endpoint pairs, and E by erasing negative ones since e>E. Each change moves by at least 1 and at most b. The cheaper distance is at most E/2, giving the first bound. The two procedures erase disjoint sets of rows, so one erases at most l/2 rows, giving the second bound. [Both wrap cases](GainMid.lean)

Finally append r constant tables to an optimal mixture for the l remaining rows. This shows t F_N(E/t)≤l F_N(E/l)+rN. Paying for the reserve on both sides proves B(t,E)≤2D+2rN for any feasible decoder. [From pairs back to the original inputs](BankJoin.lean)

### Discrete certificate for the price argument

The Lean development avoids derivatives entirely. For l rows let D₀=4bl+1. Score a pair by D₀V−Az. Choose the least nonnegative integer A at which a maximizer has z≤0. At A−1 there is a maximizer with z≥0. If A=0 use the endpoints instead. The second pair is within 4bl of optimum at A. Exchange the inputs one at a time between these two pairs. Each intermediate choice has a complementary choice, preserving their total score. As the complement cannot beat the optimum, every intermediate pair loses at most 4bl. Take a pair with 0≤z≤2b. Its integer V is at least the integer price inferred from the maximizing score, since the loss is less than D₀. [Complementary exchange](GainPairs.lean) · [Peak selection](GainPeak.lean) · [Simultaneous integer comparison](GainMix.lean) · [Integer bound](GainSlopes.lean)

For the [linear remainder proof](BOUNDED.md) the same argument uses a target Y in [0,H]. Choosing the first A with a maximizing z≤Y gives the following certificate whenever all choices within 2b of Y have V≤U. For every pair (z,V),

    D₀ V − A(z−Y) < (U+1)D₀.

At some common integer gain h the sum of the row prices also satisfies D₀ Σ f_h(c_i)+AY < (U+1)D₀. Here c_i=max(0,q_i(N)), which can exceed N. [Targeted certificate](BoostPrice.lean)
