# A finite game for every fixed Pearson decision word

[Five-probe theorem](BULK.md) · [Stabilization length](STABILIZATION.md) · [Repeated words](REPEATS.md) · [Exact three-period family](PERIODIC.md) · [Eleven-cycle formula](CURVE.md) · [Size of price tables](PRICES.md) · [Five-start radical obstruction](RADICALS.md) · [Switch theorem](QUARTIC.md) · [Exact algebraic values](ALGEBRAIC.md) · [Arithmetic and monotone thresholds](TRIPLES.md) · [Exact program](word_game.py) · [Two-label certificates](word_checks.json) · [Shortening proof](WordShort.lean) · [Dual bounds](WordDual.lean)

## 1. Question and answer

Fix any nonconstant word b of h+1 zeros and ones. Which variance floors allow these particular h+1 consecutive outcomes of a Pearson threshold search? For example, ruling out 011 and its reversal and complement forces every answer to repeat after two starts. Here we allow arbitrary fixed h and impose both piece budgets simultaneously.

The text is binary with at most r=⌊κk⌋ disjoint arithmetic pieces, κ>0 fixed. Its two letters are normalized to 0 and 1. The real template of length W has at most k disjoint arithmetic pieces. Both length and pieces are free to vary. The threshold θ is fixed in (−1,1) and the margin is γ=1/G at every start. A one means correlation greater than θ. Let M be the least squared norm of a centered window, with all windows and the template nonconstant. Define

    R = 2γ² M / ((1−θ²) k).

Write R_b(k,G,κ) for the supremum of R over texts and templates realizing the word. We can require that the text has length W+h. Cutting down to the h+1 starts cannot increase piece counts or decrease M. We can also restrict the inputs to integers without changing the following limit.

**Theorem.** As k,G independently tend to infinity, R_b tends to V_b(κ)/2. The finite optimization defining V_b is

    maximize over feasible circulations f
      minimum over probability vectors w on hit/miss pairs
        Σ_e f_e E_e(w).

Every E_e is a positive semidefinite quadratic form over rationals. The graph depends only on h. The objective in f is concave, as the minimum of linear functions. The size depends exponentially on h. At fixed h this removes W,k and G from the optimization entirely. The result concerns feasible decision sequences and their variance, without a claim about optimal query complexity.

For the word 011 the certified limits include

| κ = text budget / template budget | Limit of R, rounded |
|---|---|
| 1 | 0.535898385 |
| 6/5 | 0.629510429 |
| 5/4 | 0.647063997 |
| 4/3 | 0.673708380 |
| 3/2 | 0.723511755 |
| 5/3 | 0.766338404 |
| 7/4 | 0.776022649 |
| 2 | 0.777811993 |

For a rational ratio all the three-start values have degree at most two. [The algebraic calculation](ALGEBRAIC.md) gives an exact affine segment including 3/2 and proves that the four-bit word 0110 has value 5/8 for κ≥5/4. The [rational brackets](word_checks.json) have width below 10⁻¹². At κ=3/2 the separate estimates give only min(1.5·0.535898385, 0.777811993)≈0.777812. The strict improvement comes from requiring the text segmentation to be consistent with the pieces that make the template estimate large. Reversing b and complementing b preserve V, by reversing coordinates and negating contrasts respectively. Thus this row gives the limiting transition to forced period two for the joint budgets.

## 2. The game

For every pair (i,j) with bᵢ=1 and bⱼ=0 let wᵢⱼ≥0, summing to one. Form the raw contrast

    c = Σᵢⱼ wᵢⱼ (xᵢ−xⱼ) = Σᵢ aᵢ xᵢ

where xᵢ denotes the length-W window. In particular Σaᵢ=0. An edge consumes a single template piece, of length 1≤l<32(h+3). It carries l+h text bits. The first h and last h bits are the start and end states' bit fields. Overlaps agree, including for l<h.

A state also records one of three modes for the current text position. A ready position starts a new text piece and pays one. It can finish immediately, continue with the same bit in a constant piece, or start an arbitrary pair. A continuation of a constant piece pays nothing and can finish or continue if the next bit is equal. The second site of a pair pays nothing and must finish. Finishing makes the next position ready. This automaton represents exactly the binary arithmetic partitions, since a piece of length at least three must be constant. Each edge cost d_e counts the starts among its l consumed positions. The h lookahead positions are paid when consumed.

On the edge let S=Σcⱼ, T=Σ(2j−l+1)cⱼ for 0≤j<l. Define E_e by projecting the contrast onto the space of affine functions on these l positions:

    E_e(w) = S²/l + 3T²/(l(l²−1)).

Omit the second term at l=1. The projection has absolute mass at most 4h. Indeed each pair contrast is a signed sum of at most h simple shifts of the binary first difference. The calculation in [the arithmetic projection bound](TRIPLES.md#4-arithmetic-template-bound) gives mass at most four per shift. This also bounds E_e by a constant depending only on h.

A feasible circulation consists of weights f_e≥0 with equal entering and leaving mass at each state, Σ f_e≤1 and Σ d_e f_e≤κ. The two inequalities account for unused template and text budgets. Including zero flow is harmless. There are positive-value cycles, for example take isolated ones spaced h+1 apart and singleton template pieces. The h+1 shifts of that periodic text form a permutation matrix on a period. A small enough positive cycle mass meets both budgets.

## 3. Why finite lengths suffice

Put m=h+3. A longer piece can be shortened **without increasing either budget**, preserving or increasing its projected energy in expectation simultaneously for every contrast. This simultaneous statement permits choosing the contrast after constructing a flow.

The following fixed-length replacement works already at l≥h+6. Only the subsequent length interpolation requires l≥32m. At l≥h+6 keep the first h bits and the h bits immediately following the piece fixed. The free positions are [h,l). Each free bit participates in every offset. Its coefficient in S is zero, and its coefficient in T is −2Σi aᵢ, independent of the position. Thus S is fixed and T depends affinely on the free count of ones.

**Keeping the text partition.** For a piece crossing a boundary of the free interval, its part outside is fixed. A piece ending or starting exactly at that boundary is not a crossing piece.

* If at least one text piece lies wholly in the free interval, shrink the portions of crossing pieces inside to one site apiece. Keep the leftmost site for a left crossing and the rightmost for a right crossing. Replace all wholly contained pieces by a single constant piece filling the rest. Its two possible values bracket the original count of ones.
* Otherwise one crossing piece covers the whole interval, or two meet inside it. A single such piece must be constant. For two pieces at least one is constant. A nonconstant crossing has exactly one site inside and must keep it. If both are constant, move their common boundary to leave one site on one side or the other. Again the counts bracket the original one, possibly with equality at both ends.

In each case the interior is now constant apart from at most its first and last bits. More explicitly, if the surviving end stubs occupy a total of t∈{0,1,2} sites with b ones, the choices with a complete interior piece give counts b and b+l−h−t. For two crossing constant pieces of different values the choices give 1 and l−h−1. Two equal constant pieces, a forced single-site crossing adjacent to a constant, and a single spanning constant all give a fixed count. The case of two forced single-site crossings cannot span six or more sites. The templates on other pieces see exactly the same text as before, since the lookahead of every earlier piece is preserved. At this fixed l, randomize between the two counts so their mean is the original count. The distribution may depend on the text path and is independent of the contrast. Convexity of T² ensures the required energy inequality for every w. A degenerate bracket uses just one choice.

**Mode-level certificate for the fixed-length step.** [WordReplace](WordReplace.lean), [WordRoute](WordRoute.lean) and [WordBracket](WordBracket.lean) work on a single legal path. For a target bit that occurs strictly inside the free interval, choose one such position j. Fill the interior with that bit and retain a boundary bit where continuation of a constant requires it. An extra start forced by the left mode can be charged to an old start in [1,j] with local indices starting at zero. A start forced by the right mode has a separate witness strictly after j. If the target is absent from the interior, it is already constant and the original path suffices. This proves the two count inequalities while preserving modes. The reduced end bits may depend on the chosen path. Freezing both original bits unconditionally can cost extra. For example, 0010 followed by 0 with initial mode continuing constant and final mode ready can use a single new pair on the last two sites. With both end bits frozen, the all-one interior 0110 needs two starts.

**Changing the length.** In each resulting pattern vary only the long constant stretch. It can give length m or 2m with the same outside text and no new pieces. The free interval still has at least three positions. For a variable length n, S is constant and T_n is affine in n, since the fixed boundary contributions have affine weights and the free count is affine. Hence

    m T_l = (l−m) T_{2m} − (l−2m) T_m.

Write c₁=E_m, c₂=E_{2m}. We have S²≤m c₁, 3T_m²≤m³c₁ and 3T_{2m}²≤8m³c₂. Applying (v−u)²≤5u²+(5/4)v² gives 3T_l²≤10ml²(c₁+c₂). Therefore

    2(S²(l²−1)+3T_l²) ≤ 22ml²(c₁+c₂) ≤ l(l²−1)(c₁+c₂).

An equal mixture of the two shorter lengths suffices. [WordShort](WordShort.lean) proves the quadratic and interpolation estimates in integer scaling.

Perform the replacement from left to right on every long template piece. Each realization respects the original budgets. A later replacement preserves the boundary bits seen by all earlier pieces. This is an argument about bounding a projected contrast, so it need not preserve the old score, its variance or the decisions.

## 4. Passing from the graph to actual Pearson scores

### Upper bound

For each shortened realization, read the first W′ sites as a path of at most k edges. It has text cost at most r. Remove cycles until a simple residual path remains. The residual has fewer than 3·2ʰ edges and energy O_h(1), uniformly over contrasts. The expected edge counts of the cycles divided by k give a feasible circulation f. Thus, for every w, on the **original** template partition the squared norm of the projection z of c satisfies

    ‖z‖² ≤ k Σ f_e E_e(w) + O_h(1).

Choose a minimizing w for this f. Since the centered unit template y belongs to the piece space, ⟨y,z⟩=⟨y,c⟩. The finite test in [Section 2 of the triple argument](TRIPLES.md#2-a-finite-computable-criterion) applies to every pass/miss pair and hence their convex combination. The variance difference is at most h. Use the parameters

    Y=2γM−h|θ|/2,    A=|θ|+γ,    U=k V_b+O_h(1),    L=4hk+h/2.

The choice of L follows from ‖z‖₁≤4hk and |Σz|=|Σc|≤h. The first term is rounded up for simplicity. When Y>0 and A<1 we have

    Y² + max(0,YA−L)²/(1−A²) ≤ M U.

As in the triple proof, this implies limsup R≤V_b/2. The case Y≤0 gives R tending to zero.

### Lower bound

Take an optimal f, which exists by compactness and continuity, and a minimizing w*. Use a direct sum of the projected edge vectors, with each component weighted by √f_e. Denote the resulting combination by z*, and by zᵢⱼ the vector for a single hit/miss pair in the same space. Differentiating the squared norm along the feasible segment from w* to the pure pair gives

    ⟨z*,zᵢⱼ⟩ ≥ ‖z*‖² = V_b       for every hit i and miss j.

Decompose f into a finite nonnegative combination of directed cycles. This follows by following positive edges until a vertex repeats and subtracting the smallest flow on that cycle. For each cycle repeat it the integer part of (k−B) times its coefficient, with B a fixed reserve. In detail, for cycle j with length nⱼ and edge-flow coefficient λⱼ, use ⌊(k−B)λⱼ⌋ copies. Relative to scaling by k−B the discrepancy for any edge statistic bounded by D is at most D Σ nⱼ, independent of k and G. The same estimate applies to the projected norm and every dot product because the edge alphabet is finite. The two total costs before adding bridges are bounded by k−B and κ(k−B) respectively. If the bridges and baseline need at most C pieces on either side, choose B≥(C+1)max(1,1/κ). A closed walk spells a periodic bit string, including across the wrap, by consistency of the h-bit states. The mode component describes a valid text partition after cutting the period, with at most a constant extra cost per train. If it never starts a piece, its text is constant.

Use the projected contrast at w* as template on each consumed piece. At the end of a train append h lookahead bits from its periodic continuation, with zero template there. This keeps each train's last windows correct. The template sum on a closed cycle vanishes, since each shift sums to the same value and projection preserves sums. Call the template on the trains z, extended by zero. If aᵢ=⟨z,xᵢ⟩, then

    ‖z‖²=k V_b+O(1),      min_hit aᵢ − max_miss aⱼ ≥ k V_b−O(1).

There are only O(1) trains. Choose B large enough to pay both for bridging and for a constant number of additional pieces in each budget, using κ>0. The active length is O(k). For any 0<δ<V_b/2 choose W a multiple of four within O(1) of 2(V_b/2−δ)(1−θ²)kG². Fill the remaining sites with a long zero and a long one block to get W/2 ones. Append the first h bits of the whole text so that every window has the same squared norm W/4. On equal-sized common interiors of the two long blocks place a centered unit baseline with opposite constants. It has identical normalized dot product 1−O(k/W) with all windows and is orthogonal to z. More explicitly, let β be this common normalized dot product and define A₀=(min_hit aᵢ+max_miss aⱼ)/(2‖z‖√M). Since aᵢ=O(k), ‖z‖ is of order √k and M is of order kG², A₀=O(1/G). Mix z/‖z‖ and the baseline with coefficients √(1−u²) and u. The required midpoint is uβ+√(1−u²) A₀. It is within O(1/G) of u uniformly. Evaluating at θ±D/G for large enough fixed D brackets θ strictly inside the domain, giving the required u by continuity as in [the triple construction](TRIPLES.md#5-attaining-the-constants). The squared half-gap divided by γ² is at least V_b/(V_b−2δ)+o(1)>1. Rational approximation within the same arithmetic pieces and clearing denominators preserve these strict inequalities. This establishes liminf R≥V_b/2.

## 5. Computing certificates

The [reference solver](word_game.py) uses integer and rational arithmetic. It groups edges with given endpoints, length and text charge by the number of consumed ones. Only the extreme counts need be retained. Indeed the endpoints determine the change in the rolling sum, and the slope moment difference between consecutive windows is affine in the rolling sum:

    T_next − T_now = (l+1) x_out + (l−1) x_in − 2 sum_now.

[WordRolling](WordRolling.lean) derives this identity from the sums and proves the fixed-count and varying-length consequences for every offset. Consequently mixtures bracketing the count dominate intermediate counts for every contrast. This pruning also applies to a partial path before extending it by the same suffix. The code retains representatives at lower charges if they already bracket the count. A Gram matrix dominated entry by entry by one with no larger text cost can be dropped because the mixture weights are nonnegative. These reductions preserve the value by replacing any use of a discarded edge by a mixture with the same endpoints, and every retained edge can still be realized.

An upper certificate consists of w, a nonnegative text price P, a nonnegative T and vertex potentials π with

    E_e(w) ≤ T+P d_e+π(end)−π(start).

It implies V_b≤T+Pκ. For finite inputs the path argument gives U=kT+rP+max π−min π directly, with no asymptotic term. The functions `exclusions` and `gate` apply this test. The solver uses a sign-reversed form of [Karp's cycle-mean calculation](https://www2.eecs.berkeley.edu/Pubs/TechRpts/1977/29121.html) and checks the potential inequality directly on all retained edges. Its validity can therefore be checked without trusting how the price was chosen.

For a lower certificate take a budget-feasible mixture of cycles. For the mean Gram matrix Q on any cycle, every probability vector u obeys

    uᵀQu ≥ 2 wᵀQu − wᵀQw.

This follows from nonnegativity at u−w. The right side is affine in u and can use a different w for each cycle. Summing the weighted affine bounds and taking the smallest column gives a lower bound for every contrast. The general solver adds supporting functions and solves a finite linear program by exact simplex pivots. Its iteration limit affects the width of the interval. The reported endpoints are independently valid even if a target precision is missed. For two contrasts the solver also implements a one-dimensional search over mixtures with an exact quadratic lower check. No polynomial convergence rate is assumed.

To reproduce the joint value at a text-to-template budget ratio of 3/2 from this directory, run

```sh
python3 -B -c 'from word_game import *; a,b,*_=solve_pair(game("011"),Fraction(3,2),46); print(float(a),float(b),b-a)'
```

The convex combination of pass-minus-fail features is the geometric margin problem of finding the distance between two convex hulls. See [Bennett and Bredensteiner](https://www.robots.ox.ac.uk/~cvrg/bennett00duality.pdf) for this classical interpretation. The specific issue here is how to optimize that distance over the legal overlapping windows under two segment budgets. The reduction in Section 3 and the construction of a common Pearson baseline in Section 4 address that issue. We make no priority claim for the general geometry, cycle algorithm or circulation decomposition. Related problems include [Schroeder, Kinzel and Kanter's study of perceptron capacity](https://arxiv.org/abs/cond-mat/9607040) on a random bit sequence and [Briechle and Hanebeck's normalized matching algorithm](https://isas.iar.kit.edu/pdf/SPIE01_BriechleHanebeck_CrossCorr.pdf) using a rectangular representation. Our question is extremal feasibility of a specified output word with simultaneous segmentation budgets. These comparisons do not establish novelty.

The integer checks use [98,396 short path cases](check_word.py), direct recomputation of the projected moments, edge prices and cycle witnesses. [WordDual](WordDual.lean) checks the integer potential summation and support inequalities. The passage from the path lemmas to flows, the limiting argument and the passage to real Pearson inputs use the written proofs above. The solver and the linear program have not been verified end to end in Lean.

## 6. Four consecutive decisions

At κ=3/2, [the general solver](check_patterns.py) gives the following [rational certificates](patterns_checks.json). Decimal endpoints below are rounded outwards. Every nonconstant binary word of length four is represented up to reversal and complement.

| Word | Lower | Upper |
|---|---:|---:|
| 0001 | .6648413 | .6648428 |
| 0010 | .6087464 | .6087501 |
| 0011 | .6305147 | .6305166 |
| 0110 | .6249972 | .6250005 |
| 0101 | 1 | 1 |

The first four rows are exactly the non-period-two cases up to these symmetries. For any list of at least four decisions, a disagreement two starts apart occurs inside a four-start block. Thus for this budget ratio the supremum allowing a non-period-two list of **at least four starts** tends to the quartic number 0.664841356566226… . The [exact calculation](QUARTIC.md) also classifies the maximizing word for every positive budget ratio. The lower side uses exactly four starts. Requiring a prescribed larger number of starts can lower the value further. The finite tests need the margin promise throughout, and the tabulated limiting constants alone are not valid finite exclusion tests.

[The linear scan](binary_cutoff.py) also has a fallback using the [full three-start curve](CURVE.md) if the fixed tables do not decide. It uses a precomputed finite table, with no graph search per input. It rounds T, P and the potential range up to millionths. For three starts it takes the minimum energy bound over nine certificates, each valid for every pair of budgets. For four or more starts it can also check all four forbidden classes, taking the maximum bound among them. For five or more it can then use [eight five-bit classes](RADICALS.md). The [table audit](check_forcing.py) checks the twelve four-bit and twenty-eight five-bit forbidden words by symmetry and reproduces [three integer profiles](forcing_checks.json) with r=1495, s=1000, W=2⁴⁰ and 331 starts. All three individual budget tests are inconclusive. One profile is resolved by the three-start bound. Another requires at least the four-start bound. The third needs the five-start test. All three give 166 singleton hits, verified by recomputing the 331 scores on the original compressed input.

## 7. Independent upper-bound check without graph pruning

The [second verifier](check_complete.py) reads the rational prices, contrasts and vertex potentials from the records. It does not import the search program, its automaton, its moment recurrence or its edge pruning. It checks every displayed upper certificate for all segment lengths, including lengths beyond the bound used in the optimization. Here is why its different test is sufficient.

At a fixed length, fix the first h bits and the following h-bit state. For l≥h+6, apply the fixed-length replacement in Section 3 to the current text partition, preserving the incoming and outgoing modes of the template piece. Crossing pieces still intersect the free region in at least one site, so a continuing constant or an unfinished pair still crosses the same boundary. In particular the number of starts charged inside this edge cannot increase. A break exactly at a boundary stays a break. The reduced free interval has the form u, followed by l−h−2 equal bits, followed by v. It suffices to check the two extreme counts since energy is convex in the count.

For each bit pattern compute all nine minimum segmentation costs in the min-plus semiring. The rows and columns are ready, continuing constant, second of pair. For adjacent equal bits the transition rows are (1,1,1), (0,0,∞), (0,∞,∞). For unequal bits replace the middle column with ∞. Consecutive equal bits multiply the same matrix. Its third power equals its fourth, so these costs are fixed once the central run has length at least four. [WordTail](WordTail.lean) checks this stabilization. For the fixed pattern, the potential difference and the least compatible text cost for every mode pair are therefore independent of l.

The checker directly evaluates the contrast moments on the first two lengths of each family. The constant S and affine T from Section 3 then determine them for every longer length. After clearing denominators the inequality is a cubic polynomial in l. The verifier advances until the value and first two forward differences are nonnegative. Its third difference is six times the nonnegative leading coefficient, so all subsequent values are nonnegative by induction. Zero-price cases with zero allowed energy require identically zero moments. Shorter lengths are checked exhaustively.

[Verification records](complete_checks.json) cover 15 certificates, 30,560 short bit patterns and 3,840 infinite families, with repetitions across different dual bounds counted separately. This tests the numerical upper bounds independently of the optimization code. It still uses the mathematical reduction of the free interval and the real normalization argument.
