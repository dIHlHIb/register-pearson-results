# A fixed finite game for an arbitrary repeated word

[Exact stabilization for 0011](STABILIZATION.md) · [Fixed lists](WORDS.md) · [Exact solution for 010](PERIODIC.md)

Fix a nonconstant binary word b of length q≥2. For a text-to-template arithmetic piece ratio x>0 let ρₘ(x) be the boundary for the list bᵐ, in the order of limits of [the decision-word theorem](WORDS.md). In particular m is held fixed while the two parameters k and G tend to infinity. No period assumption is made on the input text, on the partition or on the template.

**Theorem.** A finite game depending on b alone gives a function W such that, simultaneously for all x>0 and integers m≥1,

    W(x) ≤ ρₘ(x) ≤ W(x) + 37q/m.

The sequence is nonincreasing in m. The limit does not depend on the starting phase of b. The estimate concerns the boundaries after taking the first two limits. It does not assert a uniform finite-k error in the length of the list. The constant 37 and the rate are upper estimates. For example, for [010](PERIODIC.md) and x>1 the error is strictly positive and of order 1/m².

## The smaller game

Use a hit probability vector and a miss probability vector on the q positions of b. Let a be their difference. On any stream y in [0,1] put

    vᵢ = Σₛ aₛ yᵢ₊ₛ,              0≤s<q.

Write E for the squared norm of its orthogonal projection onto affine functions on an indicated template interval, as in [the edge formula](WORDS.md#2-the-game).

* **Text graph.** The vertices record a phase modulo q, one bit and one of the three legal text modes of the fixed-list theorem. A step consumes the current site, advances the phase by one and charges one for a piece start and zero otherwise. There are 6q vertices. For every directed simple cycle C let c(C) be its charge per site and let μ(C) be the vector of its q phase means. Every phase occurs equally often.
* **Template graph.** The q vertices are phases. At phase j allow one directed edge of each length 1≤l<128q, advancing to j+l modulo q. For every directed simple cycle D let L(D) be its mean length per edge.
* **Row (C,D).** The charge is c(C)L(D). The payoff is the mean per edge of E on D for the q-periodic stream with phase values μ(C).

Mix rows with nonnegative weights of sum at most one and weighted charge at most x. Maximize the minimum payoff over a. Half this value is W(x). These are finitely many rational quadratic forms in q coordinates. The graph sizes and phase lengths given above are independent of m. Enumerating simple cycles can still cost exponentially many steps in q.

## Two estimates

For any stream in [0,1], even if not periodic, on l sites

    E ≤ min(l,13q²/l) ≤ 4q.

Indeed |v|≤1. For a pair of offsets differing by r, summing the difference of the two shifted streams gives |S|≤r, and the centered first moment satisfies |T|≤2r(l−1). To see the latter, telescope into r neighboring differences. The coefficient sequence for each neighboring difference has positive and negative masses 2(l−1), by summation by parts. Average with any coupling of the two probability vectors, use r<q and substitute into the projection formula. This also works for l=1 by omitting the moment.

For a q-periodic stream, any template edge l≥128q is dominated pointwise in a by an equal mixture of the lengths A=q+(l mod q) and B=A+q. Both end at the same phase as l and the charge can only decrease. Indeed the contrast has sum zero over a period. At a fixed starting phase and fixed residue of the length, S is constant and T is affine in length. Appending a full period changes T by a constant, since the added sum is zero. Put F=E_A+E_B. Then

    q T_l = (l−A) T_B − (l−B) T_A,
    S² ≤ 2q F,        3(T_A²+T_B²) ≤ 27q³ F,
    3 T_l² ≤ 54q l² F,        2(S²(l²−1)+3 T_l²) ≤ 112q l² F ≤ l(l²−1) F.

Hence 2E_l≤F. All comparisons are made before minimizing over a.

## Lower bound

For m≥4 the template edges in the smaller game already satisfy the fixed-list cutoff 32(mq+2). Pair each text cycle C with its template cycle D and repeat to a common number of sites. Align the phases. Average over the possible shifts of the text by whole periods of q sites, using all |C|/q such shifts within the actual length |C| of C. Keep the template partition fixed. Each alignment is a closed walk of the fixed-list graph with the row's charge per template piece.

For any contrast on bᵐ, add weights by residue modulo q. This gives a legal a. Before projection, the mean over alignments of the full contrast equals the short contrast on μ(C). By linearity of projection and convexity of squared norm, the mean energy dominates the row payoff. This construction is independent of which contrast is chosen. Mixing gives the lower bound after minimization. Restricting windows to a shorter prefix proves monotonicity and extends the bound to m<4.

## Upper bound by random cuts

It suffices to convert any fixed-list circulation to a mixture of rows. Work separately on closed walks, combining them with their original masses per template piece. A closed walk describes a cyclic bit stream with modes and a cyclic template partition. Extend it periodically and take a common multiple of its site length and nq, where n=⌊(m+1)/2⌋.

**Lift the contrast.** For each a on b take the contrast on bᵐ obtained by translating a by (i+j)q sites, averaging independently over 0≤i,j<n. Its last shift is at most (m−1)q. Equivalently translate the text with its modes forward by (n−1)q. Partition this stream into blocks of nq sites, with a uniformly random cut origin among all nq possible offsets. Replace each value by the average at sites of the same phase in its block. At each fixed site its rank among the n occurrences of that phase is uniform from 0 to n−1. Thus the expected replacement is the translated text value averaged over shifts (i−j)q, giving precisely the desired lift on the original stream. At every template piece the energy for the lift is at most the expected energy after replacement by convexity. This use of the short contrast still allows offsets to cross a cut.

**Keep whole pieces.** Retain a template piece only if it and the next q−1 sites all lie in the same block. These are exactly the sites needed by the short contrast. A length-l piece is lost with probability at most (l+q−2)/(nq), by counting cuts. Even when the ratio exceeds one this is a valid upper estimate. Using both estimates for E above, the expected lost energy is at most

    (l E + q E)/(nq) ≤ 17q/n

per original piece, where E can be replaced by the deterministic bound min(l,13q²/l). Retained pieces form a single consecutive run in each nonempty block. Append a dummy piece of length less than q when needed to return to its starting phase. It fits in the reserved q−1 sites. Each run is followed by a discarded piece, since q≥2, and distinct runs have distinct such successors. Hence all dummy pieces together use no more than the discarded pieces' allocation.

**Replace each block by cycles.** Decompose the translated text path in the block into simple text cycles and a remaining simple path of length less than 6q. This length is a multiple of q. Every phase occurs equally often even on the remainder, which consequently represents at most 5/n of the block. The vector of block means is the convex combination, by site fractions, of the cycles' phase means and the remainder's phase means. By convexity the energy on a retained piece is no greater than this mixture of energies. Omit the remainder at a loss at most (5/n)4q=20q/n per retained piece. No charge is needed for the omitted part.

Decompose the closed template phase walk including any dummy piece into simple cycles, first shortening long edges by the equal lottery above. Its number of pieces does not change under shortening and its site length is at most nq. Pair these template cycles with the text cycles using the text site fractions and template piece counts. The sum of charges in the block is at most the original number of text starts there. Indeed the sum of the text fractions times c(C) is bounded by that number divided by nq, while the sum of template piece counts times L(D) is at most nq. Extra dummy energies are nonnegative. The same bounds apply to each realization of the lottery.

**Assemble.** Normalize by the original number of pieces, average the row masses over cuts and lotteries and combine the walks. Their total mass and charge are feasible. The conversion never used a. For every a the lifted payoff is at most the converted payoff plus 37q/n. Minimize on the smaller game for this mixture, use that the full game can also choose the lifted contrast, and take the supremum over the original circulations. Dividing by two and using 2n≥m gives the assertion. Cyclic shifts of b have the same limit since the rotated lists lie between subwords of m−1 and m+1 repetitions of b.

[PhaseAverage](PhaseAverage.lean) checks the scaled inequalities for shortening, the loss from a cut, the bound on the remainder, the phase index and closure arithmetic, and the product of total charges and lengths. The cycle conversion, averaging and limit proof above also use written arguments.
