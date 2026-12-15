# Two comparisons determine a near-critical binary search

[Switch cutoff](CUTOFF.md) · [Stability estimate](STABILITY.md) · [Integer proof](BinaryDistance.lean) · [Implementation](binary_cutoff.py)

**Theorem.** Take a binary text of length N≥W. Partition the real template into s≥32 disjoint monotone pieces. Use the [cutoff notation](CUTOFF.md#1-statement) with gap γ, absolute threshold τ, γ,t≤1/16 and τ+γ<1. Assume the template and all windows are nonconstant, and every score is at least γ from the signed threshold. If every window has centered squared norm at least M after binary normalization and

    2λM ≥ (63/64) s,

then the decision at every valid start i equals the decision at i mod 2. The list is constant or strictly alternating. This is a sufficient condition. [The sharp limits](TRIPLES.md) and the [fixed-word game](WORDS.md) give stronger criteria by other methods. A large M relative to the smaller text budget can separately force a constant answer by the cutoff test. There is no text segmentation assumption or upper bound on N/W.

For the proof it suffices to use a nonnegative threshold by negating the template, with decisions reversed at a negative threshold. It suffices to treat three consecutive starts, renumbered 0,1,2.

## 1. A mark cannot lie next to another mark

Suppose starts 0 and 2 have opposite decisions. One of the edges a=0,1 switches. Use the forward difference of the bits at that edge. Let z be its retained jumps, reversing the sign of the unit template y if necessary so that the selector uses the forward orientation. More explicitly, obtain the selector for the passing-minus-failing contrast and multiply both it and the unit template by the same sign σ∈{−1,1} so z uses forward jumps. Write y₀ for the original centered unit template before this last change. If V is the smaller squared norm on the chosen edge, [stability (1)](STABILITY.md#2-the-loss-in-the-cutoff-inequality) gives

    ‖q√V σ y₀ − z − 2tσm‖² ≤ 2(s−2λM) ≤ s/32.

Here m is the centered midpoint of the adjacent windows and c their average raw mean. Use the monotone pieces of

    Y = 16(q√V σ y₀ − 2tσ(1/2−c)).

The constant adjustment centers the possible raw midpoints 0, 1/2 and 1. Thus |Yⱼ−16zⱼ|≤1+eⱼ with e nonnegative and E=Σeⱼ²≤8s. These bounds hold even when the two windows have different numbers of ones.

Let wⱼ=xⱼ₊₂−xⱼ for the text of the triple. Mark j if both zⱼ and wⱼ are nonzero. Two consecutive retained jumps have opposite signs. In that case w vanishes at the earlier position if a=0, at the later position if a=1. Consequently marks are never adjacent.

A mark inside a monotone piece has a neighbor in that piece with error sum at least 14 across the pair. Indeed if zⱼ=1 choose a neighbor with value at least Yⱼ. Its retained jump is either zero or −1. The bounds on Y force the error sum. Use the smaller neighbor if zⱼ=−1. Thus at least 98 units of squared error lie within the three sites centered on the mark. Charge 96 units. Each site pays at most three times inside its own piece. The two outer endpoints and the s−1 boundaries can supply at most s+1 endpoint marks by nonadjacency, even if we allow a singleton to count on both its boundaries. For the number J of marks this gives

    96 J ≤ 96(s+1) + 3 E.

## 2. Clipping and contradiction

Clip Y to [−2,2], obtaining C. Each of the two consecutive jump sequences has absolute dot product at most 4s with C by the [endpoint inequality](BinaryEndpoint.lean). Their sum w therefore has absolute dot product at most 8s. The residue satisfies

    4 |wⱼ(Yⱼ−Cⱼ)| ≤ 64 [j marked] + eⱼ².

Indeed a nonzero term is bounded before multiplication by 4 by 16 [j marked]+eⱼ−1. Use 4(eⱼ−1)≤eⱼ². Summing gives

    4 |⟨w,Y⟩| ≤ 32s + 64J + E ≤ 96s + 64 + 3E ≤ 120s + 64.

On the other hand the outer windows have squared norms differing by at most 2. The gap promise gives |⟨w,y₀⟩|≥2γ√M−1/√M. Use qγ=2λ, V≥M, 2λV≤s, q≤1/4 and |Σw|≤2. It follows that

    |⟨w,Y⟩|/16 ≥ 4λM − q√(V/M) − 2t ≥ 2(63/64)s − 3/2.

Multiplying by 64 would give 4 |⟨w,Y⟩|≥126s−96, a contradiction for s≥32. The argument applies to every triple, so induction proves the claim.

## 3. Computational meaning and proof scope

For integer arithmetic runs of lengths given in binary, [rigid_if_promised](binary_cutoff.py) uses O(r+s₀) arithmetic operations for r text runs and s₀ template runs, plus O(K) to enumerate K intervals if desired. The minimum disjoint monotone count is computed greedily. Extend as far as possible and cut just before the first reversing sample. No first piece can go farther, and deleting a prefix cannot increase the required number of remaining pieces. If needed, subdivide to reach 32 when W≥32. For the exact minimum variance, move two pointers through the binary runs. On each resulting range of starts the count N₁ is affine, so N₁(W−N₁)/W takes its minimum at an endpoint. The smaller root comparison uses rational arithmetic. A user-provided floor and the gap are promises. An inconclusive test returns None. The algorithm does not certify an untrusted gap.

[BinaryNeighbors](BinaryNeighbors.lean) and [BinaryMarkers](BinaryMarkers.lean) prove the mark bound on actual binary sequences and monotone partitions. [BinaryClipped](BinaryClipped.lean) proves both clipping estimates. [BinaryDistance](BinaryDistance.lean) proves the contradiction and two-probe implication from the local certificates in an arbitrary common integer scale H>0. The integer inequalities are homogeneous. For a real violating triple the last lower bound has strict slack since q√(V/M)+2t<3/2. The formal contradiction allows an additional 5 units of error energy. Round the entries of Y on a sufficiently fine common grid, preserving monotonicity, and replace eⱼ by max(0,|Yⱼ−16zⱼ|−1) on that grid. Continuity and the slack in both inequalities preserve the certificate. Clearing denominators now gives precisely its integer form. The normalization, passage to the real setting and program are outside this integer verification.

The [test suite](check_stability.py) compares greedy partitions with exhaustive dynamic programming and checks the binary variance sweep against all windows on short words. It compares predicted alternating answers with exact compressed comparisons at each start, including 513 starts for W=2³⁴ and 17 starts for W=2⁴². A periodic text with 19·2³⁶+1 starts tests constant answers of both signs. These are synthetic tests of the promised problem.
