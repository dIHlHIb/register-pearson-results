# Independent modular lanes and the cost of splitting a register

A lane of b bits adds modulo 2ᵇ. Different lanes have independent carries. An arbitrary input encoder may modify every lane and the decoder may be any function from the final tuple to the nonnegative integers. The error is worst-case absolute error for the ordinary sum of t integers in 0,…,N.

For widths b₁,…,bⱼ put K=Σᵢ(2^bᵢ−1). Write h=⌈N/2⌉. Then

    D* = ⌈max(0, Nt−hK)/2⌉       if t≥K or N≤2.

For all other t,N the right side is a lower bound. Zero error is possible whenever Nt≤K. [Arbitrary widths and t≥K](ParityLayout.lean) · [All t for N=1,2 and unary encoding](UnaryPath.lean) · [Optimal integer rounding](LayoutOrder.lean)

For comparison, optimizing over all abelian groups of at most M states with 1≤M≤t+1 gives the same formula with K=M−1. Among **noncyclic** groups of at most 2k states with k even and 2≤k≤t, use K=k. Both statements are exact. For the unrestricted budget, the fixed-order lower bound is nonincreasing in the order and the cyclic construction uses the full budget. This also proves the claim for at most M states. [Unrestricted budgets](MidAchieve.lean) · [Noncyclic budgets](MidIndex.lean)

## Numerical examples

For 256 byte inputs the following are rigorous bounds. Single-lane 11-bit equality and the split bounds use the [byte converse](FRONTIER.md) and [weighted finite differences](WEIGHTED.md), respectively.

| Widths in bits | Group order | Exponent | K | Lower | Upper |
|---|---:|---:|---:|---:|---:|
| 8 | 256 | 256 | 255 | 16,320 | 16,320 |
| 7+1 | 256 | 128 | 128 | 24,448 | 24,448 |
| 4+4 | 256 | 16 | 30 | 30,720 | 30,720 |
| 4+1+1+1+1 | 256 | 16 | 19 | 31,424 | 31,424 |
| eight 1-bit lanes | 256 | 2 | 8 | 32,128 | 32,128 |
| 11 | 2,048 | 2,048 | 2,047 | 3,596 | 3,596 |
| 10+1 | 2,048 | 1,024 | 1,024 | 6,527 | 6,527 |
| 6+5 | 2,048 | 64 | 94 | 26,624 | 26,624 |
| 6+1+1+1+1+1 | 2,048 | 64 | 68 | 28,288 | 28,288 |

The 11 and [10+1](DYADIC.md) rows both have K > t and N > 2. Their displayed values require the separate arguments linked above. The dense formula alone does not give equality in these rows.

Run `python3 -B lanes.py 255 256 6 5`. The [calculator](lanes.py) also exposes `evaluate(n,xs,widths)` for raw values. It combines the bounds in this note with those in [the exponent calculator](exponent.py). When the endpoints differ, it only reports an interval. The parameter N=0 is trivial.

## 1. From an ordinary collision to a zero-sum sequence

Let D(G) be the Davenport constant, the minimum length forcing a nonempty zero-sum subsequence. On each row consider the two successive encoder differences for the path 0 → ⌊N/2⌋ → N. Choose a shortest subsequence of the 2t differences whose sum is the original group total. It is zero-sum free, so it has at most D(G)−1 terms.

The complementary differences have total zero. On each row any subset of its two steps is an interval, including the empty choice. Thus the complement is a difference between two actual input vectors with identical messages. Each removed step costs at most h in ordinary sum. Therefore

    2D ≥ Nt − h (D(G)−1).

[Minimal subsequence](MidFree.lean) · [Decoding the complement](MidSplit.lean)

This proof uses two steps. With three steps an arbitrary subset can omit the middle one, so the same reasoning would require another argument.

If G supports exact counting of K binary inputs, use these as slots. When t≥K, send the bit indicating x≥h in each of K rows. Multiplying the count by h leaves residuals in [0,N−h] on active rows and [0,N] elsewhere. Add the midpoint of the residual interval rounded down to an integer. For any t, another construction assigns up to N slots to each row, filling min(Nt,K) slots. A row with s slots sends the first min(x,s) ones of its unary code through the binary counter, summing the contributions locally. This leaves a residual range of at most max(0,Nt−K). Hence when D(G)≤K+1 we obtain the stated equalities.

For the arbitrary-group budget, D(G)≤|G| by distinct partial sums and a cyclic counter attains K=M−1. For a noncyclic group a zero-sum-free sequence of length greater than |G|/2 would lie on a single progression by [Lev's theorem](https://arxiv.org/abs/2110.01081). Its generator would have order greater than half the group size, impossible here. The proof is included in [Lean](MixedFree.lean). For even k the group Cₖ × C₂ is noncyclic and counts k−1 and 1 bits separately.

## 2. Why the lane capacities add

The group-theoretic ingredient is the classical Davenport constant of a finite abelian p-group, as in [Olson](https://www.sciencedirect.com/science/article/pii/0022314X69900213). We give a Boolean proof of the needed upper bound for p=2. The zero-sum bound itself predates this work.

On Boolean functions write Δₓf(y)=f(y) XOR f(x+y). These differences commute. For a zero-sum-free list the iterated difference of the indicator of zero takes value one at zero, because only the empty subset contributes. If a difference along x+y is nonzero somewhere, one of the differences along x and y is nonzero somewhere. Commuting operators therefore lets us replace each direction by a single lane generator while retaining a nonzero value somewhere. For a generator of order 2ᵇ we have Δₓ²=Δ₂ₓ by cancellation, hence 2ᵇ repetitions annihilate every function. At most 2ᵇ−1 copies can occur. This proves D(G)≤K+1. Conversely each lane counts its assigned 2ᵇ−1 bits without wraparound. [Finite differences](ParityTrace.lean) · [Direct product](ParityProduct.lean) · [Arbitrary list of lanes](ParityLayout.lean)

For context, [Bhowmik and Schlage-Puchta](https://arxiv.org/abs/1702.03403) give a general bound D(G)≤E+M/E−1 when E≥√M. In particular, for k dividing E the same midpoint argument and two counters give the dense formula for C_E × C_k at K=E+k−2. This last general-rank-two corollary uses the cited external result. The Lean proofs for powers of two and the noncyclic budget above are self-contained.

## 3. How well can order and exponent predict the optimum?

Take integers a≥b≥1, E=2ᵃ and k=2ᵇ. Compare the two layouts

* one a-bit lane and one b-bit lane
* one a-bit lane and b single bits.

Both have M=Ek states and exponent E. Set t≥E+k−2. The slot counts are E+k−2 and E+b−1. Thus, if D₁,D₂ are their optimal errors,

    |2(D₂−D₁) − h(k−1−b)| ≤ 1.

Any predictor using only N,t,M,E gives the same answer for both. Its worst absolute error on this pair is at least (h(k−1−b)−1)/4. [Parameter identities](LayoutOrder.lean) · [Two-sided separation and prediction obstruction](LayoutGap.lean)

Choosing a=b and t=2k−2 forces order N√M error. Taking a=2b and t=E+k−2 gives M=o(t²) but still forces order Nk=NM/E error. As R=⌈M/min(t,E)⌉=k, this matches the [linear theorem](BOUNDED.md) up to an absolute factor. These are worst-case statements. They do not give a pointwise lower bound for every ratio of t to E. The Lean obstruction uses integer centers and tolerances. The displayed real-valued consequence follows from the triangle inequality.

### Exact extremes at a prescribed total width and largest lane

Put one widest lane first, of width a≥1. Write the remaining number of bits as qa+v with 0≤v<a. Among all such layouts, packing q more lanes of width a and the remainder v maximizes K. Splitting every remaining bit into a separate lane minimizes K. In fact transferring d bits from the smaller to the larger lane cannot decrease the sum of capacities, by monotonicity of (2^d−1)2^b in b. An induction merging a new lane with the outstanding partial one proves the stated upper bound. The lower bound follows term by term from 2^b−1≥b.

When t is at least the packed capacity, these layouts give the smallest and largest possible optimal errors, respectively. [Formal comparison including the extremizing layouts](LayoutRank.lean) For N≤2 the all-t formula gives the same ordering. The function `fixed_width(n,t,total,widest)` computes both and labels the applicable regime. Permuting the order of lanes only permutes the components of the encoders and decoder.

## 4. One main lane and auxiliary flags

For larger alphabets with K>t, use a main cyclic lane of size E and a secondary device that counts r≤t bits. Put q=min(⌊x/g⌋,c), g≥1. In each of r designated rows send the flag [q≥u] and subtract u times this flag from q before adding to the main lane. Other rows just send q. It suffices that

    c<2u,        (u−1)r+c(t−r)<E.

Then the main sum never wraps. Add u times the flag count, multiply by g, and add the midpoint of a residual interval of length t·max(g−1,N−cg), rounded down to an integer. The [formal proof](FlagLift.lean) allows any secondary exact bit counter. [Local arithmetic](FlagRows.lean)

For 10+1 bits choose r=1, g=52, c=4 and u=3. The main count is at most 1022 and each residual is at most 51. This gives error 6,528 versus 6,552 from ignoring the small lane. [Mixing caps](WeightMixed.lean) improves this to 6,527, which is [optimal even under arbitrary decoding](DYADIC.md). The [gain-52 construction](SPLIT-HARDWARE.md) reaches the same error with fewer input bits.
