# Prescribing an entire sliding correlation curve

[Construction](trace_synthesis.py) · [Checks](trace_synthesis_checks.json) · [Proof of necessity](TraceNecessity.lean) · [Finite synthesis theorem](TraceFinite.lean) · [Piece counts](CAPACITY.md) · [Isolated peaks](PEAKS.md)

## 1. Question and results

Can a given sequence appear, up to offset and a positive multiplier, as the **whole** sequence of Pearson correlations with a binary text? Both the text and the template may be designed. The text can be arbitrary. A budget k counts nonempty consecutive pieces of the template, each an arithmetic progression with its own initial value and increment.

Write p for the desired samples at positions 0,…,n, n≥1. Assume p is nonconstant. For any h define

    ω(h) = max |p(a)−p(b)| over 0≤a,b≤n with |a−b|≤h.
    L = least nonnegative integer with 4^L ≥ n.
    B(p) = Σ from j=0 to L of ω(4^j) / 2^j.

For a template with centered squared Euclidean norm E, write F(i) for its centered dot product with window i. Centering just the template gives the same F. Let V(i) be each centered window's squared norm in binary 0,1 units, M their minimum, and r(i)=F(i)/√(E V(i)). We require M,E>0. In this note the covariance in the Lean statements has an additional factor of the window length W.

**Necessity.** For every such input, including arbitrary real arithmetic templates and nonconstant V,

    B(F) ≤ 6√(kE),                 √M B(r) ≤ 6√k + 3.

**Construction.** Every nonconstant integer p is realizable exactly in the form

    F(i)=D (p(i)−p(0)),             r(i)=D (p(i)−p(0)) / √(ME).

Here D is a positive integer. The template can be centered, integral and piecewise constant. Every window has W/2 ones. The simple construction satisfies

    √(kE) / D ≤ √24 B(p).

A second construction uses **k = O(min{n, log(1+A)})** and W = O(nk) while keeping

    √(kE) / D ≤ √54 B(p),           A = max p − min p.

The template entries in both constructions use O(log(2+n)+log(1+A)) bits. Rational data can first be cleared of denominators. The logarithmic piece bound then uses the resulting integer range. The [counting theorem](CAPACITY.md) proves the worst-case order of k even if the comparison construction has arbitrary window length, nonuniform window counts, real arithmetic templates, a freely chosen offset and multiplier, and no energy requirement.

Consequently, over all realizations r=a+λp with λ>0, the smallest possible √k/(λ√M), interpreted as an infimum, lies between B(p)/9 and √24 B(p). Restricting to constant window counts improves the first denominator to 6. One may also regard this as a bound on how much contrast can survive normalization. Merely choosing a tiny multiplier can make shape synthesis easy. The theorem controls that multiplier.

### Relationship with the difference definition of Besov regularity

The difference criterion itself is classical. Compare the definition for α=1/2, p=∞, q=1 in [Abadias, de León-Contreras and Mahillo](https://arxiv.org/abs/2403.09821). Here we use a finite-interval seminorm modulo constants. To see the connection without a boundary convention, extend p by its endpoint values on the two sides of the integer line. The modulus is unchanged, and the omitted scales j>L contribute exactly ω(4^L)/2^L. On the line let d(m) be the maximum absolute difference at **exactly** distance m. Then

    Σ_{j≥0} ω(4^j)/2^j   is comparable to   Σ_{m≥1} d(m)/m^(3/2).

Indeed, for 4^j≤m<4^(j+1), d(m)≤4ω(4^j). In the other direction, for an attaining displacement 0≤t≤h and any 2h≤m<3h, the triangle inequality gives ω(h)≤d(m)+d(m−t). Sum over m and divide by h√h. The ranges [h,3h) for h=4^j are disjoint. This argument concerns the difference seminorm only. The inverse problem here asks which binary windows and arithmetic templates can realize the curve with controlled energy and piece count.

## 2. Necessity

First use a single length-l affine piece y with endpoints a,b, squared norm e and absolute sum V. Set U=|a|+|b|. Its uncentered dot product with any binary text has changes bounded by

    min(hU,V)     over distances at most h.

The V bound follows by subtracting the two binary strings. For one step of displacement, move the summation index by one. The two endpoints and the l−1 interior coefficient differences have total sum zero and total absolute sum |a|+|b|+|a−b|≤2U. Their product sum against bits is bounded by U. Telescope h changes. The same argument works for any text in [0,1].

The affine sum of squares gives l U²≤12e. For l>1 use

    12e = 3l(a+b)² + l(l+1)(a−b)²/(l−1).

For l=1 the inequality is immediate. Also V²≤le by Cauchy–Schwarz, so UV≤√12 e≤4e. We use the elementary estimate

    Σ_{j≥0} min(4^j U,V) / 2^j ≤ 3√(UV).

For positive U,V extend to all integer scales, and put t=floor(log₄(V/U)). The two geometric sums are 2·2^t U and V/2^t. With z=2^t√(U/V) in [1/2,1], their normalized sum 2z+1/z is at most three. Zero factors are immediate. Thus a single piece contributes at most 6√e. The modulus is subadditive, and the sum of the square roots of the piece energies is at most √(kE). Centering preserves the partition. [TraceScale](TraceScale.lean), [TraceAmplitude](TraceAmplitude.lean), [TraceStep](TraceStep.lean), [TraceWeight](TraceWeight.lean) and [TraceNecessity](TraceNecessity.lean) prove the finite inequality in integer scaling, allowing an independent pair of positions at each scale.

For normalization take a unit template, write the raw scores as F and order any two positions so that their standard deviations in Euclidean units satisfy u≤v. Thus u≥√M. In h shifts the count of ones changes by at most h. Since s−s²/W is 1-Lipschitz for counts in [0,W], v²−u²≤h. Subtract the two normalized scores, first using the common divisor v. Since |F at the first position|≤u, we get

    √M |r₁−r₂| ≤ |F₁−F₂| + √M (v−u)/v
                 ≤ |F₁−F₂| + min(√M,h/√M).

The last term contributes at most three by the same geometric inequality. With equal window variance it vanishes.

### Why one scale does not suffice

For n=4^t take p(i)=Σ_{j=0}^t 2^(t−j) min(i,4^j). The maximum change over length 4^k occurs at the origin by concavity. Its term j=k alone contributes 2^(t+k), and summing the geometric tails gives less than 3·2^(t+k). Hence the sum B can exceed the largest single normalized change by a factor at least (t+1)/3. By necessity **any** synthesis must pay for those scales together. This also gives a matching separation of order log n between the two tests.

## 3. Building an exact trace

Write p for p−p(0) from now on, clamped outside the sample interval. Use the forward box sum Q_h f(t)=Σ_{i=0}^{h−1} f(t+i), A_h=Q_h/h, and t_h=(h−1)/3 for h=4^j. Put

    b_h(t) = 3p(t)−p(t−h)−p(t+h)−p(t+2h).

Then |b_h|≤4ω(h), by splitting the last change in two. For any H=4^J,

    p(i) = A_H p(i−t_H) + Σ_{h=1,4,…,H/4} A_h b_h(i−t_h)/4.       (1)

Indeed each summand is A_h p(i−t_h)−A_{4h} p(i−t_{4h}). The four adjacent subboxes partition the longer one. [TraceAverage](TraceAverage.lean) proves the identity, the bound on b_h and the clamping fact.

### From integer columns to binary text

An integer sequence f with |f|≤m can be represented as

    2f(t) = Σ a_s (2x_s(t)−1),       Σ a_s=2m,

using common nonnegative integer weights and binary sequences. For the unsigned number f(t)+m in [0,2m], start with range z=2m. Take the bit indicating whether the current number is at least ceil(z/2), subtract that weight if so, and continue with range floor(z/2). At most the bit length of 2m columns are needed. The unused columns in a fixed larger budget have weight zero. Another option uses the sorted distinct values of f. Take consecutive increments from −m through the distinct values to m as the weights. For a weight ending at level u use the indicator f≥u. This costs at most one more column than the number of distinct values. Zero weights can be deleted.

For a column of weight a and box width h the corresponding binary text field has h+n entries, enough for all queried starts, followed by its complement of the same length. The template field is a for h sites, zero for n, then −a for h sites and zero for n. It contributes

    a Q_h(2x−1),       2h a² energy,       four constant pieces.

The shift by t_h is included when the column samples are formed. Concatenate fields and repeat the first n bits at the end of the text. Every length-W window has the same counts. The template is centered, and every nonzero pulse reads only its own field. [TraceLane](TraceLane.lean) and [TraceAssembly](TraceAssembly.lean) verify this, including cyclic window counts and covariance. [TraceDigits](TraceDigits.lean) and [TraceEncode](TraceEncode.lean) verify the binary encoding.

### Sharing the energy budget

Suppose C columns of weights a_s≥0 and widths h_s have been specified. Put w_s=a_s√h_s and U=Σ w_s>0. Take a power of two R≥C, normally the smallest one. For each column take the least power of two m with mU≥Rw_s and use m copies of that field with weight Ra_s/m. Since m≤R, this is integral. This multiplies the entire output by R and gives

    Σ m ≤ C+2R ≤ 3R,       k ≤ 12R,       E ≤ 2R U².               (2)

The first inequality uses m=1 or m<2Rw_s/U. For energy, 2R² w_s²/m≤2R U w_s. Each field has length 2(n+h_s), so W≤6R(n+H); using the actual number of fields also gives W≤k(n+H)/2 for the stated four-piece partition. [TraceAllot](TraceAllot.lean) and [TracePack](TracePack.lean) prove the allocation bounds.

### Basic implementation

Take J=L. Multiply (1) by 2H. Encode the top box using f=p with m=ω(H), and each finer box using f=b_h with m=4ω(h), multiplying its integer weights by H/(4h). The cost U is exactly 2H B(p). One may reserve (J+1) times the bit length of 8A columns. The implementation drops zero weights. Equations (1) and (2) give D=2HR and kE≤24 D² B(p)². The largest absolute template entry is at most RHA. The construction has no asymptotic conditions.

[TracePlan](TracePlan.lean) proves the complete preallocation identity and its exact price. [TraceSynthesis](TraceSynthesis.lean) joins the layers to the actual binary window products. [TraceFinite](TraceFinite.lean) gives a single theorem for nonconstant finite samples. In the notation of that file the bit budget is called D, the copy budget is 2^j and the integer seminorm is 2^J B(p). A difference between samples forces positive window length and template energy. The theorem allows upper bounds on the individual moduli, so it does not require a formalized maximum-finding routine.

## 4. Keeping the number of pieces small

This section concerns the second construction, compact_trace. It uses (1) with fewer layers if appropriate. Write ω_j=ω(4^j). Stop at the first J with 4^J≥n or 2^J ω₀≥4A, whichever comes first. Thus J≤L. If J<L the normalized top charge A/2^J is at most ω₀/4. For J=L the top charge is exactly the final term of B. Since every longer displacement can be subdivided into four, ω_{j+1}≤4ω_j.

First express 2H p as the sum of unnormalized boxes with integer inputs. Use 2p for the top box. Below it the nominal input to width h=4^j is 2u b_h with u=H/(4h). Encode the top exactly. Descend from the coarsest remaining layer to the finest. Add to each nominal input the residual of the preceding larger box, distributed into its four subboxes as in (1). In local field coordinates the four residual lookups for index t are at t, t+h, t+2h and t+3h.

For 0<j<J let δ_j=uω_j. Round the corrected input to the nearest multiple of δ_j. Pass the signed difference to the next smaller scale. At j=0 keep the corrected input exactly. There is no discarded residual. To check the range, the nominal input has magnitude at most 8δ_j. When there is a residual from above, δ_{j+1}≤δ_j, so the four contributions add at most 2δ_j. Thus

    |corrected input| ≤ 10δ_j.

At an intermediate scale at most five columns encode the signed integers from −10 to 10, with weights multiplied by δ_j. At j=0 encode the exact integers using their actual maximum magnitude. At the top encode p directly, doubling its weights. The binary encoding gives a further factor two, so D=4HR after allocation. For each j<J the normalized contribution to U/(4H) is at most (5/4)ω_j/2^j. The top charge is A/2^J. Therefore U/(4H)≤(3/2)B and kE≤54D²B². When J=0 the top box alone suffices. [TraceFeedback](TraceFeedback.lean) verifies the exact residual identity at every depth, the carry bound and the signed rounding rule.

Here are explicit size bounds. With b the bit length of A, J≤b+2 since ω₀≥1. The finest input is at most (5/2)H A in magnitude, the top needs at most b+1 digits, and every other layer uses at most five. Thus C≤9b+26. Alternatively, at both ends use the encoding by sorted distinct levels. The finest field has n+1 entries, and the top field has at most n+1 distinct samples by clamping. Hence C≤2(n+2)+5J≤8n+4. Take the shorter encoding separately at each end. With R the least power of two at least C,

    k ≤ 24 min(9b+26,8n+4),      |template entry| ≤ 5RHA.

Each ω_j can be computed in O(n) time with two monotone queues. All input columns have length at most n+H, with H≤4n. The direct implementation uses linear time per level or per output column in the arithmetic model, apart from sorting the two endpoint alphabets. It emits an explicit binary text on request. A short template can still require a long text. There is no compression guarantee for the text.

## 5. Reproduction and proof scope

```python
from trace_synthesis import compact_trace
obj = compact_trace([32, 32, -81, 0, 2**90+1, -2**117, 3, -6, -4])
text, runs = obj.materialize()
print(obj.width, obj.pieces, obj.scale)
# 1644 252 2048
```

The [independent product check](check_trace_synthesis.py) reads the materialized inputs, accounts for every run and verifies the exact unnormalized dot product and the count of ones at every start. Short tests also use direct dense products. The [data](trace_synthesis_checks.json) include both variants on all 1,074 nonconstant ternary traces of lengths two through six. The 1,025-sample example in §2 uses an integer prefix-sum evaluation, with no floating comparison.

The basic construction and the raw lower bound are integer theorems in Lean. The passage to real coefficients by rational approximation on a fixed partition, the normalization estimate, the Besov comparison and the size analysis of the second construction are written arguments. The Lean feedback lemmas do not certify the Python implementation or the entire optimized compiler. The test suite verifies finite examples independently.
