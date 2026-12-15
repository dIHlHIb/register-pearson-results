# How the interval count vanishes at the binary cutoff

[Fixed-length model](FIXED.md) · [Finite cutoff](CUTOFF.md) · [Retained jumps](BinaryRetain.lean) · [Two-comparison search](RIGIDITY.md)

The bound on even a single switch raises a different question. As the imposed variance approaches that cutoff, how many passing intervals can remain? This note proves a counting law all the way to the boundary for r≤s. For r>s it covers the boundary up to an additive constant in the template piece budget. The asymmetric case uses approximate periods on a finite cyclic group.

## 1. Result

Use [Section 1 of the fixed-length model](FIXED.md#1-binary-theorem), including its notation. Thus W is fixed, each of the n+1 windows has centered squared norm at least M, and n≤W. Binary text has at most r arithmetic pieces. The template has at most s arithmetic pieces. The threshold magnitude τ is at most 1−ε and the required gap is γ=1/G. The parameters r,s,G,W are sufficiently large depending only on ε. Write

    k=min(r,s),    B=1−τ²+γ²,    λ=(B−√(B²−4γ²))/2,
    D=k−2λM,       R=r−2λM.

Let K be the maximum number of explicitly reported maximal intervals. We assume M is feasible, so 0≤M≤⌊W²/4⌋/W. In the low-floor regime M≤c k G² the answer is already Θ_ε(F(1)) by [the insertion argument](FIXED.md#2-low-and-intermediate-floors), with c as there. Hereafter take M≥c k G².

* When D<0, K=1.
* When D≥0 and r≤s, **K=Θ_ε(1+D)**.
* For arbitrary r,s with D≥0, let P=min{R,M,G²D/τ²}, omitting the third term at zero threshold. Then K=O_ε(1+P). For D≥3 there is a matching lower bound K=Ω_ε(1+P). Section 6 lowers this requirement to D≥2+ζ for any fixed ζ>0, or D≥1+ζ at zero, with constants also depending on ζ.

For r>s at fixed nonzero threshold, Section 7 also forces K=1 below 2−O_ε(1/G) units of slack. At zero threshold this boundary is 1−O_ε(1/G²). The exact transition in the narrow region around these constants remains open. The nontrivial part of the upper bound in that region uses the actual nonnegative slack D. All lower examples can have identical window multisets.

For r=s the final decrease is linear in the remaining variance allowance measured in units of 1/(2λ). For r>s it matters which side has spare pieces. A zero threshold makes unused template coordinates less restrictive. At nonzero threshold the common part of two adjacent windows must also correlate with the template, which imposes the additional G²D/τ² limit.

## 2. The loss in the cutoff inequality

Use the notation of [the two-window proof](CUTOFF.md#3-the-sharp-inequality) at each switching edge. Negate the template if needed to work at nonnegative threshold and orient every edge with the passing window first. Let y be the single centered unit template. Set

    t=γτ/(1−τ²−λ),    q=2(γ+tτ),    l=(1−t)(τ−γ).

We have t,γ≤1/16, q≤1/4 and q²−4t²=4λ(1−t²). The implied constants below can depend on ε. In particular λ=Θ_ε(G⁻²), q²/λ=O_ε(1) and t=Θ_ε(τ/G) for τ>0.

At edge i let V be the smaller of the two actual variances in squared-norm units. Write E for the number of binary text jumps in that length-W edge window. Use z for the retained vector, ℓ for the number of retained jumps, m for the midpoint of the centered windows, and δ for the absolute difference of their counts of ones. Thus ℓ≤2k−δ and ℓ≤E. Put a=z+2tm. Before discarding unused terms, the cutoff argument gives

    ‖a‖² ≤ (1−t²)ℓ + 4t²V + (2t+3t²)δ − t²(E−ℓ),
    ⟨a,y⟩ ≥ q√V − max(l,0) δ/(2√V).

For the second inequality, the failing norm exceeds √V by at most δ/(2√V), and the coefficient of the passing norm is positive. Expand the squared error from q√V y. Since 2t+3t²+q<1/2 and δ≤2k−ℓ, we obtain

    ‖a−q√V y‖² + (2k−ℓ)/3 + t²(E−ℓ)
          ≤ 2(1−t²)(k−2λV) ≤ 2D.                         (1)

This one inequality simultaneously limits the number of unused pieces, the loss of alignment and, at positive threshold, the number of unretained text jumps.

### One set for all switching starts

The individual scale can be replaced by q√M since

    q²(√V−√M)² ≤ q²(V−M) ≤ q² D/(2λ) = O_ε(D).

Fix the set T of template coordinates j with q√M |yⱼ|≥1/2. At every switch i let Zᵢ be the support of its z. Since |2tmⱼ|≤1/8, every disagreement between T and Zᵢ contributes at least (3/8)² to the squared error from the common scale. By (1),

    |T △ Zᵢ| = O_ε(D),       2k−ℓ ≤ 6D.                 (2)

Here △ denotes symmetric difference. In particular |T|≥2k−O_ε(D). Unless D is smaller than a sufficiently small fixed fraction of k, the earlier upper bounds already suffice. Indeed M≥c k G² and D≥0 give M=Θ_ε(kG²). The two M-dependent caps and sG² in F(1) give O_ε(min(r,M)) switches by separating k=r and k=s. If D≥c′k then R=r−k+D≥c′r and G²D/τ²≥c′kG². We may therefore suppose D<c′k throughout the remaining upper proof, with c′ as small as needed.

## 3. Counting translates by rank

Suppose a finite set T of integers has at least 2e+1 entries and at most e elements of each translate i+T miss a fixed finite set S, where e is an integer. The [rank-counting lemma](TranslateRank.lean) bounds the number of distinct such i by

    2(|S|−|T|+3e+1).

Of the first 2e+1 elements of T at least e+1 land in S. Every such image has rank at most |S|−|T|+3e+1, because all but e of the remaining elements of T must also fit. Each fixed element of T has distinct images for distinct i. Counting these incidences in two orders proves the bound.

For the full text jump set S, |S|≤2r−1. The orientation of an edge changes the sign of its jumps but not their locations. Every i+Zᵢ lies in S. Apply the rank bound with e=⌈O_ε(D)⌉ using (2), decreasing c′ if necessary. This gives O_ε(1+r−k+D)=O_ε(1+R) switches. It completes the upper bound for r≤s, since k=r and the other caps are then redundant. At τ=0 there is no further upper bound to prove.

## 4. A counting lemma for approximate occurrences

Here is a separate combinatorial fact. Let P be a binary word of length W with m ones, 0<m≤W/8. Suppose P has at most b runs of ones. In a binary word of length at most 2W consider starts of substrings differing from P in at most b positions. If b≥1 and m≥128b, there are O(b) such starts.

This fact also follows from [Charalampopoulos, Kociumaka and Wellnitz, Theorem 3.1](https://arxiv.org/pdf/2004.08350#page=14). Their alternative to a linear-in-b occurrence bound gives a periodic approximation of period at most W/(128b) within fewer than 2b substitutions. A constant period word contradicts the minority count. A nonconstant period word forces at least one internal change per full copy, while fewer than 2b substitutions can introduce at most 4b changes beyond the original at most 2b. We use an elementary proof below to make the counting step independently checkable. We claim no priority for this occurrence bound.

Let Q be the start set translated so that its smallest element is 0. Write d=max Q. We can suppose d>128b. Consider any block of P of length d. For i∈Q, cyclically shifting this block by i changes at most 4b coordinates. On the nonwrapping part compare the two matching windows at 0 and i. On the wrapping part compare the windows at d and i. Each comparison loses at most 2b positions. A cyclic shift by one changes at most 2b positions by the run bound.

**Case 1.** Some such block has minority count h≥24b. In the cyclic group of order d take the symmetric set A consisting of the residues of Q, their negatives, 0 and ±1. A sum of L=⌊h/(8b)⌋ elements changes at most 4bL≤h/2 positions. The set LA of all such sums is proper. Indeed the average distance over all shifts is 2h(1−h/d)≥h. Also |LA|≤2h since every one of its shifts preserves at least h/2 minority sites and total minority overlap over all shifts is h².

For completeness, take a shortest path from zero to a residue outside LA using steps from A. Such a path exists since 1∈A. The A-neighborhoods of the path vertices at indices 0,3,6,… less than L are disjoint. An intersection would replace at least three steps by at most two. These neighborhoods are all inside LA, as 0∈A. Thus ⌈L/3⌉ |A|≤2h, giving |Q|≤|A|+1=O(b). The extra one accounts for 0 and d.

**Alternative overlap proof of Case 1.** The [machine-checked argument](CyclePacking.lean) uses only overlap counts. Write β=4b and O(v) for the number of minority sites shared by the block and its rotation by v. Then O(0)=h, ΣO=h² and some O(v)≤h/2. By [the shift inequality](CycleOverlap.lean), moving by 1 or by any residue from Q changes O by at most β. Take disjoint integer bands of width 3β starting at ⌈h/2⌉, stopping before exceeding h. In each band [a,a+3β), walking from 0 to the low value gives an index with overlap in [a+β,a+2β). All its translates by residues of Q lie in the band. At most 2h indices can have overlap at least h/2, yet there are ⌊h/(6β)⌋≥h/(12β) bands. Thus Q occupies at most 24β residues, again giving O(b) starts.

**Case 2.** No such block has minority count at least 24b. Some length-d block has at most d/4 ones by averaging over ⌊W/d⌋ disjoint blocks and using m≤W/8. Sliding a block by one changes its count by at most one, so every block has fewer than 24b ones. Each translate by i≤d therefore loses fewer than 24b ones past the right edge of the first window. The rest, except at most b errors, hit the one positions of that first window. Its mass is at most m+b. Apply the rank bound with e=25b. This proves the lemma.

## 5. Applying the lemma when the template has fewer pieces

Assume k=s<r, τ>0. Put b₀=1+G²D/τ². The jump indicator of the full text is a binary word of length W+n−1. Its length-W window at any switching edge differs from T in O_ε(b₀) positions by (1)–(2). It contains O_ε(k+b₀) ones. When b₀ is at least a fixed positive fraction of k, the first and last switching windows together cover all the switching windows. Their union has O_ε(b₀) jumps. Each translate i+T hits this union in Ω(k) points by (2). Each fixed element of T maps to distinct sites, so there can be only O_ε(b₀) translates. This argument uses the retained jumps for the lower overlap estimate even when the bound on unretained jumps is large.

It remains to handle b₀ much smaller than k. Replace each one in T by ones at the same position and the next two positions, clipping at the right edge. Do the same in the global text jump indicator. In the resulting words a switching window makes at most three times its old number of errors plus two for the left boundary. The new pattern has Θ(k) ones and at most W/8 for sufficiently large G because M≥c k G² and W≥4M.

**Why there are few runs.** Fix just one switch. The jump selector retains at most two positions per template piece. By (1) all but O(D) pieces retain two, one of each sign. All but O_ε(D) pieces also have absolute error at most 1/16 in every coordinate of the approximation q√M y≈z+2tm. On a piece satisfying both properties the scaled template has one entry within 3/16 of +1, one within 3/16 of −1, and all other entries within 3/16 of zero. They form an arithmetic progression, so the large entries are the endpoints. On a piece of length at least four, the endpoint difference to the interior is at least 5/8, while two adjacent interior entries differ by at most 3/8. Hence each good piece has length two or three. Expanding each endpoint to the right by two positions fills the piece and joins successive good pieces. There are O_ε(1+D) runs since the exceptional pieces contain only O_ε(D) elements of T in total by (2).

Apply Section 4 with b a sufficiently large constant times b₀ rounded up. The case of m<128b was already covered by the union argument. This proves the asymmetric upper bound. This step uses arithmetic pieces for the template. Monotonicity alone was enough for the local cutoff.

## 6. Realizing the remaining output

The next proof improves the number of spare template pieces required for a matching order to two plus any fixed slack, or one plus any fixed slack at zero threshold. Fix 0<ζ≤1. Set p=2 for τ>0 and p=1 otherwise. Suppose D≥p+ζ. Take

    u=k−p−⌊(D−p)/2⌋,    N=min{j≤W/2 : j(1−j/W)≥M},
    V=N(1−N/W),          b=N−u,          x=u/(2V).

Choose even n of order min{R,M,G²D/τ²} with a sufficiently small positive coefficient depending only on ε,ζ. At zero threshold drop the last term. If the scaled target is below two, one passing interval suffices within a constant factor. We have M≤V<M+1, x≤1/(2cG²) and

    x−λ ≥ ((D−p)/2−2λ)/(2V) ≥ ζ D/(24V)

for sufficiently large G. Use the text

    (01)^(n/2)   1^(b−n)   (01)^(u+n/2)   0^(W−b−2u−n)   (01)^(n/2).

This has W+n samples. Take n≤min{M,R}/20. The lengths are positive since M≤N≤W/2, u/M≤1/(cG²) and n is small. The text uses at most u+3n/2+2 pieces, within r since r−u−2≥R/2−3 and we only need the construction when R≥20.

**Three synchronized alternating strings.** The samples leaving the window, entering the middle oscillation and entering the full window all follow the same (01) pattern. Every window therefore has N ones. In its first b positions there are exactly b−n/2 ones, in its next 2u positions exactly u, and in the suffix exactly n/2. A ripple supported on the middle 2u positions, starting negative and ending positive, has inner product (−1)ⁱ u with the window at start i.

For τ>0 set the template baseline equal to one on the first b positions, one half on the middle 2u, and zero on the suffix. Let C₀ be the correlation with this baseline. Its dot product with every centered window is V−u/2−n/2>0. The raw squared error from the baseline is exactly u/2+n. Centering and then projecting on the centered baseline cannot increase this error. Hence

    C₀² ≥ 1−x−n/V.

The centered baseline is orthogonal to the alternating ripple. Mix the two unit components with baseline coefficient equal to the signed threshold divided by C₀. The squared oscillation is x(1−τ²/C₀²). For sufficiently large G both 1−x and C₀² are at least 1/2 and C₀>τ, taking the coefficient in the choice of n sufficiently small. Consequently the squared oscillation minus γ² is at least

    (x−λ)(B−x−λ)/(1−x) − 4x τ² n/V.

Here B−x−λ≥ε/2 for sufficiently large G. The first term is at least εζD/(48V), the second at most 2τ² n/(cG² V). Take n≤(c εζ/200)G²D/τ². This leaves a strict margin and permits rational approximation as before. The template needs at most u+2≤s pieces.

At τ=0 use only the alternating ripple, for which x>λ=γ² suffices. To save one more piece, move the ripple to the last 2u template entries and use the text of [Section 3 of the fixed-length construction](FIXED.md#3-many-switches-near-the-cutoff), with u in place of t. It has the same length and variance, uses at most u+n+2 text pieces, and now the template uses only u+1≤s pieces.

Thus K≥n/2. For r≤s and bounded D the single-interval construction already attains the stated order.

## 7. Necessary loss from long template pieces

Suppose s=k and D≤3. Any switching edge forces

    D ≥ 1−O_ε(1/G).

If in addition kτ² exceeds a sufficiently large constant depending only on ε, then

    D ≥ 2−O_ε(1/G).

At zero threshold the first error can be replaced by O_ε(1/G²). The second bound need not be uniform down to arbitrarily small positive thresholds. In combination with Section 6 this locates the limiting loss at one template piece for a zero threshold and two for any fixed nonzero interior threshold. These statements concern the template budget. The text also needs spare pieces to achieve multiple switches.

**Cost of a long piece.** Take any switching edge and partition y into exactly s arithmetic pieces, subdividing if necessary. This is possible since W≥4M and M≥c kG². Call a piece long if its length is at least M/(4k). All short pieces together occupy at most M/4 positions, so at least one piece is long. Choose z using the template selector on this partition, even when r=s. Before absorbing the count imbalance term in (1), we have

    ‖z+2tm−q√V y‖² + (1−t²)(2k−ℓ) + t²(E−ℓ)
        ≤ 2(1−t²)D + (2t+3t²+q)δ.

The final term is O_ε(1/G). On a long piece of length L the squared norm of q√V y is O_ε(1+t²L), by (1), |mⱼ|≤1 and the two retained positions per piece. Every value of a length-L arithmetic progression has square at most 4/L times its squared norm, by the [endpoint estimate](RampEnergy.lean) and reversal. Thus all scaled template entries there have magnitude O_ε(1/G). Each retained jump in this piece contributes at least 1−O_ε(1/G) to the squared error. Each unfilled position in the two-jump allowance contributes 1−t². Hence one long piece costs at least 2−O_ε(1/G) on the left, proving the first inequality.

At τ=0 one can instead use z·y≥2γ√V and the orthogonal projection of z onto the linear space of vectors affine on each template piece. On a long piece the projection's squared norm is O(1/L), since for a unit affine vector its dot product with the at most two jumps is at most 4/√L. On every other piece the squared norm is at most two. Thus 4γ²M≤2k−2+O_ε(1/G²).

**Why one long piece can be insufficient.** If just one piece is long it contains at least 3M/4 of each binary letter in the passing window a. Indeed the minority count of that entire window is at least its centered squared norm. Put c₀=(mean(a)+mean(b))/2 for the two raw windows a,b. On that piece,

    ‖q√V y − 2t(a−c₀)‖² = O_ε(1).

Here a−c₀ denotes subtracting the scalar at every site. Use (1), the at most two retained jumps on the piece, and the fact that t² times the number of actual jumps there is at most t²(E−ℓ+2). Thus the letter sequence admits an affine approximation of squared error O_ε(1/t²) when t>0.

For any length L≥4 binary word of minority count h, the least affine squared error is at least h/10. Its constant-model loss is h(1−h/L). The absolute centered first moment is at most h(L−h)/2, attained by moving the minority to one end. Fitting a slope can therefore remove at most the fraction 3h(L−h)/(L²−1)≤4/5. This proves the estimate. Applying it to the long piece implies t²M=O_ε(1), and hence kτ²=O_ε(1). Outside that range there must be at least two long pieces, proving the second inequality.

## Scope

The argument counts explicit intervals with a minimum gap at all starts. It does not accelerate searching an arbitrary sparse text to within the same bound. [The exact test suite](check_stability.py) checks 28,560 rank configurations, 223,639 overlap inequalities, 4,032 windows with inserted ones and five alternating families. [Integer records](stability_checks.json) include one with 17 starts at W=2⁴² and another with 513 starts at W=2³⁴.

The local retained-jump statement and dual identities have [integer proofs](CUTOFF.md#5-implementation-boundaries). The global estimates above use the written arguments, including the passage between real scales.
