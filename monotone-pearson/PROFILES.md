# Exact contrast for prescribed correlation profiles

[Three-sample calculation](three_scores.py) · [Integer verifier](check_three_scores.py) · [Sharp ramps](SHARP_LAG.md) · [Multiscale synthesis](TRACES.md) · [Isolated peaks](PEAKS.md) · [Compact profiles](LOCALIZATION.md)

## 1. The finite trace norm

How much of a requested curve survives as Pearson contrast when the window energy is large relative to the number of template pieces? Fix a finite consecutive set I of at least two starts. Let p be a nonconstant real vector on I. Both text and template are free to vary. The text is binary, and the template has at most k disjoint arithmetic pieces. Denote the minimum centered window energy by M, in 0,1 units as throughout these notes.

Consider exact scores of the form r(d)=a+λp(d), with λ>0. For any fixed θ in (−1,1), as k→∞, M/k→∞ and a→θ, the sharp asymptotic upper value of

    λ √(M / ((1−θ²)k))

is **1/Q_I(p)**. For a rational target p the value is unchanged if the template is required to be integral. In this formulation the upper bound applies to every sequence of admissible instances. The lower bound approaches the value with constant window counts, and with O(k) text pieces for each fixed accuracy. The construction works for all sufficiently large k, with W any sufficiently large multiple of eight relative to k. The baseline a need only converge to θ. Requiring exact equality to a given irrational baseline at every finite size could change the problem.

### Definition

Use a cyclic word x of length m≥1 with letters ±1/2, and a vector y on one period, affine separately on l nonempty consecutive pieces. The cut between periods is a permitted boundary. Its response and cost are

    s(d) = Σ_{i=0}^{m−1} y(i) x((i+d) mod m),        cost = √l ‖y‖₂.

Define Q_I(p) as the infimum of the total costs of finite sums of such responses equal to p on I up to an additive constant. This is a norm on vectors modulo constants. Positive homogeneity and the triangle inequality follow by scaling and concatenating decompositions. A cyclic word with one positive letter per period can produce any finite vector modulo constants by taking the right period and reading y in reverse. Positivity follows from the [lag theorem](SHARP_LAG.md), which gives

    |p(i+h)−p(i)| ≤ K(h) Q_I(p),              K(h)²=16h³/(9h²−1).

For a cyclic atom, apply that theorem to its single period of template and periodically extended text. The [multiscale proof](TRACES.md) also gives B(p)≤6Q_I(p). For p(t)=t/h at t=0,…,h the attaining cell of the lag theorem gives **Q_I(p)=1/K(h)**. Thus two endpoints suffice to price every linear ramp, including all prescribed interior scores.

### A finite computation

Index I from 0 to H by translation. For f supported on I with Σ f=0, write (f*x)(i)=Σ_d f(d)x(i+d), and let P be orthogonal projection onto the piece space. Then the dual norm satisfies

    Q_I*(f)² = sup over cyclic atoms of ‖P(f*x)‖₂²/l.
    Q_I(p) = max over nonzero such f of ⟨p,f⟩/Q_I*(f).

The first identity optimizes over y. The second is ordinary finite-dimensional norm duality. The supremum in the first identity is a finite maximum of rational quadratic forms. Use the graph in [the decision-word argument](WORDS.md) with **only** the H boundary bits, since there is no text budget. Each edge of length m represents one template piece and the m+H text letters seen by it. Source and target are the first and last H letters. The value is the projected energy on that piece. A closed walk is a consistent periodic text, also for periods shorter than H. Conversely every cyclic atom gives a closed walk. The largest average is attained on a simple cycle.

One can restrict to m<32(H+3). For clarity, the long-piece reduction of [§3 of that argument](WORDS.md#3-why-finite-lengths-suffice) uses only zero total of f, the preserved boundary bits, and convexity of the squared moment. It does not require signs on the individual coefficients. For m≥32(H+3), the free interior contributes nothing to the mass and contributes a single fixed coefficient times its count of ones to the moment. Replace it by all zeros or all ones, taking a convex combination preserving that count in expectation. For each resulting constant interior the mass is constant in m and the centered moment is affine in m. The [shortening inequality](WordShort.lean) bounds the energy by the average for lengths H+3 and 2(H+3). This replacement keeps both boundary states, so also bounds every closed walk. All maximizations are over finite sets after this step.

Thus the dual ball has finitely many positive semidefinite quadratic constraints. A computation may use exact real algebra or certified bounds on a compact set. The short-cycle unit response sets are compact and centrally symmetric. Their convex hull has the computed support function, so also gives the primal unit ball by separation. In particular one needs at most |I| cyclic terms by the dimension bound for convex combinations. No claim of efficient dependence on H is intended.

## 2. Transfer to actual Pearson inputs

### Upper bound

Write X_d for each centered window, V_d=‖X_d‖² and y for the centered unit template. Use any fixed zero-sum f. Project the filtered windows of the **uncentered** text minus 1/2 onto the template piece space in the first window. Write the result as z. The relevant input of length W+H can be viewed as one period. Padding the template with H zeros adds at most one piece. Testing against all vectors in the piece space shows

    ‖z‖ ≤ √(k+1) Q_I*(f).

Offset changes do not affect the product against y. Every interval sum of f*x is bounded by a constant depending only on f by telescoping. On an affine piece of length m, both the last absolute entry and the total variation of a unit vector are O(1/√m). Summation by parts bounds the norm of the projection there by O_f(1/√m), and hence its absolute sum by O_f(1). Consequently ‖z‖₁=O_f(k).

At a bounded number of lags the [normalized lag estimate](SHARP_LAG.md) makes all scores differ by O_I(√(k/M)). In particular λ tends to zero. With w=X₀/√V₀ we have ⟨y,w⟩→θ and |⟨z,w⟩|≤‖z‖₁/√M=o(√k). Decompose y along w. Using |V_d−V₀|≤H gives

    √V₀ λ ⟨p,f⟩ = ⟨y,z⟩ + O_f(1/√M)
                 ≤ √(1−θ²) √k Q_I*(f) + o(√k).

Take a maximizing f with positive pairing and use V₀≥M. This proves the upper bound. The same argument gives a useful closedness property. Subtract any one score and multiply the trace by √(M/((1−θ²)k)). If the unscaled scores converge to θ, all limit points of these vectors lie in the Q_I unit ball. They are bounded by the lag estimate. This version does not require that the successive profiles have precisely the same shape.

### Construction

Choose a finite decomposition approaching Q_I(p). For rational p one can choose rational y in every atom by approximating within the solution space of the rational linear equations, including the common offset. Discard zero terms. For copy counts m_j proportional to ‖y_j‖₂/√l_j and heights y_j/m_j put

    K=Σ m_j l_j,       E=Σ ‖y_j‖₂²/m_j.

Then √(KE) approaches the total cost under integer rounding at large common scale. This follows either by substitution or the equality condition of Cauchy–Schwarz. The summed profile is unchanged.

Repeat each period Bm_j times consecutively. Include a second field with opposite text signs and opposite template heights. Use text bits x+1/2 in each field. Reserve H further periodic text letters at its end with template zero there, so that every queried shift sees the cyclic response. The two fields together have zero template sum and their combined dot product is twice the signed cyclic product. The active template uses 2BK pieces, has energy 2BE and gives total raw profile 2B(p+constant). The number of fields is fixed. Choose B as large as possible leaving a fixed number of extra pieces for zeros and calibration. Then 2BK/k→1.

Put H zeros at the start of the text, use a final zero and one plateau to reach W/2 ones and append H zeros after W. All windows have M=W/4. The total occupied length before the plateaus is O(k) for fixed decomposition and accuracy. A unit baseline supported on equal subintervals of the two plateaus, with opposite signs and the positive sign on ones, has constant correlation tending to one. Leave H sites free for the last shift. It is orthogonal to the normalized active template. Combine the two unit vectors with coefficients θ on the baseline and √(1−θ²) on the active field. Thus a→θ and the requested normalized multiplier tends to 1/√(KE). For integer inputs first approximate the two coefficients on the unnormalized rational fields by rationals to any required relative accuracy for the nonzero coefficients, keeping zero coefficients zero. Clear denominators. This preserves the exact common affine relation across all samples. Let the chosen cost tolerance tend to zero.

### Decision words

For any fixed nonconstant decision word the best unit separation cost is the minimum Q_I(z) with every pass at least one and every failure at most zero. Indeed subtract the largest failure and divide by the score gap. Conversely one can center the threshold between the two extreme classes by the plateau adjustment of [the peak construction](PEAKS.md). The sharp limiting ratio 2M/((1−θ²)kG²) for margin 1/G is the reciprocal of **twice the square** of this minimum. This recovers the unrestricted-text version of the finite decision game. Prescribing the full numerical trace places stronger constraints.

## 3. An explicit solution for every three-sample profile

At three positions put

    m=|p₂−p₀|/2,       c=|p₁−(p₀+p₂)/2|.

Reversal and sign change allow the two coordinates to be taken nonnegative independently. For the dual filter use the two zero-sum contrasts (x₂−x₀)/2 and x₁−(x₀+x₂)/2, taking coefficients 1 and t≥0. For m+c>0 the exact price is

    Q(p)=max_{t≥0} (m+c t) / √F(t),        F(t)=max(F₁,F₂,F₃,F₄).

The four forms and periodic witnesses are as follows. A string includes the two lookahead bits. Adjacent strings on a row share them.

| Form | Polynomial | Edge strings |
|---|---|---|
| F₁ | 32/35 | 00111100 |
| F₂ | 37/70 + (4/7)t + (5/14)t² | 00111101, 01100 |
| F₃ | (1+3t)²/8 | 01101 |
| F₄ | 2t² | 0101 |

The upper envelope uses the rows in this order. The switches are

    l=(√43−4)/5,        u=(√99680−50)/430,        1.

The consecutive differences have the signs of 27−40t−25t², 113−50t−215t² and 1+6t−7t². Checking those signs also proves that no nonconsecutive form intervenes. On the first, third and fourth pieces the objective is monotone or constant. Thus it suffices to try **l, u and 1**, and also

    t=(A c−B m)/(C m−B c),        (A,B,C)=(37/70,2/7,5/14)

when C m>B c and l<t<u. This is the only possible extra maximum by differentiation. The vertical direction t=∞ cannot improve the answer. Set Q=0 for a constant profile. For example Q(0,1,2)²=35/32 and Q(0,1,0)²=1/2. [The routine](three_scores.py) evaluates this formula in floating point. The directions and envelope certificate use exact arithmetic.

### Proof that no fifth form is needed

Boundary states consist of two bits. Complementing a whole edge preserves its quadratic, so the reduced graph has two states, equal and unequal. A closed walk in this quotient lifts to a closed walk in the original graph, possibly by traversing it twice, with complemented bits on the second traversal. The means are unchanged. Thus a cycle need only be a loop or two oppositely directed edges. The displayed witnesses give the four lower bounds by direct evaluation.

Normalize the two dual coefficients so that their maximum is one. Both charts (1,t) and (t,1), 0≤t≤1, are needed. With coefficients a,b the contrast is

    ((a+b)/2)(x₁−x₀) + ((a−b)/2)(x₂−x₁).

The absolute coefficients on the two first differences sum to one. For any length-n piece the mass S is at most one in absolute value, and the centered moment T is at most 2(n−1) in absolute value. To see the moment estimate, summation by parts for a single first difference gives (n−1) times the two endpoint bits minus twice the sum of the n−1 interior bits. Therefore at n≥28 the projected energy satisfies

    S²/n + 3T²/[n(n²−1)] ≤ (13n−11)/[n(n+1)] < 13/28.

For every ordered pair of states and each chart there is a short edge with energy at least 13/28 on the **whole chart**, as shown in the [replacement table](three_scores_checks.json). Each minimum is checked at endpoints and, if appropriate, the vertex. So long lengths add no larger mean.

At lengths 1 through 27 fix the first and last two text bits consistently. For n≥2 all other bits contribute only through their sum to the moment. Checking all-zero and all-one interiors suffices by convexity. For n=1 use the one-site square. Write each resulting form as A+2Bt+Ct². Ordered by their two boundary states there are 384 distinct triples. Remove coordinatewise dominated triples within each state pair, leaving 27. Make all reduced cycles and prune by the same order, leaving 39 forms.

For any candidate and a proposed upper form let the difference be a+2bt+ct². On a closed subinterval [s,v], it suffices to verify

    a+2bs+cs² ≥ 0,       a+b(s+v)+csv ≥ 0,       a+2bv+cv² ≥ 0.

Indeed these are the three quadratic Bernstein coefficients. Each candidate can use a different upper form on each subinterval. The [Python verifier](check_three_scores.py) recursively halves either chart and covers both with 101 closed intervals across the candidates. Depth three suffices. Separately, [ThreePolar](ThreePolar.lean) proves homogeneous interpolation, [ThreeSupport](ThreeSupport.lean) contains the integer triples in units of 1/110880 and handles both charts, and [ThreeEnvelope](ThreeEnvelope.lean) checks all 39 forms on a uniform eight-interval subdivision of each chart by kernel reduction. The verifier checks the exact order and value of every triple in the Lean lists. Homogeneity and continuity extend the integer inequalities to all real directions.

The certificate establishes the upper envelope after the boundary reduction. The graph argument, the relation to the asymptotic Pearson problem, and the maximization over the four arcs use the written proofs. The observations about the number of pieces, normalized limits and exact real contrast are separate from a finite-precision implementation of Pearson correlation.
