# Which four consecutive decisions break period two?

[Five starts and S₈](RADICALS.md) · [Model and finite game](WORDS.md) · [Three starts](ALGEBRAIC.md) · [Exact values](quartic_checks.json) · [Switches](phases_checks.json)

Assume a binary text with at most ⌊κk⌋ arithmetic pieces, a template with at most k arithmetic pieces, and a fixed Pearson threshold θ in (−1,1). Every window has margin at least γ from θ. Write M for the smallest centered squared window norm, normalizing the two letters to 0 and 1. As in the [fixed-word theorem](WORDS.md#1-question-and-answer), let ρ_b(κ) denote the limiting supremum of

    R = 2γ² M / ((1−θ²) k)

for the word b as k→∞ and γ→0 independently. The word records which starts exceed θ. A period-two output is one in which positions two apart always agree, including a constant output.

## 1. Three switches

**Theorem.** Among lists with at least four starts that violate period two, the limiting supremum is the largest of ρ_0001, ρ_0010, ρ_0011 and ρ_0110. The maximizing four-bit class is unique off three switch points, up to reversal and complement.

| Text-to-template budget ratio κ | Maximizing class |
|---|---|
| 0 < κ < α | 0001 |
| α < κ < β | 0110 |
| β < κ < δ | 0001 |
| δ < κ | 0011 |

Exactly the two neighboring classes tie at each switch. The following brackets and degrees are certified in [the switch records](phases_checks.json). The exact numbers are defined by the line intersections in Section 5.

| Switch | Strict lower bound | Strict upper bound | Degree over ℚ |
|---|---:|---:|---:|
| α | 1.186758111992738838 | 1.186758111992738839 | 4 |
| β | 1.321883300225339843 | 1.321883300225339844 | 4 |
| δ | 1.924116837818474662 | 1.924116837818474663 | 8 |

In particular the envelope is **not concave** in the ratio. Each separate word has a concave curve. At α the slope increases from about .24802 to 1/2, at β from zero to about .22368, and at δ from zero to about .02536. A single supporting line cannot describe the union of these output classes near a switch.

Any failure of period two occurs inside some four consecutive starts. Restricting to these starts preserves the margin, never needs more pieces and can only raise M. Conversely a list of exactly four starts is allowed. The symmetries and a finite maximum therefore prove the reduction, including passage to the limit. A *prescribed* list length greater than four may have a lower boundary. For a finite instance use [the integer gate](binary_cutoff.py), which also accounts for endpoint errors.

### Values at κ = 3/2

| Word | ρ, truncated to 15 decimals unless exact | Degree |
|---|---:|---:|
| 0001 | .664841356566226 | 4 |
| 0010 | .608747115120722 | 4 |
| 0011 | .630515611407829 | 2 |
| 0110 | 5/8 | 1 |
| 0101 | 1 | 1 |

The first row is the exact period-two boundary in this model. The last row is periodic and excluded from the competition. In fact ρ_0101=min(κ,1). To see this, project the first adjacent difference. Its unprojected squared norm counts changes, at most twice the number of text pieces on a closed period. Its projected energy per template piece is at most two by the [price-zero all-length check](complete_checks.json) for 0101. Repeating 01 in two-site text and template pieces attains both bounds at κ=1. All hit-minus-miss vectors coincide there. Scale that circulation down for smaller budgets.

For 0110 take half the contrast −x₀+x₁+x₂−x₃. [WordMiddle](WordMiddle.lean) proves the unscaled sum of squares on any closed legal path is at most four times its text charge. Orthogonal projection cannot increase this sum. Thus ρ≤κ/2. The [independent template cap and length-ten cycle](ALGEBRAIC.md#3-four-bits-with-a-central-pair-of-hits) attain 5/8 at κ=5/4. Scale the flow by min(1,4κ/5) to get

    ρ_0110(κ) = min(κ/2, 5/8)    for all κ>0.

## 2. Uniform algebraic degree with any number of starts

**Theorem.** For every nonconstant word of h+1 bits and every positive rational κ,

    deg ρ_b(κ) ≤ max_{0≤r≤h−1} 2^r binom(h−1,r) ≤ 3^(h−1).

The first bound for two through six starts is 1, 2, 4, 12, 32. The first four bounds are attained, including [degree twelve for five starts](TWELVE.md). The eight in Section 1 concerns a *budget at a switch*, a different algebraic quantity.

**Proof.** The probability vector on hit-minus-miss pairs enters every energy only through its two marginals. All pairs of marginals are realized by taking their product. Their domain is a product of two simplices of total dimension h−1. The circulation polytope is compact and rational. By finite-dimensional convex minimax the value V=2ρ is the minimum on this domain of the maximum of finitely many convex rational quadratics, one per extreme circulation. Indeed the objective is continuous and linear in flows and convex in the marginals. For any real κ, feasible flow mixtures also prove concavity in κ by taking the minimum after mixing. Inclusion gives monotonicity.

Take the minimal face containing a minimizer in its relative interior, and work in rational affine coordinates there. Zero belongs to the convex hull of the active gradients restricted to this face. Otherwise strict separation gives a small descent step for all active functions and the inactive ones remain below the old maximum. Choose an inclusion-minimal representation of zero. Its r+1 gradients are affinely independent and its multipliers are strictly positive. Write the selected functions as

    Fᵢ(x) = ½ xᵀ Hᵢ x + ℓᵢᵀ x + cᵢ,       Hᵢ positive semidefinite.

Remove their common invariant directions N = {v : Hᵢv=0 and ℓᵢᵀv=0 for all selected i}. This is a rational linear space. Choose a rational complement of dimension d≤h−1. The selected functions, their equalities, and the independence of gradient differences descend to the complement. The projected point need only solve the selected equations. No feasibility assertion on the complement is necessary.

The equations are r ties Fᵢ=F₀ and d stationarity equations Σλᵢ∇Fᵢ=0, eliminating λ₀=1−Σᵢ₌₁ʳ λᵢ. Let H=ΣλᵢHᵢ and let G have columns ∇Fᵢ−∇F₀. A vector (v,u) killed by the Jacobian satisfies

    Hv+Gu=0,       Gᵀv=0.

Hence vᵀHv=0. Positivity of the multipliers and semidefiniteness imply Hᵢv=0 for each i. The scalar products ℓᵢᵀv coincide and their weighted sum vanishes by stationarity. Thus v=0 after the quotient, and independence gives u=0. This proves nonsingularity even for degenerate data in the original game.

The system has bidegrees bounded by (2,0) for the ties and (1,1) for stationarity. The [multihomogeneous Bézout bound, Theorem 4.1](https://homepages.math.uic.edu/~jan/mcs563s14/lec07.pdf) bounds the isolated solutions by the coefficient of X^d Y^r in (2X)^r(X+Y)^d. This is 2^r binom(d,r). The nonsingular solution is an isolated algebraic point over ℚ, and every conjugate solves the same rational equations with nonzero Jacobian. Its value has degree at most this count. Taking the maximum proves the claim. For d=0 the value is rational directly.

The degree count is part of standard polynomial optimization, compare [Nie and Ranestad, Corollary 2.5](https://arxiv.org/abs/0802.1233). The specialization here uses the two marginal simplices and the quotient proof to cover nongeneric data. It does not assume that the entire stationary system has finitely many solutions.

## 3. Computing exact affine segments

The [checker](check_quartic.py) starts with the cycles of [the approximate search](patterns_checks.json), discards the approximate mixing weights and reconstructs all quadratic forms from the bits. A path entry gives start state, end state, text cost, length and little-endian packed bits including lookahead. It checks continuity, closure and the minimum mode cost. Index all pairs (hit,miss) in lexicographic order. Let Qᵢ be the mean Gram matrix of the projected pair differences on cycle i and rᵢ its mean text charge. Thus Fᵢ(w)=wᵀQᵢw.

Fit Q₀=T+r₀P and Q₁=T+r₁P using two different charges. Here T and P are *matrices*. At a proposed unnormalized contrast z every remaining active cycle must satisfy

    zᵀ(Qᵢ−T−rᵢP)z = 0.

For 0001 and 0010 take z proportional to (x,y,1). Write the two equations as A+By+Cy²=0 and D+Ey+Jy²=0 with coefficients in ℚ[x]. Eliminating y² gives y=(CD−JA)/(JB−CE). Substitution and clearing denominators gives a quartic. For 0011 set z=(0,x,1,0) and use one equation. The actual candidates are validated on every pair, including the two unused entries. In the plateau calculation below set P=0 and T=Q₀ before solving.

Let x be the unique positive root of the indicated polynomial, listed by coefficients **from constant term upward**. Each row has one sign variation and a strict positive bracket. The [records](quartic_checks.json) specify the cleared polynomials z(x) and the integer scale of each potential.

| Word | Polynomial for x | Maximal interval of this line, endpoints rounded |
|---|---|---|
| 0001 | −11003285, 42753730, 213753281, 98901386, 12074377 | [1.249526934, 1.504328254] |
| 0010 | −1080351, −1735128, 424782, 999192, 43969 | [1.347005244, 1.509056486] |
| 0011 | −804, −762, 281 | [1.148106923, 1.847242554] |

Write t=zᵀTz, p=zᵀPz and v=2(Σz)². The line in the table is

    L(κ) = (t + κp)/v.

**Upper bound.** Use w=z/Σz and scalar prices 2t/v, 2p/v. Work modulo the root polynomial, reducing all energies to a common positive scale. A sign test encloses each coefficient times its nonnegative power of x between the values at the ends of a rational interval of width 10⁻³², swapping the endpoints for negative coefficients. Exact zero is proved by zero residue. An unresolved sign fails the run. A longest-walk calculation proposes potentials. Every inequality is checked afterwards, with no reliance on cycle search or edge pruning.

For lengths one to eight the verifier covers 4,080 bit strings. For lengths from nine onward it uses 512 families, by [the constant-interior reduction](WORDS.md#7-independent-upper-bound-check-without-graph-pruning). Within each family the cost matrix is fixed. The two contrast moments are constant and affine in length, respectively. After multiplying the slack by n(n²−1) one gets a cubic. Its first four samples, third difference and onset of nonnegative lower differences prove the full tail inequality. This establishes the upper line at **every** positive budget. A support interval specifies where there is a matching lower bound.

**Lower bound.** Choose cycle masses λᵢ solving Σλᵢ=1, Σλᵢrᵢ=κ and equality of the active coordinates of ΣλᵢQᵢz. Check nonnegative masses and that all other gradient coordinates are no smaller. The plateau omits the charge equation and checks the actual charge. Cramer's rule permits every comparison by a polynomial sign. The mixture is minimized at w by convexity and attains L after division by two. Mixtures at two budgets interpolate exactly.

**Maximality of the three tabulated intervals.** Both prices are strictly positive. Equality requires full budgets, a flow entirely on tight edges, and w minimizing the flow energy. The free count enters the slope moment with nonzero coefficient for each of the three contrasts. Thus the fixed-length replacement of a tight edge has equality in strict convexity of the squared slope. Each positive-weight replacement has the same free count. It preserves all pair moments by [the rolling identities](WordRolling.lean). A smaller charge or a non-tight representative would also give strict slack. It therefore suffices to describe tight edges among the representatives.

For positive allowed energy the gap is strictly positive from the fifth sampled length onward, using the difference check above. If the allowed energy is zero, all such edges have zero energy and zero gradient by positive semidefiniteness. One representative at the same cost and states suffices. The checker enumerates simple cycles in the resulting graph. It merges cycles with equal charge and equal gradient differences. All marginals are positive, so the product of the marginals is an interior representation of the same contrast. All gradient coordinates must agree, even if z has zero entries. In the 2 by 2 case the fourth equality follows from the zero alternating sum of the four pair differences.

There are two independent comparison coordinates at most, plus total mass. A feasible mixture at either extreme charge therefore has a basis of at most three cycles. The checker tests every independent support of sizes one through three and compares their charges exactly. It finds 10, 20 and 8 simple cycles respectively before merging, giving 5, 7 and 3 charge/gradient records. The minimum and maximum feasible charges give the maximal interval of equality, including both endpoints. Each endpoint in the records is a quotient of polynomials at the selected root.

## 4. Why the degree cannot drop

The root polynomials are irreducible modulo 11, 11 and 19 respectively. The test excludes all linear factors and, in degree four, all monic quadratic factors. At κ=3/2 let U=t+κp, and let d be the root degree. The residues

    v^(d−1), U v^(d−2), …, U^(d−1)

are linearly independent in the power basis. This proves degree d for the ratio U/v. The checker also computes its primitive minimal polynomial by maximal minors after appending the next power and clearing the common denominator.

For both quartic rows the result holds for **every rational κ in the corresponding interval**. Put U=at+bp. The independence determinant is homogeneous in a,b after clearing denominators. For 0001 reduce modulo 11 and for 0010 modulo 13. The determinant is nonzero on every point (1:j) and (0:1) of the respective projective line. A primitive integer pair cannot reduce to (0,0), so no rational budget gives a zero. This proves sharpness of the four-start upper bound throughout intervals.

## 5. Proving the switch order

Use A, I, B and C for ρ_0001, ρ_0010, ρ_0011 and ρ_0110 respectively. Each line in this table is a global upper bound for its own word. The table shows approximate coefficients for readability. The proofs use cleared exact expressions and outward rational bounds.

| Line | Word | Approximate expression | Equality needed here |
|---|---|---|---|
| E | A | .299038718 + .248020498κ | [1.18,1.20] |
| M | A | .329319561 + .223681197κ | [1.25,1.50] |
| F | A | .693583611 | [1.82,∞) |
| J | I | .346338184 + .174939288κ | upper only |
| Q | B | .368548705 + .174644604κ | upper only |
| H | B | .644783800 + .025362187κ | [1.90,1.96] |

M, J and Q are the three lines of Section 3. The [switch checker](check_phases.py) constructs E, F and H by the same method. The plateau witness has charge below 1.818. The remaining input inequalities are

    I ≤ min(κ/2, .6212677),    B ≤ min(.52κ, .12467 + .3915κ),
    A(1) > .526.

The four upper inequalities use rational potentials checked for every length. The lower bound uses three cost-one cycles with masses (207,600,193)/1000 and a supporting plane at (17,274,709)/1000. Equality of A with its own line means a sharp estimate for that word. A different word may still win the maximum.

1. For 0<κ≤1, scale the witness at 1. This beats all other words strictly. Up to 1.18 interpolate that lower bound with E(1.18)>.591. Both endpoint values beat κ/2 and the rational affine bound for B.
2. Between 1.18 and 1.25 the lines J and .12467+.3915κ are strictly below C=κ/2 by their endpoints. The unique equality E=κ/2 occurs at α inside [1.18,1.20], where E is attained. Beyond 1.20 its slope stays below 1/2.
3. From 1.25 onward I is strictly below C=5/8. On [1.25,1.50] compare C to the attained line M. It increases through C at β. Q lies strictly below M at both ends.
4. From 1.50 to 1.82 the chord joining M(1.50) and F lies below or on A by concavity. Both endpoint values exceed 5/8 and Q at their respective budgets. From 1.82 to 1.90 the plateau F exceeds H, which has positive slope.
5. From 1.90 to 1.96 both F and H are attained. They cross exactly once at δ. Above 1.96 monotonicity keeps B strictly above F.

These comparisons establish the strict winners and ties in Section 1. [WordPhases](WordPhases.lean) proves the elimination and comparison implications with the separate input bounds from the function `phase_inputs`. In that file the variables a, i and b represent A, I and B scaled by 100000n for ratio k/n. The implications have homogeneous rational linear hypotheses and conclusions. They transfer from integer to real variables because a real counterexample would solve one of finitely many rational linear systems with weak and strict constraints. Any nonempty such system has a rational point by elimination, and scaling clears denominators.

### The degrees of the switches

In the notation L=(t+κp)/v, α=2t_E/(v_E−2p_E) and β=(5v_M−8t_M)/(8p_M). The same residue independence test as in Section 4 proves that both have degree four.

For δ take the quartic minimal polynomial f of F and substitute H=(t_H+κp_H)/v_H. Clear the denominator with v_H⁴. The coefficients are in the quadratic field defined by 199y²−732y−750=0. Write the result as a(κ)+b(κ)y. Its norm, after scaling, is

    199a² + 732ab − 750b².

The primitive octic is recorded in [WordOctic](WordOctic.lean) and [the switch data](phases_checks.json). Modulo 19 it splits into two irreducible quartics. Modulo 29 the degrees are two and six. Neither prime kills the leading coefficient. A proper rational factor would have to preserve its degree in both reductions. The possible positive proper degrees {4} and {2,6} are disjoint.

The Lean kernel checks both modular products and five Bézout identities for the reduced factors. In each field, the residue of X^(q^j)−X has an inverse modulo the candidate factor. The exponents j are 2 for the quartics, 1 for the quadratic and 2,3 for the sextic. By the finite-field factorization of X^(q^j)−X these tests exclude every possible irreducible divisor of degree up to half the degree of the candidate. The Python checker separately computes gcd degrees for both prime reductions, checks squarefreeness, and compares the polynomial coefficients with the Lean input. It verifies the bracket for δ against F and H directly, avoiding any ambiguity among conjugates.

## 6. Reproduction and proof boundaries

From this directory run

```sh
python3 -B check_quartic.py | diff -u quartic_checks.json -
python3 -B check_phases.py | diff -u phases_checks.json -
```

For a fail-fast run including compilation, use `sh verify_pearson.sh` with Lean 4.19.0. Keep Python assertions enabled. The first script consumes the older cycle paths as data. It rechecks every used edge. The second uses the first script's arithmetic and rechecks the new price lines. The complete run includes the prior checks of the reused bounds.

Lean verifies the local segmentation rules, replacement and rolling lemmas, integer inequalities for the dual and the cubic tail, the closed-path text bound for 0110, the phase comparison implications, and the modular arithmetic described above. The algebraic solver, exhaustive enumeration of representatives, and the exact input inequalities for those implications use Python. The reduction to the finite game, minimax, the degree bound, field theory, and the limiting Pearson construction use written proofs. These layers have not been connected into an end-to-end proof in Lean. The degree statements quantify algebraic complexity. They give no speedup factor for practical searches.
