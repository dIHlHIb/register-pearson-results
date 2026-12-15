# A sharp degree bound for five decisions

[Model](WORDS.md) · [Degree theorem](QUARTIC.md#2-uniform-algebraic-degree-with-any-number-of-starts) · [First obstruction to radicals](RADICALS.md) · [Reproducible data](twelve_checks.json)

## 1. Result

Consider the binary-text Pearson problem of [the finite game](WORDS.md). The text and template have budgets ⌊κk⌋ and k for disjoint arithmetic pieces. For a prescribed decision word b write ρ_b(κ) for the limiting supremum of 2γ²M/((1−θ²)k), with fixed threshold θ in (−1,1), all decisions separated from θ by at least γ, and M the minimum centered squared window norm after normalizing the binary alphabet to 0,1. The two limits k→∞ and γ→0 are independent.

**Theorem.** Over all five-bit nonconstant words and positive rational ratios the largest possible degree of ρ_b(κ) over ℚ is **12**. The following are two witnesses for b=00001. Both also maximize the boundary for a failure of period two among lists with at least five starts. In each case the splitting field of the minimal polynomial of the value has group S₁₂.

| κ | Strict lower bound | Strict upper bound |
|---|---:|---:|
| 29/20 | .635478781746221610 | .635478781746221611 |
| 153/100 | .651900331773777540 | .651900331773777541 |

Each of these points admits an open real neighborhood on which a single real analytic branch attains the optimum, with 00001 still the uniquely maximizing class up to reversal and complement. In any fixed nonempty open subinterval of either neighborhood, the proportion of rational ratios whose optimum has degree 12 and group S₁₂ tends to one, when reduced fractions a/b with b>0 are ordered by max(|a|,b). This argument gives existence of neighborhoods. It does not compute their widths or assert the property for every rational point in them.

The general [degree bound](QUARTIC.md#2-uniform-algebraic-degree-with-any-number-of-starts) at five decisions is max(1,6,12,8)=12. At κ=3/2 the same word instead gives [degree eight with group S₈](RADICALS.md). That affine segment has endpoints strictly between the two ratios in this theorem. The optimum has different algebraic behavior on opposite sides of each endpoint.

## 2. Computation at the two rational ratios

For a cycle let rᵢ denote mean text charge and Qᵢ the mean Gram matrix of the four projected differences of window 4 against windows 0,1,2,3. Take the four cycles listed for each witness in [the data](twelve_checks.json). They were found by examining the endpoint bases of the neighboring affine segment. The verification uses the actual overlap strings, lengths and modes, independently of that motivation. In order, the charges are (1,9/7,2,3/2) and (1,2,5/4,4/3).

Use the first two matrices to define T and P by Qᵢ=T+rᵢP for i=0,1. Write D=Q₂−T−r₂P and E=Q₃−T−r₃P. Put

    w=(x,y,z,1−x−y−z),       f_A = wᵀ A w,       G=T+κP.

An interior four-cycle saddle has ties f_D=f_E=0. With positive masses summing to one and saturating the cost, the weighted matrix is G+aD+bE where a,b are the last two masses. Stationarity requires the gradient of f_G+a f_D+b f_E in x,y,z to vanish. Thus seek a real solution to

    f_D = f_E = det(∇f_D,∇f_E,∇f_G) = 0.

The last equation is cubic. Candidate solutions have to pass the independent checks below, including positivity and global optimality.

**Elimination.** Multiply the quadrics by every monomial of degree at most three and the cubic by each of degree at most two. This gives 50 relations on the 56 monomials of degree at most five. The [rational reduction](check_twelve.py) gives rank 44 with all degree-five monomials eliminated. Let B be the twelve free monomials, all of degree at most four. Multiplying each by X=x+2y+3z and reducing gives a matrix of rational numbers. Starting from the reduced constant, the reductions of 1 through X¹¹ are linearly independent as twelve-component vectors. Express X¹² and the coordinates in that basis. We obtain a monic relation of degree twelve, recorded after clearing denominators in [WordTwelve](WordTwelve.lean), and w=Z(X)/C for a positive integer C. Row operations produce identities valid at any common zero. We do not need a claim that every formal reduction leads to a feasible point.

**Checking the saddle.** The selected roots lie in (.929,.930) and (.918,.919), respectively. The verifier refines the sign bracket to width 10⁻¹¹⁵ and verifies a strict derivative sign there. It substitutes the recovered polynomials into both ties. It checks w>0 and Σw=1. For the masses, solve the sum, charge and first two derivative equations by determinants. The determinant is nonzero, all four masses are strictly positive, and all three derivatives vanish after substitution. This gives the lower bound by convexity. At each anchor the two prices f_T,f_P are positive. The verifier certifies the upper inequality for all edges with a vertex potential, covering the 16,352 short patterns and 2,048 infinite families of the [five-bit check](RADICALS.md#2-an-algebraic-certificate-from-five-cycles). For compactness the integer energy residues share a common divisor. The stored dual entries represent the corresponding normalized prices or potentials multiplied by `scale` times C² divided by `divisor`. All signs use rational interval bounds or exact reduction to zero.

Hence ρ=f_G/2 there. Both values exceed .63. For the other seven non-period-two classes the [rational upper certificates](five_checks.json) give at most .61 at 3/2 and slopes between zero and .25. They give at most .62 throughout [1.44,1.54]. Thus both witnesses are strict winners, including for the minimum-list-length formulation by restriction to five consecutive starts.

**Arithmetic degree and group.** The two parameter polynomials have the following squarefree factor degrees. The leading coefficients remain nonzero in every stated field.

| Ratio | Irreducible reduction | One fixed point | A power gives one transposition |
|---|---|---|---|
| 29/20 | 17 → 12 | 13 → 1+11 | 131 → 2+5+5 |
| 153/100 | 67 → 12 | 61 → 1+11 | 139 → 1+1+1+2+7 |

Lean recomputes the modular products and Bézout tests. To exclude all factors of degrees up to six in the first column it suffices to test the residues of X^(q^j)−X at j=4,5,6. For degree eleven use j=3,4,5. At 131 the remaining degree-ten factor divides X^(131^5)−X and has no linear factor, so it is a product of two different quintics. The Python check separately verifies squarefreeness and the gcd degrees for exponents one through twelve.

As in the [eight-degree argument](RADICALS.md#3-the-obstruction-belongs-to-the-value), irreducibility gives transitivity. The 11-cycle yields double transitivity. Taking the fifth or seventh power of the last type gives a transposition. This proves S₁₂. The reduced polynomial representing ρ at each anchor is nonconstant of degree less than twelve. Irreducibility excludes rationality. Double transitivity implies all twelve values on the conjugates are distinct, so the value also has degree twelve and the same splitting field.

## 3. Why the optimum persists locally

Fix either anchor κ₀. The gradient conditions used in the mass solve show that the first two components of ∇f_D and ∇f_E form a nonsingular two by two matrix. Indeed, eliminate the first two masses using their distinct charges and the mass equation. The remaining two by two system has precisely those gradient columns up to a common factor of two.

Use the five original equations in x,y,z,a,b consisting of the two ties and the three stationarity equations. The Hessian H of the weighted form in the three free coordinates is positive definite. To verify this without algebraic eigenvalues, the checker proves that the sum of the four rational Gram matrices restricts to a nonsingular matrix on the tangent space Σwᵢ=0. They are positive semidefinite and every mass is positive, so the weighted sum is positive definite there. The bordered Jacobian with blocks H and the two independent gradient columns is invertible by the same kernel argument as in [the general degree proof](QUARTIC.md#2-uniform-algebraic-degree-with-any-number-of-starts). The implicit function theorem gives a real analytic branch in a neighborhood of κ₀. Positivity of all masses, coordinates and prices persists after shrinking the neighborhood.

The important remaining issue is **every other cycle**, including cycles that might tie at κ₀. There is a way to settle all of them using just a rational rank computation. At the anchor consider

    Sym₄(ℚ) → ℚ(X),    A ↦ wᵀ A w.

Here ℚ(X) denotes the number field at the selected root. In the power basis the ten products wᵢwⱼ for i≤j have rank exactly eight. The checker also verifies that D and E are independent. Consequently the kernel is precisely the rational span of D and E. Any cycle of mean charge r and mean Gram matrix Q that is tight at the anchor has Q−T−rP in this kernel. It stays tight along the branch, since both defining ties continue to vanish.

All other simple cycles have strict slack at the anchor. There are finitely many in the [unpruned finite game](WORDS.md#2-the-game), so these inequalities hold simultaneously in a possibly smaller neighborhood. Decomposing any circulation into simple cycles and using positive prices now bounds the value by f_G/2 at the moving contrast. The positive stationary mixture realizes the same value. The seven other classes remain strictly below it by continuity. This reasoning establishes local optimality with a global comparison, without requiring any uniqueness assumption on the original flow.

## 4. Almost all rational ratios locally

Near the anchor fix the same 44 independent rows and pivot columns used in the degree-five reduction. Their nonzero minor remains invertible over rational functions of κ with no pole at κ₀. Multiplying by X and reducing with just these relations is valid on the analytic branch. The twelve-column power change of basis is invertible at κ₀ and hence in a neighborhood. The result is a monic polynomial F(κ,X) of degree twelve in X over ℚ(κ), and polynomial coordinate expressions in X with coefficients rational in κ. They are regular at the anchor. This argument uses the selected row identities only and allows other relations or extraneous solutions.

At κ₀ the polynomial specializes to the separable degree-twelve polynomial of Section 2 after restoring monic normalization. Its specialized group embeds in the generic group, so the latter is S₁₂. The expression for ρ reduced modulo F has a coefficient of positive degree in X which is nonzero at κ₀. This coefficient vanishes at most at finitely many rational ratios. Whenever the specialized group is S₁₂ and this coefficient is nonzero, the same separation argument proves degree twelve and group S₁₂ for the actual value.

By the specialization inclusion and the height-density version of [Hilbert irreducibility, Zywina, Theorem 1.1](https://pi.math.cornell.edu/~zywina/papers/Quantitative-HIT.pdf), the exceptional set has o(B²) rational numbers of height at most B. Every fixed bounded open interval of positive length contains Θ(B²) reduced fractions of height at most B. For example, count primitive lattice points in the corresponding sector of the height square by Möbius inversion. Restricting to the analytic neighborhoods proves the density assertion.

## Reproduction and scope

Run `sh verify_pearson.sh` with Lean 4.19.0 and Python assertions enabled. For the new arithmetic check alone run

```sh
python3 -B check_twelve.py | diff -u twelve_checks.json -
```

The [Lean file](WordTwelve.lean) verifies the modular factor tests for both polynomials. The exact Python checker verifies that these coefficients are the computed ones, as well as the matrix ranks, positivity, lower mixtures and upper bounds. The finite-field implications, analytic continuation and specialization arguments are written proofs. The degree-twelve theorem has not been verified end to end in Lean. The degree concerns exact representation. A separate [curvature argument](PRICES.md#6-strict-curvature-at-the-five-start-witnesses) gives a lower bound for affine price tables.
