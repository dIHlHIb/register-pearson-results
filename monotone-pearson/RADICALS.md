# Five starts are enough to leave radical formulas

[Sharp degree twelve near this interval](TWELVE.md) · [Finite game](WORDS.md) · [Four-start classification](QUARTIC.md) · [Exact checker](check_five.py) · [Certificates](five_checks.json)

## 1. A first failure of solvability by radicals

Use the binary text and arithmetic template model of [the fixed-word theorem](WORDS.md#1-question-and-answer). A template of length W has at most k arithmetic pieces, and the binary text has at most ⌊κk⌋ arithmetic pieces. The threshold θ is fixed in (−1,1), the margin at every start is at least γ, and M is the least squared norm of a centered window in the 0,1 normalization. A one means a Pearson correlation greater than θ. Let ρ_b(κ) be the limiting supremum of 2γ²M/((1−θ²)k) for a prescribed nonconstant decision word b as k→∞ and γ→0 independently.

**Theorem.** For every positive rational κ and any such word of at most four bits, ρ_b(κ) is expressible by radicals over ℚ. For b=00001 it is **not expressible by radicals** at any rational κ in a closed interval containing [1.46,1.52]. Its degree is eight, and the Galois group of its normal closure is the full symmetric group S₈.

On that entire interval of real budgets, 00001 uniquely maximizes the boundary for failure of period two among lists of **at least five starts**, up to reversal and complement of the five-bit block. Thus the obstruction also holds for the extremum over decision lists. The first claim for at most four bits follows from the [degree bound](QUARTIC.md#2-uniform-algebraic-degree-with-any-number-of-starts) and solvability of equations of degree at most four. A maximum over finitely many such words at a fixed budget is one of their values.

At κ=3/2 the three different minimum list lengths give

| Minimum number of starts | Limiting supremum allowing a disagreement two starts apart | Degree |
|---|---:|---:|
| 3 | 0.72351175484838… | 2 |
| 4 | 0.664841356566226… | 4 |
| 5 | 0.645756809497240027… | 8 |

A four-start witness is insufficient for the five-start problem. Every disagreement in a list of length at least five lies inside five consecutive decisions. Restriction gives an upper bound by the maximum over non-period-two five-bit words. Conversely, each such word itself is a permitted list. The threshold for *exactly* six or more prescribed starts is a separate question.

Here radical expressions allow field operations and any finite tower of root extractions over the rationals, including complex intermediate values. The theorem concerns exact constants. Approximations to arbitrary precision and finite sufficient tests remain possible.

## 2. An algebraic certificate from five cycles

There are four hit-minus-miss pairs (4,0), (4,1), (4,2), (4,3) with indices from zero. The [path data](five_checks.json) give five explicit closed walks in the 48-state text graph. The checker decodes the bits, verifies overlap and closure, certifies a minimum-cost legal mode path for every edge, and constructs each projected Gram matrix directly from the window differences. If Qᵢ is the cycle mean matrix and rᵢ its mean charge, the costs in order are 1, 2, 4/3, 5/4 and 3/2.

Write Q₀=T+r₀P, Q₁=T+r₁P. Seek a probability vector w satisfying

    wᵀ(Qᵢ−T−rᵢP)w = 0     for i=2,3,4.

**Finding the point.** Eliminate w₃ by the sum constraint. Multiply each of the three quadrics by all ten monomials of degree at most two. Row reduction on the 35 monomials through degree four leaves eight free monomials of degree at most three. Reduce products of each free monomial by X=w₀+2w₁+3w₂. Express successive powers through X⁸ and the original coordinates in this basis. This computation supplies a polynomial f and four integer polynomials z=(z₀,z₁,z₂,z₃) with sum equal to a positive integer D.

The coefficients of f in increasing order are

```text
    46794110608074808276865998031
   -25316261124183530568287515312
   -76725293052295625352424232592
    69647923165600537948991840192
   -18871393301889885841071487904
     1320706109848350915559655680
       69323332021004769967117568
       -3369498259200943970092032
          16188647852615690802944
```

Take x to be the root in (.924,.925). The checked derivative is strictly negative on this bracket and the endpoint signs differ. Refine by bisection to width 10⁻⁶⁴. Evaluate w=z(x)/D. The verifier checks positivity, normalization, x=w₀+2w₁+3w₂ and all three original equations by substitution. Thus any issue with whether row reduction found *all* solutions is immaterial. Only this explicit witness is used.

**Upper bound.** Put t=zᵀTz and p=zᵀPz at x. The line

    L(κ) = (t+κp)/(2D²)
         ≈ 0.337778284301484809 + 0.205319016797170145 κ

bounds ρ_00001 from above. The verifier gives vertex potentials for this contrast with template and text prices t/D² and p/D². It checks the dual inequalities over 16,352 short bit patterns and 2,048 infinite families. It uses the [same representative reduction and exact polynomial sign test](QUARTIC.md#3-computing-exact-affine-segments) as for four starts. No optimization with floating point numbers is used.

**Lower bound.** Choose the five masses to sum to one, have mean cost κ, and equalize the four coordinates of ΣλᵢQᵢz. These five linear constraints give positive masses at 1.46 and 1.52 and also at 3/2. For example at the central ratio the masses are approximately .115800, .330185, .213655, .286333 and .054027. The gradient condition gives the minimum over all pair weights. Mixing the endpoint witnesses proves ρ_00001=L throughout [1.46,1.52].

**Maximal interval of equality with this line.** Both prices are positive, so an equality witness saturates both budgets and uses tight edges. The slope coefficient of the free count has a fixed nonzero sign since the hit is strictly to the right of every miss. Equality in the count reduction preserves the full Gram inputs as in the [four-bit proof](QUARTIC.md#3-computing-exact-affine-segments). All four coordinates of w are positive. The tight graph has 18 simple cycles and seven distinct charge/gradient records. With total mass one and three gradient equalities a vertex uses at most four independent columns. Testing every such support, including smaller ones, yields six feasible bases. The two extreme charges κ₋ and κ₊ are stored as quotients of polynomials in x under `maximal` in the certificate. In particular

    1.454727374606774037 < κ₋ < 1.454727374606774038,
    1.525616980549721749 < κ₊ < 1.525616980549721750.

This is the maximal interval for L to equal ρ_00001. It need not be the full set where 00001 wins against other classes.

**Other words.** Reversal and complement reduce all 28 non-period-two words of length five to eight classes. For each of the seven others the checker reconstructs a rational upper certificate with ρ≤.61 at κ=1.5 and price between zero and .5. The bound at κ is .61 plus (κ−1.5) times half the price. The largest possible value on [1.45,1.53] is .6175. The increasing L already exceeds .63 at 1.45. Thus the domination is strict throughout [κ₋,κ₊].

## 3. The obstruction belongs to the value

**The field.** The following factorizations list monic irreducible factor degrees. Leading coefficients are nonzero in the indicated fields and the reductions are squarefree.

| Prime | Degrees | Consequence |
|---|---|---|
| 19 | 8 | f is irreducible over ℚ |
| 47 | 2,3,3 | Cubing the corresponding permutation gives a transposition |
| 67 | 1,7 | The stabilizer of one point acts transitively on the other seven |

[WordFive](WordFive.lean) checks all the modular products in Lean. For the degree-eight factor it checks Bézout identities showing invertibility of X^(19^j)−X modulo the factor for j=3,4. These exclude divisors of degrees one through four. The degree-seven factor uses j=2,3, and the quadratic and cubic factors use j=1. The distinct monic factors can also be read directly from the file. The separate Python calculation verifies squarefreeness and gcd degrees with X^(q^j)−X for all j from one through eight at each prime.

By [Dedekind's factorization theorem](https://kconrad.math.uconn.edu/blurbs/gradnumthy/galois-Q-factor-mod-p.pdf) these cycle types occur in the Galois group. For a nonmonic polynomial of degree eight with leading coefficient c, one can apply the monic version to c⁷ f(X/c). Each chosen prime is coprime to c. Irreducibility gives transitivity. The 7-cycle gives double transitivity, and conjugating the transposition yields all transpositions. Thus the group is S₈.

[WordGroup](WordGroup.lean) checks the action argument from the stated permutation hypotheses. [WordRadicals](WordRadicals.lean) gives a direct obstruction to solvability. With five distinct letters, the commutator of (a b d) and (a c e) is (a b c). Every three-cycle admits this representation. Hence every level of the derived series contains a nonidentity element.

**The actual threshold.** Non-solvability of the parameter alone would leave a gap. Reduce t and p modulo f. The coefficients of x and x² in the two residues give a 2 by 2 matrix with nonzero determinant. [WordConjugates](WordConjugates.lean) checks this integer test after clearing one common factor, and the checker reproduces its inputs from the original cycle matrices. As D is a nonzero integer, L(κ) cannot be rational for any rational κ.

Evaluate this same rational expression at the eight conjugate parameters. Equality of two results is preserved by the Galois action. If two distinct indices gave the same value then double transitivity would make all values equal, implying rationality. The [separation lemma](WordConjugates.lean) verifies this implication for any equivariant equality relation. Thus there are eight different conjugate values. Their splitting field is the same as that of f, since an automorphism fixing all values fixes every parameter. By the [Galois criterion for solvability by radicals](https://www.math.cuhk.edu.hk/courses/1819/math3040/notes3.pdf), this rules out a radical expression for the optimum. In characteristic zero, even a radical tower for a single root of an irreducible polynomial would give a solvable normal extension containing all its conjugates after adjoining the needed roots of unity.

## 4. Finite use and checks

The [implemented test](binary_cutoff.py) needs only integer arithmetic and the external margin promise. It uses a table of eight upper certificates for the five-start case. The [table checker](check_forcing.py) recomputes the positive common denominator, takes the largest potential difference in the algebraic field and rounds all three fees up to millionths. For 00001 this gives

    squared energy ≤ (675557 s + 410639 r + 1377469) / 10⁶,

where s counts template pieces and r counts text pieces. The other seven rows use the rational potentials above. This is a finite bound for every pair of budgets. The maximum over the eight rows is used only for lists of at least five starts. The finite comparison includes the window-norm and centering errors.

The [new integer profile](forcing_checks.json) has W=2⁴⁰, 331 starts, s=1000, r=1495, θ=1/2 and γ=1/4096. The three-start and four-start joint tests and the individual budget tests do not settle it. The five-start test certifies period two. Two comparisons then determine the 166 singleton hits. The reproduction checks the margin and all 331 decisions by direct compressed dot products. This example establishes a strict improvement in what can be certified on the promised domain.

For a complete run use `sh verify_pearson.sh` with Lean 4.19.0 and Python assertions enabled. The new checks are also available separately.

```sh
python3 -B check_five.py | diff -u five_checks.json -
python3 -B check_forcing.py | diff -u forcing_checks.json -
```

Lean verifies local arithmetic and group lemmas, including the modular identities, noncancellation, separation and iterated commutators. The integer and rational solver and its exhaustive edge audit are Python computations. The reduction to the finite game, interpolation, the uses of finite-field and Galois theory and the passage to Pearson scores are mathematical arguments in the text. There is no claim of an end-to-end proof in Lean or of a general obstacle to numerical computation.
