# Two finite searches determine the small-rate constant

[Quadratic game](SLOPE.md) · [Simultaneous limit](MODERATE.md) · [Cyclic identity](BlockDual.lean) · [Seam error](BlockSeam.lean)

Let α be the small-rate constant of the common-text Pearson problem. Its formula in [the quadratic game](SLOPE.md) contains an unbounded supremum and an unbounded infimum. Here we show that **α is a computable real**. In particular the leading coefficient in the simultaneous limit can be bracketed to any prescribed accuracy. The finite tests can be exponentially large and the proof supplies no a priori stopping index for the joint search.

## 1. An exact dual formula

For a symmetric finite law on vectors F of length b, each summing to zero, write

    m = E‖F‖₁ > 0,
    V(F) = sup_{y,z} E⟨F,T(y,z)⟩² / D(y).

The filter y is any nonzero real vector on any partition into l nonempty affine pieces, D(y)=(l+1)‖y‖₂², and z is a string of signs as long as needed to form all the products T(y,z)ᵢ=Σⱼ yⱼ zᵢ₊ⱼ. Then

    α = inf_F b V(F)/m².                                                       (1)

The infimum can be restricted to rational vectors with rational probabilities. No asymptotic rate or channel occurs on either side.

**First inequality.** Take any finite mixture of rows from the quadratic game. Concatenate independent copies of F on a cycle of length N divisible by b, long enough to contain a single block and the support of any row with room to spare. Write f for the result and F⁰ for one block padded by zero to length N. For a row with t signs x, filter y and v=x * reverse(y), let L be the corresponding forward filter. Independence and symmetry kill cross terms, and shifting a whole block preserves energy, so

    E av (L f)² = E‖L F⁰‖₂² / b.

Choose N also divisible by all the t. Generate a cyclic sign vector z by repeating x, multiplying each whole copy by a fresh independent fair sign, and rotating by a uniform residue modulo t. For fixed F,

    E_z ⟨F,T(y,z)⟩² = ‖L F⁰‖₂² / t.                                         (2)

Indeed for a copy starting at s the coefficient of its random sign is Σ_{p,j} xₚ yⱼ F⁰_{s+p−j}, with cyclic indices. This is L F⁰ at s+1−length(y). At each phase the expected square is the sum of the squared coefficients, and the t phases use every start once. Thus the expected row price is at most V(F)/b. If the infimum for the mixture on mean-absolute-one inputs is d, homogeneity bounds its price on f below by d (av|f|)², including the zero case. Jensen gives d(m/b)²≤V(F)/b. Taking the supremum proves α≤bV(F)/m².

[BlockDual.phaseEnergy](BlockDual.lean) certifies (2) in integer sums under the impulse and orthogonality conditions. Take all phases and all choices of block signs as rows of the impulse matrix. In each row there is one nonzero entry in each t-site window. The columns have equal squared norm 2^(N/t) and are mutually orthogonal since distinct active blocks have independent signs. The proof uses [realizeMotif](MotifPattern.lean) to obtain genuine sign texts.

**Reverse inequality.** [The hard-block lemma](SLOPE.md#2-a-finite-distribution-of-hard-input-blocks) provides m≥(1−ε)b and V(F)≤(α+ε)b for arbitrarily small ε. For fixed b the zero-sum vectors can be approximated within the zero-sum hyperplane, and the probabilities in symmetric pairs. This approximation is uniform over the entire test family. Indeed for any zero-sum u on b sites let P(u) be the sum of the absolute partial sums. Summation by parts gives

    |⟨u,T(y,z)⟩| ≤ P(u) TV(y) ≤ 8 P(u) √D(y).                                (3)

Zero sum is necessary for finiteness. If an atom has nonzero sum, use constant signs and a constant unit filter of increasing length. Apply (3) to the perturbations as well as the original vectors, then bound the change of the squares by the product of sum and difference. This proves (1) with the rational restriction.

## 2. Effective upper bounds

Fix such a rational law and integers T,L≥1. Let V₀ be the maximum for at most T pieces and length at most TL. This finite quantity admits arbitrary precision upper bounds. Enumerate lengths, partitions and signs z, then use the constant and centered linear basis on each piece, omitting the zero linear vector. For a proposed rational upper bound test positive semidefiniteness of the difference of the two rational quadratic forms by all principal minors. The bound (3) initializes bisection.

Let P be the maximum P(u) over the support. Then

    V₀ ≤ V(F) ≤ V₀(1+1/T) + 64P²/L.                                     (4)

Group short pieces of length <L into consecutive chunks of at most T pieces between the longer ones. The sum of j+1 over short chunks of j pieces is at most l+1+l/T by [the chunk count](ScaleChunks.lean). Use the triangle inequality in L² of the random vector. A chunk of j pieces costs at most √(V₀(j+1)) times its Euclidean norm. A long piece costs at most 8P/√L times its Euclidean norm by (3) and the single-piece variation estimate. Apply Cauchy–Schwarz once over all chunks and long pieces and divide the square by D. This gives (4). The upper approximations converge as T,L tend to infinity since V₀≤V(F)<∞.

## 3. Effective lower bounds

Take a finite rational mixture π with rational rows including a positive weight on the one-site sign and one-site filter. Write cᵣ=πᵣ/(tᵣDᵣ), K=Σ cᵣ Lᵣ*Lᵣ on any cycle. Then K≥aI for a equal to half the one-site weight. Let d be the infimum of av(f K f) over all periods at av|f|=1, and dₚ the infimum at period p. Here av(f K f) denotes avᵢ fᵢ(K f)ᵢ. Define

    A = Σᵣ cᵣ (length(vᵣ)−1) ‖vᵣ‖₁².

For p at least the maximum row support length,

    dₚ/(1+A/(ap)) ≤ d ≤ dₚ,       1/dₚ = max_{b∈{−1,1}ᵖ} av(b K⁻¹ b).           (5)

The finite equality follows by writing av|f|=max_b av(b f), squaring and taking the supremum of the ratio to av(f K f). For each fixed b the maximizing direction is K⁻¹b. Thus dₚ is rational and can be computed exactly.

Choose an arbitrary periodic f with av|f|=1 and take a random p-site segment with uniform origin. Close it into a cycle of its own. Its expected mean absolute value is one, so its expected price is at least dₚ by homogeneity and Jensen. Each row has at most length(v)−1 sites across the new seam. The other sites have the original expected square. A seam site's square has expectation at most ‖v‖₁² av(f²) by the triangle inequality in L², since every selected coordinate still has the uniform marginal. Thus the expected price is at most

    av(f K f) + (A/p) av(f²) ≤ (1+A/(ap)) av(f K f).

This proves (5). [BlockSeam.seamEnergy](BlockSeam.lean) proves the per-row estimate summed over every origin, including segments longer than the source period. [BlockMass](BlockMass.lean) proves the mass inequality and absorption of the error. These finite lemmas use integers and extend by scaling and continuity.

Finally, introducing an arbitrarily small positive one-site weight costs at most that relative fraction of the original infimum. Approximate the remaining weights and affine coordinates by rationals, retaining the partitions. For a fixed finite list, the resulting quadratic forms differ by at most o(1) av(f²) **uniformly** in the period, by the finite coefficient sums of the autocorrelations. The positive lower bound a absorbs this loss. Hence the supremum of d over these rational mixtures is α.

Dovetail the two enumerations, increasing the precisions and size parameters for each candidate. Keep the smallest upper and largest lower bound seen. Equations (1), (4) and (5) guarantee termination for every positive rational tolerance. The duality, analytic estimates and termination argument are written proofs. The finite Lean lemmas do not implement the enumerations.
