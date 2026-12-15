# Repetition, exact at every length and budget

[General convergence](REPEATS.md) · [Exact finite stabilization for period four](STABILIZATION.md) · [Decision-word theorem](WORDS.md) · [Integer checker](check_periodic.py) · [Potential certificates](periodic_checks.json) · [Lookup](periodic_curve.py)

## 1. Statement

Take the binary decision word b=(010)ᵐ with m≥2 and put d=m−1. Let x>0 be the text-to-template ratio of arithmetic piece budgets. Denote the limiting boundary of the [fixed-word problem](WORDS.md) by ρₘ(x). Thus for each fixed m we first let the template budget k and inverse margin G tend independently to infinity, with fixed threshold θ in (−1,1) and at most ⌊xk⌋ text pieces. The quantity being maximized is 2M/((1−θ²)kG²), where M is the least centered squared norm of a window with binary alphabet normalized to 0,1. Write Vₘ=2ρₘ to work in projected energy units.

**Theorem.** Define

    z₀ = 1/(√(9d²+4)+3d),          z₁ = 1/(3d),
    p(z) = z²+3dz/2−1/4,           X(z) = 3/2−z/(3d/2+2z),
    x₁ = X(z₁),                    x₀ = X(z₀).

Then 1<x₁<x₀<3/2. The exact answer is

| Ratio | Vₘ(x) |
|---|---|
| 0<x≤1 | x |
| 1≤x≤x₁ | 1+p(z₁)(x−1) |
| x₁≤x≤x₀ | 9/8+z²/2+p(z)(x−3/2), where z=3d(3/2−x)/(4(x−1)) |
| x≥x₀ | 9/8+z₀²/2 |

The third piece has positive length for every finite m. The last value is quadratic irrational since 9d²+4 lies strictly between (3d)² and (3d+1)². The first three formulas are rational at rational x. In particular, this gives an infinite family of nontrivial words of unbounded length with exact answers of degree at most two.

**Limit and strictness.** Let W(x)=min(x/2,3/8+x/8,9/16). For x≤1 equality ρₘ=W holds for every m≥2. For x>1 one has ρₘ>W at every finite m. At fixed x,

    lim d²(ρₘ(x)−W(x)) = 0             for x≤1,
                          (x−1)/18     for 1<x<3/2,
                          1/144        for x≥3/2.

The limit is not uniform in the transition near 3/2. These claims follow from the table, p(z₀)=0, p(z₁)=1/4+z₁² and dz₀→1/6. In the third piece the excess in doubled units is z²/2+(p(z)−1/4)(x−3/2). Alternatively strictness below 3/2 follows by interpolation between x=1 and x=3/2. The limit and leading coefficients also hold for the other phases of a repeated nonconstant three-bit word, by complement and containment between m−1 and m+1 copies of 010. The exact four-piece formula is for the indicated phase and its complement.

## 2. Three lower witnesses

All energies below are per template piece. On any closed periodic text use two-site arithmetic text pieces, repeating the period twice if necessary. The charge is half the number of consumed sites per template piece. Project on constants and linear slopes separately on each template piece. For a contrast let hₜ be the positive weight at site 3t+1, and lₜ,rₜ the absolute values of the negative weights at 3t,3t+2, for 0≤t≤d. Both Σhₜ and Σ(lₜ+rₜ) are one. These marginals describe the whole simplex of hit-minus-miss contrasts, since any two probability vectors can be coupled. Put

    J = Σ (d/2−t)(lₜ−rₜ),        w=−J/d.

**Charge one.** Repeat 100 with two-site template pieces. The contrast has no projection loss. On one period its entries up to order are 1,−Σlₜ,−Σrₜ. The squared norm per template piece is at least (2/3)(1+1/2)=1.

**Charge 3/2.** Take the 2d consecutive template triples 10cⱼ, where the cyclic word c is d zeros followed by d ones. In triple j the last contrast value minus the first is

    3/2 + Bⱼ,      Bⱼ=Σ(lₜ−rₜ)(1/2−cⱼ₊ₜ).

Here and below shifted subscripts wrap on their own cycles. The two halves of B are negatives. In the first d consecutive positions the sum of cⱼ₊ₜ over j is t, so the mean B is J/d there. The projection retains the endpoint difference, contributing its square divided by two. Averaging and applying the squared-mean inequality separately on both halves gives

    E₁(w) = 9/8+w²/2

as a lower bound.

**Charge 3/2−1/(d+2).** Use a first half H=(100)ᵈ1011 followed by its bitwise complement. Each half uses d triples and two pairs. Two orthogonal template vectors supported on these pieces have first halves

    U = (1/2,0,−1/2)ᵈ followed by four zeros,
    R = 3d zeros followed by (−1,1/2,1/2,−1).

Negate each vector on the second half. Their squared norms are d and 5. Their dot products against the text at shifts 3t,3t+1,3t+2 are

| Vector | 3t | 3t+1 | 3t+2 |
|---|---:|---:|---:|
| U | d−t | −d | t |
| R | −2 | 3 | −2 |

For clarity, let y be the text. The dot for U at shift s is Σ(y₍₃ⱼ₊ₛ₎−y₍₃ⱼ₊ₛ₊₂₎) over 0≤j<d by complementation. At s=0,1,2 this gives d,−d,0. Increasing s by three replaces the first difference term by the one at index 3d+s. The resulting increments are −1,0,1, respectively. For R the four bits at 3d+3t start with 1011, with subsequent continuation 011 when needed for offsets one and two. At t=d the continuation instead begins with the complemented four-bit ending, whose first two bits are also 01. Multiplying by the signed coefficients and using complementation gives the second row.

Thus the two dots against the contrast are −3d/2−J and 5. Project onto the span of U,R to obtain the lower bound

    E₂(w) = (d(3/2−w)²+5)/(2d+4).

**Mixing.** At z∈[z₀,z₁] put mass u=z(d+2)/(3d/2+2z) on the third construction and 1−u on the second. These are probabilities. The charge is X(z). The convex combination of E₁ and E₂ has derivative zero at w=z and hence is minimized there. Since

    E₂(z)−E₁(z) = −p(z)/(d+2),

its value is E₁(z)+p(z)(X(z)−3/2). This proves the third piece from below. Keep the last mixture at larger budgets. At z₁ the same line extrapolates to 1 at x=1. Interpolate mixtures with the charge-one construction, or scale down that construction below one. All witnesses are closed walks in the decision-word graph, with no template length above three.

## 3. A single two-stream inequality

We prove matching upper bounds by a fixed-size graph independent of d. For a filter f=(f₀,…,fₖ) and a binary stream X, the output at site i is Σ fⱼXᵢ₊ⱼ. On a template piece of length n≥1 denote by A(X), C(X) the orthogonal affine projections of outputs of

    A=(−3,6,−3,−3,6,−3),       C=(1,0,−1,−1,0,1).

Write Dᵢ(X) for the projected output of (1,0,−1) applied after shifting X forward by i sites. Let c(X) count nonconstant triples starting at the n consumed sites. On an entire cyclic text this count is at most twice the number of text pieces. Each arithmetic binary piece of length at least three is constant, so only its last two positions can contribute. The same bound holds for shorter pieces.

**Lemma.** Choose 0≤λ≤1/9, 0≤p≤1/4+λ and 0≤μ≤1/9. Let t=1+4p−4λ and set g=72 for n=2 and g=0 otherwise. There is a potential π on pairs of five-bit states such that for every n and every two binary streams X,Y,

    ⟨A(X),A(Y)⟩ + t(⟨A(X),C(Y)⟩+⟨C(X),A(Y)⟩)
      + p(216−36(c(X)+c(Y))) − λg
      + μ(g−72+36‖D₀(X)−D₃(Y)‖²)
    ≤ 162 + π(end)−π(start).

Start and end are the two streams' five-bit fields before and after consuming n positions. The streams need not be distinct or independent.

**Use of the lemma.** Put λ=z², p=p(z), so t=6dz≤2. For an arbitrary cyclic input X let Xᵢ be its shift by 3i, 0≤i<d. Choose the contrast

    (1/(12d)) Σᵢ (A+tC) on Xᵢ.

The coefficients of each length-six filter sum to zero. Its two positive entries at hit offsets sum to 12 and all other entries are nonpositive. Thus this is legal even at the two outer ends of the word. Apply the lemma to **all d² ordered pairs** Xᵢ,Xⱼ and average. Take μ=0 except on the ordered pair (0,d−1), where μ=d²λ≤1/9. This rule includes d=1.

Since Σ C(Xᵢ)=D₀(X)−D₃(X_{d−1}), the sole squared-difference term supplies precisely the missing square of the mean C contribution, because 36λ=t²/d². The g terms cancel and the constant contribution is −72λ. Sum over template pieces. Each potential telescopes and each shifted stream has the same total count of nonconstant triples. Dividing by 144, on any cycle with mean text charge r we obtain the energy bound

    9/8 + z²/2 + p(z)(r−3/2).

The intercept is positive throughout the interval (at least 9/8−(3/2)(1/4+1/9)>0). This extends to subprobability mixtures of cycles with charge at most x. Minimizing in z yields the three stated upper pieces for x≥1, since the derivative is z+(2z+3d/2)(x−3/2). For x≤1 restrict to the block 1001 at offsets 1 through 4. The unprojected squared contrast for (1,−1,−1,1)/2 costs at most one per text piece on each closed walk, by the length-one potential check below. Projection can only decrease the sum. This completes the upper argument.

## 4. Finite verification of the lemma

The expression is affine in λ,p,μ, so the eight choices λ∈{0,1/9}, p∈{0,1/4+λ}, μ∈{0,1/9} suffice. Interpolate the corresponding potentials with the same convex coefficients. This includes the case where the two streams are correlated through a shift. Each potential has 1,024 entries.

For outputs with sum S and centered moment T=Σ(2j+1−n)yⱼ the projected inner product with another output is

    SS′/n + 3TT′/(n max(1,n²−1)).

At length one the second term vanishes. The [checker](check_periodic.py) first finds candidate potentials on lengths one through three. It then checks **all 1,396,736 ordered pairs** of length n+5 bit fields over n=1,…,5 against every vertex, using integer arithmetic with a common scale of 4,320. The construction of the candidates is immaterial once these inequalities pass.

For n≥6 let L(i) be the largest potential on any pair containing state i, and R(i) the smallest. It suffices on a single stream with start i and end j to check, for both offsets a=0,3,

    ‖A+tC‖²+t²‖C‖² + p(216−72c) + μ(144‖Dₐ‖²−72)
    ≤ 162+R(j)−L(i).

Indeed the bilinear part of the lemma is ⟨A+tC,A′+tC′⟩−t²⟨C,C′⟩. Average the two single-stream bounds using twice each inner product bounded above by the sum of squared norms, reversing the sign on one C vector for the subtracted term. Use ‖u−v‖²≤2‖u‖²+2‖v‖² on the last term. The averages of L at the starts dominate the starting potential and the averages of R at the ends are bounded by the ending potential.

Check lengths six and seven directly. For n≥8 fix the first five bits and the five bits beginning at position n. Count only the first three nonconstant-triple indicators, a valid relaxation since p≥0. The remaining bits in positions 5,…,n−1 enter each filter sum with zero coefficient. In the centered moment they all have the same coefficient, since all offsets see each such bit and every filter sums to zero. The squared norms are convex in the number of remaining ones, hence it suffices to set them all to zero or all to one. In either family S is constant and T is affine in n. For example, subtracting the common interior bit from the entire string leaves only two fixed boundary patterns, because each filter kills constants. For n≥8 the two boundary contributions can be added by linearity even when their output supports overlap.

After multiplying the slack by n(n²−1) we have a cubic in n. Check it at n=8,9,10,11 and take forward differences. Nonnegative value and first three differences at 8 certify every subsequent length by induction. All 4,096 choices of boundaries, common bit and offset pass at all eight vertices without any further step.

## 5. Verification scope

[PeriodicMix](PeriodicMix.lean) checks the probability constraints, the lower price relation and the exact square left by mixing the two witnesses. [PeriodicPair](PeriodicPair.lean) checks the double sum over arbitrary positive d, including its exceptional boundary pair, telescoping, and the conversion to the missing square in each coordinate after clearing denominators. The graph enumerations, interval tests and witness regression tests are in [the integer checker](check_periodic.py). The graph reduction, construction of the walks for arbitrary d and passage to real mixtures and limits also rely on the written argument. The test on d≤64 is a regression test, not the reason the lower construction works at every d.
