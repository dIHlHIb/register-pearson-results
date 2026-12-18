# A storage lower bound from shared affine endpoints

[Operational definition](RATE-GAME.md) · [First frequency estimate](SPECTRAL.md) · [Interval evaluator](phase_upper.py) · [Complementary construction](OSCILLATION.md)

For 0<ρ<1/4 the universal binary text problem satisfies

    liminf (log₂ r)/N ≥ J(√(2ρ/1.999)),         J(v)=1−H₂((1−v)/2).             (1)

The [small-rate coefficient](SLOPE.md) satisfies α≤1.999. Together with the [lower construction](OSCILLATION.md), this puts the limiting ratio of optimal to pulse storage exponents strictly between **1/4 and 3/8**. The [transition theorem](SWITCH.md) is stronger at high ratios.

## 1. Charging only the two outer endpoints

Let w₁,…,w₅₄ be the nonnegative integers in [PhaseGrid](PhaseGrid.lean) or [phase_upper.py](phase_upper.py), normalized to sum one. Write

    q(ω) = (1−Σⱼ wⱼ cos(jω))²,            C=1.999.

For each piece length m define Aₘ and Bₘ by |Σ uⱼ exp(ijω)|²/‖u‖₂² with u the constant sequence and uⱼ=2j+1−m, respectively. Set B₁=0. We verify that for each ω there is a **single** real V with |V|≤1.55 for which all lengths satisfy

    q Aₘ − V sin(mω) ≤ C,              q Bₘ + V sin(mω) ≤ C.                   (2)

To see the benefit, take a real cosine wave with initial phase ψ on a piece. Put φ=ψ+(m−1)ω/2. Its squared projection on that affine piece is Aₘ cos²φ + Bₘ sin²φ, by the symmetry of the constant vector and antisymmetry of the centered linear vector. Multiplying by q and applying (2) bounds this by

    C + V sin(mω) cos(2φ)
      = C + (V/2) [sin(2(ψ+mω)−ω) − sin(2ψ−ω)].

At the next piece the initial phase is ψ+mω. Thus the correction terms telescope and their sum costs at most |V|. For l pieces we obtain a bound C(l+1). Taking the phase that realizes the magnitude of the Fourier transform Y of a real piecewise affine filter y, then applying Cauchy–Schwarz in the piece space, gives

    q(ω) |Y(ω)|² ≤ C(l+1) ‖y‖₂².

This is precisely the multiplier bound needed in [the independent-sign test](SPECTRAL.md#2-a-direction-with-a-small-support-function). There the admissibility condition is (l+1)‖y‖₂²≤1. Consequently C(R)≤√1.999 J⁻¹(R) in the notation of the game. This proves (1). Combine with [the mixture lower bound on C(R)](SLOPE.md#1-a-mixture-gives-a-coding-scheme), let R decrease to zero and use J(v)∼v²/(2 ln 2) to obtain α≤1.999.

## 2. Finite lengths and an infinite tail

Both evaluators check q≤22(1−cos ω) by the [homogeneous polynomial method](SPECTRAL.md#1-frequency-estimates-with-integer-data). For m≥641 the geometric-sum estimates in that note give

    max(q Aₘ,q Bₘ) ≤ max(44·25/(4m), 44·3·49m/(25(m²−1))) ≤ C−1.55.

Thus any allowed V works for the entire tail. By reflection it suffices to check [0,π], since changing ω to −ω also permits changing V to −V.

On this half circle use 8192 equal intervals of width Δ=π/8192. At each node consider every m=1,…,640. Let d=m+108 and allow for interpolation by reserving

    εₘ = (5d²+2m²) Δ² / 8

in (2). Intersect the intervals of admissible V at each node, on the grid of millionths in [−1.55,1.55]. At m=1 the second inequality is automatic. The certificates give an overlap of **at least 16,756 millionths** between the permitted intervals of every pair of neighboring nodes. Choose any common V, fixed throughout the cell.

Here is why the reserve suffices. Each of q Aₘ and q Bₘ is an even trigonometric polynomial of degree at most d. Its absolute value is at most 4 at all nodes since it is nonnegative and the node inequalities hold with |V|≤1.55. Write S for its supremum. The trigonometric Bernstein inequality bounds its second derivative by d²S. The error of linear interpolation of a twice differentiable function on an interval of width Δ is at most Δ²/8 times the supremum of the absolute second derivative, by the two-point remainder formula. Thus S≤4+d²SΔ²/8, giving S≤5 since d≤748. Including the correction term with constant V adds at most 2m² to the second derivative bound. This proves (2) on each entire cell.

For completeness, the needed Bernstein inequality follows by sampling at jπ/d for 0≤j<2d. For a trigonometric polynomial of degree at most d, its second derivative at zero is the sum of the samples weighted by D″(jπ/d)/(2d), where

    D(t) = 1+2Σ_{k=1}^{d−1} cos(kt)+cos(dt) = sin(dt) cot(t/2).

Indeed sum on each Fourier mode by discrete orthogonality. At the two extreme modes the samples agree and the second derivatives at zero also agree. The weight at zero is negative, and for j>0 the weights are (−1)^(j+1)/(2 sin²(jπ/(2d))). Testing cos(dt) therefore gives the sum of absolute weights exactly d². Translate the polynomial to bound the derivative everywhere.

## 3. Checking the node calculations

Use Q=10⁶. A cosine or sine at an integer multiple of Δ is evaluated to error below 2/Q by the [same range reduction and Taylor bounds](OSCILLATION.md#4-exact-finite-check). For q, round the unsquared nonnegative factor up before squaring. For each normalized response use its real cosine expansion by lag, including the exact constant term. The coefficient at lag j>0 is twice the autocorrelation divided by the energy. At lag 0≤j<m the constant-vector autocorrelation is m−j. Three times the linear-vector autocorrelation is

    m(m²−1) + (1−3m²)j + 2j³.

These formulas allow three running sums of sampled cosines weighted by 1, j and j³. The sum of absolute normalized cosine coefficients is at most ‖u‖₁²/‖u‖₂²≤m. Add 2m/Q to the sampled value and round up. For the correction term reserve 4/Q since |V|<2. Round εₘ upward to millionths using π<22/7. All remaining interval intersections use integer inequalities.

[PhaseLeg](PhaseLeg.lean) proves the local combination, telescoping and autocorrelation calculation. [PhaseGrid](PhaseGrid.lean) gives the integer tables, tail comparisons and evaluator. [PhaseRun](PhaseRun.lean) executes the polynomial and grid checks by `#eval`, relying on the compiler and runtime. [The Python implementation](phase_upper.py) independently runs the integer checks. Fourier analysis, derivative bounds, probability and limits are written proofs.
