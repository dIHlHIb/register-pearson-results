# Pricing a sinusoid by an adaptive affine partition

[The small-rate constant](SLOPE.md) · [Integer calculation](phase_price.py) · [Lean partition checker](WaveData.lean) · [Dual formula](BLOCK-DUAL.md)

**Theorem.** The quadratic game in (1) of [the small-rate theorem](SLOPE.md) satisfies

    α > 1.333725 > 4/3.

Consequently the ratio of the optimal storage exponent to the pulse exponent tends to 1/(2α) < 3/8 as ρ↓0. Unlike the [36-row bank](FILTER-BANKS.md), this argument supplies no explicit block length or crossover for a fixed positive ρ. It uses only finite mixtures in the definition of α.

## 1. Turning frequency response into a mixture

All integrals on the circle use normalized measure. For a real nonzero piecewise affine vector y with l pieces write

    Y(ω) = Σⱼ yⱼ exp(ijω),       D(y)=(l+1)‖y‖₂²,       B(ω)=sup_y |Y(ω)|²/D(y).

For any positive even continuous u strictly below B,

    α ≥ (8/π²) / ∫ (1/u).                                                     (1)

Indeed the quadratic energy of one row with t signs x is the Fourier average of the input power weighted by |X(λ)|² |Y(λ)|²/(t D(y)), by cyclic Parseval. If the mixture multiplier is bounded below everywhere by a constant, that constant bounds the game below since av(f²)≥(av|f|)².

Choose a finite open cover with one filter per set beating u throughout that set. For some δ>0 each ω has a whole δ-neighborhood contained in a member of this cover by compactness. Assign the first such filter y to ω, measurably, using closed neighborhoods. Choose ω with density (1/u(ω))/∫(1/u), then choose a uniform phase ψ and use

    xⱼ = sign cos(jω+ψ),            0≤j<t.

This is a finite mixture as there are finitely many filters and sign strings. In L² of ψ, projecting the sum X(λ) onto exp(±iψ) gives

    E_ψ |X(λ)|²/t ≥ (4/π²)(Fₜ(λ−ω)+Fₜ(λ+ω)),
    Fₜ(v) = |Σ_{j<t} exp(ijv)|²/t.

Indeed each first complex coefficient of sign cos equals 2/π. Each Fejér kernel has mean one and integral tending to zero outside any fixed neighborhood of zero by the geometric sum. Near either λ or −λ, the selected filter beats u(λ) at λ by evenness. On a sufficiently small such neighborhood u(λ)/u(ω)≥1−ε uniformly. Apply this to each kernel separately, also when the neighborhoods overlap. Let t grow, then ε decrease to zero. This proves (1).

The same bound holds for positive, bounded, piecewise continuous lower estimates on finitely many closed cells, with positive minimum. Decrease them by a common factor approaching one and make continuous dips near the endpoints, using the smaller estimate at shared endpoints. The reciprocal integral changes by arbitrarily little. Reflect the estimates on [0,π] evenly about zero.

## 2. A criterion on short blocks

Set M=96. In a block write rᵢ=i−(M−1)/2 for 0≤i<M. For phase φ put Uᵢ=cos(φ+rᵢω). Choose any measurable partition of the block into k affine pieces depending on φ, and let Pφ denote orthogonal projection onto this piece space. For uniform φ,

    B(ω) ≥ E‖Pφ U‖² / E k.                                                     (2)

To prove this concatenate many blocks of one sinusoid with uniform initial phase, using the prescribed rule at each block's phase. The phase in each block is marginally uniform. For any smaller price there is a choice of initial phase for which total projected energy exceeds that price times the total piece count **plus one** when the number of blocks is large, by taking expectations. Choose y equal to the projected wave. Its real product with the wave equals its own energy, so |Y(ω)| is at least the energy. This proves (2) even at rational frequencies.

Now use P=16 sample phases φⱼ=jπ/P, 0≤j<P. Let U(ω) stack all the corresponding vectors and let Π be the direct sum of any P chosen projections, with s pieces in total. Assign the same partition to every phase within π/(2P) of each sample, modulo π. Averaging the sinusoid over such an interval multiplies the sample by sinc(π/(2P)), up to a common sign, where sinc(x)=sin(x)/x. Jensen and (2) give

    B(ω) ≥ (1−π²/(12P²)) ‖Π U(ω)‖² / s.                                     (3)

## 3. Controlling the whole frequency cell

Divide [0,π] into K=1024 equal cells with half-width h=π/(2K). In a cell centered at w choose the partitions once. Write A=PM/2, g=‖Π U(w)‖². The checks below ensure g≥A/2. For all ω the sums over phases of sine squared and cosine squared at each site are P/2. Hence

    ‖U‖²=A,       ‖U′‖²≤AM²/12,       ‖U″‖²≤AM⁴/80.

The last two estimates follow by summing the second and fourth powers of rᵢ, or by convexity on each unit interval centered at rᵢ. Put d=⟨Π U(w),U′(w)⟩/g. Taylor expansion of the product with Π U(w), followed by Cauchy–Schwarz, gives for |δ|≤h

    ‖Π U(w+δ)‖² ≥ g (1+x)²,       x=dδ−M²δ²/12,       |d|≤M/√6.

Indeed the absolute quadratic remainder after division by g is at most √(A/(80g)) M²δ²/2. Here |x|<1/10, so 1+x is positive and (1+x)⁻²≤1−2x+4x² by multiplication. Integrate over the cell. Odd terms disappear, and the mean reciprocal of the explicit lower estimate in (3) is at most

    (s/g) · [1 + (5/18)(Mh)² + (Mh)⁴/180] / [1−π²/(12P²)].                    (4)

This integration controls interpolation error. Merely testing the cell centers would not justify (1).

## 4. Exact finite check

Use Q=10⁶ and integer samples of Q cos(φⱼ+rᵢw). All angles are integer multiples of π/(4K). Reduce by symmetry to [0,π/2], replace π by 3141592653/10⁹, use the degree-16 Taylor polynomial and truncate toward zero before restoring the sign. The absolute error per coordinate divided by Q is <2/Q. Indeed π is between 3141592653/10⁹ and 3141592654/10⁹ by Machin's identity π=16 arctan(1/5)−4 arctan(1/239) and alternating series. The cosine remainder is bounded by 1.6¹⁸/18!<10⁻⁹.

For one segment of length m with integer entries aᵢ, let S=Σ aᵢ and T=Σ(2i+1−m)aᵢ in local coordinates starting at zero. Its charge is

    floor(S²/m) + floor(3T²/(m(m²−1))),

omitting the second term for m=1. The constant and centered linear basis are orthogonal, so this rounds the squared norm of the projected integer vector downward. Choose partitions by a prefix dynamic program with a price per segment. It starts at MQ²/2 for the first cell and uses the previous cell's rounded energy per piece rounded down thereafter. In cell k starting at zero, segment lengths are capped at min(M,max(8,floor(4K/(k+1)))). These are search choices only. Every partition is admissible and there is no optimality premise.

Write G for the sum of charges over the P partitions in a cell. The resulting values satisfy

    1000 G ≥ 251 PMQ²          in every cell,
    Σ_cells ceil(10⁸ s Q²/G) = 61,610,593,907.

The first bound and projection contraction give √g ≥ √G/Q − 2√(PM)/Q, hence g≥0.99998 G/Q² and g≥A/2. Substitute in (4), average over cells, and apply (1). Even replacing π by 22/7 in all adverse directions gives α>1.333725.

[WaveCut](WaveCut.lean) proves that the rounded charge bounds the exact projection formula and combines these inequalities into a partition certificate. [WaveData](WaveData.lean) independently proposes cuts, then recomputes every moment directly on the listed intervals and checks coverage. [WaveRun](WaveRun.lean) executes all 16,384 partitions using Lean `#eval`. This aggregate check relies on the compiler and runtime. [WaveBounds](WaveBounds.lean) proves integer inequalities for the series truncations, the reciprocal estimate and the final constant by cleared denominators. [The Python check](phase_price.py) uses rational Taylor polynomials and incrementally updated moments. The analytic inequalities, Fourier argument and limiting construction are written proofs.
