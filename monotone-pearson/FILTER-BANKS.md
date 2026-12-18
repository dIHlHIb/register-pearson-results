# Better storage exponents from signed filters

[Game and operational theorem](RATE-GAME.md) · [Rate estimates](bank_rate.py) · [A matching variational limit](SLOPE.md)

Write J(v)=1−H₂((1−v)/2), κ=2 ln(2) R. A sign dictionary alone gives exponent J(2√ρ) bits per decision. Here we give a different family of texts with

    limsup_{ρ↓0} achieved exponent / J(2√ρ) < 0.46625.

A different [frequency construction](OSCILLATION.md) improves this limiting ratio to <3/8 without giving a specific gain at a fixed positive ratio. The finite tables here give explicit gains at several fixed ratios.

This concerns the coefficient of N in log₂ W, not the running time of a search procedure. The comparison is to the sign-dictionary upper construction, not to an optimal lower bound. Every entry below concerns a fixed ρ followed by large N.

## 1. A certificate

A row r specifies a sign string x of length t, a nonzero vector y of length h affine on l pieces, and weight λ>0. Use

    D = (l+1)‖y‖₂²,        v = x * reverse(y),        M = ‖v‖₁,
    (Lᵣ f)ᵢ = Σⱼ vⱼ fᵢ₊ⱼ.

Here * is ordinary linear convolution. Require the weighted sum of the aperiodic autocorrelations of v to be one at zero and zero elsewhere. For a periodic block of length B this implies

    Σᵣ λᵣ ⟨Lᵣ f,Lᵣ b⟩ = ⟨f,b⟩.                                                 (1)

Indeed expand in cyclic shifts and collect each lag, allowing even multiple wraps. Write

    P₀ = Σ λ t D,                  Z = Σ λ t M².

The following values are rounded up, except for the exact first row. In the last row P₀=leading36/mass36<0.9325 strictly, as verified by [longConstants](MotifBound.lean).

| Rows | P₀ | Z | Data |
|---:|---:|---:|---|
| 3 | 1.5 | 4.5 | below |
| 10 | 1.062 | 44 | [integer certificate](Motif10.lean) |
| 36 | 0.9325 | 702 | [integer certificate](Motif36.lean) |

For three rows use x=(1), y=(1,0,−1), weight 1/8 and x=y=(1,s), weight 1/16 each for s=1,−1. Each y is one affine piece. The autocorrelations cancel at lags one and two. This identity is also checked separately by [FrameIdentity](FrameIdentity.lean) and [FrameSix](FrameSix.lean). For the larger tables each row gives an integer weight, signs and the list of pieces. Divide weights by the positive common mass. [MotifData](MotifData.lean) tests the lines, signs, positive costs, autocorrelation and both sums. The stored nonzero lags use a factor of two. The two certificate theorems reduce by the Lean kernel. No trust in a numerical optimizer is needed.

To find similar examples one can enumerate short signed strings and templates, tabulate autocorrelation columns, minimize Σ λ t D under (1) and nonnegativity, then solve the selected square system again over the rationals. The certificates give feasible values, with no claim of optimality of the tables.

## 2. Realizing each phase with a binary output

In the game take H at least the maximum h and B a multiple of all t. All indices in this section are cyclic modulo B. For one row and a residue p modulo t, put free signs X at indices i+h+t−2 for i≡p, with zeros elsewhere. Define

    zⱼ = Σ_{a=0}^{t−1} x_{t−1−a} X_{j+a}.

Every sum has exactly one nonzero term. Use one period of z followed by its first H signs as the output string. For the actual filter y/√D the score against f is

    Σ_{i≡p} (Lᵣ f)ᵢ X_{i+h+t−2} / √D.

This follows by changing summation indices. [MotifPattern.realizeMotif](MotifPattern.lean) verifies both the alphabet and the adjoint identity. The extra signs make the cyclic calculation exact on all B positions of the game. The later conversion to a long nonperiodic dictionary is covered by the phase argument of [the game proof](RATE-GAME.md#4-computing-a-bounded-dictionary-width-by-types).

## 3. Paying for information

For each input f with ‖f‖₁=1 let b=sgn(f), using +1 at zero. Define, separately for each row and phase,

    G = E_Q Σ_{i≡p} (Lᵣ f)ᵢ (Lᵣ b)ᵢ,        E = E_P Σ_{i≡p} (Lᵣ b)ᵢ²/B.

In both expectations b is a function of that very input f. Only the averaging laws differ. Equation (1) gives Σᵣ λᵣ Σₚ G = Σᵣ λᵣ Σₚ E = 1. Also |(Lᵣ b)ᵢ|≤M. See [MotifFrame.banks](MotifFrame.lean).

Choose β²=M²+E/κ. Conditional on f choose independent free signs with means (Lᵣ b)ᵢ/β, flipping all means if G<0. The expected payoff is |G|/(√D β). Relative to independent uniform free signs, the expected divergence in bits bounds the output mutual information by data processing and the chain rule. For |v|<1,

    2 ln(2) J(v) = Σ_{j≥1} v^(2j)/(j(2j−1)) ≤ v²/(1−v²).

Thus the divergence is ≤BE/(2 ln(2)(β²−M²))=BR for E>0. For E=0 the signs are unbiased almost surely under P and the information is zero, including when Q charges a direction absent from P.

If every payoff is at most a, then

    1 ≤ Σ λ Σₚ |G| ≤ a Σ λ Σₚ √D β ≤ a √(P₀(1/κ+Z)).

The integer form is [MotifBound.selectPhase](MotifBound.lean), with the two weighted totals as explicit hypotheses. The real inequality follows from the displayed Cauchy–Schwarz argument. Taking B to infinity through admissible multiples gives

    C(R)² ≥ κ / (P₀(1+κZ)).
    Sufficient exponent at ρ = P₀ρ / (ln(2)(1−2P₀Zρ)),   2P₀Zρ < 1.          (2)

Any rate strictly above the displayed sufficient exponent has slack, so the bound on the limiting exponent follows by a diagonal argument. Since J(2√ρ)≥2ρ/ln(2), the 36-row certificate strictly improves the exponent whenever 0<ρ<(2−P₀)/(4P₀Z), in particular for 0<ρ≤0.0004. The three-row formula already improves it for 0<ρ<1/54.

## 4. Tighter estimates away from zero

One can use the stronger inequality

    2 ln(2) J(v) ≤ v²/(1−3v²/10),              |v|≤1.

After removing the leading v², the series is at most 1+s/6+7s²/30 for s=v², since 2 ln(2)<1.4. Multiplying by 1−3s/10 gives at most one on [0,1] (the remaining quadratic after factoring s is increasing there and equals −1/50 at one). Now β=max(M,√(E/κ+3M²/10)) is sufficient. For any τ>0,

    2τ√D β ≤ E/κ + max(2τ√D M, τ²D+3M²/10).

The same weighted sum of |G| now gives a sufficient exponent

    1 / (2 ln(2) F(τ)),
    F(τ) = 2τ/√(2ρ) − Σ λ t max(2τ√D M, τ²D+3M²/10),                        (3)

whenever F(τ)>0. Every choice of τ gives a valid inequality. [The calculator](bank_rate.py) searches this concave function using decimal arithmetic. It also reports the elementary exponent and the best available lower bound. Rounded calculator values are illustrative. [check_bank.py](check_bank.py) also proves the following strict upper bounds on (3) divided by J(2√ρ). It rounds square roots upward to multiples of 10⁻¹² to lower-bound F, and lower-bounds ln(2) J(2√ρ) by the first eight terms of Σ (4ρ)ⁱ/(2i(2i−1)). All five comparisons use rational arithmetic.

| ρ | Rows | τ | Fraction of pulse exponent |
|---:|---:|---:|---:|
| 0.0001 | 36 | 75.958 | <0.487 |
| 0.001 | 10 | 21.06836 | <0.546 |
| 0.01 | 3 | 4.71405 | <0.777 |
| 0.02 | 3 | 3.67332 | <0.815 |
| 0.03 | 3 | 3.67332 | <0.972 |

These are asymptotic storage exponents at fixed targets. The 36-row construction uses a common multiple of 66,088,582,560 for the block length. No finite-size savings are asserted. Equations (2) and (3), the divergence estimates, and the passage to a limiting exponent are written arguments.
