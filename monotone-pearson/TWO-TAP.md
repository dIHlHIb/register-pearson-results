# The two-coefficient transition has an explicit equation

[General transition](SWITCH.md) · [Reverse channel theorem](ReverseChannel.lean) · [Finite series comparisons](ReverseSeries.lean)

In the normalized units of [the uniform-source test](SWITCH.md#2-testing-pulse-optimality-on-independent-signs), restrict the filter length to at most two. Every such vector is already one affine piece, so the largest allowed norm is one. Let τ₂ be the unique positive solution in (0,1) of

    (1−t²) atanh(t) = t³.

Then 0.750<τ₂<0.752. At rate J(t), the optimal two-site score equals t for t≥τ₂, and is strictly greater than t for 0<t<τ₂. This holds for both the uniform-source test and the worst-direction dictionary problem with H=2. It is a statement about bounded dictionaries. The unrestricted Pearson problem has a [different transition](SWITCH.md).

## 1. Necessary rate for a correlation pair

For independent fair signs B₁,…,Bₙ and an arbitrary joint output string X, take the average joint law of (Bᵢ,Bᵢ₋₁,Xᵢ) at i=2,…,n. Write q,u for the magnitudes of the two correlations of Xᵢ with the inputs in this averaged law, ordering them so q≥u by choosing the traversal direction. Independent sign flips in the **local** law allow both correlations to be positive. Since the input pair is independent and uniform, q+u≤E|Bᵢ+Bᵢ₋₁|=1. One common unit filter, fixed independently of the input as required in the game, scores at most √(q²+u²)+O(1/n).

The entropy chain rule in the chosen direction gives, per interior position, at least the information of the more correlated input bit with the output sign given the other bit. Indeed condition on the whole output and the previously exposed input bits, then drop everything except these two variables. Averaging over positions can only increase the remaining conditional entropy. The resulting conditional information is convex in the channel for a fixed input law. Average with the law obtained by negating all three signs. This preserves both correlations and yields the conditional mean of X given the ordered bits b,s exactly qb+us (only the two odd basis functions survive). Thus the total required information is at least (n−1)g(q,u) bits, where

    g(q,u) = [J(q+u)+J(q−u)]/2 − J(u).                                        (1)

## 2. A channel meeting the bound near a pulse

For q>0, 0≤u≤q/4 and q+u≤1, the bound is tight asymptotically. We construct the joint law in reverse order, first specifying an autonomous output process. Conditional on that string the input signs form an inhomogeneous Markov chain.

1. Take X₁ fair and choose B₁ of conditional mean qX₁. Set m₂=(u/q) X₁.
2. For i≥2 choose Xᵢ of mean mᵢ given the preceding outputs. Put k=u(1−u²)/q and set

       mᵢ₊₁ = k Xᵢ/(1+mᵢ Xᵢ).

   This remains in [−1/2,1/2] by induction since k≤1/4.
3. Given X and Bᵢ₋₁=s, choose Bᵢ with mean qXᵢ/(1+usXᵢ). This is admissible by q+u≤1.

We claim E[mᵢ | B₁,…,Bᵢ₋₁]=uBᵢ₋₁. This holds initially by Bayes' rule. Assuming it holds, Xᵢ has conditional mean us given the input past. Averaging step 3 gives a fair bit independent of that past, and

    Pr(Xᵢ=x,Bᵢ=b | input past) = (1+usx+bqx)/4.

For the induction, condition first on the **joint** past. The expected product of mᵢ₊₁ and the indicator Bᵢ=b is

    Σ_{x=±1} (1+mᵢx)/2 · kx/(1+mᵢx) · (1+bqx/(1+usx))/2 = ub/2.

The likelihood factor cancels exactly. Taking conditional expectations given the input past and then revealing Bᵢ proves the claim. Thus the input is the desired independent source and this joint law supplies a channel given that source. The two correlations at every interior position are q,u. Conditional entropy of the input given X factors according to step 3, so the exact total information is J(q)+(n−1)g(q,u). The unit filter proportional to (q,u) achieves limiting score √(q²+u²).

[ReversePair](ReversePair.lean) through [ReverseChannel](ReverseChannel.lean) verify the finite cancellation and induction in integer arithmetic. In that representation set q=Q/D and u=U/D, scale so that A=DU/Q and L=U(D²−U²)/Q are integers, and store each past with weight w and moment v=Dmᵢw. For a=Us and k′=Qb the children at x=±1 have

    w′=(Dw+xv)(D−xa)(D+x(a+k′)),     v′=Lxw(D−xa)(D+x(a+k′)).

The joint branch probability is w′/(4D(D²−U²)w) on positive weights. [advanceLaw](ReverseLaw.lean) proves the propagated regularity, total and signed output weight. [historyLaw](ReverseChannel.lean) proves positive equal mass for every finite input history, listed with newest bit first. Rational parameters suffice by continuity, or the displayed cancellation works directly over the reals.

## 3. Why the root is sharp

For fixed t, set q=√(t²−u²) and let u approach zero. Expanding (1) gives

    ln(2) [g(q,u)−J(t)] = (u²/2)[t²/(1−t²)−atanh(t)/t] + O_t(u⁴).

The bracket has one zero: its series is −1 plus a power series in t² with strictly positive coefficients and unbounded sum at one. [rootSigns](ReverseSeries.lean) checks the signs at 3/4 and 94/125 by 20 terms of atanh and a tail bound t⁴¹/(41(1−t²)). Below the root, choose u small and positive and then increase q a little. This gives strict information slack and a strict score increase in §2.

To exclude a larger nonlocal improvement above the root put v=q²+u²≥τ₂²>0.56 and s=u². From q+u≤1 and q≥u,

    u≤(1−√(2v−1))/2,           0≤s≤0.11.

The case v=1 is immediate. Let G(v)=ln(2) J(√v)=Σ_{j≥1} vʲ/(2j(2j−1)) and hⱼ=G^(j)(v)/j!. In the average of G(v±2qu), all odd powers cancel. Positivity of the series, or its polynomial truncations followed by a limit, gives the following lower bound on the excess of this average above G(v).

    4(v−s)s h₂ + 16(v−s)² s² h₄ + 64(v−s)³ s³ h₆.

The root criterion gives 4v h₂≥1/2 by differentiation. Also h₄≥0.22 and h₆≥0.47 by taking terms through indices 15 and 21 respectively at v=14/25. Therefore the excess is at least

    (s/2)(1−s/0.56) + s²[16(0.56−s)²·0.22 + 64(0.56−s)³·0.47]
    ≥ (s/2)(1−s/0.56) + s² ≥ G(s).

For the middle bound the bracket is ≥1 on [0,0.11]. [evenTerms and quarticGap](ReverseSeries.lean) check the series truncations and the cleared polynomial after setting x=100s. The last inequality uses G(s)≤s/2+s²/(12(1−s)) and 1/(2·0.56)+1/(12·0.89)<1. This proves g(q,u)≥J(√v). Hence no channel at rate J(t) can beat t above or at the root. Apply [the pulse optimality equivalence](SWITCH.md#2-testing-pulse-optimality-on-independent-signs) for the dictionary statement.

The chain rule, calculus, conditional-probability interpretation and asymptotic limits are written arguments. The finite integer recurrences and specified rational comparisons are kernel-checked.
