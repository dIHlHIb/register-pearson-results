# A linear remainder and its optimal order

Let M be the number of group elements, E the exponent, t the number of rows and N the largest input. The [four-gain price B](EXPONENT.md) is in units of twice the error. Set R to any positive integer with M≤Rt and M≤RE. Every deterministic group protocol with error D satisfies

    B(t,E) ≤ 2D + 2CN,                  C = 12,800,000 R.

This very large coefficient is a sufficient bound. The order NR cannot be decreased uniformly, even by replacing B/2 by an arbitrary predictor using the same parameters. See [indistinguishable layouts](LANES.md). [Lean theorem](TwinLaw.lean) · [Matching family](LayoutGap.lean)

## 1. Two disjoint reserves

Write K=20R and A=100K. Run the reserve procedure of the [exponent law](EXPONENT.md) once. If it removes at most 6400A rows, the result follows from the original argument with the actual reserve size. Otherwise start a first set of special rows with those removed. For m special rows let T be the attainable group sums and v its size. Initially m²≤1600v and m>6400A. In particular

    v > 25600 A²,                         mA ≤ v.

Among sets satisfying these last two inequalities choose one of maximal length. Each symbol remaining, and also its negative, has boundary at most A on T. Otherwise move its row to the special set, increasing v by more than A. [First set](TwinOuter.lean)

Start the ordinary correction procedure again on the remaining rows. It must stop with r rows and 2rA≤v. Indeed, stop provisionally at a=⌊v/(2A)⌋. The bounds give 2v≤5aA and a²>3200v. If we reach a, the attainable set T′ on these a rows has size at least a²/1600>2v. But each element of T′ has boundary at most aA≤v/2 on T by subadditivity. Each occurs in at least v/2 ordered differences on T. This is impossible as there are only v² pairs. [Second set](TwinInner.lean)

Put s=m+r. Thus sA≤2v and 10(4s+1)K≤v. In this branch M≥K. Let L=⌊M/K⌋+1, so M≤KL≤2M, 10L≤min(t,E), and s≤L. If 2D≥(t−5L)N the binary design B(t,E)≤Nt−⌈N/2⌉min(t,E) suffices. Otherwise put l=t−s and

    U = 2D+sN < (l−3L)N.

The correction lemma on the second set gives integer loads q on the remaining l rows, bounded by b. Orient them so that H=Σ qᵢ(N)≥0 and put e=Σ max(0,qᵢ(N)). For any pair of bulk inputs with load within 2b of Eℤ, its ordinary difference V satisfies

    V ≤ U.                                                           (1)

If a difference of two choices on the first set evaluates to d g for a bulk letter g, the same holds within 2b of Eℤ±d q(g). Indeed, insert the opposite word on g into the correction lemma, then use the first set to cancel that insertion. Hypothetical words may repeat a letter, while each actual input position is used only once. [Combining the two sets](BoostHit.lean)

## 2. Choosing the scale after seeing the loads

Set Y₀=min(H,E). Erasing positive endpoint pairs until hitting or crossing zero takes at most H changes, each costing at most N, with overshoot at most b. Hence H>3L and there are more than 3L positive endpoints. Put W=⌊Y₀/L⌋+1. Then

    0 < Y₀ ≤ LW ≤ 2Y₀.

Fewer than L endpoints have load at least W. Otherwise their total load is at least Y₀, enough to reach or cross the next lower multiple of E from H in at most L steps. This violates (1). We may therefore select a letter g with load q in [1,W]. There is no frequency requirement on g.

Take I=⌊4sW/q⌋+1, X=⌊Y₀/(5q)⌋ and J=⌊X/I⌋+1. We have Iq≤(4s+1)W and 5JIq>Y₀. Thus

    M Y₀ < 5 K L J I q ≤ 5 K J (4s+1) LW ≤ 10 K J (4s+1) Y₀ ≤ v J Y₀.

Consequently two of the J translates T+jIg overlap. Their intersection gives a difference dg on the first set with I≤d≤X. So Z=dq satisfies 4sW≤Z and 5Z≤min(H,E). This scale choice is what makes the loss linear in R. [Adaptive scale and arithmetic](TwinRate.lean) · [Translate packing](BoostPack.lean)

## 3. The benefit of a movable target

Assume that (1) also holds within 2b of ±Z+Eℤ, with 5Z≤min(H,E), Z≥0. For any integer F≥0 with 2WF≤Z, we claim

    U ≥ B(l,E) + NF.                                                  (2)

In fact H>3L by erasing positive endpoint pairs to reach zero. If e≤E−Z, take Y=Z. Otherwise take Y=Z when H<E−Z, and take Y equal to the last target ±Z+jE at or below H when H≥E−Z. In every case 0≤Y≤H and H−Y≤E. For the last case, inspecting the two consecutive gaps 2Z and E−2Z gives the stronger estimates

    H−Y≤E−2Z,                    2Y−H≥Z.

Apply the [discrete price certificate](BoostPrice.lean) from the exponent law at target Y. For a suitable nonnegative rational price a it gives V+a(Y−z)<U+1 for all bulk pairs (z,V). Using the endpoint pair gives a(H−Y)>lN−U−1≥LN. Consequently aW≥N since H−Y≤min(H,E)≤WL and aZ≥2NF. If e≤E−Z, the same certificate has an integer-gain solution of cost strictly below U+1−aZ at total cap e. This gives (2).

For e>E−Z it remains to use the binary design. When E≤l we need U≥lN−⌈N/2⌉E+NF. If H≥E−Z, the midpoint changes in the exponent law can achieve the required drop H−Y≤H/2, up to an overshoot of at most 2b, using at most E−2Z changes. Otherwise erase positive endpoint pairs to reach Z or negative ones to reach E−Z. The cheaper procedure uses at most (E−2Z)/2 erasures. Either construction suffices.

When E>l we need U≥l⌊N/2⌋+NF. If H≥E−Z, apply the price certificate both to the full endpoint pair and to zero. Adding the inequalities gives

    2(U+1) > lN + a(2Y−H) ≥ lN + 2NF.

If H<E−Z, let p be the number of positive endpoints. Erasing all of them leaves a nonpositive load and ordinary difference at least (l−p)N. The certificate at Y=Z gives U≥(l−p)N+2NF. Erasing negative endpoints instead to reach E−Z costs at most (l−p)N, so U≥pN. This proves (2). [Price floor](BoostFloor.lean) · [Binary comparison](BoostBinary.lean) · [All wrap cases](BoostWrap.lean)

## 4. Reassembling the register

Take F=2s. The preceding argument gives U≥B(l,E)+2sN. Appending s zero-cap rows costs at most sN. It follows that

    B(t,E) ≤ B(l,E)+sN ≤ U−sN = 2D.

Thus the large-reserve branch pays no additive correction at all. In the small-reserve branch we pay at most 2N·6400A. [Combining the estimates](TwinBounds.lean) · [Substitution starting from arbitrary tables and decoder](TwinLaw.lean)

An alternative [repeated-letter proof](BoostRatio.lean) gives a weaker sixth-power bound. The linear proof reuses its price and translation lemmas, without a repeated-letter hypothesis. It does not require a classification of finite abelian groups.
