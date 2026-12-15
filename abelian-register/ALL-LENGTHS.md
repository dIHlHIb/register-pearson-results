# A sharp inverse theorem for one interval per word

For the structure at equality and the sharp threshold after taking the quotient by all periods, see [the boundary theorem](BOUNDARY.md).

## 1. The threshold for every length list

Take nonempty words of lengths m₁,…,mₖ in a finite abelian group G. In each word independently select either nothing or one nonempty consecutive factor. Write S for the set of sums obtained, including 0, and M=Σmᵢ. Suppose only the all-empty selection sums to 0.

**Theorem.** For M≥2 the first possible size of S at which the conclusion below can fail is

    B = M + Σᵢ min(mᵢ,2) − 1       if any mᵢ≥3,
    B = 2M                          otherwise.

When |S|<B, there is an element d and positive integer coefficients for all the letters, each letter equal to its coefficient times d. The coefficient sum L is strictly below ord(d), and

    S = {0,d,2d,…,Ld}.

Allowing arbitrary subsets does not change S or create any new zero representation. Indeed any such choice has a coefficient sum between 0 and L, positive for a nonempty choice. If |G|<B then G itself is cyclic, since ord(d)≥M+1>|G|/2. For **every** length list there is an example in a group of order B with |S|=B where even the positive representation below the order fails. For M=1 the only letter is nonzero and the conclusion always holds.

Examples of the first possible failure size are 9 for lengths (3,3), 6 for (3,1), 8 for (3,2), and 10 for (2,2,1). For one long word alone the guarantee is vacuous since the M+1 prefixes already give B points. For a family of long words the formula reduces to M+2k−1. For the same total length, splitting off individually selectable letters can raise the threshold.

**Reduction.** Every subset of a word of length one or two is a permitted choice. Replace all these words by u freely selectable letters. Keep t long words, each of length m≥3. For the remaining proof use

    C = 2u + Σlong (m+2),       M = u + Σlong m.

We prove the conclusion whenever |S|≤C−2. If t=0 we prove the additional case |S|=C−1. That case of unrestricted subset sums is [Lev's Theorem 2](https://arxiv.org/pdf/2110.01081). Section 3 proves this base case directly. The unrestricted theorem by itself cannot be applied at the outset. In the mixed sharp examples in Section 7, an unrestricted choice can sum to zero although no permitted nonempty one can.

## 2. Tools from the factor problem

Call a family **straight** if it satisfies the conclusion including the interval equality. Use [0,L]d for the indicated set when L<ord(d). A set of this form is called directed. For one long word A denotes its factor sum set including zero. Distinct prefixes ensure |A|≥m+1. We recall the precise tools used below. Proofs are in the paths, grids and critical-pair sections of [the companion proof](FACTORS.md). Its induction on long words is unnecessary here.

1. Sets X,Y of sums from disjoint subfamilies are compatible. They contain zero and the only representation of zero in X+Y is 0+0. Scherk's inequality gives |X+Y|≥|X|+|Y|−1. Call equality **critical**.
2. A subfamily of total length D contains a path of D+1 distinct prefixes in its sumset, starting at zero, with all forward differences in the sumset. Concatenate the words and free letters in any fixed order. Every consecutive factor using these positions is permitted. If X has a nonzero period and Y has such a path, compatibility gives |X+Y|≥|X|+2D. If X has the path and its nonzero part is invariant under a translation by g with ±g outside X, then |X|≥2D+1. This latter configuration is called an isolated zero.
3. If X=[0,L]d and a compatible word A of length m gives |X+A|<2L+m+1, all letters of the word lift to positive multiples of d with total w, L+w<ord(d), and X+A=[0,L+w]d. To see the count, any step outside [0,L]d separates two complete translated copies of X in the grid of interval indices and prefixes. One further point for each other prefix gives 2L+m+1 sums. When every step lies inside, the overlapping intervals cover every successive positive coordinate without returning to zero.
4. If |A|=m+1 then A is periodic or the word alone is straight. If |A|≤m+2 and X+A is critical, then A is directed, X has an isolated zero, or X+A is periodic. This last implication is the only critical-pair structure result used. It is proved in [SharpCritical](SharpCritical.lean) and is related to [Kemperman's theory](https://arxiv.org/abs/math/0508179).

## 3. The unrestricted base case

Consider u free letters with sumset S, under the same unique-zero hypothesis. Suppose |S|<2u and take a smallest counterexample to straightness. A single letter is straight. Delete any letter a and write Dₐ for the remaining set.

If the remainder is straight with interval [0,L]d, L≥u−1, its translate by a must intersect it since |S|<2u. The difference a of two points is a nonzero signed multiple of d with absolute coefficient at most L. A negative coefficient would violate compatibility. Thus the two intervals join and the positive total has no return to zero, giving straightness. Otherwise minimality implies |Dₐ|≥2u−2. The sum σ of all the letters must be missing from Dₐ, since its presence would leave a nonempty complement of sum zero. Hence |S|=2u−1 and for every letter

    Dₐ = S ∖ {σ},       Dₐ + a = S ∖ {0}.

The second identity follows from equal sizes and the exclusion of zero. Suppose there are distinct letters a,b. Choosing b alone gives b∈S ∖ {0}. From Dₐ+a=S ∖ {0} we get b−a∈Dₐ⊆S. Since b−a≠0, the identity Dᵦ+b=S ∖ {0} now gives −a∈Dᵦ=S ∖ {σ}=Dₐ. Taking a together with this selection would give a nonempty zero sum. All letters are equal and the conclusion follows.

## 4. Removing directed rows

Induct on t. Suppose a counterexample has |S|≤C−2. Fix one long word of length m, set A, and denote the remaining mass, cost and sumset by R,C′,X. Thus C=m+2+C′ and C′≤2R. If X comes from a straight remainder, its interval length parameter is at least R. Tool 3 applies since |S|≤m+C′≤m+2R. This would make the whole family straight. The induction hypothesis therefore gives |X|≥C′−1. Scherk gives |A|≤m+2.

If |A|=m+1 and A is periodic, tool 2 gives |S|≥m+1+2R≥C−1. In the other minimum-size case A is directed. We now exclude **every** directed A, including cases where we do not yet know how its letters lift.

Suppose A=[0,q]e, with q=m or m+1. Replace this word by q independent copies of e. This preserves the available sums and unique zero. The cost changes by 2q−(m+2)≥0. Induction now gives a straight representation with total T and common direction d. The copies all have the same coefficient k≥1 by injectivity below ord(d). Thus

    kq+R ≤ T,       T+1=|S| ≤ m+2R.

In particular R≥kq−m+1≥k(q−m+1), since the difference in the last comparison is (k−1)(m−1). Put h=q−m+1. Now ord(d)>T≥k(q+h) implies ord(e)>q+h. Introduce the artificial interval [0,h]e, compatible with A. Its sum with A has q+h+1<2h+m+1 points. Tool 3 forces the actual word to lift in direction e with total q, by comparing interval sizes. Scaling back by k recovers the original word without changing T or S. This proves the required contradiction.

Consequently **every** long word remaining in a counterexample has |A|=m+2 and is nondirected. Moreover the Scherk inequality for any such word added last is an equality, because

    C−2 ≥ |S| ≥ |A|+|X|−1 ≥ (m+2)+(C′−1)−1 = C−2.

## 5. Maintaining the count

For a subfamily comprising the free letters and some long words, let P be its cost by the same rule, D its total length and Y its sumset. Each of the following three conditions suffices to complete the proof.

* The subfamily is straight and already contains at least one long word.
* |Y|≥P.
* |Y|≥P−1 and Y is periodic.

Indeed, any of the conditions for the full family contradicts the assumed counterexample. Adding one more nondirected word of length m preserves their disjunction.

For the first condition, if straightness fails, tool 3 gives at least 2D+m+1 points. We have 2D≥P+1 since at least one long word is present. For the third condition, the period gives at least P−1+2m points. Subtracting the new cost P+m+2 leaves m−3≥0. In the second condition, Scherk gives at least P+m+1. The only shortfall requires both |Y|=P and criticality. Tool 4 excludes every possibility except periodicity of the new set, since an isolated zero would imply |Y|≥2D+1>P. This gives the third condition, so a loss of one cannot accumulate.

Apply this argument first to the free letters alone, with sumset F. We may suppose |F|<2u. By Section 3, F=[0,L]d with L≥u and L+1<2u. Thus u≥2. Add any first long word A. If none of the three conditions holds, tool 3 yields

    2L+m+1 ≤ |A+F| < 2u+m+2.

This forces L=u and |A+F|−|A|=2u−1. The final step rules out this value using criticality with the very same A added last.

## 6. A restriction on gaps

Write X=F+Z for the set of all remaining sums, where F=[0,u]d and Z uses the other long words. A and X are critical. If z∈A and z+d∉A, call z an exit. We claim z+jd∉A for 1≤j≤u.

If z+jd∈A for 2≤j≤u, adjoin z+d to A as an extra element. For 0≤i<u the new sum z+d+id is already obtained using z and the positive multiple (i+1)d in F. For i=u it is obtained using z+jd and the positive multiple (u+1−j)d. Even after adding an element of Z, none of these representations can give zero, since the free-letter component is nonzero. The enlarged set is therefore compatible with X and has the same sumset with X. Scherk contradicts criticality. This argument uses Scherk on sets, so the enlarged set need not be realizable by another word.

Each exit gives u distinct new points z+d,…,z+ud. These strings are disjoint for distinct exits, since an intersection would put one exit in the other's forbidden gap. Every new point is on such a string, by taking the last point of A on a path of at most u forward steps leading to it. Thus |A+F|−|A| is a multiple of u. In particular it cannot be 2u−1 when u≥2. This contradiction finishes the induction.

## 7. Exactness

* **Long words and at least two independent choices of word or letter.** Take the cyclic group of order C−1. Give each long word two end letters 2 and interior letters 1. Give every free letter value 2. Before reduction the total is C. Any selection short of the full one loses at least two units, so only the empty selection gives zero. Omitting just one internal 1 makes an unrestricted nonempty zero sum. This rules out any positive representation below the order. The positive theorem forces the set of sums to cover the whole group.
* **Only one long word, no free letters.** Work modulo m+1. Use prefix sums 0,2,1,3,4,…,m. They are all distinct and give the whole group. A positive lift below the order would assign weight one to every letter. The first prefix gives d=2. The second gives 2d=1, hence 4≡1 and 3≡0 modulo m+1. This is impossible for m≥3.
* **Only free letters, u≥2.** In the direct product of groups of orders 2 and u take one generator of the first factor and u−1 copies of a generator of the second. The sums cover all 2u elements with unique zero. Any proposed direction has order greater than a coefficient total of at least u. No letter can equal it, as every letter has order at most u. Thus each of the u coefficients is at least two. Their sum is at least 2u, whereas the order of the direction is at most the group size 2u.

## 8. Formal verification

The Lean Std formalization uses prefix paths for long words and lists for independent letters. Strictly increasing prefix coordinates encode positive integral weights on successive letters. Run `sh verify.sh` from the repository root.

| Statement | Source |
|---|---|
| All shapes, exact threshold, counterexamples, ambient group | [AllLengths](AllLengths.lean), theorems `below`, `exactness`, `ambient` |
| Equivalence of one- and two-letter words with free choices | [ShortWords](ShortWords.lean), theorem `splitShort` |
| Independent selections and the unrestricted case | [MixedBase](MixedBase.lean), [MixedFree](MixedFree.lean) |
| Model, interval extension and directed replacement | [MixedModel](MixedModel.lean), [MixedReplace](MixedReplace.lean) |
| Criticality, gap counting and preservation of the three conditions | [MixedSaturation](MixedSaturation.lean), [MixedCharge](MixedCharge.lean) |
| Induction and arbitrary subsets for the mixed case | [MixedInverse](MixedInverse.lean) |
| Examples | [MixedSharp](MixedSharp.lean), [FreeSharp](FreeSharp.lean), [LoneSharp](LoneSharp.lean), [SharpThreshold](SharpThreshold.lean) |

The sharpness theorem takes a list of long lengths and a free-letter count. Regrouping any two adjacent free letters into a short word preserves every allowed choice, as shown by `splitShort`. In the gap argument Lean uses just the needed alternative, growth at most u or at least 2u. The divisibility observation is an additional written consequence.
