# Five Boolean probes are necessary and sufficient

[Search implementation](bulk_search.py) · [Local certificates](bulk_checks.json) · [A common text with sixteen templates](bulk_family.py) · [Lean lower bound](BulkOracle.lean) · [Decision-word model](WORDS.md)

## 1. The finite problem

A binary text and a nonconstant real template give N≥7 consecutive Pearson decisions. A decision is one if the correlation strictly exceeds θ, where |θ|<1. Assume every window is nonconstant and its correlation differs from θ by at least γ=1/G. The text takes two values, normalized to 0 and 1. Write M for a positive lower bound on the centered sum of squares in each normalized window. The template has at most k disjoint arithmetic pieces. There is **no text piece budget** in the result.

The decision oracle answers one Boolean query at a chosen start. The goal is to recover the whole list of decisions. The algorithm may choose the next start from the preceding answers. It is given the promise and parameters. The finite test uses

    τ=|θ|,         A=τ+γ,        Y=2γM−3τ,
    L=24k+3,       U=(6k+4)/5.

**Theorem.** Suppose A<1, Y>0 and

    Y² + max(0,AY−L)²/(1−A²) > MU.

Then every decision list is of one of the following types.

1. All decisions except possibly the two endpoints are the same.
2. The entire list alternates.
3. The entire list is a fragment of the periodic repetition of 0001 or its complement.

Five adaptive Boolean probes always suffice. Five are necessary in the worst case, even for nine decisions with one fixed, known text, with θ=0 and with all window norms equal. This is a deterministic query result. Direct access to the template, or an oracle returning the exact numerical correlation, changes the model.

**A sharp limiting gap.** Use the [fixed-list normalization](WORDS.md) ρ=2γ²M/((1−θ²)k) in the limit of fixed θ and independently growing k,G. Among lists that do not alternate and whose interiors are nonconstant, the sharp upper boundary is

    C=(56−16√10)/9 = 0.60039520… .

Only a period-four single pulse or its complement can exceed 3/5 among the remaining lists. These attain C at every fixed N≥7 if the text-to-template budget ratio x is at least (8−√10)/3. Among the remaining lists with those pulses excluded, 3/5 itself is attained by [the period 0011](STABILIZATION.md) for x≥2. Thus the two extremal classes have distinct sharp boundaries, separated by approximately 0.00039520. The finite test above forces the three types even when N grows without bound.

## 2. From local certificates to a global description

For a short word choose signed coefficients f on its positions. Positive weights lie on hits and sum to one. Negative weights lie on misses and sum to minus one. Apply the contrast to every window coordinate and project on affine functions separately in each template piece. A length-n piece with projected energy E has two boundary states. For a contrast of width h+1 they are the h consecutive bits starting at the first position of the piece and the first position after the piece.

The [integer verifier](check_bulk.py) proves for 23 filters an inequality on every such piece

    E ≤ 6/5 + π(end)−π(start),          max π−min π ≤ 4/5.

The filters are on words of length five or seven. They exclude subwords and all reversals and complements by restricting windows, reversing coordinates or negating the contrast. The potentials telescope on open paths, giving the stated U. The [finite projection test](WORDS.md#4-passing-from-the-graph-to-actual-pearson-scores) uses the projection mass bound 4hk and a centering correction at most h/2. Taking the weaker h=6 uniformly gives Y and L in §1. In detail, replacing h≤6 by 6 reduces Y and increases L. For positive Y this cannot increase the left hand side of the test. Thus the strict test precludes any of the 23 filters anywhere in the decision list.

**Verification for unbounded lengths.** No text charging or mode reduction is needed. On every piece compute the sum S and centered moment T of the contrast, with projected energy S²/n+3T²/(n max(1,n²−1)). Below length h examine every bit string. At n≥h fix the two h-bit states. Every bit strictly between them has zero coefficient in S and the same coefficient in T. By convexity in the number of intervening ones it suffices to check the two constant fillings, including the empty filling. For each such representative S is fixed and T affine in n. Indeed subtracting the common bit from the whole string leaves just two fixed boundary strings. Even if the affected output intervals overlap, their moment contributions add. The contrast kills the subtracted constant.

The checker obtains potentials on lengths through 22. It verifies each short edge and each representative through that length, aggregating by the largest requirement per ordered pair of states. From length 23 onward multiply the slack by n(n²−1) and a positive integer scale. The result is a cubic. Check its value until this value and its first three forward differences are all nonnegative. Further nonnegativity follows by induction. Across the 23 filters and two pulse probes below, the checker covers 87,968 short strings and 181,760 families with multiplicities. The upper certificates are independent of the procedure used to find the filters.

**Seven consecutive starts.** Removing every word containing an excluded subword leaves just 16 of the 128 possible seven-bit words. In big-endian notation these are

    0, 1, 8, 17, 34, 42, 59, 63, 64, 68, 85, 93, 110, 119, 126, 127.

The [records](bulk_checks.json) give an exclusion witness for all other seven-bit words. For each remaining word the middle five bits are constant, or the whole word alternates or has the pulse form. The latter two types have a unique allowed continuation in either direction. Consequently one such occurrence forces the same period-four rule throughout. If there is none, the overlapping middle five bits force a constant interior. [BulkPeriod](BulkPeriod.lean) proves the propagation for every N≥7 directly from the list of 16 codes.

**Decoder.** Read the first three decisions a,b,c, starting at zero.

* If b≠c, read site 3 and repeat those four bits.
* If a=b=c, read site 3. When it differs, repeat those four bits. Otherwise the interior is constant.
* If a≠b=c, read site 4. When that decision equals a, repeat (a,b,b,b). Otherwise the interior is constant.

Only the constant-interior case needs the last decision. [BulkDecode](BulkDecode.lean) proves that these same probes recover every decision. A four-bit tile, or the first, interior and last bits, represent the list in constant space. With r text pieces, the [compressed implementation](bulk_search.py) takes O(r+k) integer operations to compute M and the necessary products. It reports failure when the sufficient test does not apply. As with [the two-probe algorithm](binary_cutoff.py), the margin is an external promise. Materializing an interval stream takes additional time proportional to the number of intervals plus one.

## 3. Exact price for a pulse

Every seven-site pulse fragment contains 00010 up to reversal or complement. Put

    p=(7−2√10)/3,              f=(−42,−1000p,−703+1000p,1000,−255)/1000.

This is a legal contrast for 00010. For the upper bound replace p² by y=(14p−3)/3 in the energies and the target 2(1−p)². The resulting comparisons are affine in p. The checker supplies potentials at 22514/100000 and 22516/100000, bracketing p. Interpolate to p, where 3p²−14p+3=0. Apply convex replacement of interior counts only after returning to the true square. This gives E≤2C+π(end)−π(start) with potential range below 17/50. The limiting upper bound follows from the same projection argument.

For the lower bound first take a pulse with ones at positions zero modulo four. Rotate the following texts for other phases and negate contrasts for complements. Let t be the total miss weight at offsets two modulo four. On text 10 repeated in two-site template pieces, the alternating outputs are ±(1−t). With pairs as text pieces the charge is one. For text 1100 repeated in four-site template pieces the centered moments of the four shifted texts are −4,0,4,0. The contrast has sum zero and moment −4(1+t). The charge is two. Thus the doubled energies are

    F(t)=2(1−t)²,            H(t)=4(1+t)²/5.

They agree at t=p. Weight the second construction by (1+p)/2 and the first by (1−p)/2. The derivative vanishes at t=p. The minimum of the mixture is 2C, and the charge is (8−√10)/3. These walks work simultaneously against all contrasts on the given fragment. The [fixed-word realization theorem](WORDS.md) supplies actual Pearson inputs. [BulkPulse](BulkPulse.lean) checks the scaled quadratic identities.

## 4. The exact nine-start decision set

The lower bound uses the same parameters and the same text for all answers.

| Parameter | Value |
|---|---:|
| Starts | 9 |
| Window length W | 402,686,738,432 |
| Template budget k | 20,000 |
| Text pieces in the supplied encoding | 165,144 |
| Threshold | 0 |
| Margin | 1/4096 |
| Every centered window norm squared | W/4 |
| Normalized ratio | 12001/20000 = 0.60005 |

Here W/G²=24002 exceeds the path bound 24000.8. Even the term Y² alone suffices. At threshold zero this term is independent of h. We can therefore use the extra width-nine filter for 011111110 in [the finite certificate](bulk_family_checks.json), with the same price and range bounds. It excludes both simultaneous endpoint flips. The seven-site test leaves 18 candidates at length nine, so only 16 remain. All 16 occur.

**Construction.** [The exact recipe](bulk_family.py) specifies the text by a sequence of short periodic fields and long constant pads. Each active template field has eight sites of lookahead in the same periodic text. The first and last eight text bits are zero. The first W contain W/2 ones. Hence every window has this same count. Inactive template sites are zero. Each active template period sums to zero.

For any nonconstant target label, let a be the least hit dot product and b the largest miss dot product on the active fields. Two additional constant fields of length W/4, on zeros and on ones, receive opposite template values ±(a+b)/(2·W/4), with the negative sign on ones. This subtracts (a+b)/2 at all starts while keeping template sum zero. Clear denominators by an integer scale. For the constant label use just the two constant fields. Negating templates gives the complementary labels.

In the four pulse templates use m=7745 two-site cells (2n,−2n) on 10 and n=12247 four-site cells (3m,m,−m,−3m) on 1100. Shift the active starts inside their periodic fields for the four phases. The active products are 6mn at hits and −2mn at misses. For the alternating template use 13,000 pairs. For the endpoint-only templates the eight short periods and their repetitions are listed in the recipe. Project the filter (−1,−1,−1,−1,−1,−2,−3,−15,25) onto the specified arithmetic pieces, then apply the same centering correction. The reverse construction uses the reversed text field including lookahead, with the reversed template period.

**Query lower bound.** Follow the all-zero answer path in any deterministic adaptive strategy. The answers with only the first or only the last start positive force queries at both endpoints. They belong to the same residue class modulo four. Each of the three other residue classes has a pulse example positive exactly there. Unless a query visits that class, its example follows the same path. Five distinct probes are therefore necessary. This proof uses just six members of the family and does not require the separate exclusion of simultaneous endpoint flips.

## 5. What is machine-checked

* [BulkLedger](BulkLedger.lean), [BulkLayout](BulkLayout.lean) and [BulkTotals](BulkTotals.lean) prove the arithmetic partition, periodic evaluation and shifted dot products from literal sequence sums. Constant pads with very many copies count as one piece.
* [BulkCertificate](BulkCertificate.lean) transfers the compressed checks to ordinary covariance and margin inequalities, with every window variance checked. [BulkNine](BulkNine.lean) instantiates all 16 witnesses on the same binary text by Lean kernel reduction. The numeric mask identifiers here count the **first** answer as bit zero.
* [BulkOracle](BulkOracle.lean) proves the deterministic adaptive lower bound for these Pearson inputs. [The independent run check](check_bulk_family.py) generates arithmetic runs and recomputes 144 dot products, checking the margin by exact integers. It also tests the search code on selected templates and checks all label strings up to length 14 against the local rule.
* For the upper bound the classification and adaptive decoder are Lean theorems conditional on the local list. The list comes from the integer potential verifier and the written projection argument. The reductions involving real normalization and limiting mixtures and the equivalence of the Python implementation to the mathematical decoder are not end-to-end Lean theorems.
