# How many input bits does one fewer class cost?

Let t be a power of two, t ≥ 256. Each row maps a byte independently
to a residue modulo 4t and one flag bit. Sum residues modulo 4t, XOR
flags and apply an arbitrary lookup to estimate the ordinary integer sum.
Fix the [smallest possible worst-case absolute error](DYADIC.md), D = 51t/2 − 1,
equivalently 2D+2 = 51t.

Two values of one byte are equivalent if they produce the same final
estimate for every common setting of the other bytes. Count equivalence
classes separately in each row and add the counts. A support budget limits
the number of input bits sufficient to determine the final estimate, with
one fixed mask for all inputs.

At this error the [minimum total class count](UniformLabels.lean) is
**5t+2**. At the [minimum support](TapByte.lean) of **6t+1** bits,
the [minimum class count](ByteCost.lean) is **5t+3**. Let R* be the
smallest support sufficient for 5t+2 classes. Then

    7t − 26 ≤ R* ≤ 7t + 2
    t − 27 ≤ R* − (6t + 1) ≤ t + 1.

The [support theorem](SupportSlope.lean) fixes the leading coefficient
for unrestricted lookups. The relative increase in support tends to 1/6.
The interval for R* has width 28 at every size. Each row needs at least
five classes at the class optimum, so the only possible allocations have
one seven-class row or two six-class rows, with five classes elsewhere.
The construction below realizes the latter. The lower bound does not
establish feasibility of the former.

| Bytes | Minimum support | Possible range for R* | Classes at minimum support | Minimum classes |
|---:|---:|---:|---:|---:|
| 256 | 1,537 | 1,766–1,794 | 1,283 | 1,282 |
| 512 | 3,073 | 3,558–3,586 | 2,563 | 2,562 |
| 1,024 | 6,145 | 7,142–7,170 | 5,123 | 5,122 |
| 4,096 | 24,577 | 28,646–28,674 | 20,483 | 20,482 |

At **256 bytes** the error is **6,527**. The optimum is 1,283 classes
throughout budgets 1,537–1,765 and 1,282 throughout 1,794–2,048.
A larger budget can use the same mask. At 2,048 bits the entire input
is available. The budgets 1,766–1,793 remain undecided. These are properties of the
decoded function. They do not predict gate count, delay or power.

See [the proof of the support bounds](CLASS-PRICE.md) and
[the Lean statements](SupportSlope.lean). Run `sh verify.sh` at the
root to check the complete collection.

## Construction

For the 256-byte example, put v = ⌊x/51⌋ for byte x. On the first row send (v mod 3, [v≥3]),
on the second (v, 0), and on every other row (⌊2⌊x/2⌋/51⌋, 0).
The last rule ignores bit zero. Its intervals have lengths 52, 50, 52,
50 and 52. Only 2·8+254·7 = 1,794 input bits are used. The main sum
z is at most 2+5+254·4 = 1,023. With flag b, return

    51z + 153b + 6,527.

The residual before adding the bias is nonnegative and at most
50+50+254·51 = 13,054. In an ordinary row the remainder on dividing
the rounded-down even byte by 51 is at most 50, and dropping the low
bit loses at most one more unit. The class count is at most 6+6+254·5.
[Gain.lean](Gain.lean) proves the construction with at most 5t+2 classes and 7t+2 bits
for all t≥2 with main modulus 4t a power of two and 2D≥51t−2.
The matching class lower bound applies to the powers of two t ≥ 256 at minimum error.

## An exact threshold for gain 51

Suppose the final estimate on every input can be written as

    c + 51 Σᵢ qᵢ(xᵢ)

for an integer c and arbitrary integer-valued row functions. This is a
restriction on the output. Merely using a multiplier in a circuit does
not imply it, for instance if a wrap changes the integer sum.

With t bytes, D worst-case error and R sufficient input bits, the
[general lower bound](GainSupport.lean) is **R + 2D ≥ 58t**. No class
budget is needed. With the construction above this gives exactly
**7t+2** bits when 2D+2=51t, t≥2 and 4t is a power of two.
At 256 bytes any improvement over 1,794 bits at error 6,527 must leave
this family.

To prove the bound, take one row and let a be the smallest residual
x−51qᵢ(x). Any byte congruent to a−1 modulo 51 has residual at least
a+50. If the row omits k≥1 bits, its highest omitted bit j satisfies
2ʲ≥k. In each residue class modulo 51 there is a byte with bit j clear.
The finite lemma `hit` checks this by testing r+51h for 0≤h≤4 and
0≤r≤50. Set bit j on such a byte in the class a−1. The final answer
cannot change, so the row contribution stays fixed and the residual
increases by 2ʲ. The row's residual spread is at least 50+k, also true
for k=0. Adding the number 8−k of read bits gives at least 58.
Different rows can realize their residual extrema independently, and
the total spread is at most 2D.

## Lower bound without a mask at 256 bytes

**The four cases.** Replace each byte by a representative of its class.
This preserves the output, so a row with n available labels now uses at
most n messages. Comparing inputs in the same class can give a difference
of at least ⌊255/n⌋ by testing n+1 equally spaced inputs. Such differences
combine across rows, with total at most 13,054. If the sum of n is at most
1,281, the sum of ⌊255/n⌋+10n−101 is at most 8. This nonnegative charge
vanishes at five, is 2, 1, 5 at four, six and seven respectively, and is
at least 9 elsewhere. A sum of at most 1,280 would
make the total charge at most −2, which is impossible. Thus any
counterexample to the claimed lower bound must use exactly 1,281.

Set aside one row for a test. Every other exceptional row contributes a
same-message difference. The last column is the remaining allowance on
the test row after also collecting 51 on each ordinary row.

| Budgets other than five | Test row | Allowance H |
|---|---:|---:|
| 6 | 6 | 49 |
| 4, 7 | 7 | 37 |
| 4, 6, 6 | 6 | 46 |
| 4, 4, 6, 6, 6 | 6 | 43 (relaxed to 46) |

[Charge](Fee.lean) · [Grouping](Pile.lean) · [Cases](SortCost.lean)

**Offsets supplied by the other rows.** The [base-size structure theorem](DYADIC.md)
gives common coordinates with at least 190 ordered rows. The coordinate
changes preserve equal messages. Even after removing up to five exceptional
rows there are more than the 157 ordered rows needed here.

In an ordered five-label row the five levels have lengths between 48 and
52. The flag is determined by the level. One length is 52 and some two
adjacent lengths sum to at least 102. Relative to the baseline difference
51, a step +1 can therefore gain at least 50 and the reverse step costs
52, both with the same flag change. Either some adjacent sum is at least
103, giving gain 51, or the lengths are exactly 52,50,52,50,52.
In the latter case the first three levels give steps ±2 with changes
±102 and the same flag change.

Take 64 disjoint pairs that can each give step 0 or 8 with zero XOR.
The latter gains 408 over baseline. This requires at most 132 candidates.
Among 25 more rows there are seven with the same choice of step type
and flag change, by pigeonholing. This gives two alternatives.

* Unit steps with gain at least 51 and reverse cost 52.
* Double steps with gain 102 and reverse cost 102.

For the three cases with a four-label row, unit steps with gain 50 suffice.
Write U for the step size, P for the gain, N for the reverse cost and
b for the flag change. A main offset Ud up to 512 is supplied by pairs
and at most seven small steps. The offset has flag b times the parity
of d and earns at least Pd for d≥0. For −7≤d<0 the seven rows supply
it with earnings Nd. All unused ordinary rows supply the baseline.
[Row bounds](Deck.lean) · [Combination](Exchange.lean) · [Selection](Issue.lean)

**Returning from a cycle.** Group the test inputs by the main residue
modulo U and the flag after XOR with b times the parity of the main
quotient by U. There are at most 2U groups. In one group take any two
inputs i,j and write d for their quotient difference modulo 1,024/U.
For a representative 0≤d≤512/U, offset the reversed comparison by Ud.
The two totals collide, so Pd≤i−j+H. This forces d≤6. Reversing the
pair handles the other half of the cycle. Lifting relative to one
anchor per group gives a consistent integer quotient q, since even
two lifts differ by at most 12 before reduction. For d=q(i)−q(j)≥0,

    Pd − H ≤ i−j ≤ Nd + H.

[Collision inequality](Toll.lean) · [Lifting](Unwrap.lean)

**Unit steps.** Put m=H+1. Within each of the two groups, the same
main value has input diameter below m, adjacent inputs have equal
main value, and inputs within m+1 have main values differing by at
most one. These follow from the displayed inequality for each row
of the table, using H=46 in the last case.

If there are n available labels, the n marks 0,m,…,(n−1)m fit in
the byte and use all n labels. Between consecutive marks only the
two endpoint labels can occur, by the diameter bound. If both marks
had the same group, adjacent equality would force the same main value
throughout. Hence the groups alternate. Between marks two apart,
take the last occurrence of the first label. Within the next m+1
positions the group must return, since the intervening group cannot
last more than m positions. This return uses the other endpoint label.
Thus marks 0 and 4m have the same group and differ in main value by
at most two. This gives 4m≤104+H, impossible for m≥38.
[Spacing proof](Gap.lean)

**Double steps.** Only the single six-label case remains. Here
H=49. In each group the integers i−102q(i) have diameter at most 49.
Consequently some residue modulo 51 is absent from that group.
Equal labels have equal lifted quotient within one group, so their
inputs differ by at most 49. The five inputs 0,51,102,153,204 therefore
use distinct labels, two of which must
share a group. The missing residue of this group occurs on at least
five inputs requiring five distinct labels. None can use those two
labels, so six labels do not suffice.
[Missing residue](ResidueGap.lean) · [Both exclusions](Block.lean) · [Coordinate changes](JoinCost.lean)

## Extending the class result to every larger power of two

Write t = 4Q. For Q ≥ 128, [a common choice of coordinates](WideOrder.lean)
gives at least 4Q−190 ordered rows. The arithmetic above uses only
2Q+29 ordinary ordered rows and at most five exceptional rows. The
class charge is independent of t. The Q long pairs now reach 8Q,
half the main modulus. The small steps, the bounded lifts within
each group and both spacing contradictions are unchanged.
[Uniform lower bound and equivalences](UniformLabels.lean)

## A separate certificate for the first 41 extra bits

The [support proof](EXACT-TAPS.md) bounds the number of omitted bits
among bits 2…7 by 32 in total. At support at most 1,578 this leaves
at most 74 bits in positions 0 and 1. In at least 116 of the 190
ordered rows, inputs 100 and 103 still have equal entries. This
suffices for 50 matched pairs, followed by 43 pairs using weaker
conditions. The remaining 70 rows obey the same residual test that
forces one row with at least eight classes and all others with at
least five. The 1,537-bit construction attains 1,283 throughout.
[Comparison range](TinyPrice.lean) · [Selection](TinyJoin.lean) · [Conclusion](Wider.lean)

## Related models

The class count of a single row is the singleton version of the footprint
of a function in [Network Coding for Computing: Cut-Set Bounds](https://web.eng.ucsd.edu/~massimo/Papers_files/networkcodingforcomp2001.pdf).
Here the target function itself varies over all valid approximations
computed through a fixed group. [One-round sum distinction](https://arxiv.org/abs/1301.4269)
asks the coordinator to decide a predicate of a sum. [Distributed scalar
quantization for computing](https://arxiv.org/abs/0811.3617) studies
high-resolution distortion. The numerical optima above use a worst-case
integer error and a fixed finite register.
