# The support cost of the last class

For t = 2ᵏ, k ≥ 8, fix the group C(4t) × C(2), independent byte
encoders, addition in the group and any deterministic lookup. Fix the
worst absolute error at D = 51t/2 − 1. A class in one row is a set of
byte values interchangeable in every common context of the other rows.
Use the coarsest such partition. A sufficient mask specifies bits whose
values determine the decoded estimate for all inputs.

Write R* for the smallest number of bits in a sufficient mask among
solutions with the [minimum class total](UniformLabels.lean) 5t+2.
Then **7t−26 ≤ R* ≤ 7t+2**. Increasing the class budget by one brings
the threshold down to [6t+1](TapByte.lean). For 256 bytes, therefore,
the saving of a single class costs at least 229 extra bits. The
[construction and examples](FREE-LABELS.md) give the other endpoint.

The proof also gives a local statement. Write nᵢ for the row class budgets,
with sum at most 5t+2, and rᵢ for the numbers of selected input bits.

* Every nᵢ is at least five.
* Over rows with nᵢ = 5, the sum of max(0, 7−rᵢ) is at most **20**.
  In particular, using eight bits on other rows cannot offset this sum.

See [classRigidity, priceBand and oneClass](SupportSlope.lean). The
proof counts support of the final function. The original encoders may
use bits outside the mask. The exact value of R* for arbitrary lookups
remains open.

## 1. Comparing two inputs

Replace each input by a representative of its local class. The result
still computes the same estimate and its tables respect the mask.
All later coordinate changes preserve equalities of table entries.
[Reduction](ByteProfile.lean) · [Tracking the mask](Tabulate.lean)

Write t = 4Q. Compare two settings of a collection of rows. Record the
ordinary input-sum difference x, the main difference z modulo 16Q, and
the XOR of the flags. Comparisons add on disjoint rows. A comparison of
all rows with zero group difference must have x ≤ 51t−2 by the error
bound. Use 51 per row as the reference value.

The [common coordinates](WideOrder.lean) contain at least 4Q−190 ordered
rows for Q ≥ 128. For Q = 64 use [the separate 190-row result](Scarcity.lean).
Both give at least 2Q+62 ordered rows. In an ordered five-class row,
there are usable comparisons at steps +1 and −1 with the same flag
change and input differences at least 101 and −1, respectively.
We call these weak steps. In a matched pair there are also steps 0 and
8 with flag zero and input differences at least 102 and 510.
[Row comparisons](Deck.lean) · [Adding steps](Exchange.lean)

## 2. Why every row needs five classes

Set aside the rows with nᵢ ≠ 5. Let C = Σ(nᵢ−5) ≤ 2. On n labels the
largest distance in a label is at least ⌊255/n⌋. Bound it below by
51−11(n−5) plus a nonnegative credit. Use 5−n for n ≤ 5, two for
n = 6,7, thirteen for n = 8, and 21 above eight. The total credit is
at most 11C−2 ≤ 20. Thus at most twenty rows were set aside and none
has more than eight labels. [Credit bound](Rated.lean)

Reserve Q pairs and eighteen weak rows with common flag change b.
The flag cost of d unit steps is b times the parity of d.
Group the inputs of a test row by the flag after removing that parity
term from the main coordinate. Within a group, if a comparison requires
a correcting step d with 7 ≤ d ≤ 8Q, the weak rows and pairs supply
it at a gain of at least 50d. Even an input difference of −255 in the
test row then leaves enough to contradict the collision bound. Otherwise
the within-group coordinates lift to integers with differences at most
six in absolute value. [Correction requests](Claim.lean)

For a six-class row the [spacing argument](Block.lean) with m = 47
gives a comparison worth at least 47 after correction. For seven or
eight classes use the following residue argument. For r = 51 or 52,
look at i−r q(i) in each of the two groups, with q the lifted coordinate.
If both diameters are below r−1, each group misses a residue modulo r.
All occurrences of that residue must be in the other group, using
different labels. With r = 51 this requires at least ten labels.
With r = 52 it requires at least eight. Thus r = 51 gives spread at
least 50 for seven or eight classes, worth at least 44 even after
allowing one unit of loss per step. [Residues](Spread.lean) ·
[Weak-step bounds](Cheap.lean)

The [accounting induction](Account.lean) uses up to three units of
positive excess a = min(3, Σ max(0,nᵢ−5)). It guarantees a comparison
worth at least 51 per row plus 8a−12C in total after correction.
A four-class row supplies 63 by itself. A six-class row supplies 47
instead of 51. A seven-class row supplies at least the required 43.
Once a reaches three the remaining rows need only the elementary bound.
More explicitly, processing a row with excess e = n−5 increments a by
min(e, 3−a) when e is positive. This asks the row for at most
51−12e+8e = 51−4e after correction. Rows with e < 0 leave a unchanged
and supply 51−12e or more by the credit inequality. If a already equals
three, a positive-excess row also pays 51−12e without any correction.
Thus at most three rows require a short correction. Each requires between
−4 and 6 steps, so the total is between −12 and 18. Both signs can be
supplied by the same eighteen weak rows. A large request is handled
separately using the long pairs and the other rows’ credit bounds.

If any nᵢ is below five, a exceeds C or reaches three, making 8a−12C
nonnegative for C ≤ 2. This contradicts the collision bound. At the
optimum C = 2, at most two exceptional rows remain. The same calculation
leaves at most six units of additional zero-step gain on ordinary
rows. For this last test one need set aside at most seven contributing
ordinary rows before forming the reserve. [Combined bound](Clearing.lean)

## 3. Why most five-class rows must read seven bits

If bits 0 and 1 are absent then entries 100 and 103 agree. Test the
five anchors 0, 52, 104, 156 and 208. Either the row gives a zero-step
comparison of value at least 52, or it has steps ±x with common flag,
worth 103 and −1, plus a zero step worth 51. The latter give exactly
52 per signed step above the reference. The coordinate x is initially
unknown. [Anchor argument](RawStep.lean)

Two such rows with the same step parity and flag must have equal steps
modulo 16Q and their steps must sum to two modulo 16Q. Otherwise the
weak-step test contradicts the error bound. In particular at most two
rows can use even steps. From fifteen rows one therefore gets thirteen
odd steps. Repeatedly pair two rows of equal flag, leaving three rows
at the end. Five pairs supply signed double steps, and a last matched
pair supplies a unit step. This gives every step from −11 to 11, in
coordinates scaled by an odd x with 2x ≡ 2. Such an x is its own inverse
modulo 16Q. [Pair test](PairCheck.lean) · [Selection](Steps.lean) ·
[Offsets](Offsets.lean) · [Changing coordinates](Repay.lean)

Apply the residue argument again, this time with r = 52. Each of the
at most two exceptional rows has at most seven labels and therefore
supplies 51 after correction. The combined short request is between
−6 and 12. At 12, even two input differences of −255 leave at least
114 after adding 52·12. This covers the loss of eight from using one
long step and four unit steps. Large requests can use the Q pairs as
before. Hence fifteen such ordinary rows would yield a forbidden
collision. [Combining requests](Worth.lean) · [Contradiction](Deficit.lean)

For a five-class row, omitting bit 2 forces a zero-step value of at
least 53. Omitting any of bits 3 through 5 forces at least 57.
Bits 6 and 7 are required by the [general omission bound](WireBound.lean).
If all bits from 2 through 7 are present, positive saving means both
low bits are absent. The one bit saved then costs one of the fourteen
step rows or one unit of zero-step gain. If bit 2 alone is absent
among the six high bits, at most two bits can be saved and the gain is
at least two. If a higher bit is absent the gain is at least six,
covering even the maximum possible saving of five. Each row is charged
once. This proves the total shortfall bound 14+6 = 20.
[Mask tests](Savings.lean) · [Selection of gain witnesses](Census.lean)

Finally, a six-class row reading at most three bits would allow a
same-message difference of 63. Even one such row contradicts the error
bound after charging the others at 51−10(nᵢ−5). The proof allows a saving of at most 3(nᵢ−5) on each exceptional
row. This is three for a six-class row. For a seven-class row the
allowance of six is conservative since bits 6 and 7 are required.
The two units of class excess therefore allow an additional six bits
in total. Adding the twenty units on five-class rows gives 7t−26. [Three-bit test](SixBill.lean) ·
[Sum](ShortCount.lean) · [Original model](SupportSlope.lean)
