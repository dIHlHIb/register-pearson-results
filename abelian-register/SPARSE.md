# A sparse obstruction for arbitrary decoding in 10+1 bits

Each of 256 independent encoders maps a byte to a pair in C₁₀₂₄ × C₂. The receiver gets their sum in this group. It can use **any integer lookup table** on the 2,048 messages. The objective is worst-case absolute error in the ordinary sum of the bytes. The [reference design](READOUT.md) has error 6,527.

## What a better design has to change

Subtract the value of each encoder at zero from all its entries, in both coordinates. Check the normalized entries in a row against (min(⌊x/51⌋,4), 0).

* The four inputs are 0, 50, 204, 255.
* The ten inputs include these four and 51, 101, 102, 152, 153, 203.

If **128 or more rows pass the four-input test and at least one of those passes the ten-input test**, error at most 6,526 is impossible. Any 128 rows suffice. These tests read 127·4 + 10 = **518** table positions including 128 row origins. They constrain differences relative to each origin, leaving its absolute value free. The other **65,018** positions and the entire decoder are unrestricted. The optimum in this class is exactly 6,527. Their locations matter. This is a sufficient condition and there is no minimality claim for 518.

In particular, consider the 254 clipped rows of the reference design. The two special rows may be replaced freely. Any strict improvement must break the ten-input test on **at least 127** clipped rows. In fact either all 254 fail it, or at least 127 of them fail the four-input test. The [unconditional theorem](DYADIC.md) excludes a strict improvement even if all rows are changed. The argument below is a separate proof for the stated sparse test.

[Formal table tests and edit bound](HalfCells.lean) · [Permutation and counting](HalfDistance.lean) · [Exact theorem](HalfExact.lean) · [Input and decoder model](ReadBulk.lean)

## A direct test and a numerical witness

Use Python 3.10 or later. The first command prints the two extremal input vectors for the reference design. The other commands show the format for testing a proposed replacement.

    python3 -B collision.py
    python3 -B collision.py --example > candidate.json
    python3 -B collision.py candidate.json --cells
    python3 -B collision.py candidate.json --table
    python3 -B collision.py --check

The input array has 256 rows of 256 pairs [integer, bit] in byte order. A negative sparse test alone is inconclusive. The program also evaluates four [low-bit bounds](RESIDUES.md). With no --cells switch, [the program](collision.py) computes the exact optimum over integer decoders **for the supplied tables**. After each row, store the lowest and highest attainable ordinary sum for each message, along with the last byte that attained each endpoint. Each update tries every distinct local message, using only the lowest and highest byte in that cell. Induction gives both endpoints exactly. Trace back from the largest interval to obtain a pair of inputs. An integer midpoint attains the ceiling of half the interval length. The optional decoder uses index 1024b+z and null for unreachable messages.

For the reference design, (0,0,204,…,204) and (50,50,255,…,255) both give (1016,0) with totals 51,816 and 64,870. The gap is 13,054. The second [test case](collision_checks.json) retains the sparse conditions and exercises negative labels and varying bits. Its best lookup error is 6,620. The script is checked against exhaustive enumeration of a small example. It is independent of the Lean proof.

## Proof outline

### 1. Turn the tested rows into a collision constraint

Work by contradiction with D≤6,526. The tested block can make every main count a from 0 to 512 at a common parity, up to fixed origins. Its low sum is at most 51a and its high sum is at least

    51(128+a) − ⌈(512−a)/4⌉.

The ten-input row supplies counts 0 to 4. Each four-input row can add either 0 or 4. For a target a≥4 spend 4 on that row and recurse on a−4. The ceiling changes by one when a row is added at count 0. [The cover lemma](ReadBulk.lean) only needs low and high witnesses satisfying inequalities, allowing other inputs than those listed above.

For two assignments of the remaining 128 rows having equal parity, let v be their ordinary difference and d any representative of their modular main difference with |d|≤512. Add the high witness at a=512−max(0,d) to the first and the low one at a+d to the second. The messages agree, forcing

    net(v,d) = v − 51d − ⌈max(0,d)/4⌉ ≤ 6,524.

Here 6,524 = 2·6,526 − 51·128. The net of a sum is at least the sum of the nets. [Collision inequality](HalfMove.lean)

### 2. Lift all equal-parity comparisons to ordinary integer differences

A change within one bit class or two simultaneous bit flips affects the ordinary sum by at most 510. The inequality applied in both directions puts the centered modular main difference in [−137,137]. For a pair of flips with raw differences a,b this holds for **both** a+b and a−b. Thus a and b each have a representative of magnitude at most 137 modulo 512.

For each row, choose a representative input in each occupied bit class. Lift a label by adding its centered difference modulo 512 from that representative and the representative's centered difference from the zero input, also modulo 512. A same-bit difference is then exact modulo 1024. When two rows flip together the sum is also exact modulo 1024. The actual sum of the two centered changes lies in [−274,274], and only one number in that interval can be congruent modulo 512 to a specified number of magnitude at most 137. [Choice of lifts](HalfPair.lean) · [One and two rows](HalfShift.lean)

Group flips in pairs and process changes one group at a time. Every partial difference satisfies |d|≤511. Indeed, the next difference would have magnitude at most 648 and |v−51d|≤14,800 by the previous inequalities and the small step bounds. If d≥512 then using d−1024 in the collision inequality gives a contradiction. Reverse the comparison for d≤−512. This proves that every equal-parity pair of lifted assignments satisfies both |d|≤511 and net≤6,524. [Pair extraction](HalfSwap.lean) · [Induction](HalfLift.lean)

### 3. Price the remaining rows

Take a pair realizing the full main width, ignoring parity. If the bits disagree, remove one row on which they differ. The remaining extrema then have equal parity. If the bits agree, the entire width is at most 511. In this case remove any bit-changing row if one exists, otherwise any row. In both cases, writing M for the remaining width and m=511−M, all equal-bit label differences on the removed row are at most m.

For each remaining row of width c some pair has net r satisfying both r+c≥55 and r+50c≥251. When c≤3 use 255 and 0. At c=4 some step in 0,51,…,255 has nonincreasing main label, giving net at least 51. When c≥5, any upward jump on the first 51 inputs gives net at least 50 in reverse. With no upward jump use 50 and 0. Adding these [prices](HalfPrice.lean) yields a pair on the remaining 127 rows of net at least

    max(55·127−M, 251·127−50M) = max(6,474+m, 6,327+50m).

### 4. Restore parity without losing the bound

If m≥4, the second price is already at least 6,527. Any required parity can be obtained with nonnegative net by orienting a suitable pair. For m≤3 the removed row can supply the required parity with net at least 51−m, giving at least 6,525 overall, a contradiction.

For equal bits, use two of 0,127,255 at m≤1. Otherwise, if the first 51 inputs have one bit, use the jump argument. If a different bit occurs there, pair 255 with a matching input at most 50.

For unequal bits suppose every such oriented pair has net at most 50−m. Then every cross-bit residual difference, for residual x−51·label, is at most 51−m. Indeed a positive residual difference requires a label difference at most 4. The endpoints 0 and 255 must have different bits, since otherwise comparison through an opposite bit contradicts their same-bit width. At an adjacent bit flip the two main labels differ by at most one and must agree when m≥2. Combining this with the endpoints forces m=3 and a main difference of at least 5. All inputs 0 to 50 must share the first bit and all inputs 205 to 255 the other. Each interval has a residual spread at least 50 by the jump argument. Cross-pairing the two maxima with the two minima gives total spread at least 100, although each cross difference was bounded by 48. [Cross-bit proof](HalfOdd.lean) · [Final prices](HalfCost.lean) · [Combination](HalfExact.lean)
