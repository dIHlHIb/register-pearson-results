# A dictionary for every set of hits at distance at least twelve

[Implementation](sparse_book.py) · [Direct checks](check_sparse_book.py) · [Integer results](sparse_book_checks.json) · [General theorem](JOINT_SIGNALS.md)

At threshold zero, for every positive N there is a common binary text and a family of centered integer templates with **at most 109 arithmetic pieces**. Each subset of {0,…,N−1} whose distinct elements are at least twelve apart can be selected as the hit set. The two Pearson scores have opposite signs and the same absolute value, shared across the whole family. All windows have W/2 ones. At the attained margin the ratio is

    ρ = 1013888/4006949 = 0.2530324194… .

This is above the [asymptotic threshold for unrestricted decision words](UNIVERSAL.md). The separation condition allows more contrast. No optimality of twelve or 109 is claimed.

## 1. The six cells

Use the following three cells and their reversals. Convert each string to signs by changing a zero to −1. Reverse the signs and heights together. The divider in a height vector separates two arithmetic pieces.

| Bits | Heights |
|---|---|
| 010000 | −10, 7 / −6, −5, −4, −3 |
| 101100 | 6, −9 / 8, 3, −2, −7 |
| 11000 | 5, 2, −1, −4, −7 |

For the first three cells, the sum of the products of heights with signs displaced by d, using zero extension, is as follows.

    d             −5  −4  −3  −2  −1    0   1   2   3   4   5
    product       −4  −1  −9   6   2   89  −2  −6   9   1   4

With the reversals only the central value 178 remains. The total energy of the six cells is 1,146. [JointTiles](JointTiles.lean) verifies the table's combined response at every integer displacement in both directions.

For each cell use the two sign trains (+,+) and (+,−), and one negative copy of each. This gives 24 fields. The signed text for a train concatenates two copies of the cell signs multiplied by the two train signs. Place one such train starting at each hit. Their lengths are ten or twelve, so there is no overlap. Take the positive part to get one binary field, and the positive part of the negation to get its opposite field. Both are zero at blank positions. The corresponding template consists of the two signed copies of the cell heights with the chosen overall sign. It is present just once per field.

By [the train identity](JointBinary.lean) the combined product is four times the sum of the displaced single-cell responses. This gives 712 at hits and zero elsewhere. The total energy is 8·1146=9168, the sum is zero, and there are 80 active arithmetic pieces. Multiply every active height by 32 before the calibration below.

## 2. A common binary text

Write L_n for the number of allowed words of length n, and U_n for their total number of hits. For n≤0 set L_n=1 and U_n=0. Splitting on the first decision gives

    L_n=L_{n−1}+L_{n−12},
    U_n=U_{n−1}+U_{n−12}+L_{n−12}.

Rank the words by putting the zero branch first. A one consumes its position and up to eleven following zeros. Each field contains a slot of length T=N+11 for each word in this order. Slots include exactly the occupied trains just described and zeros elsewhere. The data portion has

    D=24 T L_N sites,                 X=136 U_N ones.

For the count of ones, each opposite pair fills exactly one bit per site of a train. Each of the original cell lengths 6,6,5 contributes eight times its length per hit. Also X≤D/2, since a message has at most T/12 hits.

Put C=11392. The text, from left to right, consists of the following parts.

1. N zeros.
2. All D data sites.
3. C+N zeros.
4. C+N ones and then D+N−2X additional ones.
5. N−1 zeros.

The first four parts have length W=2(D−X+2N+C) with W/2 ones. Shifting by any number up to N−1 loses and gains only zeros. Choose the active train in each field by placing the template at the start of the appropriate slot. At every queried displacement this reads only that slot, since the train length is at most twelve. No length depends on which set is selected.

Add template height +1 at the first C sites of part 3 and −1 at the first C sites of part 4. At every shift these blocks read zeros and ones respectively. They contribute exactly −C. All other heights outside the trains are zero. The count is at most 80 active pieces, 25 zero gaps including the two ends, and four extra pieces from splitting the final gap twice. The template is centered, and

    V=9168·32²+2C=9410816,
    raw product = 32·712−C=C at hits, and −C elsewhere.

Consequently γ=C/√((W/4)V) gives ρ=2C²/(109V), proving the claimed value. [JointReply](JointReply.lean) verifies the sum of displaced cell responses, the calibrated levels and the ratio. The placement into a larger common text, the gap count and the passage to correlations use the written calculation above.

The number L_N grows as Θ(α^N) for α the positive root greater than one of α¹²=α¹¹+1. Indeed bounding the finitely many initial values of L_n/α^n above and below by positive constants propagates by the recurrence. This gives about 0.23014 independent bits per start in the sense of log₂ family size divided by N. It does not mean that arbitrary values may be prescribed at this fraction of the coordinates. The fixed grid 0,12,24,… gives ceil(N/12) individually selectable decisions. The text length grows exponentially and the margin can be small.

## 3. Reproduction

Run the root verification command, or use the following command from this directory.

    python3 -B check_sparse_book.py

The checker expands all 47 templates for N=1,7,13,15 and computes all 583 products directly, also checking the actual energy, window counts, zero sum and a greedy arithmetic partition. Larger examples use the rank and unrank operations to read needed text sites without building the full text. The N=100 example has 18,681,599 templates and W=68,839,478,528. The implementation provides random access to the dictionary, with the zero gaps implicit in the template. Neither the small tests nor the sampled large cases replace the proof for general N.
