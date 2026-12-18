# Necessary conditions from the low three bits

For arbitrary 256 byte tables in C₁₀₂₄ × C₂ and an arbitrary integer decoder, take a projection of the **local** labels. In each row look for two bytes at least r apart with the same projection. Let K be the number of rows containing such a pair. There is no assumption of proximity to a prescribed encoder.

| Projection | r | Lower bound on 2D | If D≤6,526 |
|---|---:|---:|---:|
| Main residue modulo 8 and the flag | 52 | 13,036 + K | K≤16 |
| Main residue modulo 8 alone | 52 | 13,016 + K | K≤36 |
| Main residue modulo 8 and the flag | 71 | 13,036 + 10K | K≤1 |
| Main residue modulo 8 alone | 71 | 12,996 + 10K | K≤5 |

The tests apply to both coordinates of completely unrelated row tables. A candidate improving the reference must therefore change at least 127 of the clipped rows in the [sparse test](SPARSE.md) and simultaneously keep all four counts small. These conditions are necessary. The [unconditional diameter theorem](DYADIC.md) now excludes any strict improvement. These tests can also be used separately at larger error budgets.

Run `python3 -B collision.py candidate.json --cells` to evaluate the sparse and residue tests, or omit --cells to additionally compute the exact optimum of the specified tables. The [file format and example](SPARSE.md) use integer labels and bit values. The returned residue_lower takes the largest of four integer bounds, including the more sensitive rule below.

## Graded inequalities

Choose w in {3,5,6,7}. At w=3 retain the flag. Otherwise ignore it. For each row take the largest separation in a single projected cell. Compute its contribution q by this table and then cap it at 1 for w=5 or 5 for w=6.

| Separation r | 0…51 | 52 | 53…63 | 64…70 | 71…255 |
|---|---:|---:|---:|---:|---:|
| q before the cap | 0 | 1 | 2 | r−61 | 10 |

Then **2D ≥ 13,066 − 10w + Σq**. Different weights provide separate inequalities. The contributions for different weights must not be added together. The result follows for arbitrary per-row choices of a valid witnessed contribution, so maximizing each row individually is allowed.

## Proof

Use the [weighted translation filtration](WEIGHTED.md) with degree budget 1023+w. The usual row extraction at index i asks for an ordinary separation of 91−10i, truncated below at zero. To charge q on this row we ask for 91+q−10i. Put j=i+1 and let r be the requested nonnegative separation.

The general translation argument works when max(j,2(j−w))r≤255. Otherwise, a [finite arithmetic lemma](ResidueMove.lean) shows q>0, j≤8, and j≤w when the flag is ignored. It also shows that r is at most 51+q for q≤2 or 61+q for q≥3. Only i≤10 needs checking, since all later requests are zero. Choose the two projected-equal bytes witnessing this contribution.

Their difference in the main lane is a multiple of 8. Over the two-element field the difference operator for a step of 8 is the eighth power of the unit difference operator. The same degree lower bound holds for a multiple of 8 by telescoping. If the flag also changes, its derivative costs w units, sufficient because j≤w. Translating by this single witnessed pair therefore gives the desired approximation. The requested separations decrease in i, so taking the first successful evaluation and adding the preceding approximation preserves the required support. The row prices now sum to 256·91+Σq, with at most 10(1023+w) deducted for the degree spent.

[Extraction](ResidueFee.lean) · [Accumulation](ResidueBound.lean) · [Modular projection](ResidueByte.lean) · [Arbitrary grades](ResidueScale.lean) · [Raw integer tables and clipping negative decoder outputs to zero](ResidueRaw.lean) · [Four tests and the combined theorem](ResidueTest.lean)

The clipping in the proof only transfers an assumed upper bound to a natural-valued decoder. It cannot increase the error because the true sum is nonnegative. The statement for arbitrary integer decoders does not require any clipping step in the hardware.
