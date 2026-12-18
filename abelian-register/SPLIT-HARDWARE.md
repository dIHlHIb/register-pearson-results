# How many input bits must an optimal split register use?

The [dyadic theorem](DYADIC.md) gives exact error D=51t/2−1 on the group
C(4t) × C(2) for t a power of two at least 256. A static mask specifies the
input bits that determine the **final estimate** on all binary inputs.
Two inputs agreeing on the mask must have identical estimates. The
original encoder tables can depend on other bits. Replacing each input
locally by a fixed representative of its mask class preserves the result.
[Definition and reduction](ReadMask.lean)

## Exact support and local alphabets

The [support theorem](TapByte.lean) gives **6t+1**. At equality every
row uses bits 2…7 and exactly one also uses bit 1, with 0 the least
significant position. Subject to both optima, the [smallest sum of
local alphabet sizes](ByteCost.lean) is **5t+3**, even for summaries
that need only determine the final output in every context. See the
[proof guide](EXACT-TAPS.md) for the finite case and the general
argument. These objectives measure different costs from LUT count,
routing area and adaptive queries.

### Initial bound from omitted bits

For a row assign a charge according to its highest omitted bit.

| Highest omitted bit | Charge |
|---|---:|
| 6 or 7 | 33 |
| 3, 4 or 5 | 3 |
| 2 | 2 |
| 0, 1 or none | 0 |

At weight four and price nine the [rank bound](WEIGHTED.md) admits
a row intercept of 87 plus this charge. For an omitted bit j choose
pairs of byte values differing only in that bit. A lower endpoint and
its paired upper endpoint have the same encoded value. In the triangular
rank test this lets one measure forward gaps from an earlier **lower**
endpoint to a later **upper** endpoint. The [finite lists](WireCode.lean)
verify the needed gaps at each relevant rank. [Translation proof](WireCharge.lean)

Consequently 87t + total charge ≤ 2D + 9(4t+3), leaving a total charge
at most 25. Write A for the number of rows missing any of bits 2…7 and
B for those missing any of bits 3…7. Then B ≤ A and 2A+B ≤ 25, so
A+3B ≤ 32. This bounds the number of connections missing from the high
six bits. The matching leading coefficient follows from the explicit
gain-52 construction. [Bound](WireBound.lean) · [Theorem](WireExact.lean)

## Few connections force division by 52

On C(4t) × C(2), suppose t is a power of two at least 512 and at most 6t+s bits determine an optimal estimate,
where s ≥ 0 and 334+s < t. There is a choice of local tables using
only those bits that gives **exactly the same output on every input**
with the same decoder. In one common group coordinate system, subtract
each row's origin as in the [stability theorem](DYADIC.md).

* Outside at most 302 rows the main label is ⌊(x+c)/52⌋ for a row-specific
  c in {0,1,2,3,4}.
* Outside at most 334+s rows one can take **c=0 or 4**.

The proof has a short numerical step. At most s+32 low bits (positions
0 and 1) can be in the mask. Among the rows satisfying the common-gain
inequalities, some row therefore has q(100)=q(103). Also q(203) ≤ 3
since q(255)=4. If q(100) ≤ 1 compare 103 with 0. Otherwise compare
203 with 100. Either way the input gap is 103 and the label difference
is at most one. The common gain is at least 103−51=52, hence exactly
52. Now every retained row has integer residual x−52q(x) of range at
most 51, containing both 0 and 47. Its minimum is −c for 0 ≤ c ≤ 4,
which forces the division formula. Equality at 100 and 103 restricts
c to {0,4}. The bit coordinate itself may still vary.

[Gain](WireGrid.lean) · [Bit count](WireLocks.lean) · [Two shifts](WirePhases.lean) · [Equivalent implementation](WireStructure.lean)

At minimum support the [paired comparison argument](CutAxis.lean)
improves the exception counts above to **54** and **87**, respectively.
This stronger estimate enters the exact support proof.

## Six combinational examples at t=256

All six designs attain the exact split-register error. The four balanced
implementations use the same 10-bit adder tree, one flag and a 16-bit
report. For the gain-51 pair put u=⌊x/51⌋. Row zero sends
u modulo three and flag [u≥3]. Row one sends u. The other 254 rows send
min(u,4), with the optional rounding of x down to an even value first.
Decode as 51 times the main sum plus 153 times the flag plus 6,527.

For gain 52 row zero sends q=min(⌊x/52⌋,3) with flag [x−52q≥50].
Other rows send ⌊(x+c)/52⌋ for c=0 or 4. Decode as 52 times the main
sum plus 50 times the flag plus 6,527−255c. Increasing c shifts both
residual extremes by −c per ordinary row. In every example the main sum
is at most 1,023 and the signed error extrema are −6,527 and +6,527.

| Top | Ordinary encoding | Input bits | LUT4 count | LUT depth |
|---|---|---:|---:|---:|
| split51 | clipped gain 51 | 2,048 | 5,079 | 26 |
| rounded51 | even input, clipped gain 51 | 1,794 | 4,332 | 26 |
| split52 | c=0 | 1,537 | 4,053 | 25 |
| phased52 | c=4 | 1,537 | 4,052 | 24 |
| direct52 | c=0, compressor | 1,537 | 2,637 | 20 |
| direct4 | c=4, compressor | 1,537 | 2,641 | 20 |

The last two columns use YoWASP Yosys 0.71 with
`synth -flatten -top TOP -lut 4`. The two compressor implementations
use the same row formulas as split52 and phased52. The compressor adds the high two
input bits and a one-bit correction as separate terms. Before remapping,
direct52 has 2,370 LUT4s at depth 28 and direct4 has 2,362 at depth 27.
The optional register cut holds 11 bits, with depths 17 and 15 on
the two sides. These are logic levels. No device, clock constraint,
placement, power or routed timing is modeled.

Remapping direct52 uses 34.9% fewer LUTs than remapping split52 in this
run. The difference between the two shifts is small. The independent
[compressor baselines](counter_remap.json) use 4,142 LUTs at depth 18
for the exact sum, 1,557 at depth 15 for a shift (error 3,968), and
3,936 at depth 22 for fast29 (error 3,596). **Without the split
constraint, the simple shift beats both new designs on mapped count,
depth and error.** The measurements test the cost of a fixed group
layout. They do not establish an advantage for splitting a register.

### Why three LUT4s for the isolated correction?

For e in {0,1} put u=⌊x/4⌋. The correction is
⌊(u+e)/13⌋−⌊u/16⌋. [Lean](Correction52.lean) checks both three-table
circuits for all 256 inputs. It also checks a lower bound for arbitrary
single-output LUT4s, constants and free wires. With at most two gates,
pad the first gate to four distinct input positions and the final gate
to one intermediate bit plus three direct positions. A function using
just one LUT fits this model by forwarding the first gate. Fix irrelevant
low bits to zero. For each of 15 × 20 mask pairs, comparisons with identical direct wires
force a separation at the first gate. Either the gate would have to
distinguish identical masked inputs, or three inputs would require
pairwise distinct Boolean outputs. Both are impossible.
The bound applies to the isolated correction, not a whole quotient
circuit or a compressor that can share gates across terms.

## Reproduction and trust boundary

From the repository root, run `sh verify.sh` for Lean and the portable
reference checks. For the six implementations, run
`RUN_YOSYS=1 sh verify.sh` with the matching Yosys build including ABC.
Set `YOSYS` to the executable path if necessary. Other builds may map
differently and fail an exact record comparison.

From this directory generate either version of a compressor top.
Replace direct52 by direct4 for the shifted circuit.

```sh
python3 -B fast_split.py --emit direct52 > direct52.v
python3 -B fast_split.py --emit direct52 --pipeline > direct52_pipe.v
```

1. The [balanced references](split_chips.py) check all 256 values per
   row and compute attainable extreme errors. The [compressor generator](fast_split.py)
   checks the weighted input contributions, the compressor identities
   and the report on every cut message. These are default tests.
2. For the balanced designs the [RTL checker](verify_split.py)
   verifies the interface, each leaf using only its designated byte,
   the flag, 255 distinct adders without reachable overflow, and the
   report cone on all 2,048 messages. For the compressors a separate
   [structural audit](check_counter_rtl.py) compares the generated gates
   and connections against elaborated RTL, including the optional
   [registered versions](direct_rtl.json).
3. [Mapped simulation](check_luts.py) samples 1,302 vectors per balanced
   top and 1,300 per compressor. In addition, [equivalence checks](split_cec.py)
   compare each mapped **combinational** JSON netlist, converted to BLIF,
   against a separate pre-ABC synthesis of the same RTL. The ABC miter
   simplifies to constant zero. Inverting report bit 8 gives constant
   one as a negative control. This checks the mapping step, not the original
   algorithm. No post-map sequential check is claimed.

Lean covers the mathematical optima and the isolated correction.
The correspondence and mapping checks trust Python, Yosys and ABC.
[Balanced RTL](split_tree.v) · [Elaboration](split_rtl.json) · [Balanced mapping](split_mapped.json) · [Compressor mapping](direct_map.json) · [Balanced miters](split_cec.txt) · [Compressor miters](direct_cec.json)
