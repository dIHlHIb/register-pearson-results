# Weighted finite differences for narrow registers

Every input belongs to {0,…,N}. Each of the t rows may write to every lane, using arbitrary unrelated maps. Lane widths bᵢ mean independent addition modulo 2^bᵢ. The receiver maps the final tuple to an integer estimate of the ordinary sum. D is a worst-case absolute error guarantee. All results here allow wraps and arbitrary decoding except for the explicitly separate [affine readout theorem](READOUT.md).

## Which 11-bit split is best?

With t=256 and N=255, the single lane has optimum 3,596 by the [byte theorem](FRONTIER.md). If at least two lanes of positive width are required, **10+1 uniquely minimizes optimal error**, up to permutation. With completely unrestricted encoders and decoding its exact value is open. A [sparse constraint on 518 cells](SPARSE.md) gives the exact value 6,527 even with arbitrary lookup. All six remaining intervals for these input parameters are shown below.

| Layout | Necessary D | Achievable D | Difference |
|---|---:|---:|---:|
| 10+1 | 6,518 | 6,527 | 9 |
| 9+2 | 10,792 | 10,858 | 66 |
| 9+1+1 | 10,825 | 10,859 | 34 |
| 8+3 | 16,064 | 16,096 | 32 |
| 8+2+1 | 16,142 | 16,160 | 18 |
| 8+1+1+1 | 16,171 | 16,192 | 21 |

The three intervals with largest width 8 are disjoint. The two with largest width 9 overlap. In the other 49 partitions the widest lane has at most 7 bits, so K=Σ(2^bᵢ−1)≤142 and the [dense formula](LANES.md) applies, giving at least 23,552. Including the single lane, 50 of the 56 unordered partitions have exact answers. [Separation with the widest lane placed first](WeightBest.lean) · [Two-scale constructions](LayerByte.lean) · [Three disjoint intervals](QuadExact.lean) · [Independent partition enumeration](check_exponent.py)

There are two additional exact regimes beyond that formula. Both hold at arbitrary bit widths.

* With two lanes a≥b, let p=2^a−1 and q=2^b−1. At t=p the optimum is **⌈((p−q)⌊N/2⌋+q⌊N/4⌋)/2⌉** for every N. For example at t=255, N=255, widths 8+3 the optimum is 15,969. [Two-lane proof](QuadExact.lean)
* With a main lane of odd width a and a single auxiliary bit, let 3t=2^a+1. If N modulo 12 is outside {4,5,8}, the optimum is **⌈t⌊N/4⌋/2⌉**. This includes all N=2^k−1. For t=171 bytes in 9+1 bits the optimum is 5,387. [Proof including the residue conditions](WeightThird.lean)

Run `python3 -B lanes.py 255 256 10 1` or `python3 -B lanes.py 255 171 9 1`. The weight certificate gives the rounded bound, intercept C, price P, weight w and method. Bounds need not be tight. Only the original lane capacities are charged. These statements concern error, with no inference about area, delay or power.

### Relating the two models

The interval above uses the finite layout formulation throughout. The sparse and affine restrictions are separately proved in the Readout model. A 10+1 row table gives a Readout row by lifting the first residue to 0 through 1,023 and reading the second residue as a bit. In the other direction reduce each integer entry modulo 1,024. The sum of the first coordinates reduces to the same residue and addition of the bits is XOR. For unrestricted decoding, clipping any signed output to the range of possible sums never increases absolute error. This identification is a mathematical observation outside the formal development. Clipping need not preserve the special affine decoder form.

## 1. Three price inequalities

Use a main lane of size E=2^a. Write k for the sum of capacities 2^b−1 of all auxiliary lanes. Let w be a positive integer. For each nonnegative integer i define a guaranteed separation r(i) by one of these rules.

| Case | r(i) | Budget L |
|---|---|---|
| One auxiliary bit | ⌊N/max(i+1, 2(i+1−w))⌋ | E−1+w |
| Any auxiliary lanes | ⌊N/(i+1)⌋ for i<2w, then 0 | E−1+wk |
| m lanes in all | N, ⌊N/2⌋, ⌊N/(m+2)⌋, then 0 | K |

For every C,P≥0 integral with C≤r(i)+Pi for all i,

    2D ≥ tC − PL.

[One bit](WeightLane.lean) · [Any auxiliary lanes](WeightWide.lean) · [Quadratic rule](QuadCost.lean)

For 10+1 take w=3, P=10, C=91. Through i=9 the guaranteed separations are 255, 127, 85, 63, 51, 42, 31, 25, 21, 18. This gives 2D≥256·91−10·1026=13,036. The same prices give 2D≥91t−10(2^a+2) for arbitrary main width. For 9+2 and 9+1+1 use the second rule with w=3, P=22, C=129. The third rule with P=⌊N/2⌋−⌊N/(m+2)⌋ and C=⌊N/2⌋+P gives the three lower bounds at width 8.

## 2. The translation rank argument

Work with Boolean functions on the register group, with XOR as addition. Denote translation by T and difference by Δ=1+T. Write X for a difference along the main generator and Y for any single auxiliary difference. The differences commute, X^E=0 by repeated squaring, and any product of more than k auxiliary differences vanishes by the [lane calculation](ParityLayout.lean). Thus every product with total weight exceeding E−1+wk vanishes when X costs one and Y costs w.

Suppose F(0)=1. If the span of translates of F has dimension at most d, then for any row encoder e and r with dr≤N some x≥y+r satisfies F(e(x)−e(y))=1. Otherwise the evaluation matrix on 0,r,…,dr is triangular with diagonal ones and rank d+1. In Lean this is stated using triangular families, without choosing bases. [Boolean operations](WeightBool.lean) · [Elimination](WeightChain.lean)

Here is the rank estimate. Suppose X^j F=0, all X^k′ YF=0 and all Y′YF=0. Then the rank is at most **max(j,2k′)**. Choose a longest nonzero auxiliary derivative A=Y₀F, of X-length l≤k′. Take l=0 if they all vanish. Among auxiliary-invariant functions the space killed by X^l has dimension at most l, since the kernel of X consists of constants there. The successive derivatives of A span this space. For an element BF of the translation span, where B commutes with translations and is linear, consider BA. The image has dimension at most l. In the kernel, B kills every YF and also X^s F for s=max(j−l,l), since all of them are auxiliary-invariant and killed by X^l. So this kernel has dimension at most s. The bound follows from l+s≤max(j,2k′). [Full proof](WeightRank.lean)

For one auxiliary bit the double derivative vanishes identically. For a function of weighted degree <j use k′=max(0,j−w). With multiple auxiliary lanes and j≤2w, all double auxiliary derivatives vanish as well and the rank is at most j. For the third rule, a function of degree at most two has translates differing from one another by functions of degree at most one. A degree-one function is determined by its value at zero and its m generator differences, each constant. Thus the quadratic translation rank is at most m+2. [Generator tests](QuadAxes.lean) · [Quadratic rank](QuadRank.lean)

## 3. Turning rank into a collision

Start with F the indicator of zero. After d units of degree have been spent, all derivatives of weight greater than L−d kill F. For a single row let Aᵢ₊₁ approximate F by combinations of translates T_{e(x)−e(y)} F with x−y≥r(i). The difference F+Aᵢ₊₁ must have spent at least d+i+1 units. To see existence, quotient by the functions that have already spent that much. If F is outside the span of those translates, choose a linear functional φ separating it from the span. Then z↦φ(T_z F) equals one at zero, vanishes on all the specified differences and has weighted degree below i+1. This contradicts the rank calculation. When r(i)=0 use the identity. [Separation](WeightForce.lean) · [Multiple lanes](WeightPanel.lean)

Take A₀=0 and the first i for which Aᵢ₊₁(0)=1. The function Aᵢ₊₁+Aᵢ still equals one at zero, spends at least d+i units, and its support is covered by the translates for gaps ≥r(i), since the gap schedule is decreasing. Repeat on the remaining rows. The final degree spent is at most L. Tracing support backwards yields actual input pairs with equal register messages and ordinary separation at least Σr(i). Summing the price inequalities proves the claim. [Extraction](WeightDrop.lean) · [Collision](WeightCost.lean) · [Clipped schedule](WeightCut.lean)

The broader use of nilpotence and polynomial methods in finite group algebras has substantial prior literature, including [Petrov](https://arxiv.org/abs/1606.03256). The questions to compare here are the rank bounds with weighted auxiliary directions, the per-row extraction for ordinary error and the resulting register optima. No priority claim follows from the Lean proofs.

## 4. Matching constructions

A bank of lanes can count K independently assignable binary contributions exactly. Give a row a coarse slots at value u and b fine slots at value v, in disjoint banks. On input x send y=min(⌊x/u⌋,a), followed by z=min(⌊(x−uy)/v⌋,b). The residual is nonnegative and at most

    max(v−1, u−vb−1, N−ua−vb).

Use unary slots for y,z, sum the two scaled counts and add the midpoint of the total residual interval. [Arbitrary row capacities](LayerRows.lean) · [Summation](LayerBands.lean) · [Combining banks](LayerSplit.lean)

For the two-lane formula take u=⌊N/2⌋+1, v=⌊N/4⌋+1 and one coarse slot per row, with one fine slot on q rows. The quadratic lower bound is equal. For the odd-width family use three labels above zero on each row, a common gain ⌊N/4⌋+1 and the [flag construction](FlagLift.lean) on one row at threshold two. The single-bit price takes w=2, P=⌊N/4⌋−⌊N/6⌋ (use P=1 for N=6,7) and C=⌊N/4⌋+3P.

[Row-dependent prices](RESIDUES.md) give stronger bounds when the low three main bits fail to separate distant byte values. They apply to individual proposed tables.

The calculator also tests [mixed caps with flags](WeightMixed.lean). It searches positive integer prices and weights 1…12. For fixed weight the best guaranteed unrounded separation is concave in the price. The minimum of ⌊N/(i+1)⌋+Pi is attained by testing the two positive denominators nearest √(N/P), since one can minimize before rounding down. The program tests a finite family of layered plans, so a displayed upper bound can sometimes be improved. [Regression data](exponent_checks.json) include exhaustive small groups, all 56 partitions, two families of equalities and test vectors for the six open layouts.
