# Width and size of read-once threshold programs

[Twelve-page working draft](output/pdf/Thresholds.pdf) · [Joint theorem](Tradeoff.lean) · [Gate generator](machine.py) · [Sample](majority14.json)

The results concern the number of reachable states in each layer, including the initial state and both final answers when reachable. The draft covers four optimization problems in the same model.

## One free weight

A deterministic program reads n = i + j + 2 bits in a fixed order. It must output zero at weights up to i and one at weights above i + 1. Different strings at the single free weight i + 1 may receive different answers. The transitions can depend on the position. A fixed initial state and a final Boolean decoder are part of the model.

Let A = min(i,j) + 2, B = max(i,j) + 2. Given a width cap w ≥ 1, put a = max(A − w, 0) and b = max(B − w, 0).

- A program exists exactly when ab + a + 1 ≤ w.
- Under a feasible cap the smallest sum of reachable state counts is AB + a. Count both the start and final layers.
- On 2m bits with a free tie, the minimum peak width is m + 2 − floor(sqrt(m + 1)). With a fixed tie the minimum is m + 1.

A width cap counts available state labels. It does not price the transition logic, the position index, or wiring. The programs are deterministic and exact on all required strings. No statistical assumption, fairness condition or uniform tie rule is imposed.

## Arbitrary delayed queries

For each pair (i,j), return zero if the number of ones is at most i and one if the number of zeros is at most j. Require i+j < n. All queries share the same transitions. A decoder is selected after the last bit.

Let U be the union of the inclusive rectangles [0,i] × [0,j]. The least total size is n+1+|U|, with |U| counting lattice points. Every minimizer has the same sequence of reachable layer sizes. [Family.lean](Family.lean) gives the lower bound, existence of the union height function, the exact cap condition for attaining minimum size, and the forced profile. [family.py](family.py) prints a minimum-size program, its profile, and one decoder per pair. Its reported peak is the peak at minimum size. A larger program can have smaller peak width.

## All width caps and query families

[Theorem 11](Pareto.lean) gives an exact decision recurrence for every integer size budget under a width cap. [pareto.py](pareto.py) minimizes size at any given width and returns an optimal set of transition tables and decoders, or reports infeasibility. For fixed width the running time is polynomial in the input length, with a degree that grows with width. The argument about complexity is in the draft. The Lean proof covers the mathematical recurrence and its equivalence to program existence.

For length 8 and queries (1,4) and (4,1), cap 3 is infeasible. Cap 4 permits a minimum size of 27. At cap 5 the minimum is 25. The first argument is the length, the second the width cap.

    python3 -B pareto.py 8 4 1,4 4,1

## Three available states

For a single pair of positive thresholds, a width-three solution exists exactly when n ≥ ij+2. The least size at this width is n+3+2ij. The excess over minimum size is (i−1)(j−1). For i=j=m and n=m²+2, a minimum-size solution needs peak width m+2. All positive m admit the three-state construction. In [Narrow.lean](Narrow.lean) the gates called Extend, Turn and Advance in the draft are named `turnN`, `turnE` and `east`, respectively. See [Narrow.lean](Narrow.lean) and [Separation.lean](Separation.lean).

## Reproduce the checks

Use Lean 4.19.0 with Std, Python 3.10 or later and a POSIX shell. With the toolchain installed, verification needs no network access or Python packages. Set LEAN to an absolute compiler path if needed.

    sh verify.sh
    python3 -B machine.py 6 6
    python3 -B machine.py 6 6 --cap 8
    python3 -B family.py 8 4,1 1,4

The script builds the 29 proof files with warnings treated as errors in a fresh directory. It checks 44 dependency reports against propext, Classical.choice and Quot.sound, reruns checks.py, families_check.py and check_pareto.py, compares their result files and recreates majority14.json. To check the distributed files independently, run shasum -a 256 -c SHA256SUMS.

The JSON arrays use zero-based indices. Start with q = 0. For each input bit in order, replace q by gates[t][q][bit]. Return decoder[q] for a single query, or decoders[query_index][q] for a family. Only reachable rows are present. In Lean the head of a list is the last gate applied. The semantic specification uses the same input order.

## Proof map

| Files | Contents |
| --- | --- |
| Paths, Census, Width | Two-path semantics, finite counts, lower bound per layer |
| Flow, Necessary | Propagation and integrated width lower bound |
| Routing, Compiler, Slim | Diagram semantics and construction of actual gates |
| Bands, Offset | Discrete areas, interval schedule and capacity |
| Exact, SizeLower, OptSize | Both tail orders, total lower bound and matching construction |
| Tradeoff, Fixed, Capacity | Joint optimum, root test, fixed tie rules and maximum even length |

The main entry points in namespace GridCost are exactWidth, tradeoff, rootWidth, majority, fixedLower, fixedTight, capacity and tenBits. The tradeoff statement assumes i ≤ j. Reflecting the input bits and complementing the decoder preserves size, so machine.py also accepts the opposite order.

The formal theorem constructs a program existentially. The executable implements the schedule separately. The checks use an interval dynamic program without the threshold formula for pruning, exhaustive small input tests, and min/max propagation on a larger generated grid. The draft discusses the interval reduction. These tests do not constitute a source-level proof of the Python code.

Additional proof modules include Envelope and AnyGap for arbitrary lengths, Boundary and Rigidity for the recurrence, JointBuild and Family for query families, Interior and Charge for width-dependent lower bounds, and Narrow and Separation for the three-state frontier. The three-state gates and row invariant reuse the companion width-three construction. The accounting of reachable states and the comparison against minimum-size solutions are proved here, with no external Lean imports beyond Std.

For the family checks, the verifier enumerates all 625 decreasing query regions of lengths 0 through 6. It compares all minimizing layer profiles in an independent interval dynamic program with the profile from family.py. The 245 additional width-capped cases have positive gap, including 70 width-three cases. The new cap search is checked against independent forward partitioning on 4,081 small region and cap combinations, including 1,832 infeasible ones, and 497 single-query cases. The forward check also recomputes the full example tables for lengths 8 and 10 and caps 1 through 8. Compression, Round and Pareto contain the proof of the constrained recurrence. In the draft’s backward step at time t, the triangular bound gives H(t) = 0. Each strict drop adds one run to the initial run.

## Draft

The PDF is included. To regenerate it independently, use ReportLab and set PAPER_FONTS to a folder holding the Georgia and Arial TrueType families named in paper.py. These fonts are not redistributed or needed for verification. The note makes no claim of priority or peer review.
