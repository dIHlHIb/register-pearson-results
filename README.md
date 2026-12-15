# Finite-group sum registers and compressed Pearson matching

Two research artifacts with Lean 4 proofs, executable reference algorithms and reproducible tests. The sharp inverse theorem has a full English proof. Further mathematical notes are in Chinese. These results have not been peer reviewed.

## Reproduce both projects

Use a clean checkout, a POSIX shell, Lean **4.19.0** and Python **3.10+**. The root `lean-toolchain` selects the matching compiler for elan. The default tests use only Lean Std and the Python standard library.

```sh
sh verify.sh
```

The script verifies both SHA-256 manifests, builds the Lean modules in fresh temporary directories with warnings treated as errors, compares 893 axiom dependency reports against the included logs, and reruns the integer tests. A dependency report can use `propext`, `Classical.choice` and `Quot.sound`. The counts describe the checks performed, not a count of independent results.

To include the MATLAB interface tests, use `RUN_MATLAB=1 sh verify.sh`. MATLAB must have a working Python interface. Set `LEAN` or `MATLAB` to specify the corresponding executable. For the optional [compiled integer path](monotone-pearson/NATIVE.md) use `RUN_NATIVE=1 sh verify.sh` with a supported C++17 compiler, or `RUN_NATIVE=1 RUN_MATLAB=1 sh verify.sh` to include MEX. Optional synthesis and machine-specific timing experiments have separate scripts in the two project directories. Timings are examples for the stated synthetic workloads. Absolute times and speedups can differ across machines. The manifests cover the research files, so use the individual project scripts if deliberately editing the sources.

## 1. Approximate summation in one finite abelian group

Each of t input positions uses its own table to encode an integer. Only the group sum is observed. Error is the maximum absolute error in recovering the ordinary sum over all input tuples.

* For byte inputs, t≥96 and 7t+1≤M≤8t+1, the optimum is **⌈min{31t,28t+24(8t+1−M)}/2⌉**. For 256 bytes this gives 257 exact budgets. Error below 3,968 requires 2,018 states. [All optimal encoders](abelian-register/ENCODERS.md) are characterized at **every one of the 257 budgets**. The right endpoint allows a half-integer step with at most one exceptional row.
* For inputs in 0…N with N+1=s(s+1), s≥4, t≥3s+1 and (s−1)t+1≤M≤st+1, the optimum is **⌈min{st,(s−1)t+s(st+1−M)}/2⌉**. Both theorems allow arbitrary encoders and decoders and optimize over all abelian groups of the given order.
* Among estimates attaining the best worst-case error, the [minimum number of input bits determining the output](abelian-register/ReadUpper.lean) jumps from **768 to 1,893** when the budget goes from 2,017 to 2,018 states. At 2,048 states it is 2,043 out of 2,048 bits.
* The optimal 11-bit circuit for 256 bytes attains error 3,596. In a generic LUT4 mapping it uses 3,936 tables at depth 22 versus 4,142 at depth 18 for exact summation with the same generator. Optimality concerns error. These numbers do not establish silicon area, timing or power.

### Sharp inverse theorem for consecutive factors

Let the nonempty words in a finite abelian group have lengths mᵢ with total M≥2. From each word choose at most one consecutive factor. Suppose only the all-empty choice gives zero. Count the distinct sums, including zero. The first possible failure of the conclusion below occurs at exactly

    B = M + Σᵢ min(mᵢ,2) − 1     if any word has length at least three,
    B = 2M                        otherwise.

With fewer than B sums, all letters are positive multiples of one element, with coefficient total below its order, and the sums fill the corresponding interval of multiples starting at zero. Even arbitrary subsets give the same set of sums. For **every** length list an example in a group of order B has B sums and fails the conclusion. The second case recovers [Lev's unrestricted theorem](https://arxiv.org/abs/2110.01081).

**Structure at the boundary.** Put C = M + Σ min(mᵢ,2) and let H be the stabilizer of the sumset S. With **|S| < C** the sumset is always **H + {0,d,…,kd}**. Every shape can first violate this at C in any group with an element of order greater than 2C. If H is trivial, straightness holds throughout this range. With at least two words of length three or more, a failure of straightness below C forces a subgroup except for a pair of length-three words with identical factor sets and nine sums. Two copies of (4,9,4) modulo 12 realize the exception.

[Boundary proof and examples](abelian-register/BOUNDARY.md) · [Uniform theorem](abelian-register/BoundaryBlocks.lean) · [Sharpness](abelian-register/BoundaryExact.lean) · [Several long words](abelian-register/BoundaryClass.lean) · [One long word with free letters](abelian-register/BoundarySingle.lean)

[Full proof in English](abelian-register/ALL-LENGTHS.md) · [Critical-pair and grid lemmas](abelian-register/FACTORS.md) · [中文说明](abelian-register/SEGMENTS.md) · [Lean theorem and sharp examples](abelian-register/AllLengths.lean) · [Short words](abelian-register/ShortWords.lean)

[Model and reproduction](abelian-register/README.md) · [Frontiers and classification](abelian-register/FRONTIER.md) · [Interval theorem](abelian-register/INTERVAL.md) · [Byte proof](abelian-register/GridExact.lean) · [Infinite family](abelian-register/RectExact.lean) · [Endpoint proofs and counts](abelian-register/ENCODERS.md) · [Group reduction](abelian-register/IntervalGroup.lean) · [Build log](abelian-register/core.log)

## 2. Exact interval reporting for compressed sliding Pearson correlation

Two integer sequences are given as arithmetic-progression segments, with jumps allowed. Return every maximal interval of starts whose correlation strictly exceeds a threshold. Take at most R segments in total, a fixed template length W, and a text length allowed to vary from W to 2W. Assume nonconstant windows and template, a ratio at most 2^(H−1) between the largest and smallest centered window norms, and distance at least 1/G from the threshold at every start.

With [separate budgets](monotone-pearson/ASYMMETRIC.md) of r text pieces and s template pieces the sharp worst-case interval count is

    Θ(min{W, rs, rG², sHG², G√(rsH)}).

At threshold zero this holds for r≥8, s≥9, W≥4, H≥1, G≥5. For each fixed threshold strictly between −1 and 1, r,s,G must be sufficiently large depending on the threshold. The [template-only upper bound](monotone-pearson/AsymmetricUpper.lean) of O(sHG²) works for arbitrary text and even nonlinear monotone template pieces. The [zero-threshold lower bound](monotone-pearson/SeparateLower.lean) constructs integer step signals for the given budgets.

With a **combined** budget R≥16, W≥4, H≥1 and G≥5, the worst number at threshold zero is

    Θ(min{W, R², RG², RG√H}).

At threshold zero this includes the constant-energy case H=1. For **every fixed threshold −1<τ<1** the same order holds for all sufficiently large G depending on τ, even for piecewise constant integer inputs. Lower-bound constants can depend on τ. A randomized search with certified answers matches this expression up to the input term and logarithmic factors under the stated exact convolution cost model. The proof uses a theoretical choice of algorithms. The executable version uses trial budgets and an exact fallback. A separate theorem gives the tight exponent 1/6 for increments restricted to 3, 4 and 5.

For integer step signals, it suffices to find a common period of the text slices swept by the template jumps and endpoints. The three window moments can drift by constants each period. A two-dimensional convex integer search reports all K intervals in **(R + Λₚ + K) · poly(b)** bit operations, where Λₚ counts active jump pairs in the first period and b bounds input bit lengths. The [precise period convention and proof](monotone-pearson/PERIOD.md) cover short periods, aperiodic input, both threshold signs and constant windows.

* On two synthetic cases with W=10¹⁸, 2⁴⁰ possible starts, 1,546 input runs and threshold 0.9999, the MATLAB interface returns 65,536 intervals without drift and 768 with drift. Median times over eight rotated trials were 19.59 ms and 9.94 ms versus 222.90 ms and 222.33 ms for the corresponding full step sweeps with the same bulk transfer.
* On twelve 30-day queries derived from [USGS catalogue](https://earthquake.usgs.gov/fdsnws/event/1/) event times, the bounded native MATLAB path took a median 0.57 ms at one-minute resolution versus 10.17 ms for a dense prefix method and 19.69 ms for an FFT method. Both dense methods reused text preprocessing. Both were faster at hourly resolution. The [benchmark](monotone-pearson/CATALOG.md) gives the full comparison and assumptions.
* With two compiled controls on the same catalogue, the [adaptive C++ implementation](monotone-pearson/NATIVE.md) took **30.25 µs** per query at minute resolution versus **520.25 µs** for the faster prepared dense method. At hourly resolution the dense method was faster. The MATLAB MEX entry took **106.49 µs** at millisecond resolution on a text of 31,536,000,000 positions. The [formal binary search](monotone-pearson/CellSearch.lean) locates interval boundaries on a convex cell.

[Periodic sweeps](monotone-pearson/PERIOD.md) · [Convexity](monotone-pearson/DriftCell.lean) · [Integer solver](monotone-pearson/integer_cell.py) · [Fixed thresholds](monotone-pearson/POSITIVE.md) · [Integer construction](monotone-pearson/CarrierCertificate.lean) · [Step algorithm and benchmark](monotone-pearson/STEPS.md) · [Model and usage](monotone-pearson/README.md) · [Joint bound](monotone-pearson/JOINT.md) · [Variation proof](monotone-pearson/VARIATION.md) · [Search and proof scope](monotone-pearson/BOX.md) · [Lean witness](monotone-pearson/CoherentSharp.lean) · [Path certificate](monotone-pearson/BoxCertificate.lean) · [Timing and controls](monotone-pearson/MEASUREMENTS.md) · [Build log](monotone-pearson/verification.log)

**Scope of verification.** The formal developments cover the stated register theorems and core Pearson constructions, identities and certificates. The other variation bounds involving text compression, the complete amortized search analysis, the nonzero-threshold asymptotic calibration and rounding, the integer solver, and the equivalence of the programs to the mathematical models include written arguments or tests. The Lean build does not certify the implementation or establish priority.

## Related work

The register model relates to [distributed functional scalar quantization](https://arxiv.org/abs/0811.3617), [linear sketches under modular updates](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CCC.2019.13) and [critical pairs in abelian groups](https://arxiv.org/abs/math/0508179). The specific objectives here are finite state budgets, worst-case error and encoder structure.

The sequence results build on problems also studied in [normalized template matching](https://publikationen.bibliothek.kit.edu/1000123150), [MASS](https://www.cs.unm.edu/~mueen/FastestSimilaritySearch.html), [compressed text convolution](https://arxiv.org/abs/1303.3945), [sparse nonnegative convolution](https://arxiv.org/abs/2107.07625) and [approximate sparse recovery](https://arxiv.org/abs/2306.02381). Related recent work on [approximate Hamming distances](https://arxiv.org/abs/2612.08411) uses a different matching criterion. Here the object of study is exact reporting of Pearson threshold intervals and its dependence on the gap and window norms.
