# Finite-group sum registers and compressed Pearson matching

Two research artifacts with Lean 4 proofs, executable reference algorithms and reproducible tests. The full mathematical notes are in Chinese. These results have not been peer reviewed.

## Reproduce both projects

Use a clean checkout, a POSIX shell, Lean **4.19.0** and Python **3.10+**. The root `lean-toolchain` selects the matching compiler for elan. The default tests use only Lean Std and the Python standard library.

```sh
sh verify.sh
```

The script verifies both SHA-256 manifests, builds the Lean modules in fresh temporary directories with warnings treated as errors, compares 680 axiom dependency reports against the included logs, and reruns the integer tests. A dependency report can use `propext`, `Classical.choice` and `Quot.sound`. The counts describe the checks performed, not a count of independent results.

To include the MATLAB interface tests, use `RUN_MATLAB=1 sh verify.sh`. MATLAB must have a working Python interface. Set `LEAN` or `MATLAB` to specify the corresponding executable. Optional synthesis and machine-specific timing experiments have separate scripts in the two project directories. Timings are examples for the stated synthetic workloads. Absolute times and speedups can differ across machines. The manifests cover the research files, so use the individual project scripts if deliberately editing the sources.

## 1. Approximate summation in one finite abelian group

Each of t input positions uses its own table to encode an integer. Only the group sum is observed. Error is the maximum absolute error in recovering the ordinary sum over all input tuples.

* For 256 byte inputs, a budget of 2,048 states permits minimum error **3,596** with arbitrary tables, decoder and choice of finite abelian group. Error **3,968** is optimal throughout 1,793–1,880 states. The classification of all optimal tables extends through 1,879 states.
* For byte inputs and t≥2, suppose each table uses a common group direction, independent translations and a scalar image covering every integer from zero to its maximum, with those endpoints attained at inputs 0 and 255. Interior order is unrestricted. For 7t+1≤M≤8t+1 the minimum error over M-state schemes with arbitrary decoding is **⌈min{31t,28t+24(8t+1−M)}/2⌉**.
* These hypotheses matter. For error at most 3,967 the unrestricted 256-input problem still has a state-count interval of 1,881–2,018. Logic mapping data do not establish silicon area, timing or power.

[Model and reproduction](abelian-register/README.md) · [Classification](abelian-register/RIGIDITY_GRID.md) · [Interval theorem](abelian-register/INTERVAL.md) · [Lean frontier](abelian-register/IntervalExact.lean) · [Group reduction](abelian-register/IntervalGroup.lean) · [Build log](abelian-register/core.log)

## 2. Exact interval reporting for compressed sliding Pearson correlation

Two integer sequences are given as arithmetic-progression segments, with jumps allowed. Return every maximal interval of starts whose correlation strictly exceeds a threshold. Take at most R segments in total, a fixed template length W, and a text length allowed to vary from W to 2W. Assume nonconstant windows and template, a ratio at most 2^(H−1) between the largest and smallest centered window norms, and distance at least 1/G from the threshold at every start.

For integer R≥16, W≥4, H≥1 and G≥5, the worst number of intervals is

    Θ(min{W, R², RG², RG√H}).

The lower bound holds at threshold zero, including the constant-energy case H=1. A randomized search with certified answers matches this expression up to the input term and logarithmic factors under the stated exact convolution cost model. The proof uses a theoretical choice of algorithms. The executable version uses trial budgets and an exact fallback. A separate theorem gives the tight exponent 1/6 for increments restricted to 3, 4 and 5.

[Model and usage](monotone-pearson/README.md) · [Joint bound](monotone-pearson/JOINT.md) · [Variation proof](monotone-pearson/VARIATION.md) · [Search and proof scope](monotone-pearson/BOX.md) · [Lean witness](monotone-pearson/CoherentSharp.lean) · [Path certificate](monotone-pearson/BoxCertificate.lean) · [Timing and controls](monotone-pearson/MEASUREMENTS.md) · [Build log](monotone-pearson/verification.log)

**Scope of verification.** The formal developments cover the stated register theorems and core Pearson constructions, identities and certificates. The global variation estimates, the complete amortized search analysis, padding the joint witness to every larger template length and the equivalence of the programs to the mathematical models include written arguments or tests. The Lean build does not certify the implementation or establish priority.

## Related work

The register model relates to [distributed functional scalar quantization](https://arxiv.org/abs/0811.3617), [linear sketches under modular updates](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CCC.2019.13) and [critical pairs in abelian groups](https://arxiv.org/abs/math/0508179). The specific objectives here are finite state budgets, worst-case error and encoder structure.

The sequence results build on problems also studied in [normalized template matching](https://publikationen.bibliothek.kit.edu/1000123150), [MASS](https://www.cs.unm.edu/~mueen/FastestSimilaritySearch.html), [compressed text convolution](https://arxiv.org/abs/1303.3945), [sparse nonnegative convolution](https://arxiv.org/abs/2107.07625) and [approximate sparse recovery](https://arxiv.org/abs/2306.02381). Related recent work on [approximate Hamming distances](https://arxiv.org/abs/2612.08411) uses a different matching criterion. Here the object of study is exact reporting of Pearson threshold intervals and its dependence on the gap and window norms.
