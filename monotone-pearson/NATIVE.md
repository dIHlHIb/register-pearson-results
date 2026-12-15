# Exact integer step matching in C++ and MATLAB

The [standalone routine](native_step.hpp) and [MEX interface](stepIntervals.cpp) report maximal intervals with Pearson correlation **strictly above** a signed rational threshold. The fast path accepts integer step signals. Both constant windows and a constant template give no matches. The C++ interval endpoints are zero-based and inclusive. MATLAB endpoints are one-based and inclusive.

## Run

The default verification needs Lean and Python only. At the repository root use `RUN_NATIVE=1 sh verify.sh` to also compile and test C++ with a C++17 compiler supporting `__int128` and `__builtin_ctzll`, for example Clang or GCC. Use `RUN_NATIVE=1 RUN_MATLAB=1 sh verify.sh` for both interfaces. The MATLAB check needs a compatible MEX compiler and working Python integration. It builds the MEX binary in a temporary directory.

For direct use in MATLAB, run the following in the `monotone-pearson` directory.

```matlab
mex('-R2018a','-O','CXXFLAGS=$CXXFLAGS -std=c++17','stepIntervals.cpp')
x = int64([4 1 0; 4 2 0; 4 1 0]);
y = int64([2 2 0; 2 1 0]);
ranges = stepIntervals(x, y, int64(1), int64(2))
```

Each row gives length, level and zero increment. Request one output. Both signals must be nonempty, all lengths positive, total text length N at most 2³⁶, pattern length W at most N, levels between −1024 and 1024, and (r+1)(s+1)≤2²⁰ for the two row counts. For threshold p/q require |p|≤q≤10⁶ and q>0. The MEX rejects unsupported inputs. The original [MATLAB function](pwlPearsonMatches.m) remains available for general arithmetic segments and larger integers.

## Computation

Write C=W·dot−SₓSᵧ, X=W·Fₓ−Sₓ² and Y=W·Fᵧ−Sᵧ² using sums S and sums of squares F. A pair of jumps at a and b contributes minus the product of their heights to the second difference at lag a−b, with both signals extended by zero. The sum and square sum use the two window boundaries. The moments dot, Sₓ and Fₓ vary affinely between changes. The template stays fixed. In particular C is affine, X is concave and Y is constant.

For p≥0 evaluate the convex expression max(qC,0)²−p²XY. Positive scores give matches. For p<0 use max(−qC,0)²−p²XY and take the complement of the nonnegative scores. This sign choice handles both exact ties and constant windows. Two failing endpoints discard a cell. For two passing endpoints, compare successive scores to find a minimum. A failing minimum separates two outer passing intervals. Binary search locates each transition. Finally merge touching intervals. [StepSweep](StepSweep.lean) proves the difference identities, [DriftCell](DriftCell.lean) the convexity and sign rules, and [CellSearch](CellSearch.lean) the integer binary search for a sublevel interval. The theorem uses a reversed index for the right boundary. The C++ implementation also skips unnecessary searches and uses specialized arithmetic. Its machine behavior is checked by tests.

* When N−W>4096(r+1), sort jump events and integrate them. This is the reference compressed path.
* Otherwise keep one cursor into ordered text jumps for each template jump and boundary. At lag zero, sum the areas of text runs under each template run. The initial dot slope is the sum of the current text values at template jumps times the negated jumps. Integrate further changes in blocks of 1024 lags. Skip empty gaps by restarting from the smallest pending lag. A bitmap orders the occupied positions, including simultaneous events. For small operands, reuse the shared endpoint of adjacent cells.
* When the small-operand test below holds, N−W≤2²⁰ and N−W≤3(r+1)(s+1) within the cursor path, accumulate the dot changes in a direct histogram and check each start. These dispatch constants are engineering choices. They give no guarantee of selecting the fastest method.

The tiled computation visits at most 1+⌊(N−W)/1024⌋ blocks. Within its dispatch bound the cursor scans cost O((r+1)(s+1)), including scans over inactive columns. The histogram path also takes linear work in this product. The sorted path costs at most O(P log(2+P)) for P=(r+1)(s+1), plus the searches. Each searched cell costs O(log(2+N−W)) score evaluations. The two-dimensional [periodic method](PERIOD.md) is separate and can handle much larger lengths.

Using run pairs for second differences is established in [Gawrychowski and Uznański, equation (2) and the following second difference](https://arxiv.org/pdf/1704.01311) for indicator correlations. [Willms](https://arxiv.org/abs/1206.4572) relates binary autocorrelation to runs. The experiments here concern an exact Pearson interval implementation with explicit controls. They do not establish priority for the event technique.

### Arithmetic limits

The sum of absolute dot slope changes is at most 2²⁰·2048²=2⁴². The boundary events for Fₓ and Sₓ satisfy the same bound. Their integrated initial values fit in signed 128 bits even before cancellation. True moments and their differences are bounded by 2⁵⁶ and 2⁵⁷, so subsequent integrations over actual affine cells fit in signed 64 bits. By Cauchy–Schwarz, |C|, X and Y are at most W²B², where B is the maximum absolute input level. Thus scaled comparison operands are below 2¹¹². Each product uses two 128-bit limbs. The sum of the cross terms of the 64-bit halves is below 2¹¹³. Comparing adjacent scores adds two unsigned products, still below 2²²⁵. For W²B² max(2,q)<2⁶³ the short path uses signed 64-bit operands and signed 128-bit products.

## Measured results

The [compiler comparison](native_bench.cpp) includes input validation and interval construction. Both dense controls reuse precomputed text prefix sums, window sums and variances. One evaluates template differences against shifted prefix arrays in cache-sized blocks. The other deposits all jump products into a dense histogram and scans the candidate starts. The adaptive routine starts directly from compressed runs on each call. No dense preprocessing is charged to either control in the query columns.

The [catalogue](CATALOG.md) provides the same twelve queries at each resolution. All times below are **microseconds per query** on an Apple M4, Apple Clang 21 with `-O3`, MATLAB R2026b in single-thread mode. For each input take the median of 13 rotating trials in C++ or 10 alternating trials in MATLAB, then the median of three separate runs, then the median across templates. Each preparation time is measured once per run and input. The MATLAB columns include argument passing and result transfer. The MEX uses the MATLAB compiler option `-O`. Compare timings within each interface because their build flags and call boundaries differ. Synthesis of the input tables and compilation are excluded.

| Resolution | Dense preparation | Adaptive C++ | Prefix C++ | Histogram C++ | Sorted C++ | MATLAB MEX | Original MATLAB entry |
|---|---:|---:|---:|---:|---:|---:|---:|
| 1 hour | 15.54 | 23.06 | 35.94 | 13.04 | 80.61 | 26.11 | 545.06 |
| 10 minutes | 87.25 | 20.86 | 186.38 | 54.00 | 86.15 | 23.39 | 420.05 |
| 1 minute | 1530.52 | 30.25 | 2070.92 | 520.25 | 93.48 | 34.44 | 379.97 |
| 1 millisecond | — | — | — | — | — | 106.49 | 6177.36 |

At one minute the ratio of median times against the faster prepared dense control is about 17.2. At hourly resolution the dense histogram is about 1.77 times faster. The millisecond text has 31,536,000,000 positions and fits the MEX bounds. The original entry there uses Python arbitrary precision, so the roughly 58-fold difference includes the precision and interface change. The dashes indicate unmeasured cases. The catalogue is a single sparse data source with self-matches.

### Crossover with run count

For reproducible random levels in −16…16 and random breakpoints, W=N/8 and threshold 1/2, each entry is the median of three cases of the faster dense query time divided by adaptive time. Values below 1 favor the dense method. A high fraction of these random queries have no hits. This experiment measures scanning cost.

| N | Text runs | 8 template runs | 32 | 128 |
|---:|---:|---:|---:|---:|
| 8,192 | 32 | 1.84 | 1.85 | 0.62 |
| 8,192 | 128 | 1.44 | 0.60 | 0.72 |
| 8,192 | 512 | 0.47 | 0.58 | 0.82 |
| 8,192 | 2048 | 0.50 | 0.73 | 0.89 |
| 65,536 | 32 | 24.00 | 9.60 | 2.90 |
| 65,536 | 128 | 6.92 | 3.32 | 1.08 |
| 65,536 | 512 | 3.16 | 1.05 | 0.63 |
| 65,536 | 2048 | 0.97 | 0.61 | 0.79 |
| 524,288 | 32 | 61.06 | 24.51 | 7.28 |
| 524,288 | 128 | 30.20 | 15.57 | 3.36 |
| 524,288 | 512 | 18.97 | 4.96 | 1.17 |
| 524,288 | 2048 | 5.44 | 1.65 | 0.61 |

[Raw C++ timings](native_timing.csv) · [Raw MATLAB timings](mex_timing.csv) · [Summary script](summarize_native.py) · [Checks](native_checks.json)

Run `python3 -B summarize_native.py` for the stored tables. To remeasure use `python3 -B check_native.py --benchmark` and `matlab -singleCompThread -batch "checkNative(true)"` three times each. The recorded timings precede a change to the untimed benchmark input parser and additional input assertions. The timed functions are unchanged. The stored CSV files prepend a run number to each numeric record. Absolute timings vary. [Correctness checks](check_native.py) cover 3,960 small cases with 23,442 starts by direct pairwise contrasts, 662 larger cases using a separate arbitrary-precision algorithm or an immediate boundary result, all 48 catalogue queries, eight rejection cases and five malformed input records followed by a valid query. Both dense controls are checked on 3,996 inputs. The tests also compare the adaptive path and full event sort. The sorting and adaptive paths share the score implementation.
