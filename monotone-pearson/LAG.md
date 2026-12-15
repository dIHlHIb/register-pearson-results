# Exact search by period-two differences

[Python](lag_two.py) · [Lean lemmas](LagTwo.lean) · [Oracle tests](lag_checks.json) · [Local timings](lag_timing.json) · [Benchmark](bench_lag.py)

A period-two *answer* can follow from a [margin assumption](RADICALS.md). Here a different use of period two gives an exact search on arbitrary integer ramps. It exploits near cancellation in the *input*. The output can be irregular. No margin assumption or supplied variance floor is needed.

## 1. Algorithm and cost

The text x and template y have lengths N and W≤N. Each is a list of disjoint arithmetic pieces (length, first value, step), with r and s pieces. Let n=N−W. Define

    e(t) = x(t+3)−x(t+2)−x(t+1)+x(t)    for 0≤t<N−3.

Call a nonzero location a defect. An affine trend plus a period-two oscillation has no defects in its interior. Let Z count pairs of a defect t and a template piece [k,k+m) for which some integer start i satisfies 0≤i≤n−3 and k≤t−i<k+m. Let K count maximal passing intervals.

**Claim.** For any rational threshold in [−1,1], [the algorithm](lag_two.py) computes all strictly passing intervals in order, with constant windows failing, in

    (r+s+Z+K) · poly(b)

bit operations, where b bounds the bit sizes of the lengths, input values, steps and threshold numerator and denominator. The event array needs O(r+s+Z) integers apart from the output. The optional cap raises `PairLimit` before processing an excess pair, allowing a caller to choose another exact method. There is no cap by default.

**Sparse data.** The second backward difference of a zero-padded ramp is supported on at most four positions. The sum of this difference at t+2 and t+3 is e(t). Accumulate and discard zeros after combining all pieces, excluding padded positions. Hence there are at most 8r defects even for a general text. Redundant input boundaries can increase the cost. Defects depend on the samples alone.

**Event sweep.** Let C(i)=Σⱼ x(i+j)y(j) and D(i)=C(i+2)−C(i). Then

    D(i+1)−D(i) = Σⱼ e(i+j)y(j).

A defect and a ramp y(k+u)=a+du contribute e(t)·(a+d(t−k)−di) to this sum on the integer interval

    [max(0,t−k−m+1), min(n−2,t−k+1)).

Insert two events for the endpoint changes of intercept and slope. Binary search locates the first overlapping ramp for each defect. Following the ramp list visits exactly the intersecting pieces. Include text boundaries and the same boundaries shifted by −W as extra cuts, so each prefix used for window statistics stays on one polynomial. The table has O(r+Z+1) entries and sorting and binary searches cost a factor polynomial in b.

**Local reconstruction.** Seed up to the first three C values by direct compressed merges. On a cell starting at L suppose the local right-hand side is a+bi at relative index i, and let d=D(L). Summing once gives D(L+i)=d+ia+b i(i−1)/2. For ε in {0,1}, summing on one parity gives

    C(L+2j+ε) = C(L+ε) + jd + a j(j−1+ε)
                           + b j(j−1)(4j−5+6ε)/6.

The quotient is an integer. At a cut move both starting values and d forward by evaluation. The last two or three starts may lack a forward residual. Evaluating C at index i uses residuals only up to i−3. Carrying dummy values past the last start never affects an answer. [Lean](LagTwo.lean) checks the sparse identity, its transfer to dot products, both summations and the cubic formula.

**Thresholding.** On each parity, the centered dot numerator is cubic at most. The window sum and sum of squares have degrees at most two and three, so the centered variance numerator has degree at most four. For threshold p/q, write C₀ for W times the centered dot and X,Y for W times the two centered squared norms. It suffices to test signs of C₀ and q²C₀²−p²XY, the latter of degree at most six. For nonnegative thresholds require both strictly positive. For negative thresholds reject when C₀≤0 and the second expression is nonnegative. This rejects constant windows too. Constant templates are handled at entry.

At most seven evaluations identify the required polynomials or cover a shorter cell. The [integer interval routine](pwl_variance.py) recursively finds the sign changes of the forward difference and binary searches the resulting monotone ranges. Its degree is bounded, so this costs poly(b) per cell even for a very long cell. Interlace the two parity lists. Whenever both pass, output the entire interval directly. Where exactly one passes, each interior passing site is a separate output interval. Only a bounded number of sites per parity block can merge across its ends. This charges enumeration to K plus the number of cells.

**Effect of the filter.** Z is at most 8rs and can have product order. It can also vanish when both signals require many ramps. For example, an alternating binary text of length 4m and alternating binary template of length 2m each need linearly many disjoint ramps. Their second differences have linearly many nonzeros and a quadratic number of pairs in the older [all-pairs sweep](ramp_match.py). The new residual is identically zero on the valid range. Its time on this family is linear up to bit factors, including the output. This comparison concerns the two implementations. Other specialized techniques are possible.

Forward differences and sparse correlation have a long history, including [Clifford, Kociumaka and Porat, Section 3](https://arxiv.org/pdf/1708.05223#page=6) for string matching. The present derivation combines a mixed lag-one and lag-two difference with clipping to the valid starts, polynomial Pearson tests on the two parities and interval output. The [earlier periodicity result](PERIOD.md) instead tests a common period on slices of step data. These comparisons do not establish priority.

## 2. Measurements and limitations

Run `python3 -B bench_lag.py` from this directory. Times below are medians in milliseconds on a single Apple M4 CPU thread with low scheduling priority. Input generation and the warmup are excluded. The four methods rotate order over five runs and produce exactly the same 166 intervals on the [five-start example](forcing_checks.json) with W=2⁴⁰, 1,495 text pieces, 1,000 template pieces and 331 starts. No method expands the text.

| Python method | Extra information | Median ms |
|---|---|---:|
| Two comparisons after certification | External margin promise | 3.89 |
| Mixed differences | None | 5.26 |
| Direct compressed dot at each start | None | 240.99 |
| All pairs of second differences | None | 1921.52 |

The new exact method processes eight defects, eight intersecting pairs and 166 cells. It is about 46 times as fast as the direct compressed scan **on this constructed input**. The comparisons do not measure a dense FFT, a native implementation or real device data. The promised test does not verify its precondition inside the timed call. The separate oracle checks it for this input.

The noise experiment fixes W=4096, 337 starts and 128 template ramps. It replaces a seeded subset of 2,216 alternating pairs in the text with integer ramps. At full replacement Z grows to 46,211. The mixed algorithm takes 17.44 ms compared with 4.66 ms before replacement. The direct times are 217.68 and 184.75 ms. On dense singleton ramps with W=600 and just five starts, direct evaluation wins by 1.30 to 1.64 ms. The [raw results](lag_timing.json) include all six short horizons. A cheap direct calculation is sensible for very few starts.

The deterministic [test program](check_lag.py) compares 101,194 individual decisions with dense integer arithmetic, verifies 20,433 raw dot products from the cubics, and compares against the all-pairs solver on windows with lengths above 2⁵⁸/2. It includes signed thresholds, equality, constant windows, 200-bit inputs and cap exhaustion. Lean does not verify the event table construction, root isolation routine, interlacing code or Python execution.
