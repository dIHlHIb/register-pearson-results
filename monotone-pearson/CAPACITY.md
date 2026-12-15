# How many template pieces can an arbitrary curve require?

[Construction](trace_capacity.py) · [Checks](trace_capacity_checks.json) · [Energy-sensitive version](TRACES.md) · [Lean synthesis](TraceCapacity.lean) · [Boundary catalogue](TraceCatalogue.lean)

Consider N=n+1 samples p(0),…,p(n), with n≥1. Both the binary text and the length-W template are free to choose. All windows and the template must have positive centered energy. Require the Pearson scores to equal a+λp(i) with a common offset a and multiplier λ>0. No answer below charges for the description of the text. A constant-piece template uses a partition into nonempty constant runs. An arithmetic template may also have nonzero slope on each piece.

For integers A≥1 and samples in {0,…,A} let K(N,A) be the smallest piece budget that realizes every **nonconstant** such trace. The budget can be considered separately for each model. For long traces write K(∞,A)=sup over N of K(N,A). Put q=A+1, b=ceil(log₂ q), so b is the bit length of A.

| Model | K(∞,A) |
|---|---|
| Constant pieces and the same count of ones in every window | **b+1 exactly** |
| Arithmetic pieces and the same count in every window | **b or b+1**, with **b+1** necessary if q is a power of two |
| Arithmetic pieces with arbitrary nonconstant binary windows | between **max(1,b−1)** and **b+1** |

For finite N the last model satisfies **K(N,A)=Θ(min(N,log₂ q))** with absolute constants. This same order remains sufficient while keeping √k/(λ√M) within an absolute factor of the best possible per trace, by the [energy construction](TRACES.md). Here k counts allocated template pieces and M is the minimum centered window energy. The exact b+1 construction optimizes the piece count, with no contrast guarantee.

## 1. One signed column per boundary

The upper bound uses only the **largest step**, not the whole spread. Suppose |p(i+1)−p(i)|≤A for integer p, and set D=ceil(log₂(2A+1))=b+1. Take positive weights of total 2A using the binary expansion for [bounded integer columns](TRACES.md). Every integer in [0,2A] is a subset sum. In the expansion of A negate the weights selected, giving signed weights u₀,…,u_{D−1} of sum zero. Subset sums now cover every integer in [−A,A]. Indeed for a desired step d use the exclusive-or of the digit vectors of A+d and A. This gives bits z_j(i) such that

    p(i+1)−p(i)=Σ_j u_j z_j(i).

Use W=Dn and concatenate the D binary columns of length n. Append a copy of the first column, so all windows have equal counts. On the j-th length-n template run use height y_j=−Σ_{s≤j} u_s. Thus y_{D−1}=0. As the window advances by one, each run loses its leftmost bit and gains the bit at the next boundary. The dot product increment is

    Σ_j y_j (z_{j+1}(i)−z_j(i)) = Σ_j u_j z_j(i),

where z_D=z₀. Both centering and the Pearson denominator are common across shifts. A nonconstant output forces a nonconstant template and nonconstant windows. All values are integers before normalization. The template entries have magnitude at most A. In particular a ramp of any length with unit steps needs at most two constant pieces.

[TraceDigits](TraceDigits.lean), [TraceBoundary](TraceBoundary.lean), [TraceColumns](TraceColumns.lean) and [TraceCapacity](TraceCapacity.lean) check the column expansion, the signed conversion, the field layout, the step identity, the window counts and the exact integrated products. An alternative for large alphabets uses W=N and one one at the end of the first window, all other text bits zero. The reversed samples as template realize the raw products p(i) and cost at most ceil(N/2) arithmetic pieces by pairing adjacent samples. For unrestricted real p this latter bound is sharp in the worst case. For each fixed binary text, partition and W, centered templates lie in a space of dimension at most 2k−1. Dividing the window products by the fixed window norms is linear, the global scalar can be absorbed into the template, and the offset adds one dimension. Countably many spaces of dimension at most 2k<N cannot cover real N-space, by Lebesgue measure. This argument alone says nothing about the countable set of integer traces.

### Matching lower bound for constant pieces

At fixed counts the incoming bit equals the outgoing bit. For k constant pieces of any lengths, the increment of the raw dot product is determined by the k left boundary bits, so at most 2^k different increments can occur. [TraceCatalogue](TraceCatalogue.lean) explicitly constructs a covering list of length 2^k even with unequal run lengths. An affine change of scores preserves the number of different steps. The trace

    0,0,1,0,2,0,3,0,…,A,0

uses every step from −A to A. Thus D pieces are necessary for this single length-(2A+2) trace. Extending it gives the same lower bound at every larger length. For byte levels this gives **nine pieces on 512 samples**. For A=4095 the construction uses thirteen pieces and W=106483 for 8192 samples.

## 2. What survives arbitrary slopes?

On a nonempty arithmetic piece from site u through v let a and b be the first and last template entries and let d be the slope. Its contribution to the second forward difference of the unnormalized product at i is

    a x(i+u) + (d−a)x(i+u+1) − (b+d)x(i+v+1) + b x(i+v+2).       (1)

This follows by shifting the summation index twice. It holds for a one-site piece too. [TraceBoundary.curvature](TraceBoundary.lean) checks this identity. Adjacent pieces share an endpoint after using half-open intervals. Thus only **two columns per boundary** occur. A column means the bits read at a fixed displacement as the window moves. Centering the template preserves its arithmetic partition.

Fix one input whose windows all have equal counts. The last boundary stream agrees with the first. Any length-m block of scores uses, for its m−2 second differences, at most m−1 consecutive bits per left boundary. For that fixed template and text, the number of different second-difference blocks is therefore at most 2^{k(m−1)}.

For m>2A+1 there are exactly q^m−(q−1)^m distinct second-difference blocks among length-m words on q levels. Equal differences imply that the two words differ by an integer affine progression. Its range is at most 2A, so the slope must vanish. Every class modulo translation has a unique representative with minimum zero. Counting gives the formula.

Concatenate all q^m words to force every block in one trace. The global λ is common to all blocks. Thus

    q^m − (q−1)^m ≤ 2^{k(m−1)}.

As m grows the left side divided by q^{m−1} tends to q>1. This forces 2^k>q for a sufficiently long trace. Equivalently k≥floor(log₂ q)+1. In particular arbitrary arithmetic slopes do not save even one piece in the worst case for any power-of-two alphabet under the equal-count restriction. For other alphabets the two bounds here differ by one. The [small enumerations](check_trace_capacity.py) count actual blocks without imposing m>2A+1.

## 3. Variable window counts and unrestricted lengths

We give a finite counting bound so that the freedom to choose W, real template parameters and window counts is explicit. The dimension argument for real traces cannot simply be applied to a finite grid.

For at most k arithmetic pieces, record k+1 binary strings of length n. These are the bits at the endpoints of the half-open pieces during shifts i=0,…,n−1. Missing pieces can be padded with duplicate final boundaries and zero coefficients. There are at most 2^{(k+1)n} records, independent of W. Call the difference between the last and first boundary strings v. With t₀=0 and t_{i+1}=t_i+v_i, the counts are S+t_i for some unknown initial S. The variances have the form

    V_i = C₀+C₁ t_i+C₂ t_i².

For a fixed record, allow all three real parameters, retaining positive variances. For a centered template, (1) shows that the raw products lie in a fixed linear space of dimension at most d=2(k+1)+2. There are two coefficients per boundary and the two initial values to integrate the second differences. This overcounts the possibilities, which is harmless.

If p is realizable, absorb the multiplier and template norm into the product coefficients. Some vector F in the same space then satisfies

    F_i=(p(i)+c)√V_i

for a real c. Include c and the three parameters of V, so the enlarged family has at most d+4 variables. For i=0,…,n and every level u in the alphabet, consider the qN polynomials

    F_i²−(u+c)² V_i

of total degree at most three. At the chosen parameters every i has the desired level as a root, possibly with one additional root. To count the choice without losing a factor exponential in N, also record the signs of F_i. Given the zero sets and signs, the level of each position is unique. With two distinct roots a positive sign selects the larger and a negative sign the smaller. At zero there is only one root.

Here are two elementary counting details.

* For m polynomials of degree at most three in s variables, the number of zero patterns is at most (3m+1)^s. Use the [Rónyai–Babai–Ganapathy zero-pattern method](https://doi.org/10.1090/S0894-0347-01-00367-8). For each attainable support of the nonzero polynomials choose a point realizing it and take the product of the polynomials in that support. By ordering supports by size, evaluation gives a triangular matrix with nonzero diagonal. Hence these products are independent. They have degree at most 3m, giving the stated bound even by counting exponents separately.
* N linear forms on d variables have at most Σ_{j=0}^d 2^j binom(N,j) sign patterns, counting zeros. Inserting one hyperplane can split a previous sign region into at most three. Every region gaining new signs meets the hyperplane, and distinct old signs give distinct restrictions there. Thus the increase is at most twice the corresponding bound in one lower dimension. The recurrence, starting with one pattern for no forms or zero-dimensional homogeneous forms, gives the sum. An identically zero form adds no choices. The sum is at most (1+2N)^d.

Consequently, for K(N,A)≤k,

    q^N ≤ 2^{(k+1)(N−1)} (3qN+1)^{2k+8} (1+2N)^{2k+4}.           (2)

We included constant target words on the left. They are covered in the enlarged family by taking F=0 and c the negative of the constant. This argument is uniform in window length and even allows real templates.

Taking N-th roots at fixed q,k gives k≥ceil(log₂ q)−1 for the unrestricted long-trace model. For finite N let b'=log₂ q≥1. Taking logs in (2), using log₂ N≤N, N≥2 and k≥1 gives N b'≤40 k (N+b'). In particular k≥min(N,b')/80. The constants are deliberately loose. Together with §1 or the [compact construction](TRACES.md), this proves the asserted finite order. The same bound shows that a uniform independent q-level word almost surely requires at least a constant multiple of that order as N grows whenever the right side of (2) divided by q^N tends to zero.

## 4. Verification and limits

The [test program](check_trace_capacity.py) compares literal dot products, window counts and both centered norms for 6,624 small traces, a large signed integer example and explicit full-step witnesses. The latter use prefix counts. The Lean files cover exact integer identities, the fixed-count construction and the boundary catalogue. The transfer to normalized real scores, the dimension argument, the word counts and (2) use the written proofs. The general facts about zero patterns and hyperplane arrangements are auxiliary results. No claim is made that the alphabet bound closes the remaining one- or two-piece gaps for the unrestricted models.
