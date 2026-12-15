# Twelve queries for existence and output-sensitive reporting

[Algorithm](edge_search.py) · [Finite filters](edge_filters.json) · [Integer verifier](check_edges.py) · [Lean propagation](PeakEdges.lean) · [Query charge](PeakReport.lean) · [Lower bound](PEAKS.md)

## Query theorem

Use the binary Pearson problem in [the five-query theorem](BULK.md). A length-W template has at most k disjoint arithmetic pieces. The text may have any number of runs. Each of the N correlations has distance at least γ=1/G from a fixed threshold θ in (−1,1), and M>0 is a lower bound on every centered window sum of squares in binary 0,1 units. Put

    τ=|θ|,   A=τ+γ,   Y=2γM−6τ,   L=48k+6,   U=(105000k+85097)/100000.

Suppose A<1, Y>0 and

    Y² + max(0,AY−L)²/(1−A²) > M U.

Then the following hold for every N.

* Existence of a pass is determined by the first six and the last six Boolean decisions. These at most twelve probes are nonadaptive.
* All maximal passing intervals can be reported with **at most min(N,10I+12) Boolean probes**, where I is the number of intervals. The scan uses constant working space apart from the inputs and output.
* Any six consecutive equal decisions force that decision forward through index N−7, using indices 0 through N−1. By reversal they also force it back to index 6. Thus if the interior from 6 through N−7 is not constant, no run reaches six anywhere.

For fixed θ, as k,G tend to infinity, the test holds whenever ρ=2γ²M/((1−θ²)k) exceeds **0.525** by a fixed amount. In the opposite direction [single-peak families](PEAKS.md) require N probes even with exact numerical replies and zero or one output interval, at every fixed target ratio below **0.4782312**. The two sufficient regimes differ by less than a factor of 1.098. No sharp transition or optimality of twelve is asserted. Above 0.6 with fixed slack, the [stronger high-variance test](BULK.md) recovers the entire decision string in five probes, even for dense output.

At θ=0, the simpler inequality 4M/G²>U suffices directly by the contrast argument, including the limiting case A=1. The implementation uses the displayed joint test for A<1. It relies on the supplied margin promise. Failure of the test returns no conclusion.

## From local words to search

A decision substring consisting of six zeros and then a one with six further bits has 64 possible endings. Every one contains at position zero or one a word in the following list.

    0000001000000   0000001000001   000000111111
    00000100001     0000010001      000001001      00000101
    00000110        000001110       0000011110     00000111110

Indeed, after the first one, either the next bit is one, in which case read until the first zero or the sixth one, or count the zeros up to the next one. [The verification record](edges_checks.json) contains the complete mapping. Each listed word has a contrast certificate as shown below. Negating the contrast gives the complemented exclusion, and reversing both signals gives the reversed exclusion. It follows that the first possible change after any six identical bits must lie among the last six positions. This proves propagation and the existence result. [PeakEdges](PeakEdges.lean) checks the 64 cases and proves the rule and the two-end decision procedure for arbitrary lengths from the exclusion premise.

For reporting, scan from left to right until seeing six identical decisions in succession. Skip directly to the final six positions if more than six remain. The omitted decisions all agree with the last one read. No probe is repeated. The decision string has at most 2I+1 constant runs. Before the first run reaching length six each completed run costs at most five probes. The first long run and all remaining work together cost at most twelve. If no such run exists, reading everything costs at most 5(2I+1). [PeakReport](PeakReport.lean) proves the skip rule for both polarities and the query charge on run lengths. Reporting endpoints of long intervals requires no expansion.

The [compressed implementation](edge_search.py) computes M by scanning the binary text runs. Each product is obtained in O(r+k) integer operations for r text pieces, so existence takes O(r+k) operations and reporting takes O((r+k)(I+1)). The query theorem counts point probes. It does not imply a matching running-time lower bound when direct template access is available. [Tests](edge_search_checks.json) cover 124,799 short decision strings satisfying the propagation rule, a simulated 10¹⁸-position oracle, and compressed binary inputs with a trillion starts and three thresholds. The simulated oracle tests index arithmetic only.

## Exact certificates on unbounded piece lengths

The signed integer filter for each word has positive mass d on passes and negative mass −d on failures. Divide by d. Write h+1 for its width, so h≤12. At a template piece of length n use as states the h bits at the beginning of the piece and the h bits immediately following it, in chronological order with the least significant bit first. For integer filter output u_j, put

    s = Σ u_j,      t = Σ (2j+1−n)u_j,      r=max(1,n²−1).

The squared affine projection is (rs²+3t²)/(nrd²). [The checker](check_edges.py) proves for every edge that this is at most

    (105000 + π(end) − π(start))/100000,        0≤π≤85097.

Each potential is stored on half the states, using complement symmetry. For n<h a depth-first enumeration appends one bit at a time. Appending output u updates (s,t) to (s+u,t−s+nu) where n denotes the old length. The first text bit is fixed by complement symmetry.

For n≥h the two endpoint words occupy disjoint sites. Every intervening bit has zero coefficient in s and the same coefficient in t, since the filter has sum zero. Convexity in the number of interior ones reduces to the two constant interiors. Complementing both endpoint words preserves potentials and squares, so checking the all-zero interior for all ordered pairs covers the all-one interior. With zero filling, the contributions of the two endpoints add, even if their output supports overlap. The mass s is constant and the moment t=mn+v is affine in n, determined by lengths h and h+1.

Multiply the slack by 100000 n(n²−1)d². For n≥h it becomes

    a n³ + b n² + c n + d₀,
    a = (105000 + π(end) − π(start))d² > 0,
    b = −100000(s²+3m²),   c = −a−600000mv,   d₀ = 100000(s²−3v²).

Check the endpoint h. If the first and second derivatives there are nonnegative the polynomial increases thereafter. Otherwise the only possible interior local minimum is at (−b+√(b²−3ac))/(3a) with positive discriminant. Check the two integers straddling it, clamping to h. Integer square root suffices for the floor since the denominator is a positive integer. This proves all lengths from **20,252,928 short cases and 40,534,016 infinite families**, counted with multiplicity across the filters.

The potential differences telescope over the template pieces, giving U. The [projection and centering inequality](WORDS.md#4-passing-from-the-graph-to-actual-pearson-scores) bounds the absolute mass by 4hk and the centering correction by h/2. Taking h=12 weakens the test for shorter filters and gives the common Y,L above. The strict inequality excludes each word on any consecutive set of starts. The real projection argument and integer verifier are separate from the Lean proof of the decision procedure.
