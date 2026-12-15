# A period that stabilizes, except for a narrow extra arc

[General convergence theorem](REPEATS.md) · [A period that never stabilizes above ratio one](PERIODIC.md) · [Lean identities](FourPhase.lean) · [Exact verifier](check_stabilization.py) · [Records](stabilization_checks.json)

Use the [fixed-list model](WORDS.md) and write V=2ρ for twice the limiting boundary, with text-to-template piece ratio x>0. Take any consecutive fragment of the bi-infinite repetition of 0011. No periodicity is required of the text in the maximization.

## 1. Exact stabilization length

**Theorem.** All fragments of length at least seven have the same doubled boundary

    H(x)=min(x, 2/3+x/3, 16/15+x/15, 6/5).

Its breakpoints are 1, 3/2 and 2. The least length such that **every** fragment of that length or longer has value H is

| Budget ratio x | Required length |
|---|---:|
| 0<x≤3/2 | 5 |
| 3/2<x<2 | 7 |
| x≥2 | 5 |

The quantifier over starting phase matters. The six-bit word 001100 and its complement already have value H everywhere. Every five-bit fragment, and each of the remaining six-bit fragments, has a common value J. This function agrees with H off (3/2,2) and exceeds it strictly throughout that interval.

**Exact formula for the excess.** Define

    A(u)=1+u²/10,           B(u)=1+(4−u)²/35,
    P(u)=4(B(u)−A(u)),      X(u)=2−(4−u)/(16+10u),
    l=(7√3−4)/6,            r=4−√7.

For 3/2≤x≤2 put

    u = max(l, min(r, (16x−28)/(21−10x))),
    J(x) = A(u)+(x−7/4)P(u).

The two affine pieces meet a strictly concave rational arc at X(l)≈1.9104303442 and X(r)≈1.9104424986. The arc's width is between 0.000012 and 0.000013. At its interior point X((√7854−48)/30) the excess in the original normalization (J−H)/2 is maximal, between 0.000011753789 and 0.000011753791. The integer checks give rational brackets on all three budget coordinates. The small size of this effect is relevant to the exact classification. It gives no general speedup estimate.

## 2. Common lower bounds

Align the periodic text with the fragment itself, continuing it periodically in both directions. For every hit-minus-miss contrast the four outputs in a period are (1,v,−1,−v) for some v. Use two-site text pieces. These template cycles give the following mean charges and projected energies.

| Template lengths | Charge | Energy per piece |
|---|---:|---:|
| 2,2 | 1 | 1+v² |
| 3,3,3,3 | 3/2 | 7(1+v²)/6 |
| 3,5 | 2 | 6/5+4v²/15 |

The last cycle starts with the entry 1. The entries follow by projection on the constant and the centered linear coordinate in each piece. Taking v=0 as a lower estimate, interpolate mixtures between listed charges, scale the first below one, and keep the last above two. This proves H is a lower bound for every fragment under discussion.

## 3. The six-bit obstruction

Consider 011001. Write the signed contrast as (−a,b,c,−d,−e,g), where a+d+e=b+c+g=1 and all six parameters are nonnegative. Put U=2(a+g)+(c+d)/2. These two text walks supply additional witnesses.

| Cyclic bits | Template lengths | Text encoding | Charge | Energy at least |
|---|---|---|---:|---|
| 0110011 | 3,4 | Repeat twice and use pairs | 7/4 | A(U) |
| 011001100 | 3,6 | Cyclically 11,00,11,000 | 2 | B(U) |

The first three sites in each walk give centered moment −4. The second piece has centered moment −2U or −2(4−U), respectively. Omitting both constant terms gives the displayed lower bounds. The [moment columns](stabilization_checks.json) and [integer identities](FourPhase.lean) check these calculations.

For l≤u≤r mix the first walk with weight α=(8−2u)/(8+5u), the second with weight 1−α. Its charge is X(u). Its lower quadratic is minimized at U=u. In fact multiplying the excess at U=u+y by 10(8+5u) gives 8y². At that minimum the value is A(u)+(X(u)−7/4)P(u). Since 2A(l)−B(l)=7/6 and B(r)=6/5, interpolate with the common witnesses at 3/2 and 2. This realizes the lower bound J. The five-bit word 01100 inherits the bound by restriction.

A separate short proof of strictness uses α=5/14 at x=107/56. For every U,

    311640 [α A(U)+(1−α) B(U)−H(107/56)] = 6(53U−72)²+7.

Thus the gap is at least 1/44520 in doubled units at this budget. Concavity of the boundary and affinity of H on [3/2,2] give strictness everywhere inside.

## 4. Upper certificates on two short words

A bound T+xP uses a signed contrast with positive and negative masses one, a pair of nonnegative prices T,P and a potential on bit fields and text modes. On each edge of text cost j the projected energy must be at most T+jP+π(end)−π(start). See [the independent verifier](WORDS.md#7-independent-upper-bound-check-without-graph-pruning) for the proof by cycles and the fixed-length reduction.

* Every fragment of length at least five contains 0110 or its complement. The [four-site text estimate](WordMiddle.lean) gives V≤x.
* On 001100, the contrast (−1,−2,3,3,−2,−1)/6 proves all three remaining lines of H.
* On 01100, the contrast (−4,5,3,−3,−1)/8 proves the lines 2/3+x/3 and 6/5. In the middle use

      (−1,4−2u,2u−2,2−2u,2u−3)/2
      T=A(u)−(7/4)P(u),       P=P(u).

  This proves J by choosing the clamped parameter in §1. The contrast has legal signs for 1≤u≤3/2. Each bound on 01100 applies to 011001 by appending a zero coefficient.

For the middle certificate treat u² as a separate variable y in all energies and prices. The relevant parabola lies inside the rational triangle

    36y+48u≥131,       y≥8u−9,       y≤917/500.

Indeed the first two inequalities are tight at l and r respectively and monotonicity gives them throughout. Also r²<917/500. The [checker](check_stabilization.py) verifies the affine inequalities on all representative edges at all three vertices, using separate potentials. Linear interpolation gives them on the parabola. Perform convex replacement of arbitrary interiors only after returning to y=u². The [Lean barycentric formula](FourPhase.lean) gives the interpolation weights.

For each of these three probes and the five constant-price certificates, the checker constructs potentials on lengths one through seven, then verifies all short strings and the infinite families of long edges after clearing denominators. The fixed-length reduction and the cubic argument are those of [the general proof](WORDS.md#7-independent-upper-bound-check-without-graph-pruning). There are 278,176 short strings and 34,816 tail families counted across probes. The edge enumerations are exact Python computations. The reduction, interpolation over real numbers and limiting argument use the written proofs.

On the arc, inversion of X gives u=(16x−28)/(21−10x). Differentiating the optimal mixture gives J′=P(u), strictly decreasing there. To locate the largest excess set P(u)=1/15. This yields 30u²+96u−185=0. The positive root lies strictly between l and r. At this root (J−H)/2=(u²/10−11/60)/2. The affine extensions have the endpoint derivatives, giving the stated maximum.

## 5. Why the threshold is minimal

Up to reversal and complement all five-bit fragments equal 01100, and all six-bit fragments equal either 011001 or 001100. Every seven-bit fragment contains 001100 or its complement. Restriction plus the preceding bounds proves the positive assertions and the necessity of seven in the open middle interval.

For x>1 the four-bit word 0110 has doubled boundary [min(x,5/4)](QUARTIC.md), strictly above H. For x≤1 use 0011. The contrast may be symmetrized under reversal and negation when each construction is mixed equally with its reversed walk. Convexity makes the energy of the symmetrized contrast a lower estimate. This leaves (−a,a−1,1−a,a). The periodic text 00110 with template lengths 3,2 and the alternating text with length 2 both have charge one. The former text partitions cyclically as 11,000. Their energies are 1+a² and 2(1−2a)². With weights 19/20 and 1/20 the excess over one, multiplied by 540, equals (27a−4)²+11. Scale down by x to prove strictness at every smaller positive budget. This establishes the length lower bound five throughout.
