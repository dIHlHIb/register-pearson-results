"""Independent template/text caps. Integer tests for both signs of the threshold."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import isqrt
from random import Random
import json

from carrier import Witness
from check_carrier import trial
from check_joint import pack
from ramp_match import matches


def select(r, s, W, H, G):
    assert r >= 8 and s >= 9 and W >= 4 and H >= 1 and G >= 5
    t, h, g = s//9, max(1, H-3), G//5
    a = min(r//8, W//4, t*h*g*g)
    b = (a-1)//h+1
    m = min(t, g*g, isqrt(t*g*g//b), W//(4*a))
    q = (b*m-1)//(g*g)+1
    assert 0 < q <= b <= a and 4*a*m <= W
    assert 6*a+1 <= r and 4*q*m+1 <= s and b*m <= q*g*g
    cap = 10000*a*m
    assert min(W, r*s, r*G*G, s*H*G*G) <= cap or r*s*H*G*G <= cap*cap
    return a, b, m, q


def oracle(r, s, W, H, G, counts):
    a, b, m, q = select(r, s, W, H, G)
    P, K = 2*m, a*m
    X = [(j*P-1, 1) for j in range(1, b)]
    X += [(W-1+j*P, 1 << (max(j, 0)//b)) for j in range(1-q, a)]
    Y = [(i, 1 if (W-1-i)%2 == 0 else -1) for i in range(W-q*P, W)]
    x, y = pack(X, W+2*K-1), pack(Y, W)
    assert len(x) <= r and len(y) <= s
    assert matches(x, y, Fraction(0)) == [(2*j, 2*j) for j in range(K)]
    assert sum(v for _, v in Y) == 0
    norm_y = W*sum(v*v for _, v in Y)
    text = dict(X)
    energies = []
    for i in range(2*K):
        win = [v for j, v in X if i <= j < i+W]
        cov = W*sum(text.get(i+j, 0)*v for j, v in Y)
        energy = W*sum(v*v for v in win)-sum(win)**2
        assert energy > 0 and (cov > 0) == (i%2 == 0)
        assert (G*cov)**2 >= energy*norm_y
        energies.append(energy)
    assert max(energies) <= min(energies)*4**(H-1)
    counts["examples"] += 1
    counts["windows"] += len(energies)
    counts["equal_energy"] += int(max(energies) == min(energies))
    counts["partial_last_group"] += int(a%b != 0)
    counts["padding"] += int(W > (a+q)*P)
    counts["text_heavier"] += int(len(x) > len(y))
    counts["template_heavier"] += int(len(x) < len(y))
    return dict(r=r, s=s, W=W, H=H, G=G, K=K, text_runs=len(x), template_runs=len(y))


def main():
    rng = Random(398)
    scales = [8, 9, 16, 17, 31, 37, 101, 500, 2048, 10**12, 2**127]
    probes = 0
    for r, s, W, H, G in product(scales, scales[1:], [4, 17, 200, 10**9, 2**96],
                                [1, 4, 7, 40, 10**18], [5, 9, 11, 1000, 10**20]):
        select(r, s, W, H, G)
        probes += 1
    zero, grouped = Counter(), Counter()
    examples = [oracle(*p, zero) for p in (
        (100000, 9, 4096, 8, 35), (8, 100000, 4096, 1, 60),
        (306, 78, 2001, 7, 47), (88, 100, 71, 5, 45))]
    for _ in range(180):
        oracle(rng.randint(8, 300), rng.randint(9, 320), rng.randint(4, 1200),
               rng.randint(1, 16), rng.randint(5, 64), zero)
    for b, tau, stride in product([2, 3, 4, 7, 10], [Fraction(1, 8), Fraction(2, 5)], [1, 2]):
        width = b if stride == 1 else 2*b+1
        w = Witness(width, 2, 16, 4*b, min(2, b), 2, Fraction(8*b+1, 8*b),
                    Fraction(1), 256*b, tau, hold=b)
        trial(w, b <= 4, grouped)
        assert len(set(w.v)) == 4
        assert len(w.packed()[1]) <= 5+4+w.q*(w.A+1)
    print(json.dumps(dict(parameter_tests=probes, zero=zero, grouped=grouped, examples=examples),
                     indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
