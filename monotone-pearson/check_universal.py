"""Check the two directions independently on expanded, small integer data."""
import json
from random import Random
from universal_words import (Dictionary, parameters, upper, sample_size,
                             hard_word, hard_filter, spaced)


def dictionary_checks():
    count = 0
    cases = 0
    for n in range(1, 7):
        for B in [1, 3]:
            d = Dictionary(n, B)
            W = d.W
            text = [d.bit(i) for i in range(W+n-1)]
            for b in range(1 << n):
                y = [0]*W
                for i, u in d.pulses(b):
                    assert y[i] == 0
                    y[i] = u
                assert sum(y) == 0 and sum(a*a for a in y) == d.energy
                assert 1+sum(a != c for a,c in zip(y,y[1:])) <= d.pieces
                for i in range(n):
                    x = text[i:i+W]
                    assert 2*sum(x) == W
                    assert sum(a*c for a,c in zip(x,y)) == d.product(b,i) == B*(2*((b>>i)&1)-1)
                    count += 1
                cases += 1
    rng = Random(934)
    d = Dictionary(1000, 50)
    b = rng.getrandbits(d.N)
    assert all(d.product(b,i) == d.B*(2*((b>>i)&1)-1) for i in range(d.N))
    return dict(dense_words=cases, dense_scores=count, implicit_word_length=d.N,
                decimal_digits_in_window=len(str(d.W)), implicit_signed_product=d.B)


def filter_checks():
    count = 0
    for j in range(8):
        for h in [2, 3, 4, 9]:
            for L in [1, 5, 16]:
                p = parameters(j,h,L)
                D = p['D']
                w = spaced(j,D)
                E, N = p['E'], p['N']
                assert len(w) == N
                assert sum(t*t for t in w) == E
                for s in range(1,D+1):
                    assert sum(a*b for a,b in zip(w,w[s:])) == 0
                f = hard_filter(j,h,L)
                assert len(f) == p['M'] and sum(f) == 0
                x = [0]*h + w + [0]*h
                assert sum(a*b for a,b in zip(x,f)) == E*h*(h-1)
                assert sum(map(abs,f)) >= E*h*(h-1)
                for i, val in enumerate(f):
                    total = sum(x[i]-x[i+a-b] for a in range(h) for b in range(h)
                                if 0<=i+a-b<len(x))
                    # Terms omitted above can only occur where x[i] itself is zero.
                    assert total == val
                assert hard_word(j,h,L) == ''.join('1' if x>=0 else '0' for x in f)
                count += 1
    return count


def examples():
    out=[]
    k = 10**8
    for j in [17,24,30,39,49,60]:
        p = sample_size(j)
        h,L,E,R,T = (p[key] for key in ('h','L','E','R','T'))
        assert h*E*(p['N']+p['D'])<=R**2
        assert 192*R**2<=L*T
        q=upper(j,h,L,k)
        if j == 39:
            assert (p['M'],h,L,R,T) == (1100285934236,1420,387150390,41461940552997,
                                         852551802333685825397)
            assert 100000*q < 25106
        out.append(dict(**p, k=k, exact_upper=str(q)))
    return out


if __name__ == '__main__':
    print(json.dumps(dict(dictionary=dictionary_checks(), filters=filter_checks(),
                          parameter_only=examples()),indent=2,sort_keys=True))
