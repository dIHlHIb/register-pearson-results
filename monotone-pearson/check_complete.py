"""Independent upper verifier. Reads public numerical certificates only.

No imports from the search, no graph generator, no pruning and no length
cutoff. Compute exact mode-to-mode segmentation costs for each representative
then certify the infinite tail by third finite differences.
"""
from fractions import Fraction
from itertools import product
from pathlib import Path
from math import lcm
from functools import lru_cache
import json

X = 10**6  # unreachable for the short representatives
ID = (0,X,X,X,0,X,X,X,0)
EQUAL = (1,1,1,0,0,X,0,X,X)
DIFFERENT = (1,X,1,0,X,X,0,X,X)


@lru_cache(None)
def times(A,B):
    return tuple(min(X,min(A[i*3+k]+B[k*3+j] for k in range(3)))
                 for i in range(3) for j in range(3))


def matrix(bits,n):
    A = ID
    for j in range(n):
        A = times(A,EQUAL if bits[j]==bits[j+1] else DIFFERENT)
    return A


def code(bits):
    return sum(x*(1<<i) for i,x in enumerate(bits))


def coefficients(word,weights):
    a = [0]*len(word)
    labels = [(i,j) for i,u in enumerate(word) if u=='1'
              for j,v in enumerate(word) if v=='0']
    assert len(weights) == len(labels) and min(weights)>=0 and sum(weights)>0
    for f,(i,j) in zip(weights,labels):
        a[i] += f
        a[j] -= f
    assert sum(a) == 0
    return a


def moments(a,bits,n):
    c = [sum(t*y for t,y in zip(a,bits[j:])) for j in range(n)]
    return sum(c),sum((2*j+1-n)*v for j,v in enumerate(c))


def tail_check(n,fee,den,S,T,d):
    """fee/den is the upper bound for integer contrast energy."""
    if fee == 0:
        assert S == T == d == 0
        return 0
    assert fee>0
    def gap(j):
        k = n+j
        return (k*k-1)*(fee*k-den*S*S)-3*den*(T+j*d)**2
    a,b,c,d3 = map(gap,range(4))
    first,second,third = b-a,c-2*b+a,d3-3*c+3*b-a
    assert third == 6*fee
    steps = 0
    while True:
        assert a>=0
        if first>=0 and second>=0:
            return steps
        a,first,second = a+first,first+second,second+third
        steps += 1


def verify(word,record):
    h = len(word)-1
    if 'p' in record:
        p = Fraction(record['p'])
        weights = [p.denominator-p.numerator,p.numerator]
    else:
        weights = record['weights']
    a = coefficients(word,weights)
    pi = [Fraction(t) for t in record['potentials']]
    assert len(pi) == 3 << h
    P = Fraction(record['price'])
    A = 2*Fraction(record['upper'])-P*Fraction(record['ratio'])
    assert min(A,P)>=0
    den = lcm(*(t.denominator for t in [A,P,*pi]))
    units = sum(weights)**2
    C = int(A*den)*units
    charge = int(P*den)*units
    v = [int(x*den)*units for x in pi]

    @lru_cache(None)
    def fee(i,j,mat):
        return C+min(charge*k+v[3*j+t%3]-v[3*i+t//3]
                     for t,k in enumerate(mat) if k<X)

    def amount(bits,n):
        return fee(code(bits[:h]),code(bits[n:]),matrix(bits,n))

    # The central constant part in the long case has length at least 4.
    # Its equal transitions give a min-plus power stable from exponent 3.
    start = h+6
    small = tails = steps = 0
    for n in range(1,start):
        for bits in product((0,1),repeat=n+h):
            S,T = moments(a,bits,n)
            factor = max(1,n*n-1)
            assert (S*S*factor+3*T*T)*den <= amount(bits,n)*n*factor
            small += 1
    for w in product((0,1),repeat=2*h+3):
        def make(n):
            return w[:h+1]+(w[h+1],)*(n-h-2)+w[h+2:]
        u,z = make(start),make(start+1)
        S,T = moments(a,u,start)
        S1,T1 = moments(a,z,start+1)
        assert S == S1 and matrix(u,start) == matrix(z,start+1)
        steps = max(steps,tail_check(start,amount(u,start),den,S,T,T1-T))
        tails += 1
    return dict(word=word,ratio=record['ratio'],short=small,tails=tails,max_extra=steps)


def main():
    p = Path(__file__).parent
    pairs = json.loads((p/'word_checks.json').read_text(encoding='utf-8'))
    all4 = json.loads((p/'patterns_checks.json').read_text(encoding='utf-8'))
    cube = times(EQUAL,times(EQUAL,EQUAL))
    assert times(cube,EQUAL) == cube
    checked = [verify(pairs['word'],r) for r in pairs['bounds']]
    checked.extend(verify(r['word'],r) for r in all4)
    print(json.dumps(dict(certificates=checked,short=sum(t['short'] for t in checked),
                          infinite_families=sum(t['tails'] for t in checked)),
                     sort_keys=True,indent=2))


if __name__ == '__main__':
    main()
