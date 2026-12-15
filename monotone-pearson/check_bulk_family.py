"""Reproduce a sharp five-probe decision tree and a common-text family."""
from fractions import Fraction as F
from itertools import product
import json

from bulk_family import ledger, text_runs, template_runs, G, W, K, N
from bulk_search import bulk_if_promised, certified, decode
from binary_cutoff import binary_floor, Signal, joint_gate
from lag_two import dot
from check_bulk import catalogue, constant


def test_words():
    allowed = set(catalogue()['allowed'])
    counts = []
    for n in range(7,15):
        tests = 0
        for w in product('01',repeat=n):
            word = ''.join(w)
            if not all(word[j:j+7] in allowed for j in range(n-6)):
                continue
            o = decode(n,lambda i:w[i]=='1')
            assert len(o.probes)<=5
            assert all(o.at(i)==(w[i]=='1') for i in range(n))
            assert [j for a,b in o.intervals() for j in range(a,b+1)]==[
                j for j,v in enumerate(w) if v=='1']
            tests += 1
        counts.append(tests)
    # Also verify constant-time access on a list too long to enumerate.
    n = 2**160+13
    for j in range(4):
        o = decode(n,lambda i:i%4==j)
        assert all(o.at(i)==(i%4==j) for i in (0,1,n//3,n-2,n-1))
    return counts


def main():
    assert W%4==0 and 5*W>(6*K+4)*G**2
    assert certified(K,W//4,G,0)
    assert not certified(K,0,G,0)
    assert not certified(K,W//4,G,F(G-1,G))
    x = Signal(text_runs())
    assert x.n==W+N-1 and binary_floor(x,W,0,1)==W//4
    assert not joint_gate(len(x.ramps),K,N,W//4,G,0)
    out = {}
    for word,entries,d,scores,E in ledger():
        y = Signal(template_runs(entries,d))
        assert y.n==W and len(y.ramps)<=K and y.sums[-1]==0 and y.squares[-1]==E
        for i,s in enumerate(scores):
            assert x.prefix(i+W)[0]-x.prefix(i)[0]==W//2
            assert dot(x,y,i)==s and 4*G**2*s*s>=W*E
            assert (s>0)==(word[i]=='1')
        # Replay every decision list. Exercise the compressed reader on
        # examples with both possible numbers of probes and both signs.
        result = decode(N,lambda i:scores[i]>0)
        assert ''.join(str(int(result.at(i))) for i in range(N))==word
        if word in ('000000000','000000001','100000000','100010001','110111011'):
            assert bulk_if_promised(x.ramps,y.ramps,G,0)==result
        out[word] = dict(segments=len(y.ramps),scale=d,norm=E,products=scores,
                         probes=result.probes)
    allowed = set(catalogue()['allowed'])
    # Two possible simultaneous endpoint flips need an extra length-nine
    # bound. At zero threshold the raw squared-gap term alone suffices.
    extra = constant('011111110',(-195,140,42,38,32,2,48,118,-225))
    assert F(extra['span'])<=F(4,5) and W>G*G*F(6*K+4,5)
    candidates = {w for w in map(''.join,product('01',repeat=N))
                  if all(w[j:j+7] in allowed for j in range(N-6))}
    assert candidates-set(out)=={'011111110','100000001'} and set(out)<=candidates
    assert len(out)==16
    # On the all-zero path there is an indistinguishable alternative
    # after any four queries, including repeated and adaptive queries.
    for queries in product(range(N),repeat=4):
        assert any('1' in w and all(w[i]=='0' for i in queries) for w in out)
    print(json.dumps(dict(width=W,starts=N,template_budget=K,ratio=str(F(W,2*K*G**2)),
                          inverse_margin=G,text_segments=len(x.ramps),profiles=out,
                          allowed_counts=test_words(),extra=extra,checks=N*len(out)),
                     indent=1,sort_keys=True))


if __name__=='__main__':
    main()
