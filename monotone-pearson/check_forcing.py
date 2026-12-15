"""Audit the fixed exclusion table and examples not settled by single budgets."""
import json
from fractions import Fraction
from pathlib import Path

from binary_cutoff import (THREE,FOUR,FIVE,Signal,ap_gate,binary_floor,incidence,joint_gate,
                           monotone_count,monotone_gate,rigid_gate,text_gate)
from check_stability import long_profile


def rounded(r):
    rho = Fraction(r['ratio'])
    p = Fraction(r['price'])
    T = 2*Fraction(r['upper'])-rho*p
    pot = list(map(Fraction,r['potentials']))
    return tuple(-(-x*10**6//1) for x in (T,p,max(pot)-min(pot)))


def fifth(record):
    """Round an algebraic potential inequality towards larger fees."""
    from check_five import Selected
    from check_quartic import add,sub,scale
    root = Selected(tuple(record['root_poly']))
    z = add(*record['weights'])
    assert len(z)==1 and z[0]>0
    dual = record['dual']
    d = dual['scale']*z[0]**2
    def ceiling(a):
        lo,hi = -1,100*10**6
        def ok(n):
            return root.sign(sub((n*d,),scale(10**6,a)))>=0
        assert not ok(lo) and ok(hi)
        while lo+1<hi:
            m = (lo+hi)//2
            if ok(m):
                hi = m
            else:
                lo = m
        return hi
    pi = dual['potentials']
    lo = hi = pi[0]
    for v in pi:
        if root.sign(sub(v,lo))<0:
            lo = v
        if root.sign(sub(v,hi))>0:
            hi = v
    rows = {record['word']:tuple(ceiling(x) for x in (
            dual['intercept'],dual['price'],sub(hi,lo)))}
    for row in record['other']:
        rows[row['audit']['word']] = tuple(map(int,rounded(row)))
    return rows


def main():
    path = Path(__file__).parent
    triple = json.loads((path/'word_checks.json').read_text(encoding='utf-8'))
    four = json.loads((path/'patterns_checks.json').read_text(encoding='utf-8'))
    assert triple['word'] == '011'
    assert tuple(rounded(r) for r in triple['bounds']) == THREE
    assert {r['word']:rounded(r) for r in four if len(r['word'])==4 and r['word']!='0101'} == FOUR
    seen = set()
    for key in FOUR:
        other = ''.join(str(1-int(i)) for i in key)
        seen.update([key,other,key[::-1],other[::-1]])
    assert seen == {f"{i:04b}" for i in range(16)}-{'1111','0000','1010','0101'}
    record5 = json.loads((path/'five_checks.json').read_text(encoding='utf-8'))
    assert fifth(record5)==FIVE
    seen5 = set()
    for key in FIVE:
        other = ''.join(str(1-int(i)) for i in key)
        seen5.update([key,other,key[::-1],other[::-1]])
    assert seen5 == {f"{i:05b}" for i in range(32)}-{'11111','00000','10101','01010'}
    examples = []
    for k in (655,670,740):
        W,u,n,G,t = 2**40,998,330,4096,Fraction(1,2)
        record = long_profile(W,k,G,t,u,n)
        N,A,B = record['minority'],record['coefficient'],record['scale']
        b = N-u
        wave = [(2,0,1)]
        x = Signal(wave*(n//2)+[(b-n,1,0)]+wave*(u+n//2)+
                   [(W-b-2*u-n,0,0)]+wave*(n//2))
        y = Signal([(b,2*A,0)]+[(2,A-B,2*B)]*u+[(W-b-2*u,0,0)])
        M = binary_floor(x,W,0,1)
        r,s = len(x.ramps),len(y.ramps)
        assert not text_gate(incidence(x),M,G,t)
        assert not ap_gate(s,M,G,t)
        assert not monotone_gate(monotone_count(y),M,G,t)
        assert not rigid_gate(monotone_count(y),M,G,t)
        assert joint_gate(r,s,n+1,M,G,t)
        assert joint_gate(r,s,3,M,G,t) == (k == 740)
        assert joint_gate(r,s,4,M,G,t) == (k != 655)
        assert joint_gate(r,s,5,M,G,t)
        record['needed_block'] = {655:5,670:4,740:3}[k]
        examples.append(record)
    print(json.dumps(dict(words=len(seen),five_words=len(seen5),examples=examples),sort_keys=True,indent=2))


if __name__ == '__main__':
    main()
