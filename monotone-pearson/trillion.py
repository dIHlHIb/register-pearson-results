"""A constant-norm, high-threshold stress test in run-length form.

The optional --full check reconstructs all intervals via the general
piecewise-polynomial matcher without expanding either signal.
"""
from fractions import Fraction
from math import isqrt
from argparse import ArgumentParser
from carrier import merge
from ramp_match import matches, Signal
import json


def construct(r, m, W, L, B, T, period=None):
    threshold = Fraction(9999, 10000)
    p, q = threshold.numerator, threshold.denominator
    A = 2*m
    P = period or A
    assert A <= P
    S = r*P
    end = S + 2*(L+S)
    assert end + S + 2 < W-P and min(r,m,L,B,T) > 0
    X = W*(2*(L+S)+r*B*B)-(r*B)**2
    Y0 = W*(2*L+A*T*T)
    base, swing = W*2*L, W*B*T
    goal = (q*(2*base+swing))**2//(4*p*p*X)
    assert goal > Y0
    a = isqrt((goal-Y0)//(2*W))
    Y = Y0+2*W*a*a

    left = [(P-1,0),(1,B)]*(r-1)+[(P,0)]
    right = [(1,B)]+[(P-1,0),(1,B)]*(r-1)+[(P-1,0)]
    text = merge(left+[(L+S,1),(L+S,-1),(W-1-end,0)]+right)
    template = merge([(S,0),(L,1),(S,0),(L,-1),(S,0),(1,a),(1,-a),(W-A-end-2,0)]
                     +[(1,-T),(1,T)]*m)
    x,y = Signal(text),Signal(template)
    assert x.n==W+S-1 and y.n==W and y.sums[-1]==0
    assert W*y.squares[-1]==Y
    def cert(G):
        return (p*G>=q and (G*q*base)**2 <= (G*p-q)**2*X*Y
                and (G*q*(base+swing))**2 >= (G*p+q)**2*X*Y)
    assert 0 < swing < base and cert(10**18)
    lo,hi = 1,10**18
    while lo<hi:
        mid = (lo+hi)//2
        if cert(mid):
            hi = mid
        else:
            lo = mid+1
    assert cert(lo)
    return text,template,threshold,dict(W=W,N=x.n,text_runs=len(text),template_runs=len(template),
                max_abs_sample=max(abs(v) for _,v,_ in text+template),
                window_starts=S, period=P, G=lo,H=1,threshold=str(threshold),intervals=r*m)


def replay(full=False):
    reports = []
    for r,m,L,B,T,W,P in [(8,8,15000000,16,11,10**12,16),
                          (256,256,10**10,64,48,10**12,512),
                          (256,256,10**16,32768,16384,10**18,2**32)]:
        x,y,tau,report = construct(r,m,W,L,B,T,P)
        if full or r==8:
            actual = matches(x,y,tau)
            assert actual == [(j*P+i,j*P+i) for j in range(r) for i in range(0,2*m,2)]
            report["checked_by_matcher"] = True
        else:
            report["checked_by_matcher"] = False
        reports.append(report)
    return reports


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true")
    print(json.dumps(replay(parser.parse_args().full),indent=2))
