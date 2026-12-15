"""Exact comparisons for the constants and separate log interval checks."""
from fractions import Fraction as F
from itertools import product
import json
from math import factorial, isqrt
from storage_rate import rates


def proof_constants():
    t=F(1991,2000)
    alpha=F(99,100)
    d=F(1,200)
    assert 4*F(248,1000)>t*t and 1-12*(1-t)>F(1,3)
    assert (3*alpha*alpha+1)/(4*alpha)<t
    assert 81*(1-alpha**2)**2/(256*alpha**3)<F(1,5000)
    assert t*(t-F(1,5000))>alpha
    assert sum(F(53,10)**k/factorial(k) for k in range(17))>200
    assert 4*(3*d+F(1,10))*F(63,10)<3*alpha**2*(1-d)
    return dict(t=str(t), q=str(alpha), d=str(d), exp_series_last_power=16)


def sign_moments():
    checked=0
    for a in product(range(-2,3), repeat=4):
        v=sum(x*x for x in a)
        u=sum(x**4 for x in a)
        r=sum(x**6 for x in a)
        xs=[sum(x*b for x,b in zip(a,s)) for s in product((-1,1), repeat=4)]
        assert sum(x**2 for x in xs)==16*v
        assert sum(x**4 for x in xs)==16*(3*v*v-2*u)
        assert sum(x**6 for x in xs)==16*(15*v**3-30*v*u+16*r)
        assert sum((x*x+v)*(x*x-v)**2 for x in xs)<=6*v*sum((x*x-v)**2 for x in xs)
        checked+=1
    return checked


def ln(y):
    # rational lower and upper bounds via the atanh series on [1,2]
    assert y>0
    if y<1:
        l,u=ln(1/y)
        return -u,-l
    if y>2:
        a,b=ln(y/2)
        return a+L2,b+U2
    z=(y-1)/(y+1)
    p=z
    s=0
    for i in range(24):
        s+=2*p/(2*i+1)
        p*=z*z
    return s,s+2*p/(49*(1-z*z))


L2,U2=ln(F(2))


def certify(x):
    # Work at each end of a rational root enclosure using monotonicity.
    y=10**18
    a=isqrt(int(x*y*y))
    def val(k):
        d=F(y-k,2*y)
        p,q=ln(1/d)
        r,s=ln(1/(1-d))
        return 1-(d*q+(1-d)*s)/L2,1-(d*p+(1-d)*r)/U2
    return val(a)[0],val(a+1)[1]


def example(rho):
    l,u=map(F,rates(rho))
    r=F(rho)
    a,b=certify(4*r)
    assert a<=u<=b and b-a<F(1,10**16)
    if r>=F(248,1000):
        assert l==u
    else:
        c,d=certify(r)
        assert c<=2*l<=d and d-c<F(1,10**16)
    x=10**10
    return dict(rho=rho, lower_floor_1e10=int(l*x), upper_floor_1e10=int(u*x))


if __name__=='__main__':
    print(json.dumps(dict(constants=proof_constants(), moment_tests=sign_moments(),
        rates=[example(r) for r in ['0.01','0.1','0.2','0.24','0.248','0.249','0.2499']]),
        sort_keys=True,indent=2))
