"""Interval test for telescoping phase bounds in PHASE-BOUND.md."""
from phase_price import make_cosines, Q
from spectral import add, chebyshev, homogeneous, multiply, prove

WEIGHTS = (321915,187968,61014,79072,15540,59215,2000,37784,15681,16860,10722,
           23547,5066,10276,14962,10490,4711,11821,5899,10427,6696,4031,4100,11383,
           4682,3279,5009,5085,3861,5925,2045,3306,3277,3817,2598,5041,918,803,
           2304,2770,1852,2150,1363,1522,1205,318,0,2173,1049,919,0,511,216,822)
DEN, LAST = 8192, 640
LIMIT, CAP, TAIL = 1999000, 1550000, 22


def ceildiv(x,y):
    return -((-x)//y)


def margin(m):
    # Linear interpolation error for q times the squared response,
    # plus that of the sinusoidal correction. Upper bounds in units of 1/Q.
    return ceildiv((5*(m+108)**2+2*m**2)*22**2*Q,8*(7*DEN)**2)


def endpoints(table):
    w, limit, cap = WEIGHTS, LIMIT, CAP
    assert Q==10**6 and len(w)==54 and min(w)>=0 and limit+cap<4*Q
    assert 5*(LAST+108)**2*22**2 <= 8*(7*DEN)**2
    assert LAST+1>=2
    k=LAST+1
    assert 2*TAIL*25*Q <= 4*k*(limit-cap)
    assert 2*TAIL*3*49*k*Q <= 25*(k*k-1)*(limit-cap)
    mod = 2*DEN
    budget = [limit-margin(m)-4 for m in range(1,LAST+1)]
    for a in range(DEN+1):
        q = sum(x*(Q+2-table[a*j%mod]) for j,x in enumerate(w,1))
        q = ceildiv(q*q,sum(w)**2*Q)
        low, high = -cap, cap
        u = v = z = 0
        for m in range(1,LAST+1):
            sine = table[(DEN//2-m*a)%mod]
            c = table[m*a%mod]
            base = m*Q+2*(m*u-v)
            tests = [(budget[m-1]*Q-q*(ceildiv(base,m)+2*m),-sine)]
            if m>1:
                d = m*(m*m-1)
                raw = d*Q+2*(d*u+(1-3*m*m)*v+2*z)
                tests.append((budget[m-1]*Q-q*(ceildiv(raw,d)+2*m),sine))
            for b,t in tests:
                if t>0:
                    high=min(high,b//t)
                elif t<0:
                    low=max(low,ceildiv(b,t))
                else:
                    assert b>=0,(a,m,b)
            assert low<=high, (a,m,low,high)
            u += c
            v += m*c
            z += m**3*c
        yield low,high


def checks():
    a = [sum(WEIGHTS)]
    for j,w in enumerate(WEIGHTS,1):
        a = add(a,chebyshev(j),-w)
    t = TAIL*sum(WEIGHTS)**2
    leaves,depth = prove(homogeneous(add([t,-t],multiply(a,a),-1)))
    a = list(endpoints(make_cosines(DEN)))
    gap,k = min((min(u,y)-max(l,x),i) for i,((l,u),(x,y)) in enumerate(zip(a,a[1:])))
    assert gap==16756,(gap,k)
    return dict(intervals=len(a)-1, gap=gap, narrowest=k, limit=LIMIT,
                leaves=leaves, depth=depth)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    print(checks())
