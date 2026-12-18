"""Storage-rate estimates. See FILTER-BANKS.md, PHASE-BOUND.md and SWITCH.md."""
import ast
import re
from decimal import Decimal as D, localcontext
from functools import lru_cache
from pathlib import Path

from storage_rate import information, rates


@lru_cache(None)
def certificate(n, *, rows_only=False):
    if n == 3:
        rows = [(2,[1],[[1,0,-1]])] + [(1,[1,s],[[1,s]]) for s in (1,-1)]
        a, p, z = 16,24,72
    else:
        if n not in (10,36):
            raise ValueError("unknown table")
        text = Path(__file__).with_name(f"Motif{n}.lean").read_text(encoding="utf-8")
        rows = [ast.literal_eval(line.strip().strip(",")[1:-1])
                for line in text.splitlines() if line.lstrip().startswith("⟨")]
        a,p,z = [int(re.search(fr"def {k}{n} : Int := ([0-9]+)",text)[1])
                 for k in ("mass","leading","constant")]
    assert len(rows) == n and a>0
    ac = {}
    bills = []
    for w,x,lines in rows:
        assert w>0 and x and set(x) <= {-1,1}
        for v in lines:
            assert v and all(a+c==2*b for a,b,c in zip(v,v[1:],v[2:]))
        y = sum(lines,[])
        d = (1+len(lines))*sum(t*t for t in y)
        assert d>0
        v = [0]*(len(x)+len(y)-1)
        for i,t in enumerate(x):
            for j,u in enumerate(reversed(y)):
                v[i+j] += t*u
        for k in range(len(v)):
            ac[k] = ac.get(k,0)+w*sum(t*u for t,u in zip(v,v[k:]))
        bills.append((w*len(x),d,sum(map(abs,v))))
    assert ac.pop(0)==a and not any(ac.values())
    assert p==sum(w*d for w,d,m in bills)
    assert z==sum(w*m*m for w,d,m in bills)
    if rows_only:
        return rows
    return a,p,z,tuple(bills)


def sufficient(r,n):
    a,p,z,bills = certificate(n)
    root = (2*r).sqrt()
    terms = [(D(w)/a, 2*D(d).sqrt()*m, d, D(3)*m*m/10) for w,d,m in bills]
    def value(t):
        return 2*t/root-sum(w*max(b*t,d*t*t+c) for w,b,d,c in terms)
    # Beyond the right endpoint F is nonpositive by the quadratic terms.
    lo,hi = D(0),2*a/(root*p)
    for _ in range(110):
        u,v = (2*lo+hi)/3,(lo+2*hi)/3
        if value(u) < value(v):
            lo = u
        else:
            hi = v
    gain = max(value((lo+hi)/2),D(a)/(2*p*r)-D(z)/a)
    if gain <= 0:
        return D("Infinity")
    return 1/(2*D(2).ln()*gain)


def bounds(rho):
    with localcontext() as ctx:
        ctx.prec = 65
        r = D(str(rho))
        low,old = rates(rho)
        low = max(low, information((2000*r/1999).sqrt()))
        if r >= D("0.177241"):
            return old,old,old,"pulse"
        high, label = min([(old,"pulse")]+[(sufficient(r,n),str(n)) for n in (3,10,36)])
        return low,high,old,label


if __name__ == "__main__":
    print("rho          lower       upper       pulse       upper/pulse  table")
    for r in ("0.00001","0.0001","0.0004","0.001","0.005","0.01","0.02","0.03",
              "0.04","0.1","0.177241","0.2","0.248"):
        l,u,p,n = bounds(r)
        print(f"{r:10} {l:.9f} {u:.9f} {p:.9f} {u/p:10.6f}   {n}")
