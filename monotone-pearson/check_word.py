"""Independent dot products and cycle checks on finite contrast games."""
from fractions import Fraction
import json

from word_game import game,upper,solve_pair,gate,exclusions,form


def bits(x,n):
    return [(x>>j)&1 for j in range(n)]


def transitions(u,x,n,h):
    assert x % (1<<h) == u//3
    a = bits(x,n+h)
    current = {(u%3,0)}
    for j in range(n):
        nxt = set()
        for state,charge in current:
            if state == 2:
                nxt.add((0,charge))
            else:
                cost = charge+int(state == 0)
                nxt.add((0,cost))
                if a[j] == a[j+1]:
                    nxt.add((1,cost))
                if state == 0:
                    nxt.add((2,cost))
        current = nxt
    return {(3*(x>>n)+state,c) for state,c in current}


def direct(x,h,n,pairs,D):
    # Independent evaluation on explicit windows, no moment recurrence.
    v = bits(x,n+h)
    sums,slopes = [],[]
    for i,j in pairs:
        a = [v[k+i]-v[k+j] for k in range(n)]
        sums.append(sum(a))
        slopes.append(sum(u*(2*k-n+1) for k,u in enumerate(a)))
    return tuple(D//n*sums[i]*sums[j]+3*D//(n*max(n*n-1,1))*slopes[i]*slopes[j]
                 for i in range(len(pairs)) for j in range(i,len(pairs)))


def exhaustive():
    count = 0
    for word,length in [('01',7),('011',8),('1011',5),('0011',5)]:
        h = len(word)-1
        _,D,pairs,g = game(word,limit=length)
        for n in range(1,length+1):
            for x in range(1 << (h+n)):
                f = direct(x,h,n,pairs,D)
                assert f == form(n,x,h,(x%(1<<n)).bit_count(),pairs,D)
                for mode in range(3):
                    u = 3*(x % (1<<h))+mode
                    for v,c in transitions(u,x,n,h):
                        # Domination of a convex combination can hold without
                        # entrywise dominance of either extreme representative.
                        for p in (0,1,2):
                            w = [1+(i+p)%3 for i in range(len(pairs))]
                            factors = [a*b*(1 if i==j else 2) for i,a in enumerate(w)
                                       for j,b in enumerate(w) if j>=i]
                            def dot(row):
                                return sum(a*b for a,b in zip(row,factors))
                            assert any(d<=c and dot(q)>=dot(f) for d,q,_,_ in g[u,v])
                        count += 1
    return count


def certificate(G,rho):
    low,high,p,price,mix = solve_pair(G,rho,46)
    order,D,pairs,edges = G
    assert pairs == [(1,0),(2,0)]
    mass = charge = a = b = c = Fraction()
    raw = []
    for w,cycle in mix:
        assert w>=0
        mass += w
        data = []
        for j,(u,v,(cost,f,n,x)) in enumerate(cycle):
            assert cycle[(j+1)%len(cycle)][0] == v
            assert (v,cost) in transitions(u,x,n,2)
            assert f == direct(x,2,n,pairs,D)
            k = w/len(cycle)
            charge += k*cost
            a += k*f[0]/D
            b += k*f[1]/D
            c += k*f[2]/D
            data.append([u,v,cost,n,x])
        raw.append(dict(mass=str(w),cycle=data))
    assert mass <= 1 and charge <= rho
    if a > b and c > b:
        optimal = (a*c-b*b)/(a+c-2*b)
    else:
        optimal = min(a,c)
    assert optimal == 2*low
    upper_value,pot = upper(G,rho,[p.denominator-p.numerator,p.numerator],price)
    assert upper_value == 2*high
    for (u,v),row in edges.items():
        for cost,f,n,x in row:
            r,t,s = direct(x,2,n,pairs,D)
            energy = ((1-p)**2*r+2*p*(1-p)*t+p*p*s)/D
            assert energy-price*cost <= upper_value-price*rho+pot[v]-pot[u]
    assert high-low < Fraction(1,10**12)
    if rho == Fraction(3,2):
        setup = exclusions(G,rho,[p.denominator-p.numerator,p.numerator],price)
        for tau in (Fraction(),Fraction(1,2),Fraction(-2,3)):
            k,g = 16000,2**17
            assert gate(setup,k,Fraction(725,1000)*(1-tau*tau)*k*g*g/2,g,tau)
    return dict(ratio=str(rho),lower=str(low),upper=str(high),p=str(p),price=str(price),
                potentials=list(map(str,pot)),mixture=raw)


def main():
    G = game('011')
    ratios = [Fraction(n,d) for n,d in [(1,2),(1,1),(6,5),(5,4),(4,3),(3,2),(5,3),(7,4),(2,1)]]
    alo,ahi,_,_,_ = solve_pair(game("010"),Fraction(1),46)
    assert alo <= 1 <= ahi and ahi-alo < Fraction(1,10**12)
    data = dict(alternating=[str(alo),str(ahi)],small_paths=exhaustive(),word='011',vertices=G[0],edges=sum(map(len,G[3].values())),
                bounds=[certificate(G,rho) for rho in ratios])
    print(json.dumps(data,indent=2,sort_keys=True))


if __name__ == '__main__':
    main()
