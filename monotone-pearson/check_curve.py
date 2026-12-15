"""An eleven-cycle basis and eight curved pieces for the word 011."""
from fractions import Fraction as F
from itertools import combinations
from math import isqrt
import json

from check_algebraic import potentials
from check_quartic import primitive,add,scale,sub,at,cycle,signs
from three_curve import (BANK,PAIRS,SPANS,ROOTS,ARCS,blend,deriv,sign,
                         on_root,boundary,below)

PATHS = [
    [[3,3,1,2,5]],
    [[3,6,1,2,9],[6,3,1,2,6]],
    [[0,3,1,2,4],[3,11,2,3,25],[11,8,1,2,11],[8,0,1,3,6]],
    [[0,3,1,2,4],[3,11,2,3,25],[11,8,1,2,11],[8,0,1,4,14]],
    [[0,6,2,6,188],[6,2,2,3,6],[2,5,1,2,4],[5,9,1,4,49],[9,3,2,6,67],[3,11,2,3,25],[11,8,1,2,11],[8,0,1,4,14]],
    [[0,6,2,6,188],[6,2,2,3,6],[2,5,1,2,4],[5,9,1,3,25],[9,3,2,6,67],[3,11,2,3,25],[11,8,1,2,11],[8,0,1,3,6]],
    [[2,5,1,2,4],[5,3,1,4,17],[3,11,2,3,25],[11,8,1,2,11],[8,6,1,4,46],[6,2,2,3,6]],
    [[0,6,2,6,188],[6,8,2,3,22],[8,0,1,3,6]],
    [[0,6,2,6,188],[6,8,2,3,22],[8,0,1,4,14]],
    [[0,0,2,6,60]],
    [[0,6,2,6,188],[6,0,2,3,6]]]


def bracket(i):
    a,b,c = ROOTS[i]
    d = 10**15
    D = b*b-4*a*c
    assert c>0 and a*(a+b+c)<0 and isqrt(D)**2<D
    k = 1 if b>0 else -1
    t = (-b*d+k*(isqrt(d*d*D)+int(k<0)))//(2*c)
    L,R = F(t,d),F(t+1,d)
    assert 0<L<R<F(9,25) and at(ROOTS[i],L)*at(ROOTS[i],R)<0
    return L,R


def root_sign(f,i):
    a,b,c = ROOTS[i]
    x,y,z = (tuple(f)+(0,0,0))[:3]
    assert len(f)<=3
    u,v = x-z*F(a,c),y-z*F(b,c)
    lo,hi = [signs(u+v*p) for p in bracket(i)]
    assert lo==hi==sign(*on_root((x,y,z),i))
    return lo


def dual(T,P,p,q,strict=False):
    # Linear moment valuation at (p,q), possibly q != p*p.
    def lin(R):
        return R[0]+R[1]*p+R[2]*q
    t,s = lin(T),lin(P)
    assert min(t,s)>=0
    pi,rows = potentials(p,q,t,s)
    assert len(rows)==1016+128
    for a,b,charge,values in rows:
        u = min(t+s*c+pi[3*b+i%3]-pi[3*a+i//3]
                for i,c in enumerate(charge) if c<10**6)
        if len(values)==1:
            assert u>=values[0]
            continue
        z = [(u-values[j])*(8+j)*((8+j)**2-1) for j in range(4)]
        A,B,C,D = z[0],z[1]-z[0],z[2]-2*z[1]+z[0],z[3]-3*z[2]+3*z[1]-z[0]
        assert D==6*u and D>=0
        for _ in range(80):
            assert A>0 if strict else A>=0
            if B>=0 and C>=0:
                break
            A,B,C = A+B,B+C,C+D
        else:
            raise AssertionError("tail incomplete")
    if strict:
        return pi,rows
    return max(pi)-min(pi)


def nodes(i):
    a,b,c = ROOTS[i]
    return [(x,-(a+b*x)/c) for x in bracket(i)]


def control(j):
    T,P = ARCS[j]
    a,b = SPANS[j]
    l,r = bracket(a)[0],bracket(b)[0]
    m = F(1,3) if j in (0,3) else F(round((l+r)*5000),10000)
    assert all((x-m)*(y-m)<0 for x in bracket(a) for y in bracket(b))
    points = [(m,m*m)]
    for i in a,b:
        points.extend(nodes(i))
        points.extend(((x+m)/2,x*m) for x in bracket(i))
    return m,max(dual(T,P,p,q) for p,q in points),len(points)


def endpoints(j):
    T,P = ARCS[j]
    i,k = PAIRS[j]
    lo,hi = BANK[i][0],BANK[k][0]
    assert lo<hi
    # The derivative numerator of -T'/P' is constant.
    delta = T[1]*P[2]-P[1]*T[2]
    assert delta
    side = None
    out = []
    for root in SPANS[j]:
        assert root_sign(T,root)>0 and root_sign(P,root)>=0
        assert root_sign(deriv(BANK[i][1:]),root)*root_sign(deriv(BANK[k][1:]),root)<0
        s = root_sign(deriv(P),root)
        assert s and side in (None,s)
        side = s
        def ratio(z):
            return -at(deriv(T),z)/at(deriv(P),z)
        r,t = sorted(ratio(x) for x in bracket(root))
        assert lo<r<t<hi
        out.append((r,t))
    assert out[0][1]<out[1][0]
    return out


def intersections():
    # Vertices of the tree are row numbers. Two lines meet exactly
    # when their two edges in the tree share a vertex.
    groups = {}
    for j,k in combinations(range(len(ARCS)),2):
        T,P = [sub(f,g) for f,g in zip(ARCS[j],ARCS[k])]
        shared = set(PAIRS[j]) & set(PAIRS[k])
        if not any(P):
            assert any(T) and not shared
            continue
        r = next(-F(t,p) for t,p in zip((*T,0,0),P) if p)
        assert (add(T,scale(r,P))==(0,)) == bool(shared)
        if shared:
            h, = shared
            assert BANK[h][0] == r
            groups.setdefault(h,set()).update((j,k))
    assert sum(len(g)-1 for g in groups.values())==7
    return {h:sorted(j+1 for j in g) for h,g in groups.items()}


def corners():
    for i,k,root,left,right in [(2,1,0,None,0),(8,9,1,5,6)]:
        r,*f = BANK[i]
        assert BANK[k][0]==r and root_sign(sub(f,BANK[k][1:]),root)==0
        assert root_sign(deriv(f),root)*root_sign(deriv(BANK[k][1:]),root)<0
        A,B = ((0,0,0),tuple(f)) if left is None else ARCS[left]
        T,P = ARCS[right]
        assert root_sign(sub(B,P),root)>0
        for t,p in [(A,B),(T,P)]:
            assert root_sign(sub(add(t,scale(r,p)),f),root)==0
        for t,p in ARCS:
            # At either kink, the only possible arc row with that
            # charge attaining the value is the indicated polynomial.
            z = sub(add(t,scale(r,p)),f)
            assert root_sign(z,root)>0 or z==(0,)


def tight_profiles(T,P,probes):
    """Simple cycles on edges tight at every moment probe."""
    from check_algebraic import cases
    from check_complete import code
    def tight(p,q):
        pi,rows = dual(T,P,p,q,strict=True)
        t,s = [f[0]+p*f[1]+q*f[2] for f in (T,P)]
        assert min(t,s)>0
        edges = set()
        for (a,b,charge,values),(n,bits,long) in zip(rows,cases(),strict=True):
            if long:
                continue  # strict slack on every representative
            for i,c in enumerate(charge):
                if c<10**6:
                    u,v = 3*a+i//3,3*b+i%3
                    if t+s*c+pi[v]-pi[u] == values[0]:
                        edges.add((u,v,c,n,code(bits)))
        return edges
    edges = set.intersection(*(tight(p,q) for p,q in probes))
    found = {}
    def walk(r,v,path,seen):
        if r==v and path:
            charge,((a,b),(t,d)) = cycle('011',path)
            assert b==t
            key = (charge,a,2*(b-a),a-2*b+d)
            found.setdefault(key,path)
            return
        for e in sorted(edges):
            if e[0]==v and e[1]>=r and e[1] not in seen:
                walk(r,e[1],path+[e],seen|{e[1]})
    for r in range(12):
        walk(r,r,[],set())
    return found


def classify():
    # Only the four leaf arcs and two corners are needed for uniqueness.
    records = []
    extra = (F(10,7),F(75,49),F(-158,245),F(577,735))
    for j in (2,4,6,7):
        a,b = SPANS[j]
        x = F(round((bracket(a)[0]+bracket(b)[0])*5000),10000)
        assert all((u-x)*(v-x)<0 for u in bracket(a) for v in bracket(b))
        found = tight_profiles(*ARCS[j],[(x,x*x)])
        want = {BANK[k] for k in PAIRS[j]}
        if j==4:
            want.add(extra)
            r,*f = extra
            assert blend(*ARCS[j],r)==tuple(f) and r<endpoints(j)[0][0]
        assert set(found)==want
        records.append(dict(arc=j+1,probe=str(x),profiles=pack(found)))
    for root,base,other,lines in [(0,2,1,(((0,0,0),BANK[2][1:]),ARCS[0])),
                                 (1,8,9,(ARCS[5],ARCS[6]))]:
        T,P = [scale(F(1,2),add(x,y)) for x,y in zip(*lines)]
        found = tight_profiles(T,P,nodes(root))
        assert BANK[base] in found and BANK[other] in found
        assert len(found)==(5 if root==0 else 2)
        r,*f = BANK[base]
        for row in found:
            if row!=BANK[base]:
                assert row[0]==r and root_sign(sub(f,row[1:]),root)==0
                assert root_sign(deriv(f),root)*root_sign(deriv(row[1:]),root)<0
        records.append(dict(corner=str(r),profiles=pack(found)))
    return records


def pack(found):
    return [dict(coefficients=list(map(str,key)),path=path) for key,path in sorted(found.items())]


def figures(interval):
    D = 10**12
    a,b = [x*D//1 for x in interval]
    assert a==b
    return [a,a+1,D]


def arithmetic():
    assert on_root(BANK[2][1:],0)[1] != 0
    zeros = [F(0)]
    previous = F(1)
    total_low = total_high = F()
    def sqrt_bounds(y):
        d = 10**18
        z = isqrt(y*d*d//1)
        return F(z,d),F(z+1,d)
    def check_gap(T,P,i,l,r):
        _,m,_ = on_root(T,i)
        _,n,_ = on_root(P,i)
        if n:
            z = -m/n
            assert z<l or z>r
            zeros.append(z)
        else:
            assert m and not r
            zeros.append(None)
    for j,((T,P),(a,b)) in enumerate(zip(ARCS,SPANS)):
        (l,L),(r,R) = endpoints(j)
        check_gap(T,P,a,previous,L)
        if j==5:
            check_gap(T,P,b,r,F(5,3))
            previous = F(5,3)
        else:
            previous = r
        # K_j = |delta| (right-left) /
        # (sqrt(8 a_left a_right) (sqrt(a_left)+sqrt(a_right))).
        d = abs(T[1]*P[2]-T[2]*P[1])
        al,au = sorted(T[2]+t*P[2] for t in (l,L))
        bl,bu = sorted(T[2]+t*P[2] for t in (r,R))
        assert P[2] and min(al,bl)>0
        total_low += d*(r-L)/(sqrt_bounds(8*au*bu)[1]*(sqrt_bounds(au)[1]+sqrt_bounds(bu)[1]))
        total_high += d*(R-l)/(sqrt_bounds(8*al*bl)[0]*(sqrt_bounds(al)[0]+sqrt_bounds(bl)[0]))
    check_gap(*ARCS[-1],6,previous,None)
    assert figures((total_low,total_high))==[85795274878,85795274879,10**12]
    return dict(root_coefficient_zeros=list(map(str,zeros)),constant=figures((total_low,total_high)))


def lean_arcs():
    from pathlib import Path
    source = (Path(__file__).parent/'ThreeBasis.lean').read_text()
    lines = source.split('def line : Nat → Line')[1].split('def onLine')[0]
    rows = [row.split('⟨')[1].split('⟩')[0] for row in lines.splitlines() if '⟨' in row]
    assert len(rows)==8
    for (T,P),row in zip(ARCS,rows):
        assert [840*c for pair in zip(T,P) for c in pair]==list(map(int,row.split(',')))


def finite_example():
    from binary_cutoff import (THREE,FOUR,FIVE,Signal,curve_gate,beyond,incidence,
        monotone_count,text_gate,ap_gate,monotone_gate,rigid_gate,rigid_if_promised,
        binary_floor,intervals,first_dot)
    from check_alphabet import compare
    from check_stability import crop
    W,u,n,G,t,N = 2**40,9998,1000,512,F(1,2),602783000
    b = N-u
    X = N*(W-N)
    C = 2*X-(u+n)*W
    Y = 4*X-2*u*W
    B = 2**64
    A = isqrt(B*B*X*(2*u*W)//(4*C*C-X*Y))
    wave = [(2,0,1)]
    text = wave*(n//2)+[(b-n,1,0)]+wave*(u+n//2)+[(W-b-2*u-n,0,0)]+wave*(n//2)
    pat = [(b,2*A,0)]+[(2,A-B,2*B)]*u+[(W-b-2*u,0,0)]
    x,y = Signal(text),Signal(pat)
    r,s = len(text),len(pat)
    assert (r,s)==(11500,10000) and x.n==W+n and y.n==W
    den = W*y.squares[-1]-y.sums[-1]**2
    assert den==A*A*Y+B*B*2*u*W
    # The dot product has only two values. Check both parities and
    # the two ends directly, and the margin inequality for each shift.
    for i in range(n+1):
        side = (-1)**i
        ones = n//2-(i//2)+(b-n)+i//2
        assert ones==b-n//2
        v = W*(2*A*ones+u*(A+side*B))-N*y.sums[-1]
        assert v==A*C+side*B*u*W
        assert side*compare(v,X*den,G+2*side,2*G)>=0
        if i in (0,1,313,524,n-1,n):
            sig = Signal(crop(text,i))
            assert sig.prefix(W)[0]==N and v==W*first_dot(sig,y)-N*y.sums[-1]
    M = binary_floor(x,W,0,1)
    assert M==F(X,W)
    assert not beyond(min(monotone_count(x),monotone_count(y)),M,G,t)
    assert not text_gate(incidence(x),M,G,t) and not ap_gate(s,M,G,t)
    assert not monotone_gate(monotone_count(y),M,G,t) and not rigid_gate(monotone_count(y),M,G,t)
    # Even with the new mass and variance terms the old three-window
    # price table would not pass. Check the other two tables as used.
    def target(h,w,L):
        a = t+F(1,G)
        z = 2*M/G-w*t
        assert z>0 and h>=2
        return (z*z+max(0,z*a-L)**2/(1-a*a))/M
    fee = F(min(a*s+b*r+c for a,b,c in THREE),10**6)
    need = target(2,F(17,25),F(17,25)*(3*s+1))
    assert need<fee
    for h,table in [(3,FOUR),(4,FIVE)]:
        assert target(h,F(h,2),4*h*s+F(h,2))<F(max(a*s+b*r+c for a,b,c in table.values()),10**6)
    v,w,_ = boundary(F(r,s))
    assert w==0 and 2*v*s+F(5359,5000)<need
    assert curve_gate(r,s,M,G,t)
    ans = rigid_if_promised(text,pat,G,t)
    assert ans==(True,True,n+1) and list(intervals(ans))==[(i,i) for i in range(0,n+1,2)]
    return dict(W=W,text_pieces=r,template_pieces=s,starts=n+1,hits=n//2+1,
                minority=N,threshold=str(t),G=G,old_price=str(fee),
                exact_with_cap=str(2*v*s+F(5359,5000)),target=str(need))


def main():
    lean_arcs()
    assert len(BANK)==len(PATHS)+1==12
    for j,path in enumerate(PATHS,1):
        for u,v,c,n,x in path:
            assert 0<=min(u,v) and max(u,v)<12 and 0<=x<2**(n+2) and 1<=n<160
        r,((a,b),(t,d)) = cycle("011",path)
        assert t==b and (r,a,2*(b-a),d-2*b+a)==BANK[j]
    assert len(set(PAIRS))==len(SPANS)==len(ARCS)==8
    assert {h for pair in PAIRS for h in pair}==set(range(2,12))-{9}
    for (T,P),(i,k) in zip(ARCS,PAIRS):
        for index in i,k:
            r,*f = BANK[index]
            assert blend(T,P,r)==tuple(f)
    corners()
    assert root_sign(ARCS[-1][1],6)==0
    assert SPANS[0][0]==0 and SPANS[-1][1]==6 and SPANS[5][1]==SPANS[6][0]==1
    results = []
    previous = 1
    initial = nodes(0)
    cap = max(dual((0,0,0),BANK[2][1:],p,q) for p,q in initial)
    controls = len(initial)
    for j,((a,b),(T,P)) in enumerate(zip(SPANS,ARCS)):
        lo,hi = endpoints(j)
        if j:
            assert a==SPANS[j-1][1]
            if j==6:
                assert previous<F(5,3)<lo[0]
            else:
                for f,g in zip(ARCS[j-1],ARCS[j]):
                    assert not root_sign(sub(f,g),a)
        assert previous<lo[0] and hi[1]<2
        previous = hi[1]
        m,d,probes = control(j)
        controls += probes
        cap = max(cap,d)
        results.append(dict(pair=PAIRS[j],roots=[a,b],middle=str(m),potential_cap=str(d),
                            start=figures(lo),stop=figures(hi),T=list(map(str,T)),P=list(map(str,P))))
    assert cap<=F(10718,10000)
    # Independent rational certificates for the original query set.
    from pathlib import Path
    data = json.loads((Path(__file__).parent/'word_checks.json').read_text())
    for row in data['bounds']:
        x = F(row['ratio'])
        assert not below(x,F(row['lower'])) and below(x,F(row['upper']))
    for j in range(8):
        lo,hi = endpoints(j)
        x = (lo[1]+hi[0])/2
        u,v,D = boundary(x)
        assert not v and not below(x,u) and below(x,u+F(1,10**100))
    print(json.dumps(dict(word="011",cycles=PATHS,roots=ROOTS,pieces=results,
                          intersections=intersections(),controls=controls,classification=classify(),
                          arithmetic=arithmetic(),finite=finite_example(),
                          potential_cap=str(cap)),sort_keys=True,indent=2))


if __name__ == "__main__":
    main()
