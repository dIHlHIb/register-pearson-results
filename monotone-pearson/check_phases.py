"""Exact changes of the maximizing non-period-two four-bit word."""
from check_quartic import (F,ONE,X,add,scale,mul,sub,rem,primitive,at,matvec,dot,
                           cycle,forms,lincomb,roots,Root,prime_witness,lower,
                           upper,minimal,setup,json)
from check_complete import verify,times,EQUAL

SHORT = [[[0,10,2,4,56],[10,6,0,2,11],[6,11,2,3,26],[11,4,2,6,123],
          [4,21,1,3,57],[21,13,2,4,71],[13,15,0,2,20],[15,14,2,3,37],
          [14,19,2,6,388],[19,0,1,3,6]],
         [[0,10,2,4,56],[10,6,0,2,11],[6,11,2,3,26],[11,21,1,3,59],
          [21,13,2,4,71],[13,15,0,2,20],[15,14,2,3,37],[14,0,1,3,4]],
         [[0,21,1,3,56],[21,0,1,3,7]],[[6,6,1,2,10]]]
FLAT = [[[0,11,2,4,56],[11,0,2,9,507]],
        [[11,4,2,6,123],[4,11,2,4,57]],[[8,8,1,2,10]]]
FINAL = [[[6,7,2,4,34],[7,6,1,3,18]],[[4,12,2,10,5113],[12,4,2,4,28]],
         [[6,6,2,4,34]]]
UNIT = [[[8,8,1,2,10]],[[0,19,1,2,24],[19,0,1,3,6]],[[0,21,1,3,56],[21,0,1,3,7]]]


def line(z,T,P):
    t,p = [dot(z,matvec(M,z)) for M in (T,P)]
    v = scale(2,mul(add(*z),add(*z)))
    return t,p,v


def new_segment(word,paths,budgets):
    data = [cycle(word,path) for path in paths]
    if budgets:
        T,P,eq = forms(data)
    else:
        T = data[0][1]
        P = lincomb([(0,T)])
        eq = [lincomb([(1,M),(-1,T)]) for _,M in data[1:]]
    p,z = roots(word,eq)
    r = Root(p)
    assert all(r.sign(v)>=0 for v in z) and r.sign(add(*z))>0
    for M in eq:
        assert not r.sign(dot(z,matvec(M,z)))
    t,u,v = line(z,T,P)
    _,cert = upper(word,r,z,T,P)
    for a,b in [(t,'intercept'),(u,'price')]:
        assert not r.sign(sub(scale(cert['scale'],a),cert[b]))
    record = dict(word=word,paths=paths,root_poly=p,prime=prime_witness(p),
                  root=r.interval,weights=z,dual=cert)
    if budgets:
        for k in budgets:
            nums,den = lower(r,data,z,k)
            assert all(r.sign(g)>0 for g in nums)
        record['interval'] = list(map(str,budgets))
    else:
        nums,den = lower(r,data,z,None)
        assert all(r.sign(g)>0 for g in nums) and r.sign(u)==0
        start = add(*(scale(c,g) for (c,_),g in zip(data,nums)))
        record['start_bound'] = r.bracket(start,den)
        assert r.sign(sub(start,scale(F(91,50),den)))<0
    return (r,t,u,v),record


def norm_quadratic(f,t,p,v,g):
    # Norm over y satisfying g. Evaluate f((t+p*k)/v)*v^4 in Q[y]/g,
    # leaving k free.
    rows = [(f[-1],)]
    power = ONE
    for c in reversed(f[:-1]):
        power = rem(mul(power,v),g)
        rows = [rem(add(mul(a,t),mul(b,p)),g)
                for a,b in zip(rows+[(0,)],[(0,)]+rows)]
        rows[0] = add(rows[0],scale(c,power))
    A = tuple(w[0] for w in rows)
    B = tuple(w[1] if len(w)>1 else 0 for w in rows)
    return primitive(add(scale(g[2],mul(A,A)),scale(-g[1],mul(A,B)),scale(g[0],mul(B,B))))


def mod_gcd_degree(f,q,j=None):
    """Degree of gcd with x^(q^j)-x over a prime field."""
    def reduce(a,b):
        h = list(a)
        while len(h)>=len(b):
            c = (h.pop()*pow(b[-1],-1,q))%q
            for i,y in enumerate(reversed(b[:-1])):
                h[-1-i] = (h[-1-i]-c*y)%q
        while h and not h[-1]:
            h.pop()
        return tuple(h)
    def times(a,b):
        return reduce(tuple(x%q for x in mul(a,b)),f)
    if j is None:
        a = f
        b = tuple(i*x%q for i,x in enumerate(f) if i)
        while b and not b[-1]:
            b = b[:-1]
        while b:
            a,b = b,reduce(a,b)
        return len(a)-1
    x = X
    for _ in range(j):
        a = ONE
        for _ in range(q):
            a = times(a,x)
        x = a
    a,b = f,reduce(tuple(x%q for x in sub(x,X)),f)
    while b:
        a,b = b,reduce(a,b)
    return len(a)-1


def irreducible_eight(f):
    assert len(f)==9
    cert = {}
    for q in range(2,200):
        if not f[-1]%q or any(q%j==0 for j in range(2,q)):
            continue
        if mod_gcd_degree(f,q)!=0:
            continue
        # Factor degrees 4+4 or 6+2. Computing gcd degrees at
        # all divisors verifies the indicated factorization pattern.
        ds = [mod_gcd_degree(f,q,j) for j in (1,2,3,4,6)]
        if ds==[0,0,0,8,0]:
            cert['4+4'] = q
        if ds==[0,2,0,2,8]:
            cert['6+2'] = q
        if len(cert)==2:
            return cert
    raise ValueError(cert)


def ratio(t,u,v,k):
    return add(t,scale(k,u)),v


def value(line,k):
    r,t,u,v = line
    return r.bracket(*ratio(t,u,v,k))


def isolate_poly(f,lo,hi):
    D = 10**18
    a,b = int(lo*D),int(hi*D)
    def test(x):
        return at(f,F(x,D))>0
    side = test(a)
    assert side!=test(b)
    while a+1<b:
        m = (a+b)//2
        if test(m)==side:
            a = m
        else:
            b = m
    return [a,b,D]


def crossings(early,middle,flat,late):
    r,t,p,v = early
    s,a,b,c = middle
    u,x,_,y = flat
    l,g,h,d = late
    z = sub(v,scale(2,p))
    j = scale(2,t)
    m = sub(scale(5,c),scale(8,a))
    n = scale(8,b)
    A = r.bracket(j,z)
    B = s.bracket(m,n)
    assert F(A[0],A[2])>F(118,100) and F(A[1],A[2])<F(120,100)
    assert F(B[0],B[2])>F(125,100) and F(B[1],B[2])<F(150,100)
    H = minimal(u.p,x,y)
    f = norm_quadratic(H,g,h,d,l.p)
    primes = irreducible_eight(f)
    low,high = F(19,10),F(49,25)
    C = isolate_poly(f,low,high)
    # Bracket the actual crossing independently, avoiding conjugates.
    for k,side in zip(C[:2],(-1,1)):
        N = F(k,C[2])
        D = 10**27
        w = F(value(flat,N)[1],10**18)
        # Refine a rational separating value.
        left,right = int((w-F(1,10**18))*D),int(w*D)
        while left+1<right:
            mid = (left+right)//2
            if u.sign(sub(scale(mid,y),scale(D,x)))<0:
                left = mid
            else:
                right = mid
        assert u.sign(sub(scale(left,y),scale(D,x)))<0<u.sign(sub(scale(right,y),scale(D,x)))
        bound = right if side>0 else left
        assert l.sign(sub(scale(D,add(g,scale(N,h))),scale(bound,d)))==side
    return [dict(bracket=A,minimal_poly=minimal(r.p,j,z)),
            dict(bracket=B,minimal_poly=minimal(s.p,m,n)),
            dict(bracket=C,minimal_poly=f,factor_patterns=primes,plateau_poly=H)]


def other_prices():
    # The search only proposes prices. The independent infinite-family
    # check is the authority on their validity.
    from word_game import game,upper as proposed
    rows = []
    for word,x,p,v in [('0010',[293,500,207],F(1),F(1,2)),
                       ('0011',[0,86,14,0],F(26,25),F(13,25)),
                       ('0010',[246,513,241],F(0),F(6212677,10**7)),
                       ('0011',[0,84,16,0],F(783,1000),F(51617,10**5))]:
        _,pi = proposed(game(word,limit=12),F(1),x,p)
        row = dict(weights=x,potentials=list(map(str,pi)),price=str(p),upper=str(v),ratio='1')
        row['audit'] = verify(word,row)
        rows.append(row)
    return rows


def anchor():
    data = [cycle('0001',path) for path in UNIT]
    assert all(c==1 for c,_ in data)
    masses = [207,600,193]
    Q = lincomb([(F(i,1000),M) for i,(_,M) in zip(masses,data)])
    z = [(F(i,1000),) for i in [17,274,709]]
    y = matvec(Q,z)
    bound = min(c[0] for c in y)-dot(z,y)[0]/2
    assert bound>F(526,1000)
    return dict(paths=UNIT,masses=masses,anchor=[17,274,709],lower=str(bound))


def old(word):
    r,data,z,T,P = setup(word)
    if word=='0001':
        for k in [F(5,4),F(3,2)]:
            nums,_ = lower(r,data,z,k)
            assert all(r.sign(v)>0 for v in nums)
    return r,*line(z,T,P)


def phase_inputs(early,middle,flat,late,inner,block):
    """Bounds used verbatim in WordPhases.lean, units of 1/100000."""
    def check(L,j,a,b):
        r,t,p,v = L
        y = scale(100000,(t,p)[j])
        assert r.sign(sub(y,scale(a,v)))>=0 and r.sign(sub(scale(b,v),y))>=0
    check(early,0,29903,29904)
    check(early,1,24802,24803)
    check(middle,0,32931,32932)
    check(middle,1,22368,22369)
    check(flat,0,69358,69359)
    check(flat,1,0,0)
    check(late,0,64478,64479)
    check(late,1,2536,2537)
    check(inner,0,0,34634)
    check(inner,1,0,17494)
    check(block,0,0,36855)
    check(block,1,0,17465)
    for L,k,lo in [(early,'1.18',59100),(middle,'1.50',66400),
                   (flat,'1.82',69350),(late,'1.96',69400)]:
        a,_,d = value(L,F(k))
        assert a*100000>lo*d


def compare(early,middle,flat,late):
    inner,block = old('0010'),old('0011')
    phase_inputs(early,middle,flat,late,inner,block)
    def below(A,B,k):
        a,b = value(A,k),value(B,k)
        assert a[1]<b[0] and a[2]==b[2]
    k1,k2,k3,k4,k5,k6 = map(F,['1.18','1.25','1.5','1.82','1.9','1.96'])
    # On [0,1] use 0.526*k vs 0.52*k and k/2. On [1,1.18]
    # interpolate the two displayed lower endpoints of 0001.
    def bound(k):
        return F(12467,100000)+F(783,2000)*k
    a,_,d = value(early,k1)
    assert F(526,1000)>bound(1)
    assert F(a,d)>k1/2>bound(k1)
    assert k2/2>bound(k2)
    # From 1.18 to 1.25 use the price for 0010 below the middle pair.
    for k in [k1,k2]:
        _,b,d = value(inner,k)
        assert F(b,d)<k/2
    # After 1.25 the constant bound on 0010 is strict.
    assert F(6212677,10**7)<F(5,8)
    below(block,middle,k2)
    below(block,middle,k3)
    below(block,flat,k4)
    below(late,flat,k5)
    below(flat,late,k6)
    a,_,d = value(flat,k4)
    assert F(a,d)>F(5,8)
    return dict(unit=anchor(),auxiliary=other_prices())


def main():
    cube = times(EQUAL,times(EQUAL,EQUAL))
    assert times(cube,EQUAL)==cube
    early,A = new_segment('0001',SHORT,[F(118,100),F(120,100)])
    middle = old('0001')
    flat,B = new_segment('0001',FLAT,[])
    late,C = new_segment('0011',FINAL,[F(190,100),F(196,100)])
    result = dict(early=A,plateau=B,late=C,
                  switches=crossings(early,middle,flat,late),
                  comparisons=compare(early,middle,flat,late))
    from pathlib import Path
    lean = Path(__file__).with_name('WordOctic.lean').read_text()
    data = lean.split('def octic : List Int :=',1)[1].split(']',1)[0].split('[')[1]
    assert [int(x) for x in data.split(',')]==list(result['switches'][2]['minimal_poly'])
    assert result['switches'][2]['factor_patterns']=={'4+4':19,'6+2':29}
    print(json.dumps(result,sort_keys=True,indent=2))


if __name__=='__main__':
    main()
