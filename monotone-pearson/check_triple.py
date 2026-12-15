"""Integer witnesses for failure of two-periodicity just below the AP bound."""
from fractions import Fraction
from math import isqrt

from binary_cutoff import Signal,first_dot,shifted,rigid_if_promised,ap_gate,monotone_count,monotone_gate,text_gate,incidence
from check_alphabet import compare,sq


def project(bits,lengths,p,q):
    """Project q*(x1-x0)+p*(x2-x1) and clear denominators."""
    assert len(bits) == sum(lengths)+2 and bits[:2] == bits[-2:]
    u = [q*(b-a)+p*(c-b) for a,b,c in zip(bits,bits[1:],bits[2:])]
    y,values = [],[]
    for n in lengths:
        m = 840*sum(u[:n])//n
        t = sum((2*j-n+1)*a for j,a in enumerate(u[:n]))
        d = 840*3*t//(n*(n*n-1))
        block = [m+(2*j-n+1)*d for j in range(n)]
        assert sum(block) == 840*sum(u[:n])
        assert sum((2*j-n+1)*a for j,a in enumerate(block)) == 840*t
        values.extend(block)
        y.append((n,block[0],2*d))
        u = u[n:]
    assert sum(values) == 0
    return y,values


def block(word,lengths,p,q):
    x = [int(b) for b in word]
    y,v = project(x,lengths,p,q)
    dots = [sum(a*b for a,b in zip(x[j:],v)) for j in range(3)]
    assert sq(v) == 840*(q*(dots[1]-dots[0])+p*(dots[2]-dots[1]))
    return x[:-2],y,dots,sq(v)


def witness(size,G,tau,ratio):
    """Construct W+2 bits and W template entries in arithmetic runs.

    ratio is a target for 2*gamma²*M/((1-tau²)*s), a first-order proxy.
    Verify all three actual scores after rounding and centering.
    """
    tau = Fraction(tau)
    q = 10**15
    p = (82*q-isqrt(6230*q*q))//13
    ax,ay,ad,an = block('10010',[3],p,q)
    bx,by,bd,bn = block('10011000010',[3,6],p,q)
    b = (size-5)*(35*(2*q-p))//(2*(35*(2*q-p)+12*q+22*p))
    a = size-5-2*b
    assert min(a,b) > 0
    W = 4*int(ratio*(1-tau*tau)*size*G*G/2)
    M = W//4
    ones = W//2 - a*sum(ax)-b*sum(bx)-1
    zeros = W-len(ax)*a-len(bx)*b-1-ones
    L = min(ones,zeros)-2
    assert L > 0
    d = [a*u+b*v for u,v in zip(ad,bd)]
    n = a*an+b*bn
    mid = d[0]+min(d[1:])
    def at(t):
        return compare(mid+2*t*L,M*(n+2*t*t*L),2*tau.numerator,tau.denominator)
    low,high = -840*q,840*q
    assert at(low) < 0 and at(high) > 0
    while high-low > 1:
        h = (high+low)//2
        if at(h) > 0:
            high = h
        else:
            low = h
    t = low
    x = [(1,v,0) for v in ax]*a+[(1,v,0) for v in bx]*b
    x.extend([(1,1,0),(zeros,0,0),(ones,1,0),(2,1,-1)])
    y = ay*a+by*b+[(1,0,0),(L,-t,0),(zeros-L,0,0),(L,t,0),(ones-L,0,0)]
    assert len(y) == size
    X,Y = Signal(x),Signal(y)
    assert X.n == W+2 and Y.n == W and Y.sums[-1] == 0
    norm = M*(n+2*t*t*L)
    assert Y.squares[-1]*M == norm
    actual = []
    for j in range(3):
        assert X.prefix(W) == (W//2,W//2)
        z = first_dot(X,Y)
        assert z == d[j]+L*t
        sign = -1 if j == 0 else 1
        target = tau+Fraction(sign,G)
        assert sign*compare(z,norm,target.numerator,target.denominator) >= 0
        actual.append(z)
        X = shifted(X)
    assert rigid_if_promised(x,y,G,tau) is None
    assert not ap_gate(size,M,G,tau)
    return dict(W=W,M=M,s=size,G=G,tau=str(tau),dots=actual,denominator_squared=norm,
                first_order_ratio=str(Fraction(2*M,G*G*size)/(1-tau*tau)),
                decisions=[False,True,True],cycles=[a,b],baseline=t)


def two_trains(kind,size,G,tau,ratio):
    """Two rational trains, one zero bridge and a common plateau pair."""
    q = 10**15
    if kind == 'text':
        p = 2*q-isqrt(3*q*q)
        a_word,b_word = '1010','110011'
        # The derivative of 2(1-p)² is -4(1-p), of 1+p² is 2p.
        b = (size-7)*2*(q-p)//(2*(2*q-p))
        a = size-7-2*b
    else:
        p = 3*q-isqrt(8*q*q)
        a_word,b_word = '10010','110011'
        # The derivative of 2-2p+2p² is -2+4p, of 3/2+p+3p²/2 is 1+3p.
        b = (size-7)*(2*q-4*p)//(3*q-p)
        a = size-7-b

    def train(word):
        v = [int(c) for c in word]
        d = [2*(q*(z-u)+p*(w-z)) for u,z,w in zip(v,v[1:],v[2:])]
        if kind == 'monotone' and word == b_word:
            d[:2] = [sum(d[:2])//2]*2
        if kind == 'monotone':
            assert d == sorted(d)
        y = [(2,d[i],d[i+1]-d[i]) for i in range(0,len(d)-1,2)]
        if len(d)%2:
            y.append((1,d[-1],0))
        assert sum(d) == 0
        return v[:-2],y

    ax,ay = train(a_word)
    bx,by = train(b_word)
    # Labels 10 and 11 are the two states. The bridges carry zero template.
    bits = ax*a+[1,0]+bx*b+[1,1]
    y = ay*a+[(2,0,0)]+by*b+[(2,0,0)]
    W = 4*int(ratio*(1-tau*tau)*size*G*G/2)
    M = W//4
    ones = W//2-sum(bits)-1
    zeros = W-len(bits)-1-ones
    L = min(ones,zeros)-2
    assert L > 0
    x = [(2,bits[i],bits[i+1]-bits[i]) for i in range(0,len(bits)-1,2)]
    if len(bits)%2:
        x.append((1,bits[-1],0))
    x.extend([(1,1,0),(zeros,0,0),(ones,1,0),(2,1,-1)])
    X = Signal(x)
    Y = Signal(y)
    n = Y.squares[-1]
    assert Y.n == len(bits) and Y.sums[-1] == 0
    d = [first_dot(u,Y) for u in (X,shifted(X),shifted(shifted(X)))]
    assert n == 2*(q*(d[1]-d[0])+p*(d[2]-d[1]))
    mid = d[0]+min(d[1:])
    lo,hi = -2*q,2*q
    while hi-lo > 1:
        t = (lo+hi)//2
        if compare(mid+2*t*L,M*(n+2*t*t*L),2*tau.numerator,tau.denominator) > 0:
            hi = t
        else:
            lo = t
    t = lo
    y.extend([(1,0,0),(L,-t,0),(zeros-L,0,0),(L,t,0),(ones-L,0,0)])
    Y = Signal(y)
    assert X.n == W+2 and Y.n == W and Y.sums[-1] == 0
    if kind == 'text':
        assert len(x) <= size and len(y) == size
        gate,budget = text_gate,2*size
    else:
        assert monotone_count(Y) <= size
        gate,budget = monotone_gate,size
    dots = []
    norm = M*Y.squares[-1]
    for j in range(3):
        assert X.prefix(W) == (W//2,W//2)
        z = first_dot(X,Y)
        assert z == d[j]+L*t
        sign = -1 if j == 0 else 1
        cut = tau+Fraction(sign,G)
        assert sign*compare(z,norm,cut.numerator,cut.denominator) >= 0
        dots.append(z)
        X = shifted(X)
    assert rigid_if_promised(x,y,G,tau) is None
    bound = Fraction(536 if kind == 'text' else 858,1000)
    assert gate(budget,bound*(1-tau*tau)*size*G*G/2,G,tau)
    return dict(W=W,G=G,tau=str(tau),budget=size,kind=kind,cycles=[a,b],
                first_order_ratio=str(Fraction(2*M,G*G*size)/(1-tau*tau)),
                excluded_at_first_order_ratio=str(bound),dots=dots,denominator_squared=norm,
                decisions=[False,True,True])


def finite():
    from itertools import product
    total = 0
    p,q = 236127,1000000
    for n in range(1,12):
        for x in product((0,1),repeat=n+2):
            H = sum((i > 0 and v != x[i-1]) or (i+1 < len(x) and v != x[i+1])
                    for i,v in enumerate(x))
            assert incidence(Signal([(1,v,0) for v in x])) == H
            u = [q*(b-a)+p*(c-b) for a,b,c in zip(x,x[1:],x[2:])]
            v = sum((2*i-n+1)*a for i,a in enumerate(u))
            a,b,c,d = x[0],x[1],x[-2],x[-1]
            flip = int(a != b)-int(c != d)
            price = 9333744000000+2777767920258*flip
            scalar = max(n*n-1,1)
            assert 6*(sum(u)**2*scalar+3*v*v) <= price*n*scalar
            assert sum(u) == q*(c-a)+p*(d-b)
            assert abs(sum(u)) <= p+q
            assert abs(v) <= 2*(p+q)*(n-1)
            # Check the actual projected absolute mass over the piece.
            abs_num = sum(abs(sum(u)*scalar+3*v*(2*j-n+1)) for j in range(n))
            assert abs_num <= 4*(p+q)*n*scalar
            total += 1
    return total


def main():
    import json
    records = []
    for tau in (Fraction(0),Fraction(1,2),Fraction(-2,3)):
        for s,G,r in [(512,100,Fraction(7,10)),(16000,2**17,Fraction(311,400))]:
            v = witness(s,G,tau,r)
            if s == 16000:
                upper = Fraction(778,1000)
                assert ap_gate(s,upper*(1-tau*tau)*s*G*G/2,G,tau)
                v['excluded_at_first_order_ratio'] = str(upper)
            records.append(v)
        for kind,target in [('text',5355),('monotone',8574)]:
            records.append(two_trains(kind,16000,2**17,tau,Fraction(target,10000)))
    print(json.dumps(dict(projected_words=finite(),triples=records),indent=2,sort_keys=True))


if __name__ == '__main__':
    main()
