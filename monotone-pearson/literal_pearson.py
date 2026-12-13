"""A projection from Boolean intersection thresholds to exact Pearson queries."""
from monotone_sum import energy, fill, signal, CUT
from monotone_ov import calibration


def indices(blue, x):
    # An optional intersection at 0, two private alternatives and a fixed spacer.
    return (0 if x else (4 if blue else 2), 8 if blue else 6)


def setup(m,d,H,buffered=False):
    if min(m,d)<1 or not 0<=H<=d:
        raise ValueError('Require positive shape m,d and 0<=H<=d')
    h=16*(10*d)
    S=32*h
    T=m*m*S
    W=4_000_000+80*T
    V=4*(W**3-W)//3
    X=V+m*energy(h)+4*(m*2*d)
    extra=calibration(V,energy(h)-4*H+int(buffered),X,X)
    if buffered:
        c=V+energy(h)-4*H-3
        assert 10000**2*c*c<=9999**2*X*(X+extra)<10000**2*(c+2)**2
    return h,S,T,W,tuple(fill(extra))


def side(rows,H,blue,buffered=False):
    """Both sides are constructed independently. The row count is common."""
    m,d=len(rows),len(rows[0])
    h,S,T,W,hs=setup(m,d,H,buffered)
    packets=[]
    for i,row in enumerate(rows):
        if len(row)!=d or any(v not in (0,1) for v in row):
            raise ValueError('Expected rectangular Boolean matrix')
        offset=-i*S if blue else i*m*S
        packets.append((2*T+offset,h))
        for j,x in enumerate(row):
            for slot in indices(blue,x):
                packets.append((6*T+offset+8*(10*j+slot),-1 if blue else 1))
    if blue:
        pos=12*T
        for a in hs:
            packets.append((pos,a))
            pos+=8*a
        assert pos<=W
    return signal(W if blue else W+T,packets)


def difference_runs(ramps):
    """Canonical RLE of the first differences, storing the first sample separately."""
    out=[]
    def append(n,b):
        if n==0:
            return
        assert n>0 and b in (3,4,5)
        if out and out[-1][1]==b:
            n+=out.pop()[0]
        out.append((n,b))
    for j,(n,a,b) in enumerate(ramps):
        if j:
            append(1,a-prev)
        append(n-1,b)
        prev=a+(n-1)*b
    assert sum(k for k,_ in out)==sum(r[0] for r in ramps)-1
    return ramps[0][1],out


def restore(first,edges):
    """Convert slope runs back to nonoverlapping affine sample runs."""
    ramps=[]
    for n,b in edges:
        ramps.append((n,first,b))
        first+=n*b
    ramps.append((1,first,0))
    return ramps


def columns(rows,H,blue):
    start,edges=difference_runs(side(rows,H,blue))
    return [start]+[x for pair in edges for x in pair]


def design(m,d,H,blue):
    """Compile a fixed projection for canonical edge-run fields.
    Each returned triple gives the input address (-1 for constant) and the
    two possible integers in that field. Every bit is a constant or a literal.
    This small reference compiler uses O((md)^2) probes of individual fields.
    """
    a=[[0]*d for _ in range(m)]
    origin=columns(a,H,blue)
    result=[(-1,v,v) for v in origin]
    for j in range(m*d):
        i,k=divmod(j,d)
        a[i][k]=1
        new=columns(a,H,blue)
        a[i][k]=0
        assert len(new)==len(origin)
        for r,(x,y) in enumerate(zip(origin,new)):
            if x!=y:
                assert result[r][0]==-1
                result[r]=(j,x,y)
    return result


def evaluate(design,word):
    return [b if j>=0 and word[j] else a for j,a,b in design]

