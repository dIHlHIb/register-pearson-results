"""Exact two-dimensional integer feasibility for a convex quadratic,
one affine half-plane and a box. All coefficients and bounds are integers.
The return value is an integer point, or None if the intersection is empty.
"""
from fractions import Fraction as F
from itertools import product
from math import ceil, floor

HALF = F(1,2)


def plus(x,y,a=1):
    return (x[0]+a*y[0],x[1]+a*y[1])


def cross(x,y):
    return x[0]*y[1]-x[1]*y[0]


def dot(x,y):
    return x[0]*y[0]+x[1]*y[1]


def cost(q,p):
    a,b,c,d,e,f = q
    x,y = p
    return x*(a*x+b*y+d)+y*(c*y+e)+f


def clip(poly, height):
    out=[]
    u=poly[-1]
    a=height(u)
    for v in poly:
        b=height(v)
        if a*b<0:
            out.append(plus(u,plus(v,u,-1),F(a,a-b)))
        if b>=0:
            out.append(v)
        u,a=v,b
    return out


def along(q,u,v):
    """Quadratic and linear coefficients along u + t v."""
    a,b,c,d,e,_ = q
    x,y=u
    i,j=v
    return i*(a*i+b*j)+c*j*j, i*(2*a*x+b*y+d)+j*(b*x+2*c*y+e)


def inside(q,poly):
    """A rational point at cost <= 1/2. The polygon is convex and CCW."""
    if not poly:
        return None
    for p in poly:
        if 2*cost(q,p)<=1:
            return p
    a,b,c,d,e,_=q
    det=4*a*c-b*b
    if det>0:
        p=F(b*e-2*c*d,det),F(b*d-2*a*e,det)
        # A degenerate clip may be a point or a segment.
        if (len(poly)>=3 and 2*cost(q,p)<=1
                and any(cross(plus(poly[k],poly[k-1],-1),plus(poly[k-1],poly[k-2],-1))
                        for k in range(len(poly)))
                and all(cross(plus(v,poly[k-1],-1),plus(p,poly[k-1],-1))>=0
                        for k,v in enumerate(poly))):
            return p
    for k,v in enumerate(poly):
        u=poly[k-1]
        w=plus(v,u,-1)
        i,j=along(q,u,w)
        if 0 < -j < 2*i:
            p=plus(u,w,F(-j,2*i))
            if 2*cost(q,p)<=1:
                return p
    return None


def reduce_basis(a,b):
    """Lagrange reduction in triangle coordinates, keeping lattice lifts."""
    def image(x):
        # Omit the common divisor det(a,b).
        return cross(x,b),cross(a,x)
    u,v=(1,0),(0,1)
    s,t=image(u),image(v)
    while True:
        if dot(s,s)>dot(t,t):
            u,v,s,t=v,u,t,s
        k=round(dot(s,t)/dot(s,s))
        if not k:
            return u,v,dot(t,t)
        v,t=plus(v,u,-k),plus(t,s,-k)


def feasible(box,q,g):
    """Box (xmin,xmax,ymin,ymax), q(x,y)<=0 and g(x,y)>=0."""
    l,h,r,s=box
    if l>h or r>s:
        return None
    a,b,c,d,e,f=q
    assert a>=0 and c>=0 and 4*a*c>=b*b
    normal=g[:2]

    def ok(p):
        return (l<=p[0]<=h and r<=p[1]<=s and
                dot(normal,p)+g[2]>=0 and cost(q,p)<=0)

    def line(p,v):
        lo=hi=None
        for A,B in ((v[0],p[0]-l),(-v[0],h-p[0]),
                    (v[1],p[1]-r),(-v[1],s-p[1]),(dot(normal,v),dot(normal,p)+g[2])):
            if A>0:
                bound=-(B//A)
                lo=bound if lo is None else max(lo,bound)
            elif A<0:
                bound=(-B)//A
                hi=bound if hi is None else min(hi,bound)
            elif B<0:
                return None
        if lo>hi:
            return None
        A,B=along(q,p,v)
        t=(lo if B>=0 else hi) if not A else min(hi,max(lo,(-B+A)//(2*A)))
        x=plus(p,v,t)
        return x if ok(x) else None

    if h==l:
        return line((l,0),(0,1))
    if r==s:
        return line((0,r),(1,0))
    for p in product((l,h),(r,s)):
        if ok(p):
            return p

    # Expand each integral constraint by 1/2. This leaves all integer
    # answers unchanged and gives a known inradius if any answer exists.
    poly=[(l-HALF,r-HALF),(h+HALF,r-HALF),(h+HALF,s+HALF),(l-HALF,s+HALF)]
    poly=clip(poly,lambda p: dot(normal,p)+g[2]+HALF)
    o=inside(q,poly)
    if o is None:
        return None
    for p in product(*[(floor(k),ceil(k)) for k in o]):
        if ok(p):
            return p
    unit=F(1,64*(1+sum(map(abs,q+g)))*(2+max(map(abs,box))))

    def far(form,width):
        z=F(width)
        while True:
            for sign in (1,-1):
                t=inside(q,clip(poly,lambda p: sign*form(plus(p,o,-1))-z))
                if t is not None:
                    return plus(t,o,-1)
            if z<=unit:
                return None
            z/=2

    u=far(lambda p:p[0],h-l+1)
    if u is None:
        return None
    v=far(lambda p:p[1]-p[0]*u[1]/u[0],4*(s-r+1))
    if v is None:
        return None
    # K contains triangle O,O+u,O+v and is contained in O+[-6,6]u+[-2,2]v.
    m,n,norm=reduce_basis(u,v)
    det=cross(m,n)
    assert abs(det)==1
    if 64*norm<=cross(u,v)**2:
        center=plus(o,plus(u,v),F(1,3))
        x=plus((0,0),m,round(cross(center,n)/det))
        x=plus(x,n,round(cross(m,center)/det))
        assert ok(x)
        return x
    mid=cross(m,o)/det
    radius=6*abs(cross(m,u))+2*abs(cross(m,v))
    # Normalized inter-line spacing > sqrt(3)/16.
    assert radius<60
    for k in range(ceil(mid-radius),floor(mid+radius)+1):
        x=line((k*n[0],k*n[1]),m)
        if x is not None:
            return x
    return None
