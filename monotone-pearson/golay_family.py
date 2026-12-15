"""A known binary text with N possible unique hits and a null template.

Construction cost is proportional to the segment count and independent of
the number of starts in the integer arithmetic model. See TRAINS.md.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from math import isqrt, lcm

def response(h,d):
    """Dot product of a decreasing ramp against a shifted signed step."""
    if d<0:
        d=-d
    if d<=h:
        return 2*h*h-2*h*d-d*d
    if d<2*h:
        return d*(d-2*h)
    return 0


def energy(h):
    return 2*h*(4*h*h-1)//3


def design(J,Q):
    # All anchors except the last cancel exactly.
    w = {1<<J:F(1)}
    for j in reversed(range(J)):
        h = 1<<j
        w[h] = sum(v*response(k,h) for k,v in w.items())/(h*h)
    total = sum(w[h]*isqrt(10**24*energy(h)) for h in w)
    m = {h:max(1,round(Q*w[h]*isqrt(10**24*energy(h))/total)) for h in w}
    A = sum(h*h*w[h] for h in w)
    E = sum(energy(h)*w[h]**2/m[h] for h in w)
    c = A*A/(2*sum(m.values())*E)
    return c,m,w,A,E


def golay(n):
    """n is a power of two. Use concatenation and a sign change."""
    if n<1 or n&(n-1):
        raise ValueError('expected power of two')
    a=b=(1,)
    while len(a)<n:
        a,b=a+b,a+tuple(-s for s in b)
    return a,b


@dataclass(frozen=True)
class Family:
    J:int
    Q:int
    B:int
    N:int
    W:int
    G:int

    def __post_init__(self):
        if (self.J<0 or self.Q<1 or self.N<1 or self.W%8 or
                self.G<=1 or self.B<=0 or self.B&(self.B-1)):
            raise ValueError('invalid parameters')
        c,m,w,a,e=design(self.J,self.Q)
        D=lcm(*m.values())
        assert all(v.denominator==1 for v in w.values())
        A=int(4*self.B*D*a)
        E=int(4*self.B*D*D*e)
        C=self.W//8
        T=4*sum(n.bit_count() for n in m.values())
        length=8*self.B*sum(h*m[h] for h in m)
        guard=self.N+2*(1<<self.J)
        # Each train has a leading guard. Reserve a final guard, then
        # two calibration pads. Fill to W/2 ones and W/2 zeros.
        zeros=self.W//2-length//2-(T+1)*guard-C-self.N
        ones=self.W//2-length//2-C-self.N
        if min(zeros,ones)<=0:
            raise ValueError('insufficient space')
        if self.W*(2*C*E+A*A)>2*C*A*A*self.G**2:
            raise ValueError('margin too small')
        k=4*self.B*sum(m.values())+T+5
        for key,val in dict(c=c,m=m,w=w,D=D,A=A,E=E,C=C,T=T,guard=guard,
                            zeros=zeros,ones=ones,k=k).items():
            object.__setattr__(self,key,val)

    def trains(self):
        for h in sorted(self.m):
            n=self.m[h]
            slope=self.D*int(self.w[h])//n
            while n:
                size=n&-n
                n-=size
                for seq in golay(self.B*size):
                    yield h,slope,seq
                    yield h,slope,tuple(-s for s in seq)

    def text(self):
        for h,_,seq in self.trains():
            yield self.guard,0,0
            for s in seq:
                yield h,int(s>0),0
                yield h,int(s<0),0
        yield self.guard+self.C+self.N,0,0
        yield self.C+self.N+self.ones,1,0
        yield self.zeros+self.N-1,0,0

    def template(self,u=None):
        """None gives the null input, via an out-of-range center."""
        if u is None:
            u=self.guard-1
        elif not 0<=u<self.N:
            raise IndexError(u)
        for j,(h,b,seq) in enumerate(self.trains()):
            yield self.guard-(u if j==0 else 0),0,0
            for s in seq:
                f=2*self.C*b*s
                yield 2*h,f*(2*h-1),-2*f
        yield self.guard+u,0,0
        yield self.C,self.A,0
        yield self.N,0,0
        yield self.C,-self.A,0
        yield self.N+self.ones+self.zeros,0,0

    def score(self,u,i):
        """Uncentered integer dot product for the generated signals."""
        d=i-(self.guard-1 if u is None else u)
        s=sum(int(v)*response(h,d) for h,v in self.w.items())
        return self.C*(4*self.B*self.D*s-self.A)

    def norm(self):
        return 4*self.C**2*self.E+2*self.C*self.A**2

    def ratio(self):
        return F(self.W,2*self.k*self.G*self.G)
