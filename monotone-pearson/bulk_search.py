"""At most five exact decision probes for a promised binary Pearson input.

Uses only the template's arithmetic piece count and the normalized variance
floor. The separation promise is external. A failed test returns None.
"""
from lag_two import dot
from dataclasses import dataclass
from fractions import Fraction as F
from binary_cutoff import Signal, binary_floor, terms


@dataclass(frozen=True)
class Result:
    starts: int
    pattern: tuple
    probes: tuple

    def at(self,i):
        if not 0<=i<self.starts:
            raise IndexError(i)
        if len(self.pattern)==4:
            return self.pattern[i%4]
        return self.pattern[0 if i==0 else 2 if i==self.starts-1 else 1]

    def intervals(self):
        """Maximal passing intervals, inclusive. Space independent of output."""
        if len(self.pattern)==4:
            # Every periodic tile returned here has both symbols.
            i = 0
            while i<self.starts:
                if not self.at(i):
                    i += 1
                    continue
                first = i
                while i<self.starts and self.at(i):
                    i += 1
                yield first,i-1
        else:
            a,b,c = self.pattern
            if b:
                yield int(not a),self.starts-1-int(not c)
            else:
                if a:
                    yield 0,0
                if c:
                    yield self.starts-1,self.starts-1


def decode(n,read):
    """Decode on the certified language. read(i) returns one Boolean."""
    if n<7:
        raise ValueError('at least seven starts required')
    probes = []
    def ask(i):
        probes.append(i)
        return bool(read(i))
    a,b,c = ask(0),ask(1),ask(2)
    if b!=c or a==b:
        d = ask(3)
        if b!=c or b!=d:
            return Result(n,(a,b,c,d),tuple(probes))
    elif ask(4)==a:
        return Result(n,(a,b,c,b),tuple(probes))
    last = ask(n-1)
    return Result(n,(a,b,last),tuple(probes))


def certified(s,M,G,tau):
    """Path bound at h=6. M is in binary 0,1 units."""
    u,g,_ = terms(G,tau)
    A = u+g
    if M<=0 or s<1 or A>=1:
        return False
    M = F(M)
    Y = 2*g*M-3*u
    if Y<=0:
        return False
    z = max(0,Y*A-(24*s+3))
    return Y*Y+z*z/(1-A*A)>M*F(6*s+4,5)


def compare(x,y,i,threshold):
    W = y.n
    a,b = x.prefix(i)
    u,v = x.prefix(i+W)
    p,q = y.sums[-1],y.squares[-1]
    E = (W*(v-b)-(u-a)**2)*(W*q-p*p)
    if E<=0:
        raise ValueError('constant window or template')
    z = W*dot(x,y,i)-(u-a)*p
    d = (z*threshold.denominator)**2-E*threshold.numerator**2
    return (z>0 and d>0) if threshold>=0 else (z>=0 or d<0)


def bulk_if_promised(text,template,G,tau,*,floor=None):
    """Strict Pearson > tau. All scores must exist and be at least 1/G
    away from tau. If supplied, floor must be a valid lower bound on
    the least centered sum of squares after normalizing the text to bits.
    """
    x,y = Signal(text),Signal(template)
    W = y.n
    if x.n<W:
        raise ValueError('text shorter than template')
    letters = {v for n,a,d in x.ramps for v in (a,a+d*(n-1))}
    if len(letters)!=2 or any(d and n>2 for n,a,d in x.ramps):
        raise ValueError('two distinct text values required')
    if W*y.squares[-1]==y.sums[-1]**2:
        raise ValueError('constant template')
    n = x.n-W+1
    M = binary_floor(x,W,min(letters),max(letters)-min(letters)) if floor is None else F(floor)
    if n<7 or not certified(len(y.ramps),M,G,tau):
        return None
    return decode(n,lambda i:compare(x,y,i,F(tau)))
