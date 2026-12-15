"""At most 12 probes for existence. Output-sensitive probes for reporting.

See EDGES.md. A failed sufficient test returns None. The separation margin
is a promise about every score, not something inferred from the samples.
"""
from fractions import Fraction as F
from itertools import chain
from binary_cutoff import Signal, binary_floor, terms
from bulk_search import compare


def gate(k,M,G,tau):
    u,g,_=terms(G,tau)
    if k<1 or M<=0 or u+g>=1:
        return False
    M=F(M)
    Y=2*g*M-6*u
    z=max(0,(u+g)*Y-(48*k+6))
    return Y>0 and Y**2+z*z/(1-(u+g)**2)>M*F(105000*k+85097,100000)


def exists(n,read):
    """Read the first and last six sites, with no duplicates."""
    if n<0:
        raise ValueError('negative start count')
    return any(read(i) for i in chain(range(min(6,n)),range(max(6,n-6),n)))


def report(n,read):
    """Inclusive maximal passing intervals. Uses at most 10*I+12 probes."""
    if n<0:
        raise ValueError('negative start count')
    i=run=0
    state=False
    while i<n:
        value=bool(read(i))
        if value!=state:
            if state:
                yield run,i-1
            run=i
            state=value
        i+=1
        if i-run>=6 and i<n-6:
            i=n-6
    if state:
        yield run,n-1


def search(text,template,G,tau,*,all_intervals=False):
    """Return existence, or an interval iterator if all_intervals is set."""
    x,y=Signal(text),Signal(template)
    W=y.n
    if x.n<W:
        raise ValueError('text shorter than template')
    letters={v for n,a,d in x.ramps for v in (a,a+d*(n-1))}
    if len(letters)!=2 or any(d and n>2 for n,a,d in x.ramps):
        raise ValueError('two distinct text values required')
    if W*y.squares[-1]==y.sums[-1]**2:
        raise ValueError('constant template')
    n=x.n-W+1
    M=binary_floor(x,W,min(letters),max(letters)-min(letters))
    if M<=0:
        raise ValueError('constant window')
    if n>12 and not gate(len(y.ramps),M,G,tau):
        return None
    threshold=F(tau)
    method=report if all_intervals else exists
    return method(n,lambda i:compare(x,y,i,threshold))
