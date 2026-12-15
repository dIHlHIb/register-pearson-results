"""A 109-piece binary Pearson dictionary for every 12-separated hit set.

All coordinates are zero based. The methods bit() and template() provide
random access without materializing the exponentially long text.
"""
from fractions import Fraction
from functools import lru_cache
from itertools import product


TILES = (
    ("010000", (-10,7,-6,-5,-4,-3)),
    ("101100", (6,-9,8,3,-2,-7)),
    ("11000",  (5,2,-1,-4,-7)),
)
H = 32
C = 356*H


def streams():
    for (b,y), rev, s, v in product(TILES,(False,True),(1,-1),(1,-1)):
        a = [2*int(t)-1 for t in b]
        if rev:
            a, y = a[::-1], y[::-1]
        yield (tuple(int(k*v*z>0) for k in (1,s) for z in a),
               tuple(H*k*v*z for k in (1,s) for z in y))


def count(t):
    """L[n] is the number of legal words of length n, U their total hits."""
    L, U = [1], [0]
    for n in range(1,t+1):
        m = max(0,n-12)
        U.append(U[-1]+U[m]+L[m])
        L.append(L[-1]+L[m])
    return L,U


class SparseBook:
    def __init__(self, N):
        if not isinstance(N,int) or N<1:
            raise ValueError("positive number of starts required")
        self.N = N
        self.L,U = count(N)
        self.size = self.L[-1]
        self.T = N+11
        self.data = 24*self.T*self.size
        self.ones = 136*U[-1]
        self.W = 2*(self.data-self.ones+2*N+C)
        self.k = 109
        self.E = 9168*H*H+2*C
        self.rho = Fraction(2*C*C,self.k*self.E)
        self.fields = tuple(streams())

    def rank(self, hits):
        pos, b = 0, 0
        for i in hits:
            if not isinstance(i,int) or not pos<=i<self.N:
                raise ValueError("use ordered positions at least 12 apart")
            b += self.L[self.N-i-1]
            pos = i+12
        return b

    @lru_cache(maxsize=128)
    def unrank(self, b):
        if not isinstance(b,int) or not 0<=b<self.size:
            raise ValueError("rank outside dictionary")
        i, out = 0, []
        while b:
            omit = self.L[self.N-i-1]
            if b>=omit:
                out.append(i)
                b-=omit
                i+=12
            else:
                i+=1
        return tuple(out)

    def bit(self, j):
        """The text is independent of the query and of the template."""
        if not 0<=j<self.W+self.N-1:
            raise IndexError(j)
        if j<self.N or j>=self.W:
            return 0
        j-=self.N
        if j>=self.data:
            return int(j>=self.data+C+self.N)
        stream, rem = divmod(j,self.T*self.size)
        entry, off = divmod(rem,self.T)
        tile = self.fields[stream][0]
        for u in self.unrank(entry):
            if 0<=off-u<len(tile):
                return tile[off-u]
            if u>off:
                break
        return 0

    def template(self, hits):
        """Return nonzero blocks as (start, tuple of integer heights).
        Each block has one or more exact arithmetic pieces. All gaps are zero.
        """
        b = self.rank(hits)
        seg = [(self.N+(j*self.size+b)*self.T,y)
               for j,(_,y) in enumerate(self.fields)]
        a = self.N+self.data
        return seg+[(a,(1,)*C),(a+C+self.N,(-1,)*C)]

    def dot(self, hits, i):
        """Read the active entries. On the two plateaus the product is -C."""
        if not 0<=i<self.N:
            raise IndexError(i)
        b = self.rank(hits)
        return sum(t*self.bit(i+self.N+(j*self.size+b)*self.T+u)
                   for j,(_,y) in enumerate(self.fields)
                   for u,t in enumerate(y))-C
