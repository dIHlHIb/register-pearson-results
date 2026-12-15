"""Discover exact common periods on the slices read by template edges."""
from bisect import bisect_right, bisect_left
from heapq import merge
from math import lcm
from pwl_variance import append_interval


def z_lengths(a):
    z = [0]*len(a)
    u = v = 0
    for j in range(1,len(a)):
        if j<v:
            z[j] = min(v-j,z[j-u])
        while j+z[j]<len(a) and a[z[j]]==a[j+z[j]]:
            z[j] += 1
        if j+z[j]>v:
            u,v = j,j+z[j]
    return z


def shortest(jumps, start, n):
    """Shortest period <= n//2 from internal jumps (position, signed change)."""
    inside = [(j-start,d) for j,d in jumps if start<j<start+n]
    if not inside:
        return 1 if n>=2 else 0
    word = []
    for i,(j,d) in enumerate(inside):
        if i:
            word.append(j-inside[i-1][0])
        word.append(d)
    z = z_lengths(word)
    change = 0
    for r in range(1,len(inside)):
        change += inside[r-1][1]
        p = inside[r][0]-inside[0][0]
        if 2*p>n:
            break
        # r internal jumps disappear at each end. Start values must agree.
        if (not change and inside[r-1][0]<=p and inside[-r][0]>=n-p
                and 2*r+z[2*r]==len(word)):
            return p
    return 0


def mismatch(jumps, offsets, n, p):
    """Find a slice on which translation by p fails, or return None."""
    # At coordinate i the running sum is x[i+p]-x[i].
    edges = merge(((j-p,d) for j,d in jumps if j<n+offsets[-1]),
                  ((j,-d) for j,d in jumps if j<n+offsets[-1]-p))
    i = 0
    delta = 0
    for j,d in edges:
        if delta and i<j:
            k = bisect_left(offsets,j)-1
            if k>=0 and offsets[k]+n-p>i:
                return offsets[k]
        delta += d
        i = max(j,0)
    if delta:
        return offsets[-1]
    return None


def common_period(jumps, offsets, n):
    """Zero means that no simultaneous period of length at most n/2 exists."""
    p = 1
    while 2*p<=n:
        bad = mismatch(jumps,offsets,n,p)
        if bad is None:
            return p
        q = shortest(jumps,bad,n)
        if not q:
            break
        p = lcm(p,q)
    return 0


def shifted_dot(text, pat, start):
    prior = text.prefix(start)[0]
    value = 0
    for k,(_,a,_) in zip(pat.knots[1:],pat.ramps):
        now = text.prefix(start+k)[0]
        value += (now-prior)*a
        prior = now
    return value


def profile(text, pat, jumps, edges, dot, s, f):
    n = text.n-pat.n
    offsets = sorted({0,pat.n}.union(q for q,_ in edges))
    p = common_period(jumps,offsets,n)
    if p:
        a,b = text.prefix(p)
        c,d = text.prefix(p+pat.n)
        return p, (shifted_dot(text,pat,p)-dot,c-a-s,d-b-f)
    return 0, (0,0,0)


def moment_period(text,pat,jumps,edges,dot,s,f):
    p,delta=profile(text,pat,jumps,edges,dot,s,f)
    return 0 if any(delta) else p


def tile(ranges, p, count):
    if not ranges:
        return []
    if ranges==[(0,p-1)]:
        return [(0,count-1)]
    out = []
    for start in range(0,count,p):
        for a,b in ranges:
            if start+a>=count:
                break
            append_interval(out,start+a,min(count-1,start+b))
    return out
