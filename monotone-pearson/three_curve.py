"""Exact three-start Pearson boundary for every rational budget ratio.

The returned triple (u,v,D) means u + v*sqrt(D). No root extraction,
graph search or input-dependent iteration is used by the lookup.
"""
from fractions import Fraction as F

# (text charge, constant, linear and quadratic terms of energy)
ROWS = (None,
        (1,2,-4,2), (1,1,0,1),
        ('5/4','3/2',-1,'7/6'), ('5/4','29/20','-17/20','139/120'),
        ('3/2','10/7','-5/28','41/56'), ('3/2','207/140','-23/70','311/420'),
        ('4/3','8/5','-16/15','38/45'),
        ('5/3','172/105','-46/105','79/210'), ('5/3','11/7','-5/21','23/63'),
        (2,'32/35','64/35','32/35'), (2,'51/35','12/35','11/35'))
BANK = (None,)+tuple(tuple(map(F,r)) for r in ROWS[1:])

# Polynomial in the contrast p, ascending powers. Take the unique root in [0,1].
ROOTS = ((1,-4,1),(6,-18,1),(396,-1278,491),(-135,366,227),
         (-177,534,164),(-19,52,21),(38,-164,13))
PAIRS = ((2,3),(2,4),(4,5),(3,6),(7,6),(6,8),(8,10),(8,11))
SPANS = ((0,1),(1,2),(2,1),(1,3),(3,4),(4,1),(1,5),(5,6))


def blend(a,b,x):
    return tuple(c+x*d for c,d in zip(a,b))


def arc(i,j):
    r,*a = BANK[i]
    s,*b = BANK[j]
    price = tuple((v-u)/(s-r) for u,v in zip(a,b))
    return blend(a,price,-r),price


ARCS = tuple(arc(i,j) for i,j in PAIRS)


def sign(u,v,D):
    """Sign of u+v*sqrt(D), D positive."""
    if not v:
        return (u>0)-(u<0)
    if v < 0:
        return -sign(-u,-v,D)
    if u >= 0:
        return 1
    t = D*v*v-u*u
    return (t>0)-(t<0)


def on_root(f,i):
    """Evaluate a quadratic on a selected contrast."""
    a,b,c = ROOTS[i]
    x,y,z = f
    u,v = x-z*F(a,c),y-z*F(b,c)
    return u-v*F(b,2*c),v*F(1 if b>0 else -1,2*c),b*b-4*a*c


def deriv(f):
    return f[1],2*f[2],0


def raw(ratio):
    """Twice the limiting boundary."""
    x = F(ratio)
    if x <= 0:
        raise ValueError("positive budget ratio required")
    if x <= 1:
        return on_root((x,0,x),0)
    for j,((T,P),(a,b)) in enumerate(zip(ARCS,SPANS)):
        if j == 5 and x > F(5,3):
            continue
        f = blend(T,P,x)
        # sign(f'(p) P'(p)) is the sign of x minus the endpoint ratio.
        def side(i):
            return sign(*on_root(deriv(f),i))*sign(*on_root(deriv(P),i))
        if side(a) <= 0:
            return on_root(f,a)
        if side(b) <= 0:
            return f[0]-f[1]*f[1]/(4*f[2]), F(0), 1
        if j == 5:
            return on_root(f,b)
    return on_root(ARCS[-1][0],6)


def boundary(ratio):
    u,v,D = raw(ratio)
    return u/2,v/2,D


def below(ratio,limit):
    """Exact strict test of rho_011(ratio) < limit."""
    u,v,D = raw(ratio)
    return sign(u-2*F(limit),v,D)<0
