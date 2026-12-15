"""Optimal normalized cost of any prescribed three scores. See PROFILES.md."""
from fractions import Fraction as F
from math import sqrt

# A + 2 B t + C t^2
FORMS = (
    (F(32,35), F(0), F(0)),
    (F(37,70), F(2,7), F(5,14)),
    (F(1,8), F(3,8), F(9,8)),
    (F(0), F(0), F(2)),
)
WITNESSES = (
    ('00111100',),
    ('00111101','01100'),
    ('01101',),
    ('0101',),
)


def norm3(p):
    """Floating evaluation. A value of zero means the profile is constant."""
    x,y,z = map(F, p)
    m = abs(z-x)/2
    c = abs(2*y-x-z)/2
    if max(m,c) == 0:
        return 0.0
    l = (sqrt(43)-4)/5
    u = (sqrt(99680)-50)/430
    candidates = [l, u, 1.0]
    A,B,C = FORMS[1]
    if C*m>B*c:
        t = (A*c-B*m)/(C*m-B*c)
        if l < t < u:
            candidates.append(float(t))
    m, c = float(m), float(c)
    return max((m+c*t) / sqrt(max(float(a)+2*float(b)*t+float(d)*t*t
                                   for a,b,d in FORMS)) for t in candidates)
