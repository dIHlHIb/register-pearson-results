"""Exact limiting Pearson boundary for m copies of 010, m >= 2."""
from fractions import Fraction as F


def boundary(m, ratio):
    """Return (a,b,D) representing rho = a + b*sqrt(D)."""
    if type(m) is not int or m<2 or F(ratio)<=0:
        raise ValueError("integer m >= 2 and positive ratio required")
    x = F(ratio)
    if x<=1:
        return x/2,F(0),1
    d = m-1
    # Minimize over z in [z0,1/(3d)]. The unconstrained minimizer
    # is rational. Compare with z0 through its increasing quadratic.
    z = min(F(1,3*d),3*d*(F(3,2)-x)/(4*(x-1)))
    if z>0 and 4*z*z+6*d*z>=1:
        p = z*z+F(3*d,2)*z-F(1,4)
        return F(9,16)+z*z/4+p*(x-F(3,2))/2,F(0),1
    return F(20+9*d*d,32),-F(3*d,32),9*d*d+4


def below(m, ratio, target):
    """Strict comparison without cancellation or square-root arithmetic."""
    a,b,D = boundary(m,ratio)
    t = a-F(target)
    if not b:
        return t<0
    return t<=0 or t*t<D*b*b
