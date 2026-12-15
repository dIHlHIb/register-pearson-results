"""Run-count exponents in STORAGE.md. Returns base-two rates per decision."""
from decimal import Decimal as D, localcontext


def information(a):
    if not 0<=a<=1:
        raise ValueError("amplitude must belong to [0,1]")
    if a==1:
        return D(1)
    return ((1-a)*(1-a).ln()+(1+a)*(1+a).ln())/(2*D(2).ln())


def rates(rho):
    """Bounds on the optimal asymptotic exponent. Supply decimal text."""
    with localcontext() as ctx:
        ctx.prec=70
        r=D(str(rho))
        if not 0<r<D('0.25'):
            raise ValueError("require 0 < rho < 1/4")
        a=r.sqrt()
        high=information(2*a)
        return (high if r>=D('0.248') else information(a)/2,high)


if __name__=='__main__':
    for rho in ['0.01','0.1','0.2','0.24','0.248','0.249','0.2499']:
        l,u=rates(rho)
        print(f"{rho:>6}  {l:.9f}  {u:.9f}")
