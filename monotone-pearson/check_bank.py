"""Exact checks for the frame bounds, spectral tests and short-filter transition."""
from fractions import Fraction as Q
from math import isqrt, lcm
import json
import affine_moments
import bank_rate
import spectral
import switch_bounds
import phase_price
import phase_upper


def root_up(x):
    scale = 10**12
    return Q(isqrt(int(x * scale**2)) + 1, scale)


def ratio(r, n, tau, bound):
    """Bound the ratio to the pulse exponent using (3) in FILTER-BANKS."""
    r, tau = Q(r), Q(tau)
    mass, _, _, bills = bank_rate.certificate(n)
    gain = 2*tau/root_up(2*r)
    for weight, d, m in bills:
        gain -= Q(weight, mass) * max(2*tau*root_up(d)*m, tau*tau*d+Q(3*m*m,10))
    pulse_nats = sum((4*r)**i/(2*i*(2*i-1)) for i in range(1,9))
    assert gain > 0
    assert 1/(2*gain*pulse_nats) < Q(bound)
    return dict(rho=str(r), table=n, tilt=str(tau), ratio_below=bound)


def cyclic(n):
    """Direct cyclic sums on all phases, using the pooled autocorrelation identity."""
    mass, _, _, _ = bank_rate.certificate(n)
    rows = bank_rate.certificate(n, rows_only=True)
    period = lcm(*(len(x) for _,x,_ in rows))
    # Pool over every cyclic shift. This identity does not require the
    # length divisibility used when packing nonoverlapping motifs.
    for length in (2, 13, 97):
        f = [(i+3)**3 % 17 - 5 for i in range(length)]
        g = [(7*i+1)**2 % 19 - 7 for i in range(length)]
        total = 0
        for weight, x, lines in rows:
            y = sum(lines,[])
            def dot(v, k):
                return sum(t*u*v[(i-j+k)%length] for i,t in enumerate(x)
                           for j,u in enumerate(y))
            total += weight*sum(dot(f,k)*dot(g,k) for k in range(length))
        assert total == mass*sum(a*b for a,b in zip(f,g))
    return dict(mass=mass, table=n, period=period)


def checks():
    return dict(wave=phase_price.check(), upper=phase_upper.checks(),
                frames=[cyclic(n) for n in (3,10,36)],
                gains=[ratio(*row) for row in [
                    ("0.0001",36,"75.958","0.487"),
                    ("0.001",10,"21.06836","0.546"),
                    ("0.01",3,"4.71405","0.777"),
                    ("0.02",3,"3.67332","0.815"),
                    ("0.03",3,"3.67332","0.972")]],
                contrast=spectral.check(spectral.CONTRAST),
                pairs=spectral.check(spectral.PAIRS),
                moments=affine_moments.checks(), switch=switch_bounds.checks())


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    print(json.dumps(checks(), indent=2, sort_keys=True))
