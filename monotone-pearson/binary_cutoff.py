"""Binary Pearson switch cutoff and adjacent-window witnesses.

The fast test uses an external margin promise. A successful test rules out
switches only on that domain. It is deliberately separate from solve().
"""
from fractions import Fraction
from math import isqrt

from ramp_match import Signal


def terms(G,tau):
    if type(G) is not int or G < 1:
        raise ValueError('G must be a positive integer')
    u = abs(Fraction(tau))
    if u >= 1:
        raise ValueError('require |threshold| < 1')
    g = Fraction(1,G)
    B = 1-u*u+g*g
    return u,g,B


def beyond(k,M,G,tau):
    """Exact rational comparison against the smaller quadratic root."""
    u,g,B = terms(G,tau)
    if (M <= 0 or k <= 0 or g > Fraction(1,16) or u+g >= 1
            or 1-u*u-2*g*g/B <= 16*g*u):
        return False
    c = Fraction(k,2)/Fraction(M)
    return 2*c < B and c*(B-c) < g*g


def first_dot(x,y):
    """One dot product of integer ramps in a single merge."""
    j = i = dot = 0
    t = 0
    while t < y.n:
        n,a,d = x.ramps[i]
        m,b,e = y.ramps[j]
        a += (t-x.knots[i])*d
        b += (t-y.knots[j])*e
        u = min(x.knots[i+1],y.knots[j+1])
        l = u-t
        dot += a*b*l+(a*e+b*d)*(l*(l-1)//2)+d*e*(l*(l-1)*(2*l-1)//6)
        t = u
        i += int(t == x.knots[i+1])
        j += int(t == y.knots[j+1])
    return dot


def monotone_count(signal):
    """Minimum number of disjoint monotone pieces, allowing constant steps."""
    count = 1
    direction = 0
    prev = None
    for n,a,d in signal.ramps:
        for step,length in ((0 if prev is None else a-prev,1),(d,n-1)):
            if not length or not step:
                continue
            if direction*step < 0:
                # Cut the edge causing the reversal. Its far end starts
                # a new piece. Remaining copies still set a direction.
                count += 1
                direction = 0
                length -= 1
            if length:
                direction = step
        prev = a+(n-1)*d
    return count


def binary_floor(x,W,low,span):
    """Exact normalized minimum by moving through two lists of bit runs."""
    step_runs = []
    for n,a,d in x.ramps:
        first = (a-low)//span
        if d and n == 2:
            step_runs.extend([(1,first),(1,1-first)])
        else:
            step_runs.append((n,first))
    count = (x.prefix(W)[0]-W*low)//span
    best = count*(W-count)
    i = j = 0
    left = step_runs[0][0]
    right = step_runs[0][0]-W
    while right <= 0 and j+1 < len(step_runs):
        j += 1
        right += step_runs[j][0]
    while right > 0:
        h = min(left,right)
        count += h*(step_runs[j][1]-step_runs[i][1])
        best = min(best,count*(W-count))
        left -= h
        right -= h
        if left == 0:
            i += 1
            left = step_runs[i][0]
        if right == 0 and j+1 < len(step_runs):
            j += 1
            right = step_runs[j][0]
    return Fraction(best,W)


def constant_if_promised(text,template,G,tau):
    """Return None if inconclusive, otherwise the list assuming the promise."""
    x,y = Signal(text),Signal(template)
    W = y.n
    if x.n < W:
        raise ValueError('text shorter than template')
    letters = {v for n,a,d in x.ramps for v in (a,a+d*(n-1))}
    if len(letters) != 2 or any(d and n > 2 for n,a,d in x.ramps):
        raise ValueError('two distinct text values required')
    s = max(letters)-min(letters)
    M = binary_floor(x,W,min(letters),s)
    k = min(monotone_count(x),monotone_count(y))
    if not beyond(k,M,G,tau):
        return None
    return [(0,x.n-W)] if decision(x,y,tau) else []


def rigid_gate(s,M,G,tau):
    """True when the proof forces a constant or alternating list.

    M is an exact lower bound on each centered square norm after normalizing
    the binary text to 0 and 1. The comparison uses the smaller root.
    """
    if s < 32 or M <= 0:
        return False
    u,g,B = terms(G,tau)
    if g > Fraction(1,16) or u+g >= 1 or 1-u*u-2*g*g/B <= 16*g*u:
        return False
    c = Fraction(63*s,128)/Fraction(M)
    return 2*c <= B and c*(B-c) <= g*g


def incidence(x):
    """Number of sites touching at least one actual transition."""
    active = 0
    changed = False
    last = None
    for n,a,d in x.ramps:
        jump = last is not None and last != a
        if jump:
            active += 1 if changed else 2
        changed = jump
        if n > 1:
            changed = d != 0
            if changed:  # binary nonconstant ramp has exactly two sites
                active += 1 if jump else 2
        last = a+(n-1)*d
    return active


def triple_gate(M,G,tau,U,L):
    """U bounds squared norm, L bounds centered dot against binary data."""
    if M <= 0 or U <= 0:
        return False
    u,g,_ = terms(G,tau)
    A = u+g
    M = Fraction(M)
    Y = 2*g*M-u
    if A >= 1 or Y <= 0:
        return False
    excess = max(0,Y*A-L)
    return Y*Y+excess*excess/(1-A*A) > M*U


def text_gate(H,M,G,tau):
    return triple_gate(M,G,tau,Fraction(535899*H,10**6),
                       Fraction(1267949*(H+1),2*10**6))


def monotone_gate(s,M,G,tau):
    return triple_gate(M,G,tau,Fraction(1715730*s+313709,10**6),
                       Fraction(1171573*(2*s+1),2*10**6))


def ap_gate(s,M,G,tau):
    """Finite upper bound for unequal outer decisions on a triple.

    s counts disjoint arithmetic pieces. The rational upper envelopes
    for the graph potential and its increment are rounded outwards.
    """
    U = Fraction(1555624*s+462962,10**6)
    L = Fraction(1236127*(4*s+1),2*10**6)
    return triple_gate(M,G,tau,U,L)


# Coefficients (T, P, potential range) in millionths. The independent
# certificate checks round every entry upwards from a feasible dual.
THREE = ((0,1071797,1071797),(95730,976068,976068),(397460,717968,923049),
         (469752,659502,925234),(507457,629971,901050),(611647,556919,862084),
         (990716,325177,722584),(1210876,194955,628990),(1555624,0,462962))
FOUR = {'0001':(658637,447367,1223353),'0010':(692748,349836,770626),
        '0011':(737097,349291,1116923),'0110':(1250001,0,750000)}

FIVE = {'00001':(675557,410639,1377469),'00010':(641000,386000,881070),
        '00011':(819500,267000,1137037),'00100':(779000,294000,707446),
        '00101':(870500,233000,932380),'00110':(720500,333000,1165156),
        '01001':(1220000,0,539817),'01110':(878000,228000,901920)}


def curve_gate(r,s,M,G,tau):
    """Exact joint coefficient for 011 including the endpoint allowance.

    Every optimal contrast on the certified curve has p <= 9/25.
    The affine projection on each piece has mass at most 3*(1+p).
    """
    from three_curve import below
    if min(r,s,M)<=0:
        return False
    t,g,_ = terms(G,tau)
    A = t+g
    M = Fraction(M)
    h = Fraction(17,25)
    Y = 2*g*M-h*t
    if A>=1 or Y<=0:
        return False
    excess = max(0,A*Y-h*(3*s+1))
    limit = (Y*Y+excess*excess/(1-A*A))/M
    return below(Fraction(r,s),(limit-Fraction(5359,5000))/(2*s))


def joint_gate(r,s,starts,M,G,tau):
    """Exclude all non-period-two blocks using joint segmentation budgets."""
    if starts < 3:
        return True
    u,g,_ = terms(G,tau)
    A = u+g
    if M<=0 or A>=1:
        return False
    M = Fraction(M)
    def excludes(h,fee):
        Y = 2*g*M-u*Fraction(h,2)
        if Y <= 0:
            return False
        L = 4*h*s+Fraction(h,2)
        z = max(0,A*Y-L)
        return Y*Y+z*z/(1-A*A) > M*Fraction(fee,10**6)
    price3 = min(t*s+p*r+c for t,p,c in THREE)
    if excludes(2,price3):
        return True
    if starts >= 4 and excludes(3,max(t*s+p*r+c for t,p,c in FOUR.values())):
        return True
    if starts >= 5 and excludes(4,max(t*s+p*r+c for t,p,c in FIVE.values())):
        return True
    return curve_gate(r,s,M,G,tau)


def shifted(x):
    n,a,d = x.ramps[0]
    return Signal(([(n-1,a+d,d)] if n > 1 else [])+x.ramps[1:])


def decision(x,y,tau):
    W = y.n
    a,b = x.prefix(W)
    p,q = y.prefix(W)
    E = (W*b-a*a)*(W*q-p*p)
    if not E:
        return False
    cut = Fraction(tau)
    z = W*first_dot(x,y)-a*p
    diff = (z*cut.denominator)**2-E*cut.numerator**2
    return (z > 0 and diff > 0) if cut >= 0 else (z >= 0 or diff < 0)


def rigid_if_promised(text,template,G,tau,*,floor=None):
    """Return (first decision, alternating, number of starts), or None.

    Requires all defined scores to be at distance >= 1/G from tau. An
    optional floor is also a promise, in normalized squared-norm units.
    Without it, compute the actual minimum over all windows. Does not expand
    samples, scan the list of starts or materialize the output intervals.
    """
    x,y = Signal(text),Signal(template)
    W = y.n
    if W > x.n:
        raise ValueError('text shorter than template')
    letters = {v for n,a,d in x.ramps for v in (a,a+d*(n-1))}
    if len(letters) != 2 or any(d and n > 2 for n,a,d in x.ramps):
        raise ValueError('two distinct text values required')
    size = x.n-W+1
    s = monotone_count(y)
    span = max(letters)-min(letters)
    M = binary_floor(x,W,min(letters),span) if floor is None else Fraction(floor)
    if W*y.squares[-1] == y.sums[-1]**2:
        raise ValueError('constant template')
    if beyond(min(s,monotone_count(x)),M,G,tau):
        return decision(x,y,tau),False,size
    if not (text_gate(incidence(x),M,G,tau) or monotone_gate(s,M,G,tau)
            or ap_gate(len(y.ramps),M,G,tau)
            or joint_gate(len(x.ramps),len(y.ramps),size,M,G,tau)
            or (W >= 32 and rigid_gate(max(32,s),M,G,tau))):
        return None
    a = decision(x,y,tau)
    b = decision(shifted(x),y,tau) if size > 1 else a
    return a,a != b,size


def intervals(result):
    """Stream the maximal zero-based inclusive passing intervals."""
    if result is None:
        raise ValueError('inconclusive test')
    hit,switch,size = result
    if switch:
        for i in range(0 if hit else 1,size,2):
            yield i,i
    elif hit:
        yield 0,size-1


def feasible(w,W,N,G,tau):
    u,g,B = terms(G,tau)
    x = Fraction(w*W,2*N*(W-N))
    return 2*x <= B and x*(B-x) > g*g


def last_count(w,W,G,tau):
    """Largest minority count below the strict two-window cutoff."""
    _,_,B = terms(G,tau)
    lo,hi = w,W//2
    if lo > hi:
        raise ValueError('not enough room')
    while lo < hi:
        mid = (lo+hi)//2
        if Fraction(w*W,mid*(W-mid)) <= B:
            hi = mid
        else:
            lo = mid+1
    if not feasible(w,W,lo,G,tau):
        raise ValueError('no interior count')
    hi = W//2+1
    while hi-lo > 1:
        mid = (hi+lo)//2
        if feasible(w,W,mid,G,tau):
            lo = mid
        else:
            hi = mid
    return lo


def coefficients(w,W,N,G,tau):
    """Clear a dyadic approximation to the two orthogonal coefficients."""
    if not (abs(tau)+Fraction(1,G) < 1 and 1 <= w <= N <= W//2 and feasible(w,W,N,G,tau)):
        raise ValueError('strictly feasible interior profile needed')
    t = Fraction(tau)
    x = Fraction(w*W,2*N*(W-N))
    r = t*t*x/((1-x)*(1-x-t*t))
    bits = 8
    while True:
        b = 1 << bits
        bits *= 2
        a = isqrt(b*b*r.numerator//r.denominator)
        if t < 0:
            a = -a
        scale = a*a*(1-x)+b*b*x
        ok = True
        for s in (-1,1):
            # Need s * score >= s * threshold + 1/G, both normalized.
            z = s*a*(1-x)+b*x
            p = s*t+Fraction(1,G)
            if p >= 0:
                ok &= z >= 0 and z*z >= p*p*scale
            else:
                ok &= z >= 0 or z*z <= p*p*scale
        if ok:
            return a,b


def witness(w,W,N,G,tau):
    """w+2 text and at most w+3 template pieces. Second start passes."""
    a,b = coefficients(w,W,N,G,tau)
    h,z = N-w+1,W-N-w+1
    x = [(2,1,-1)]*(w-1)+[(h,1,0),(z,0,0),(1,1,0)]
    y = [(2,a-b,2*b)]*(w-1)
    if h > 1:
        y.append((h-1,2*a,0))
    y.append((1,a-b,0))
    if z > 1:
        y.append((z-1,0,0))
    y.append((1,a+b,0))
    return x,y
