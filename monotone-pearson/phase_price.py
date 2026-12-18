"""An integer certificate for the sinusoidal lower bound in OSCILLATION.md.

A prefix search chooses partitions. Only the scores of the resulting
partitions matter. All rounding in the projection calculation is downward.
"""
from fractions import Fraction as F
from math import factorial

M, K, P = 96, 1024, 16
Q = 10**6
COST = 10**8
DEN = 4*K


def make_cosines(den=DEN):
    # Reduce to [0,pi/2]. Use the Taylor polynomial through degree 16.
    table = []
    for i in range(den//2+1):
        angle = F(3141592653*i, den*10**9)
        t = sum((-1)**k * angle**(2*k) / factorial(2*k) for k in range(9))
        table.append(int(t*Q))
    def value(i):
        i = min(i, 2*den-i)
        return table[i] if i<=den//2 else -table[den-i]
    return [value(i) for i in range(2*den)]


def partition(values, cap, price):
    # cost is total rounded energy minus price times number of pieces.
    best, pieces = [0], [0]
    for j in range(1,M+1):
        s = r = 0
        win = None
        for length in range(1,min(j,cap)+1):
            i = j-length
            x = values[i]
            r += s-(length-1)*x
            s += x
            gain = s*s//length
            if length>1:
                gain += 3*r*r//(length*(length*length-1))
            candidate = best[i]+gain-price
            if win is None or candidate>win:
                win, count = candidate, 1+pieces[i]
        best.append(win)
        pieces.append(count)
    return best[-1]+price*pieces[-1], pieces[-1]


def cells():
    cos = make_cosines()
    price = M*Q*Q//2
    for k in range(K):
        cap = min(M,max(8,4*K//(k+1)))
        g = s = 0
        for phase in range(P):
            values = [cos[((2*k+1)*(2*i+1-M)+phase*(DEN//P))%(2*DEN)]
                      for i in range(M)]
            e, count = partition(values,cap,price)
            g += e
            s += count
        # Verify sufficient energy for the derivative and rounding bounds.
        assert 1000*g >= 251*P*M*Q*Q
        yield g, s
        price = g//s


def check():
    points = list(cells())
    cost = sum((COST*s*Q*Q+g-1)//g for g,s in points)
    pi = F(22,7)
    h = M*pi/(2*K)
    factor = (1+5*h*h/18+h**4/180)/(1-pi**2/(12*P*P))
    mean = F(cost,K*COST) * factor / F(99998,100000)
    alpha = 8/(pi**2 * mean)
    assert alpha > F(4,3)
    return dict(block=M, phases=P, cells=K, cost=cost,
                alpha_floor_millionths=int(alpha*10**6))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    print(check())
