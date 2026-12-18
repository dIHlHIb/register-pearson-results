"""Four integer gains for additive sum estimation. All arguments are exact integers."""
from dataclasses import asdict, dataclass
import argparse
import json
from math import gcd, isqrt


@dataclass(frozen=True)
class Design:
    cost: int
    gain: int
    short_cap: int
    long_rows: int
    rows: int

    def encode(self, i, x):
        if not 0 <= i < self.rows:
            raise IndexError(i)
        return min(x // self.gain, self.short_cap + (i < self.long_rows))

    def decode(self, z):
        return self.gain * z + self.cost // 2


def optimum(n, t, budget):
    """Minimum sum of residual ranges. Budget counts code units, not states."""
    if min(n, t, budget) < 0:
        raise ValueError("nonnegative arguments required")
    if not t:
        return Design(0, 1, 0, 0, 0)
    c, r = divmod(min(budget, n * t), t)
    candidates = {h for d in (c + 1, c + 2)
                  for h in (max(1, (n + 1) // d), n // d + 1)}
    def cost(h):
        return ((t - r) * max(h - 1, n - c * h)
                + r * max(h - 1, n - (c + 1) * h))
    w, h = min((cost(h), h) for h in candidates)
    return Design(w, h, c, r, t)


def dyadic_byte(n, t, order):
    return n == 255 and t >= 256 and (t & (t-1)) == 0 and order == 8*t


def estimate(n, t, order, exponent):
    """The caller supplies the group order and exponent, or both equal for cyclic."""
    if exponent <= 0 or order <= 0 or order % exponent:
        raise ValueError("a positive exponent must divide the positive order")
    rem = order
    while rem > 1:
        common = gcd(rem, exponent)
        if common == 1:
            raise ValueError("order and exponent must have the same prime divisors")
        rem //= common
    base = optimum(n, t, exponent).cost
    design = optimum(n, t, exponent - 1)
    uniform = isqrt(1600 * order)
    r = (order - 1) // min(t, exponent) + 1 if t else 1
    charge = min(uniform, 12800000 * r) if t else uniform
    d = max(exponent, order // 2 + 1)
    low = max(0, (base + 1) // 2 - n * charge, (n*t - ((n+1)//2)*(d-1) + 1)//2)
    # Universal byte/rectangular converses. The formulas also hold
    # below their sharp intervals. Negative terms do not help the bound.
    if n == 255 and t >= 96:
        low = max(low, (min(31*t, 220*t+24-24*order)+1)//2)
        if exponent < order:
            low = max(low, min((55*t-3*order-6)//2, (104*t+5-3*order)//4)+1)
    s = isqrt(n+1)
    if n+1 == s*(s+1) and s >= 4 and t >= 3*s+1:
        low = max(low, (min(s*t,(s-1)*t+s*(s*t+1-order))+1)//2)
    upper = (design.cost + 1) // 2
    details = {}
    if dyadic_byte(n, t, order) and exponent < order:
        if exponent == 4*t:
            low = max(low, 51*t//2-1)
            details = {"one_lane_upper": upper,
                       "split_design": {"main_gain": 52, "flag_offset": 50,
                                        "bias": 51*t//2-1, "special_cap": 3}}
            upper = 51*t//2-1
        else:
            low = max(low, 85*t//2-88)
    return {"max_input": n, "rows": t, "order": order, "exponent": exponent,
            "leading_twice_error": base, "lower": low, "upper": upper,
            "design": asdict(design), **details}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("max_input", "rows", "order"):
        parser.add_argument(name, type=int)
    parser.add_argument("--exponent", type=int, help="default assumes a cyclic group")
    args = parser.parse_args()
    val = estimate(args.max_input, args.rows, args.order,
                   args.order if args.exponent is None else args.exponent)
    print(json.dumps(val, sort_keys=True, indent=2))
