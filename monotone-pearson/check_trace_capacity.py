"""Direct comparison of all window products and both centered powers."""
from itertools import product
import json
from trace_capacity import encode_steps, impulse


def audit(p):
    n, A = len(p)-1, max(p)-min(p)
    x, runs = encode_steps(p)
    k = (2*A).bit_length()
    assert k == A.bit_length()+1 == len(runs)
    assert all(a != b for (_, a), (_, b) in zip(runs, runs[1:]))
    assert len(x) == (k+1)*n and set(x) == {0, 1}
    y = [a for size, a in runs for _ in range(size)]
    for text, wave in [(x, y), impulse(p)]:
        W = len(wave)
        s, f = sum(text[:W]), sum(wave)
        V = W*s - s*s
        E = W*sum(a*a for a in wave)-f*f
        assert V > 0 and E > 0
        base = None
        for i, level in enumerate(p):
            win = text[i:i+W]
            assert len(win) == W and sum(win) == s
            u = W*sum(a*b for a, b in zip(wave, win))-s*f
            if base is None:
                base = u-W*level
            assert u == base+W*level
    return k


def benchmark(A):
    p = [0, 0]
    for d in range(1, A+1):
        p += [d, 0]
    assert set(b-a for a,b in zip(p,p[1:])) == set(range(-A, A+1))
    text, runs = encode_steps(p)
    count = [0]
    for x in text:
        count.append(count[-1]+x)
    n = len(p)-1
    base = None
    for i, level in enumerate(p):
        s = sum((count[i+(j+1)*n]-count[i+j*n])*a for j, (_, a) in enumerate(runs))
        if base is None:
            base = s
        assert s-base == level
    return dict(maximum=A, samples=n+1, different_steps=2*A+1,
                sharp_pieces=len(runs), window=n*len(runs))


def main():
    tests = 0
    for q in range(2, 5):
        for m in range(2, 7):
            for p in product(range(q), repeat=m):
                if min(p) != max(p):
                    audit(p)
                    tests += 1
    count = {}
    for q, m in [(2, 4), (4, 5), (8, 5), (16, 4)]:
        images = {tuple(a-2*b+c for a,b,c in zip(p,p[1:],p[2:]))
                  for p in product(range(q), repeat=m)}
        count[q] = [m, len(images), q**(m-1)]
    print(json.dumps(dict(small=tests, second_differences=count,
                          huge=audit([-(1 << 110), -1, 0, 42, 1 << 500]),
                          all_steps=[benchmark(a) for a in (1, 2, 3, 7, 255, 4095)]),
                     indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
