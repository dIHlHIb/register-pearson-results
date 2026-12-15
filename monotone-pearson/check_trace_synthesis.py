"""Check the literal fields, independent of the synthesis arithmetic."""

import itertools
import json
from trace_synthesis import synthesize, compact_trace


def audit(p, direct=True):
    obj = synthesize(p)
    n, W, K = len(p) - 1, obj.width, obj.pieces
    text, runs = obj.materialize()
    assert len(text) == W + n and set(text) == {0, 1}
    assert sum(m for m, _ in runs) == W and len(runs) == K
    assert all(m > 0 for m, _ in runs)
    assert sum(m*a for m, a in runs) == 0
    E = sum(m*a*a for m, a in runs)
    assert obj.energy == E > 0
    if direct:
        y = [z for m, z in runs for _ in range(m)]
    count = [0, *itertools.accumulate(text)]
    for i, target in enumerate(p):
        assert 2*(count[i+W] - count[i]) == W
        end = i
        dot = 0
        for m, a in runs:
            dot += (count[end+m] - count[end])*a
            end += m
        if direct:
            assert dot == sum(v*b for v, b in zip(y, text[i:i+W]))
        assert dot == obj.scale*(target - p[0])
    J = len(obj.variation)-1
    assert 4**J >= n and (J == 0 or 4**(J-1) < n)
    B = 0
    for j, w in enumerate(obj.variation):
        if direct or n <= 512:
            assert w == max(abs(p[b]-p[a]) for a in range(n+1)
                            for b in range(a, min(n, a+4**j)+1))
        B = 2*B + w
    H, R = 4**J, obj.budget
    assert obj.scale == 2*H*R and obj.offset == p[0]
    assert B*B*obj.scale**2 <= 36*K*E*H
    assert K*E*H <= 24*B*B*obj.scale**2
    assert K <= 12*R and W <= 6*R*(n+H)
    assert max(abs(a) for _, a in runs) <= R*H*(max(p)-min(p))
    return dict(samples=n+1, width=W, pieces=K, squared_norm=E,
                common_scale=obj.scale, modulus=list(obj.variation),
                largest_template_entry=max(abs(a) for _, a in runs))


def compact_audit(p, direct=False):
    obj = compact_trace(p)
    n, W, K = len(p)-1, obj.width, obj.pieces
    text, runs = obj.materialize()
    count = [0, *itertools.accumulate(text)]
    E = obj.energy
    assert len(runs) == K and sum(t for t, a in runs) == W
    assert sum(t*a for t, a in runs) == 0
    assert E == sum(t*a*a for t, a in runs) > 0 and set(text) == {0, 1}
    if direct:
        y = [v for t, v in runs for _ in range(t)]
    for i, value in enumerate(p):
        assert 2*(count[i+W]-count[i]) == W
        j, dot = i, 0
        for t, a in runs:
            if a:
                dot += (count[j+t]-count[j])*a
            j += t
        if direct:
            assert dot == sum(a*b for a, b in zip(y, text[i:i+W]))
        assert dot == obj.scale*(value-p[0])
    J, R, B = len(obj.variation)-1, obj.budget, 0
    H = obj.scale//(4*R)
    A = max(p)-min(p)
    assert K <= 12*R and W <= 6*R*(n+H)
    assert max(abs(a) for _, a in runs) <= 5*H*A*R
    for w in obj.variation:
        B = 2*B+w
    assert B*B*obj.scale**2 <= 36*K*E*4**J
    assert K*E*4**J <= 54*B*B*obj.scale**2
    assert K <= 24*min(8*n+4, 9*A.bit_length()+26)
    return dict(samples=n+1, width=W, pieces=K, squared_norm=E,
                scale=obj.scale, largest_box=H, budget=R)


def main():
    lengths = {}
    for m in range(2, 7):
        count = 0
        for p in itertools.product([-1, 0, 1], repeat=m):
            if min(p) < max(p):
                audit(p)
                compact_audit(p, True)
                count += 1
        lengths[m] = count
    edge = [32, 32, -81, 0, 2**90+1, -2**117, 3, -6, -4]
    # The oscillations at all scales have the same sign at the origin.
    examples = {}
    for t in (1, 3, 5):
        p = [sum(2**(t-j)*min(i, 4**j) for j in range(t+1)) for i in range(4**t+1)]
        row = audit(p, direct=t < 4)
        B = sum(w*2**(t-j) for j, w in enumerate(row['modulus']))
        assert B >= (t+1)*4**t
        assert max(w*2**(t-j) for j, w in enumerate(row['modulus'])) <= 3*4**t
        examples[t] = row
    unusual = [
        edge, [0, 1], [i*i % 51 for i in range(257)],
        [i % 2 for i in range(4097)],
        [i**2 - i**3 for i in range(65)],
        [(-1)**i * (1 << (23*i)) for i in range(41)],
        [i % 3 for i in range(45)] + [1024, 5, 3, -77, 500, 3],
    ]
    small = [compact_audit(p) for p in unusual]
    print(json.dumps(dict(ternary=lengths, signed=audit(edge), scales=examples, compact=small),
                     indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
