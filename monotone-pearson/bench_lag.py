"""Optional local timings of exact searches and the promised-margin test."""
from fractions import Fraction
from pathlib import Path
from statistics import median
from time import perf_counter
import json
import lag_two
from binary_cutoff import Signal,rigid_if_promised,intervals
from pwl_variance import append_interval
from ramp_match import matches as all_pairs


def profile():
    data = json.loads(Path(__file__).with_name('forcing_checks.json').read_text())
    row = next(x for x in data['examples'] if x['needed_block']==5)
    W,u,n = row['W'],row['s']-2,row['positions']-1
    A,B = row['coefficient'],row['scale']
    b = row['minority']-u
    wave = [(2,0,1)]
    x = wave*(n//2)+[(b-n,1,0)]+wave*(u+n//2)+[(W-b-2*u-n,0,0)]+wave*(n//2)
    y = [(b,2*A,0)]+[(2,A-B,2*B)]*u+[(W-b-2*u,0,0)]
    assert len(x)==row['r'] and len(y)==row['s']
    return x,y,row['G'],Fraction(row['threshold'])


def direct(text,pattern,limit):
    x,y = Signal(text),Signal(pattern)
    W = y.n
    Y = W*y.squares[-1]-y.sums[-1]**2
    out = []
    for i in range(x.n-W+1):
        a,b = x.prefix(i)
        c,d = x.prefix(i+W)
        X = W*(d-b)-(c-a)**2
        v = W*lag_two.dot(x,y,i)-(c-a)*y.sums[-1]
        cmp = (limit.denominator*v)**2-limit.numerator**2*X*Y
        if X*Y and ((v>0 and cmp>0) if limit>=0 else (v>=0 or cmp<0)):
            append_interval(out,i,i)
    return out


def stress():
    from random import Random
    rng = Random(5027)
    runs = []
    # Keep the same ramp counts and lengths while changing the number
    # of defects. The random template and all replacement values are fixed.
    W,n = 4096,336
    y = [(32,rng.randint(-40,40),rng.randint(-5,5)) for _ in range(W//32)]
    order = list(range((W+n)//2))
    rng.shuffle(order)
    changes = [(2,rng.randint(-150,150),rng.randint(-25,25)) for _ in order]
    for count in [0,8,64,512,len(order)]:
        x = [(2,0,1)]*len(order)
        for i in order[:count]:
            x[i] = changes[i]
        t = Fraction(-1,80)
        stats = {}
        jobs = [('lag',lambda:lag_two.matches(x,y,t,stats=stats)),
                ('direct',lambda:direct(x,y,t))]
        expected = direct(x,y,t)
        assert jobs[0][1]()==expected
        timings = {'lag':[],'direct':[]}
        for j in range(5):
            for name,job in jobs[::1-2*(j%2)]:
                start = perf_counter()
                result = job()
                elapsed = perf_counter()-start
                assert result==expected
                timings[name].append(round(elapsed*1000,4))
        runs.append(dict(replacements=count,output=len(expected),**stats,
                         **{k:median(v) for k,v in timings.items()}))
    return runs


def short_cases():
    from random import Random
    rng = Random(771)
    def ramps(m):
        return [(1,rng.randint(-50,50),0) for _ in range(m)]
    y = ramps(600)
    rows = []
    for count in (1,3,5,12,48,180):
        x = ramps(len(y)+count-1)
        stats = {}
        t = Fraction(0)
        ref = direct(x,y,t)
        samples = []
        for job in [lambda:lag_two.matches(x,y,t,stats=stats),lambda:direct(x,y,t)]:
            assert job()==ref
            times = []
            for _ in range(5):
                start = perf_counter()
                result = job()
                elapsed = perf_counter()-start
                assert result==ref
                times.append(round(elapsed*1000,4))
            samples.append(median(times))
        rows.append(dict(starts=count,lag=samples[0],direct=samples[1],**stats))
    return rows


def main():
    x,y,G,t = profile()
    expected = [(i,i) for i in range(0,331,2)]
    stats = {}
    jobs = [('promised',lambda:list(intervals(rigid_if_promised(x,y,G,t)))),
            ('lag_two',lambda:lag_two.matches(x,y,t,stats=stats)),
            ('direct',lambda:direct(x,y,t)),
            ('all_pairs',lambda:all_pairs(x,y,t))]
    for _,job in jobs:
        assert job()==expected
    samples = {name:[] for name,_ in jobs}
    for j in range(5):
        for name,job in jobs[j%4:]+jobs[:j%4]:
            start = perf_counter()
            result = job()
            elapsed = perf_counter()-start
            assert result==expected
            samples[name].append(round(elapsed*1000,4))
    print(json.dumps(dict(lag_stats=stats,samples_ms=samples,stress=stress(),short=short_cases(),
                          median_ms={k:median(v) for k,v in samples.items()}),indent=2))


if __name__=='__main__':
    main()
