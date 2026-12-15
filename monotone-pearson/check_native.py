"""Compare the optional bounded C++ routine with Python integer oracles."""
import argparse
from collections import Counter
from fractions import Fraction
from itertools import product
import json
import os
from pathlib import Path
from random import Random
import subprocess
from tempfile import TemporaryDirectory

from check_catalog import load
from check_matches import direct
from ramp_match import Signal, cubic_matches


def encode(x,y,p,q,reps=0):
    return f"{len(x)} {len(y)} {p} {q} {reps} " + " ".join(f"{a} {b}" for a,b in x+y)


def batches(exe,rows):
    result=subprocess.run([exe],input="\n".join(rows)+"\n",capture_output=True,text=True)
    if result.returncode:
        raise RuntimeError(f"native exit {result.returncode} {result.stderr.strip()}")
    out=result.stdout.splitlines()
    if len(out)!=len(rows):
        raise RuntimeError("native output length mismatch")
    return out


def catalog(ms):
    day=86400000//ms
    w=30*day
    n=365*day
    changes=Counter({0:0,n:0})
    for stamp in load():
        i=stamp//ms
        changes[i]+=1
        changes[min(n,i+day)]-=1
    t=sorted(changes)
    level=0
    x=[]
    for a,b in zip(t,t[1:]):
        level+=changes[a]
        x.append((b-a,level))
    for k in range(12):
        y=[(min(b,(k+1)*w)-max(a,k*w),v)
           for a,b,(_,v) in zip(t,t[1:],x) if a<(k+1)*w and b>k*w]
        yield x,y


def random_runs(rng,n,r,b):
    cuts=[0]+sorted(rng.sample(range(1,n),r-1))+[n]
    out=[]
    for a,z in zip(cuts,cuts[1:]):
        v=rng.randint(-b,b)
        if out and out[-1][1]==v:
            v=-b if v==b else v+1
        out.append((z-a,v))
    return out


def tests(exe):
    requests=[]
    expected=[]
    stats=Counter()
    def check(x,y,p,q,ref,tag,controls=False):
        stats[tag]+=1
        requests.append(encode(x,y,p,q))
        expected.append(" ".join(map(str,[len(ref)]+[v for pair in ref for v in pair])))
        if controls:
            requests.append(encode(x,y,p,q,-1))
            expected.append("OK")
            stats["both_dense_controls"]+=1
    def brute(x,y,p,q):
        def unpack(a):
            return [v for n,v in a for _ in range(n)]
        ref=direct(unpack(x),unpack(y),Fraction(p,q))
        check(x,y,p,q,ref,"small",True)
        stats["brute_starts"]+=sum(k for k,_ in x)-sum(k for k,_ in y)+1
    for a in product((-1,1),repeat=6):
        for b in product((-1,1),repeat=3):
            for p in range(-2,3):
                brute([(1,v) for v in a],[(1,v) for v in b],p,2)
    rng=Random(560413)
    for _ in range(1400):
        n=rng.randint(1,36)
        w=rng.randint(1,n)
        x=random_runs(rng,n,rng.randint(1,n),1024)
        y=random_runs(rng,w,rng.randint(1,w),1024)
        q=rng.randint(1,10**6)
        brute(x,y,rng.randint(-q,q),q)
    def large(x,y,p,q):
        def signal(a):
            return Signal([(n,v,0) for n,v in a])
        if p==q or len({v for _,v in y})==1:
            ref=[]
        else:
            ref=cubic_matches(signal(x),signal(y),Fraction(p,q))
        check(x,y,p,q,ref,"wide")
    for _ in range(420):
        n=rng.randint(1<<35,1<<36)
        w=rng.randint(1<<33,n)
        x=random_runs(rng,n,rng.randint(2,8),1024)
        y=random_runs(rng,w,rng.randint(2,6),1024)
        q=10**6
        large(x,y,rng.choice([-q,0,1,-1,q-1,1-q,q,rng.randint(-q,q)]),q)
    for p in (-1000000,-999999,-500000,0,500000,999999,1000000):
        y=[(1<<34,1024),(1<<34,-1024)]
        large(y+y,y,p,10**6)
        large([(1<<35,1024),(1<<35,-1024)],y,p,10**6)
    # Multiple tiles, equal lags, exact cell boundaries and the change
    # of mode around n = 4096*(r+1). Keep values at full magnitude.
    for r in (3,10,25):
        for s in (2,5,12):
            for n in (1023,1024,1025,5000,4096*(r+1),4096*(r+1)+1):
                for w in (2049,(1<<35)-1):
                    x=random_runs(rng,w+n,r,1024)
                    y=random_runs(rng,w,s,1024)
                    large(x,y,rng.choice([-1000000,-1,0,1,500000]),1000000)
    # Force repeated changes close to the ends of very long windows.
    for _ in range(120):
        w=(1<<35)-1
        x=(random_runs(rng,6000,8,1024)+[(w-6000,rng.choice([-1024,1024]))]
              +random_runs(rng,6000,8,1024))
        y=random_runs(rng,6000,7,1024)+[(w-6000,rng.choice([-1024,1024]))]
        large(x,y,rng.choice([-999999,-500000,-1,0,1,500000,999999]),1000000)
    for c in json.loads(Path("catalog_checks.json").read_text()):
        for k,(x,y) in enumerate(catalog(c["bin_ms"])):
            ref=[(a,b) for t,a,b in c["zero_based"] if k==t]
            check(x,y,1,2,ref,"catalog",c["bin_ms"]>1)
    for x,y,p,q in [
            ([(1,1025)],[(1,2)],1,2), ([(1,-1025)],[(1,2)],1,2),
            ([(1,1)],[(2,2)],0,1), ([(0,0)],[(1,2)],0,1),
            ([(1,1)],[(1,2)],-2,1), ([(1,1)],[(1,2)],1,1000001),
            ([(1,0)]*1024,[(1,1)]*1024,0,1), ([(2**36+1,0)],[(1,2)],0,1)]:
        requests.append(encode(x,y,p,q))
        expected.append("unsupported")
        stats["guard"]+=1
    for row in ("0 1 0 1 0 4 1","1048577 1 0 1 0 2 2","invalid header",
                "1 1 0 1 0 4 1", "1 1 0 1 0 4 1 1 2 extra"):
        requests.append(row)
        expected.append("unsupported")
        stats["malformed_records"]+=1
    # A malformed line must leave the next valid query intact.
    requests.append(encode([(1,0),(1,1)],[(1,0),(1,1)],0,1))
    expected.append("1 0 0")
    for i,(a,b) in enumerate(zip(batches(exe,requests),expected)):
        if a!=b:
            raise AssertionError((i,requests[i][:280],a,b))
    print(json.dumps(stats,sort_keys=True))


def benchmark(exe):
    rows=[]
    tags=[]
    def add(group,case,x,y):
        n,w=(sum(k for k,_ in v) for v in (x,y))
        rows.append(encode(x,y,1,2,13))
        tags.append((group,case,n,w,len(x),len(y)))
    for ms in (3600000,600000,60000):
        for k,(x,y) in enumerate(catalog(ms)):
            add("catalog",k,x,y)
    rng=Random(160780)
    for n in (8192,65536,524288):
        for r in (32,128,512,2048):
            for s in (8,32,128):
                for i in range(3):
                    add("random",i,random_runs(rng,n,r,16),random_runs(rng,n//8,s,16))
    print("group,case,N,W,r,s,K,prepare_us,auto_us,prefix_us,histogram_us,sorted_us")
    for tag,row in zip(tags,batches(exe,rows)):
        print(*tag,row,sep=",")


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--benchmark",action="store_true")
    args=ap.parse_args()
    with TemporaryDirectory() as tmp:
        binary=Path(tmp)/"comparison"
        subprocess.run([os.environ.get("CXX","c++"),"-std=c++17","-O3","-DNDEBUG",
                        "native_bench.cpp","-o",binary],check=True)
        (benchmark if args.benchmark else tests)(binary)
