from itertools import product
from collections import Counter
from register_bits import Grid, Clipped, allocation, bounds, ceil
import json


def extra_checks():
    scores=0
    for t in range(1,9):
        for n in range(21):
            for M in range(1,t*n+2):
                p=allocation(t,n,M)
                c,r=divmod(M-1,t)
                def fee(g,j):
                    return max(g-1,n-g*j)
                best=min((t-r)*fee(g,c)+r*fee(g,c+1) for g in range(1,n+2))
                assert p.bias==ceil(best,2)
                scores+=1
    # All decoders at a fixed modulus are represented by the diameter
    # condition for each residue. Directly enumerate small input cubes.
    wraps=0
    for t in range(1,5):
        for n in range(1,6):
            for a in range(t+1):
                for g in range(1,n+1):
                    l,r=divmod(n,g)
                    b=r+1
                    by_code={}
                    for x in product(range(n+1),repeat=t):
                        k=sum(v//g for v in x[:a])
                        lo,hi=by_code.get(k,(t*n,0))
                        by_code[k]=min(lo,sum(x)),max(hi,sum(x))
                    for M in range(1,a*l+3):
                        bins={}
                        for k,(lo,hi) in by_code.items():
                            low,high=bins.get(k%M,(t*n,0))
                            bins[k%M]=min(low,lo),max(high,hi)
                        u=a*l%M
                        diam=t*n-u*b-max(u-a,0)*(g-b)
                        assert max(hi-lo for lo,hi in bins.values())==bins[0][1]==diam
                        assert any(c*(n//s)<M and c*(s-1)+(t-c)*n<=diam
                                   for c in range(a+1) for s in
                                   [g<<j for j in range(l.bit_length())])
                        wraps+=1
    # Independently enumerate all scalar gains at the exact byte frontier.
    # Test both sides of each threshold and the state/bit discontinuity.
    slope=0
    for t in [1,72,73,74,80,152,153,154,232,233,234,256,512,1024,4096]:
        for k in range((t+7)//80+1):
            M=8*t+1-k
            D=14*t+12*k
            direct=min((t-k)*max(g-1,255-8*g)+k*max(g-1,255-7*g)
                       for g in range(1,257))
            assert direct==2*D
            assert allocation(t,255,M).bias==D
            prev=bounds(t,255,D-1)
            at=bounds(t,255,D)
            assert prev['required_states_at_least']>=M+1
            assert at['clipped']['states']<=M
            if 80*(k+1)<=t+7:
                assert at['required_states_at_least']==at['clipped']['states']==M
            slope+=1
    assert bounds(256,255,3595)['bits_low']==12
    assert bounds(256,255,3596)['bits_high']==11
    return dict(clipped_all_gains=scores,modular_diameters=wraps,byte_thresholds=slope)


def check():
    trials=0
    hist=Counter()
    grid_count=grid_states=exact=0
    for t in range(1,17):
        for n in range(32):
            for D in range(t*n//2+2):
                r=bounds(t,n,D)
                hist[r['bits_high']-r['bits_low']]+=1
                assert r['bits_high']<=r['bits_low']+1
                assert r['shift_bits']<=r['bits_low']+2
                grid_count+=r['grid_bits']==r['bits_low']
                grid_states+=r['required_states_at_least']==r['grid']['states']
                # Enumerate every step with its minimum feasible active count.
                # For fixed step increasing the active count cannot shrink the modulus.
                R=max(0,n*t-2*D)
                opts=[(1+ceil(R,n+1-g)*(n//g),g) for g in range(1,n+1) if t*(g-1)<=2*D] if R else [(1,1)]
                assert min(opts)[0]==r['grid']['states']
                assert min(k for k,g in opts if g&(g-1)==0)==r['shift']['states']
                if r['supporting_line']:
                    p=r['supporting_line']
                    assert all(p['p']<=p['a']*(n//(j+1))+p['b']*j for j in range(n+1))
                if t*(n//2)<=2*D:
                    assert r['required_states_at_least']==r['grid']['states']==1+ceil(R,max(n-n//2,1))
                sc=r['clipped']['states']
                assert r['required_states_at_least']<=sc<=r['grid']['states']
                assert sc==1 or allocation(t,n,sc-1).bias>D
                exact+=r['required_states_at_least']==sc
                if D==0 or n==1:
                    assert r['grid']['states']==r['required_states_at_least']==max(0,n*t-2*D)+1
                if 1 < t <= 4 and n<=4:
                    for k in ('grid','shift','clipped'):
                        grid=(Clipped if k=='clipped' else Grid)(**r[k])
                        mask=(1<<(grid.states-1).bit_length())-1
                        for word in product(range(n+1),repeat=t):
                            z=0
                            for i,x in enumerate(word):
                                z=(z+grid.encode(i,x)) & mask
                            assert abs(grid.decode(z)-sum(word))<=D
                            trials+=1
    return dict(invariants=extra_checks(),grid_width_exact=grid_count,grid_states_exact=grid_states,grid_cases=sum(hist.values()),states_exact=exact,width_gap=dict(sorted(hist.items())),
                tested_words=trials,examples=[bounds(*p) for p in
                    [(3,3,1),(3,13,9),(10000,1,1000),(1024,65535,2000000),(256,255,4096),
                     (256,255,3595),(256,255,3596),(256,255,3608),(256,255,3620),
                     (1048576,1024,32768),(10**9,10**9,10**14)]])


if __name__=='__main__':
    print(json.dumps(check(),indent=1))
