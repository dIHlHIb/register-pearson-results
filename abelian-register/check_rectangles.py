"""Exhaust small integer gains, alongside a full 256-byte sweep."""
import json
from register_bits import allocation, bounds

def replay():
    checked=gains=0
    for c in range(2,15):
        for g in range(1,32):
            n=g*(c+1)-1
            h=(n+c+2)//(c+2)
            for t in (1,2,3,4,7,12,19):
                for k in range(t+1):
                    M=(c+1)*t+1-k
                    fee=min(t*(g-1),t*(h-1)+k*(c+1)*(g-h))
                    # Gains beyond g incur at least g units of error per row
                    # in the sum-of-ranges test, so can never improve.
                    brute=min(k*max(j-1,n-j*c)+(t-k)*max(j-1,n-j*(c+1))
                              for j in range(1,g+1))
                    assert fee==brute
                    assert allocation(t,n,M).bias==(fee+1)//2
                    gains+=g
                    checked+=1
    t=256
    cases=[]
    excluded=0
    for M in range(1793,2050):
        gap=min(3968,3584+12*(2049-M))
        sol=allocation(t,255,M)
        assert sol.bias==gap
        assert bounds(t,255,gap-1)['required_states_at_least']>M
        if M<=2017:
            excluded+=1
        if M in (1793,1824,1874,1879,1880,1881,2016,2017,2018,2048,2049):
            cases.append(dict(M=M,D=gap,step=sol.step,cap=sol.cap,larger=sol.larger))
    family=0
    for s in range(4,21):
        n=s*(s+1)-1
        for t in (3*s+1,3*s+2,8*s):
            for k in range(t+1):
                M=s*t+1-k
                gap=(min(s*t,(s-1)*t+s*k)+1)//2
                assert allocation(t,n,M).bias==gap
                assert bounds(t,n,gap-1)['required_states_at_least']>M
                family+=1
    return dict(rectangle_budgets=family,small_budgets=checked,integer_gains=gains,byte_budgets=257,
                affine_examples=cases,exclusions_at_D3967=excluded)

if __name__=='__main__':
    print(json.dumps(replay(),indent=2))
