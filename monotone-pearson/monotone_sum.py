"""Reduction from three-set integer a+b=c to one monotone Pearson match decision.
The returned signals use steps 3, 4 or 5 and the fixed strict threshold 9999/10000.
"""
from fractions import Fraction

CUT = Fraction(9999,10000)


def energy(h):
    return 4*(2*h*h*h+h)//3


def fill(value):
    """Realize an exact multiple of four by disjoint, moment-free packets."""
    assert value>=0 and value%4==0
    while value:
        lo,hi=1,2
        while energy(hi)<=value:
            lo,hi=hi,hi*2
        while hi>lo+1:
            mid=(lo+hi)//2
            if energy(mid)<=value:
                lo=mid
            else:
                hi=mid
        yield lo
        value-=energy(lo)


def signal(length,packets):
    out=[]
    pos=0
    for at,h in sorted(packets):
        polarity=1 if h>0 else -1
        h=abs(h)
        assert at>=pos and at+8*h<=length and h>0
        if at>pos:
            out.append((at-pos,1+4*pos,4))
        pos=at
        for sign in (polarity,-polarity,-polarity,polarity):
            out.append((h,1+4*pos,4+sign))
            pos+=h
            out.append((h,1+4*pos+h*sign,4-sign))
            pos+=h
    if pos<length:
        out.append((length-pos,1+4*pos,4))
    return out


def reduce_sum(A,B,C):
    A,B,C=map(set,(A,B,C))
    if not all((A,B,C)) or not all(type(x) is int and x>=0 for x in A|B|C):
        raise ValueError('three nonempty sets of nonnegative integers required')
    n=max(map(len,(A,B,C)))
    U=max(1,max(A|B|C))
    h=16*n
    step=32*h
    T=2*U*step
    W=4_000_000+1000*T
    V=4*(W**3-W)//3
    E=energy(h)
    X=V+len(C)*E+4*len(A)
    Y0=V+E+4*len(B)
    D0=V+E
    p,q=CUT.numerator,CUT.denominator
    den=4*p*p*X
    extra=4*((q*q*D0*D0-p*p*X*Y0+den-1)//den)
    assert extra>0 and q*q*D0*D0<=p*p*X*(Y0+extra)<q*q*(D0+4)**2
    text=[(2*T+c*step,h) for c in C]+[(6*T+a*step,1) for a in A]
    template=[(2*T,h)]+[(6*T-b*step,1) for b in B]
    pos=12*T
    for size in fill(extra):
        template.append((pos,size))
        pos+=8*size
    assert pos<=W
    return signal(W+T,text),signal(W,template),step


if __name__=='__main__':
    from ramp_match import matches
    A,B,C=[2,9,20],[3,7,25],[5,8,12,27,90]
    x,y,step=reduce_sum(A,B,C)
    print('samples',sum(s[0] for s in x),'runs',len(x),len(y),'step',step)
    print('witness values', [a//step for a,b in matches(x,y,CUT)])
