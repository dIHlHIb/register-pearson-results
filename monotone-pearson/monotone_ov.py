"""All orthogonal pairs as exact Pearson matches of two increasing signals."""
from monotone_sum import signal, energy, fill, CUT


def calibration(V,E,X,Y):
    # Exactly the score at E-4 must fail, the score at E must pass.
    p,q=CUT.numerator,CUT.denominator
    den=4*p*p*X
    extra=4*((q*q*(V+E-4)**2-p*p*X*Y+den-1)//den)
    assert extra>0 and q*q*(V+E-4)**2<=p*p*X*(Y+extra)<q*q*(V+E)**2
    return extra


def encode(A,B):
    """Rows are bit vectors. Shift step*(i*len(B)+j) represents pair (i,j)."""
    if not A or not B or not A[0]:
        raise ValueError('empty matrix')
    d=len(A[0])
    for rows in (A,B):
        if any(len(row)!=d or any(x not in (0,1) for x in row) for row in rows):
            raise ValueError('expected Boolean vectors of the same positive dimension')
    m,n=len(A),len(B)
    h=16*d
    step=32*h
    T=m*n*step
    W=4_000_000+80*T
    left=[(2*T+i*n*step,h) for i in range(m)]
    right=[(2*T-j*step,h) for j in range(n)]
    left.extend((6*T+i*n*step+8*k,1)
                for i,row in enumerate(A) for k,x in enumerate(row) if x)
    right.extend((6*T-j*step+8*k,-1)
                 for j,row in enumerate(B) for k,x in enumerate(row) if x)
    V=4*(W**3-W)//3
    E=energy(h)
    X=V+m*E+4*(len(left)-m)
    Y=V+n*E+4*(len(right)-n)
    extra=calibration(V,E,X,Y)
    pos=12*T
    for size in fill(extra):
        right.append((pos,size))
        pos+=8*size
    assert pos<=W
    return signal(W+T,left),signal(W,right),step


def tiny():
    return [[1,0,1],[0,1,0],[0,0,0]],[[0,1,0],[1,1,0],[1,0,1]]


if __name__=='__main__':
    from ramp_match import matches
    A,B=tiny()
    x,y,step=encode(A,B)
    starts=matches(x,y,CUT)
    assert all(a==b and a%step==0 for a,b in starts)
    print('samples',sum(s[0] for s in x),'runs',len(x),len(y),'step',step)
    print('orthogonal pairs', [divmod(a//step,len(B)) for a,b in starts])
