"""List switches in repeated event cells, including nonzero moment drift."""
from integer_cell import feasible


def failure(lo,hi,width,C,S,F,q2,z,reject):
    """Find a false bit inside a cell whose endpoints are true."""
    if width<2:
        return None
    c,d,e=C
    if reject:
        c,d,e=-c,-d,-e
    s,m,n=S
    f,g,h=F
    for w,sign in ((0,-1),(q2,1)):
        q=(w*d*d+z*m*m, 2*(w*d*e+z*m*n), w*e*e+z*n*n,
           2*w*c*d+z*(2*s*m-g), 2*w*c*e+z*(2*s*n-h),
           w*c*c+z*(s*s-f)+int(reject))
        point=feasible((lo,hi,1,width-1),q,(sign*d,sign*e,sign*c))
        if point is not None:
            return point[0]
    return None


def switches(result,left,width,n,p,C,S,F,q2,z,reject,report):
    """An event cell owns edges starting at left through left+width-1."""
    c,d,e=C    # covariance numerator, increment per cycle, slope within cell
    s,m,b=S    # window sum
    f,g,h=F    # W times window sum of squares

    def visit(j,w):
        a=s+j*m
        out=[]
        report(out,0,w+1,c+j*d,e,f+j*g-a*a,h-2*a*b,b,q2,z,reject)
        offset=left+j*p
        for u,v in out:
            if u:
                result.append(offset+u)
            if v<w:
                result.append(offset+v+1)

    count=(n-left-width)//p+1
    for_end=n-left-count*p
    if for_end>0:
        visit(count,for_end)

    def endpoint(t):
        a=s+t*b
        out=[]
        report(out,0,count,c+e*t,d,f+h*t-a*a,g-2*a*m,m,q2,z,reject)
        return out

    begin,end=endpoint(0),endpoint(width)
    cuts={0,count}
    for l,r in begin+end:
        cuts.update([l,r+1])
    cuts=sorted(cuts)
    for lo,stop in zip(cuts,cuts[1:]):
        first=any(l<=lo<=r for l,r in begin)
        last=any(l<=lo<=r for l,r in end)
        if first!=last:
            for j in range(lo,stop):
                visit(j,width)
        elif first and width>=2:
            stack=[(lo,stop-1)]
            while stack:
                l,r=stack.pop()
                if l==r:
                    visit(l,width)
                    continue
                j=failure(l,r,width,C,S,F,q2,z,reject)
                if j is not None:
                    visit(j,width)
                    if l<j:
                        stack.append((l,j-1))
                    if j<r:
                        stack.append((j+1,r))


def rebuild(edges,count,initial):
    out=[]
    prev=0
    active=initial
    for i in sorted(edges):
        assert prev<i<count
        if active:
            out.append((prev,i-1))
        active=not active
        prev=i
    if active:
        out.append((prev,count-1))
    return out
