"""Rational certificates for all length-four words up to symmetries."""
import json
from fractions import Fraction
from check_word import direct,transitions
from word_game import game,solve,tangent,upper


def verify(word,ratio,precision=18):
    g = game(word)
    order,D,labels,edges = g
    lower,high,x,price,mix = solve(g,ratio,bits=precision)
    assert 0 < lower <= high <= lower+Fraction(1,1<<precision)
    v,pot = upper(g,ratio,x,price)
    assert v == 2*high
    # Recompute the lower certificate on its actual words.
    budget = mass = 0
    values = [Fraction() for _ in labels]
    support = []
    h = len(word)-1
    for w,cyc,weights in mix:
        assert w>0 and min(weights)>=0
        b,y = tangent(D,cyc,weights)
        mass += w
        budget += w*b
        path = []
        for i,(u,j,(c,f,n,t)) in enumerate(cyc):
            assert (j,c) in transitions(u,t,n,h)
            assert j == cyc[(i+1)%len(cyc)][0]
            assert direct(t,h,n,labels,D) == f
            path.append([u,j,c,n,t])
        for i,k in enumerate(y):
            values[i] += k*w
        support.append(dict(cycle=path,mass=str(w),weights=weights))
    assert min(values)>=2*lower and mass<=1 and budget<=ratio
    return dict(word=word,ratio=str(ratio),lower=str(lower),upper=str(high),
                states=order,edges=sum(map(len,edges.values())),weights=x,
                price=str(price),potentials=list(map(str,pot)),support=support)


def main():
    records = [verify(word,Fraction(3,2)) for word in
               ['011','0001','0010','0011','0101','0110']]
    print(json.dumps(records,indent=2,sort_keys=True))


if __name__ == '__main__':
    main()
