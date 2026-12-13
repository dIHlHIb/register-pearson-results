"""Check all 2^8 values of each projected input, plus exact Pearson profiles."""
import json
from itertools import product
from random import Random
from ramp_match import matches
from literal_pearson import CUT,setup,side,difference_runs,restore,columns,design,evaluate


def check():
    maps=[]
    for blue in (False,True):
        plan=design(2,4,2,blue)
        changes=sum(a!=b for j,a,b in plan)
        for bits in product([0,1],repeat=8):
            rows=[bits[:4],bits[4:]]
            assert evaluate(plan,bits)==columns(rows,2,blue)
        maps.append(dict(side='blue' if blue else 'red',fields=len(plan),
                         variable=changes,assignments=256))
    def test(A,B,H):
        m,d=len(A),len(A[0])
        h,step,T,W,tail=setup(m,d,H)
        X,Y=side(A,H,False),side(B,H,True)
        want=[((i*m+j)*step,)*2 for i,x in enumerate(A) for j,y in enumerate(B)
              if sum(a*b for a,b in zip(x,y))<=H]
        assert matches(restore(*difference_runs(X)),restore(*difference_runs(Y)),CUT)==want
        X,Y=side(A,H,False,True),side(B,H,True,True)
        assert matches(X,Y,CUT)==want
        return len(want)
    count=0
    for H in range(3):
        for a,b in product(product([0,1],repeat=2),repeat=2):
            test([a],[b],H)
            count+=1
    rng=Random(71561)
    for m,d in [(2,2),(3,3),(2,5)]:
        A,B=[[[rng.randrange(2) for j in range(d)] for i in range(m)] for s in range(2)]
        for H in range(d+1):
            test(A,B,H)
            count+=1
    positives=0
    for v in product([0,1],repeat=5):
        positives+=test([v],[[1]*5],2)
    assert positives==16
    return dict(canonical_fields=maps,intersection_profiles=count,
                buffered_profiles=count+32,majority_inputs=32,majority_matches=positives)


if __name__=='__main__':
    print(json.dumps(check(),indent=2))

