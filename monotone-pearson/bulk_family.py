"""One binary text and sixteen integer templates for nine decisions.
The ledger uses repetitions to avoid expanding a 402-billion-bit window.
Materialization produces arithmetic runs and is optional.
"""
from fractions import Fraction as F
from math import lcm

K,G,N = 20000,4096,9
W = 24002*G*G
C = W//4
M,L = 7745,12247
SHORT = [(1018,('110000',)),
         (1674,('11000110111111','111000001111','111')),
         (2072,('101',)),
         (548,('011','01','01')),
         (3070,('111','1100011011')),
         (1317,('11111000111',)),
         (280,('1010101','011','111','0011','01','10','11')),
         (88,('1011011','011','111','0011','011','011'))]
FILTER = (-1,-1,-1,-1,-1,-2,-3,-15,25)


def train(pieces):
    """Project the fixed integer contrast on each arithmetic piece."""
    bits = ''.join(pieces)
    start = 0
    for part in pieces:
        n = len(part)
        v = [sum(t*int(bits[(start+j+i)%len(bits)]) for i,t in enumerate(FILTER))
             for j in range(n)]
        slope = F(6*sum((2*j+1-n)*u for j,u in enumerate(v)),n*max(1,n*n-1))
        yield n,F(sum(v),n)-F(n-1,2)*slope,slope
        start += n


def reverse(ramps):
    return [(n,a+(n-1)*d,-d) for n,a,d in reversed(ramps)]


def segment(bits,size):
    return (bits,size)


def text_plan():
    """Each field gives the repeating string and number of sites used."""
    out = [segment('0',8),segment('10',26000+12),segment('1100',4*L+12)]
    for copies,parts in SHORT:
        bits = ''.join(parts)
        n = len(bits)*copies+8
        # The second field is the exact reversal of the first.
        out.extend([segment(bits,n),segment(''.join(bits[(n-1-j)%len(bits)]
                                                    for j in range(len(bits))),n)])
    out.extend([segment('0',C+8),segment('1',C+8)])
    ones = sum((n//len(b))*b.count('1')+b[:n%len(b)].count('1') for b,n in out)
    zeros = sum(n for b,n in out)-ones
    out.extend([('0',W//2-zeros),('1',W//2-ones),('0',8)])
    assert all(n>0 for b,n in out)
    assert sum(n for b,n in out)==W+8
    return out


def specifications():
    """A block is (text field, local offset, copy count, template period)."""
    yield '0'*9,[],1
    yield '10'*4+'1',[(1,0,13000,[(2,1,-2)])],0
    for phase in range(4):
        word = ''.join('1' if (i+phase)%4==0 else '0' for i in range(N))
        yield word,[(1,phase,M,[(2,2*L,-4*L)]),(2,phase,L,[(4,3*M,-2*M)])],0
    for flip in range(2):
        entries = []
        for j,(copies,parts) in enumerate(SHORT):
            ramps = list(train(parts))
            entries.append((3+2*j+flip,0,copies,reverse(ramps) if flip else ramps))
        yield ('1'+'0'*8 if flip else '0'*8+'1'),entries,0


def ledger():
    """Exact gap, norm, range and integer scaling on the common text."""
    plan = text_plan()
    assert plan[0]==plan[-1]==('0',8)
    assert plan[-5:-3]==[('0',C+8),('1',C+8)]
    for word,entries,baseline in specifications():
        scores = [F() for _ in range(N)]
        norm = F()
        for j,off,count,ramps in entries:
            bits,size = plan[j]
            y = [a+k*d for n,a,d in ramps for k in range(n)]
            assert sum(y)==0 and len(y)==len(bits) and count>0
            assert off+count*len(y)+8<=size
            norm += count*sum(t*t for t in y)
            for i in range(N):
                scores[i] += count*sum(t*int(bits[(off+i+k)%len(bits)]) for k,t in enumerate(y))
        if baseline:
            shift = F(C)
        else:
            pos = min(s for s,t in zip(scores,word) if t=='1')
            neg = max(s for s,t in zip(scores,word) if t=='0')
            assert pos>neg
            shift = (pos+neg)/2
        entries = entries+[(len(plan)-5,0,1,[(C,shift/C,0)]),
                           (len(plan)-4,0,1,[(C,-shift/C,0)])]
        scores = [v-shift for v in scores]
        norm += 2*shift*shift/C
        assert norm>0 and all((s>0)==(t=='1') for s,t in zip(scores,word))
        assert all(4*G*G*s*s>=W*norm for s in scores)
        den = lcm(*(F(t).denominator for j,o,c,r in entries for _,a,d in r for t in (a,d)))
        # One zero gap before each block and one at the end suffice.
        assert 1+sum(1+c*len(r) for j,o,c,r in entries)<=K
        for sign in (1,-1):
            w = word if sign>0 else word.translate(str.maketrans('01','10'))
            yield w,entries,sign*den,[int(s*den*sign) for s in scores],int(den*den*norm)


def text_runs():
    """Expand only nonconstant train fields, two sites per arithmetic run."""
    for b,n in text_plan():
        if len(b)==1:
            yield n,int(b),0
            continue
        for i in range(0,n-1,2):
            a = int(b[i%len(b)])
            yield 2,a,int(b[(i+1)%len(b)])-a
        if n%2:
            yield 1,int(b[(n-1)%len(b)]),0


def template_runs(entries,scale):
    plan = text_plan()
    index = 0
    for j,off,copies,ramps in entries:
        start = sum(n for b,n in plan[:j])+off
        assert index<=start
        if index<start:
            yield start-index,0,0
        index = start
        for _ in range(copies):
            for n,a,d in ramps:
                assert F(a*scale).denominator==F(d*scale).denominator==1
                yield n,int(a*scale),int(d*scale)
                index += n
    if index<W:
        yield W-index,0,0
    assert index<=W
