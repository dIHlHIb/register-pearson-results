from reportlab.pdfgen.canvas import Canvas
from reportlab.pdfbase import pdfmetrics as fm
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.platypus import Paragraph
from reportlab.lib.styles import ParagraphStyle
from reportlab.lib.colors import HexColor
from pathlib import Path
import os
root=Path(__file__).resolve().parent
os.chdir(root)
folder=Path(os.environ.get('PAPER_FONTS','/System/Library/Fonts/Supplemental'))
for name,f in [('G','Georgia'),('GB','Georgia Bold'),('GI','Georgia Italic'),('S','Arial'),('SB','Arial Bold')]:
    fm.registerFont(TTFont(name,str(folder/(f+'.ttf'))))
fm.registerFontFamily('G',normal='G',bold='GB',italic='GI',boldItalic='GB')
out=root/'output/pdf'
out.mkdir(parents=True,exist_ok=True)
c=Canvas(str(out/'Thresholds.pdf'),pagesize=(612,792),invariant=1)
c.setTitle('Width and size of read-once threshold programs')
c.setAuthor('Anonymous working draft')
c.setSubject('Deterministic read-once branching programs')
teal='#155479'
ink='#182937'
quiet='#4D606B'
pale='#EDF4F9'
copper='#A54C23'
rule='#CADAD8'
def line(x,y,w,clr=rule,thick=.6):
    c.setStrokeColor(HexColor(clr))
    c.setLineWidth(thick)
    c.line(x,y,x+w,y)
def text(x,y,t,font='G',sz=10.5,clr=ink,align='left'):
    if fm.stringWidth(t,font,sz)>493: print('WIDE TEXT',P,t)
    c.setFont(font,sz)
    c.setFillColor(HexColor(clr))
    {'left':c.drawString,'right':c.drawRightString,'mid':c.drawCentredString}[align](x,y,t)
def rect(x,y,w,h,color):
    c.setFillColor(HexColor(color))
    c.rect(x,y,w,h,stroke=0,fill=1)
def page(n,sec):
    global Y,P
    P=n
    text(62,750,'READ-ONCE THRESHOLD PROGRAMS', 'SB',8.2,teal)
    text(550,750,sec.upper(),'S',8.2,quiet,'right')
    line(62,740,488,teal,.85)
    Y=718
def end():
    print(P,round(Y,1))
    assert Y >= 55
    line(62,48,488)
    text(62,31,'Working draft   /   15 December 2026','S',8.5,quiet)
    text(550,31,f'{P}   /   12','SB',9,teal,'right')
    c.showPage()
def title(s):
    global Y
    Y-=16
    text(62,Y,s,'GB',19)
    Y-=22
def h(s):
    global Y
    Y-=14
    text(62,Y,s,'GB',12.1,teal)
    Y-=9
def para(s,sz=10.55,ld=15.3,gap=8,clr=ink,x=62,w=488,face='G'):
    global Y
    if P>1 and face=='G' and sz==10.55:
        sz,ld = (11.1,16.6) if P<3 else ((10.55,15.5) if P==12 else (10.9,16.2))
    p=Paragraph(s,ParagraphStyle('p',fontName=face,fontSize=sz,leading=ld,textColor=HexColor(clr),spaceAfter=0,splitLongWords=False))
    _,ht=p.wrap(w,2000)
    Y-=ht
    p.drawOn(c,x,Y)
    Y-=gap
def eq(t,sz=12.3):
    global Y
    Y-=14
    text(306,Y,t,'G',sz,teal,'mid')
    Y-=14
def tab(header,rows,widths,step=20):
    global Y
    assert sum(widths)==488
    for k,row in enumerate([header]+rows):
        rect(62,Y-step,488,step,teal if k==0 else ('#EDF4F9' if k%2 else '#FAFBFB'))
        x=62
        for j,(s,w) in enumerate(zip(row,widths)):
            f='SB' if k==0 or not j else 'G'
            fs=9.2 if k==0 else 9.65
            if fm.stringWidth(s,f,fs)>w-14:print('WIDE CELL',P,s)
            text(x+8,Y-step/2-3.3,s,f,fs,'#FFFFFF' if not k else ink)
            x+=w
        Y-=step
    Y-=12
def cap(s):
    para(s,9.35,12.8,10,quiet,face='S')
def ref(s,link):
    global Y
    y=Y
    para(s,9.65,13.4,5,quiet)
    c.linkURL(link,(62,Y+4,550,y),relative=0,thickness=0)

page(1,'Deterministic branching programs')
text(62,687,'Width and size of read-once threshold programs','GB',19)
text(62,659,'Free ties, delayed queries and the cost of a three-state restriction','GI',13.1,quiet)
Y=634
line(62,643,488)
para('<b>Abstract.</b> A deterministic program reads a string of 2m bits once in a fixed order. It must return the majority bit whenever the vote is strict. How few states suffice if it can break ties as it likes? We prove that the minimum width is m + 2 minus the integer square root of m + 1. For every feasible width cap we also determine the minimum total number of reachable states. Both formulas extend to an arbitrary threshold with one unconstrained weight. For arbitrary families of delayed threshold queries we also identify the minimum total size by a union of rectangles and determine the entire layer profile of every minimizer. A three-state solution can coexist with unbounded width at minimum size. For every cap we give an exact algorithm, polynomial for fixed width.')
h('1    Model and main theorem')
para('Fix nonnegative integers i and j, and put n = i + j + 2. On inputs of weight at most i the answer must be zero. On inputs having at most j zeros it must be one. The answer at weight i + 1 can depend on the whole input. Each of the n layers of transitions has its own map from a state and the next bit to a new state. Only the last state is decoded.')
para('A program has one start state. Write W for the largest number of reachable states in any layer, and S for the sum of these numbers over all n + 1 layers, including both endpoints. Set A = i + 2 and B = j + 2. Exchanging zeros and ones and complementing the output lets us assume A ≤ B. Write x<sub>+</sub> for max(x, 0).')
h('Theorem 1    Exact tradeoff')
para('For an integer width cap w ≥ 1, put a = (A − w)<sub>+</sub> and b = (B − w)<sub>+</sub>. A program with W ≤ w exists if and only if')
eq('ab + a + 1 ≤ w.')
para('For every feasible cap the least possible size is')
eq('S = AB + a.')
para('Equivalently, let r be the largest integer with r(r + B − A) ≤ B. Then the least width is A + 1 − r. Indeed for w ≤ A the condition reads (a + 1)(b + 1) ≤ B. A cap of A always suffices. The two equalities are achieved by one program at the minimum width.')
h('Corollary 2    Majority on 2m bits, m ≥ 1')
para('Here A = B = m + 1, so r is the integer square root of m + 1. At minimum width the optimal size is (m + 1)² + r − 1. A fixed tie rule requires width m + 1 and size (m + 1)(m + 2) − 1. Thus freeing the tie saves r − 1 states at the peak. The savings are additive, and the optimal width remains linear in m.')
end()
page(2,'The lower bound')
title('2    Adjacent weights and their runs')
para('After t bits, clip each prefix weight to the integer interval [L, H], where L = (t − B)<sub>+</sub> and H = min(t, A). Write D<sub>t</sub> = H − L + 1. Every vertex of this interval occurs. The parameters A and B stay fixed throughout a run.')
h('Lemma 3    A state can span at most one clipped edge')
para('Suppose one state is reached at weights x and y with clipped values differing by at least two, in increasing order. Then x ≤ A − 2, y ≥ t − B + 2, and y ≥ x + 2. A common suffix with max(0, A − y) ones exists because n = A + B − 2. The two final weights would be at most A − 2 and at least A, forcing opposite answers at the same state.')
para('Mark edge k if some state spans k and k + 1 after clipping. Let E<sub>t</sub> be the set of marked edges, N<sub>t</sub> its cardinality and C<sub>t</sub> the number of its maximal consecutive runs. Let U<sub>t</sub> denote the actual number of reachable states.')
eq('U(t) ≥ D(t) − C(t).')
para('Indeed each marked edge requires its own state. A vertex on no marked edge also requires its own state. The marked runs cover N<sub>t</sub> + C<sub>t</sub> vertices. This accounts for at least N<sub>t</sub> + D<sub>t</sub> − (N<sub>t</sub> + C<sub>t</sub>) states. Distinct paths reaching one vertex may use different states.')
def row(y,lo,hi,marks,label):
    text(62,y-3,label,'SB',9.4,quiet)
    for k in range(lo,hi):
        line(147+k*37,y,37,copper if k in marks else rule,3.2 if k in marks else 1)
    for k in range(lo,hi+1):
        x=147+k*37
        c.setFillColor(HexColor(teal))
        c.circle(x,y,3.6,fill=1,stroke=0)
        text(x,y-15,str(k),'S',8,quiet,'mid')
    runs=sum(k-1 not in marks for k in marks)
    text(549,y-3,str(hi-lo+1-runs)+' states','SB',9,teal,'right')
row(Y-13,0,7,{0,1,2,3,4},'t = 7')
row(Y-48,0,8,{0,1,2,3,4,5,7},'t = 8')
row(Y-83,1,8,set(range(1,8)),'t = 9')
Y-=110
cap('Figure 1. The optimal construction for A = B = 8 and w = 7. Colored segments mark merged pairs. At t = 8 the new run at edge 7 saves a second state. The two runs meet one step later.')
h('Lemma 4    Two inequalities for the same quantity')
para('Define M<sub>t</sub> = N<sub>t</sub> + (t − A)<sub>+</sub> + (t − B)<sub>+</sub>. Since N<sub>t</sub> ≤ H − L, we have 0 ≤ M<sub>t</sub> ≤ t. Whenever k is marked, the next layer must mark both k and k + 1 if they remain in its edge interval. This follows by appending the same zero or the same one to the two paths. Consequently')
eq('M(t + 1) ≥ M(t) + C(t),       and for t < A,    M(t + 1) ≥ M(t) + C(t + 1).',11.2)
end()
page(3,'Counting the cost')
title('3    Summing the two inequalities')
para('<b>Proof of Lemma 4.</b> Before clipping, the union of E<sub>t</sub> with its shift by one contains N<sub>t</sub> + C<sub>t</sub> distinct edges. Clipping can remove one edge at each end. A left loss is possible only when t ≥ B and a right loss only when t ≥ A. The added terms in M pay for these losses. This proves the first inequality.')
para('For t &lt; A ≤ B there is no clipping. Each edge k of the old set is now a nonfinal edge of some run, because k + 1 must also be present. Thus N<sub>t</sub> ≤ N<sub>t+1</sub> − C<sub>t+1</sub>. This proves the second inequality, including cases where the program makes many new merges at once.')
h('Necessity of the width condition')
para('Suppose w ≤ A. Width one cannot separate the constant words, so w ≥ 2. Put T = w + a + b ≤ n. From t = w through T, the required number of runs satisfies')
eq('C(w + s) ≥ min(s, a) + 1 − max(0, s − b),       0 ≤ s ≤ a + b.')
para('Call the right side R(s). It counts pairs in the integer rectangle [0, a] × [0, b] with sum s. Hence its sum is (a + 1)(b + 1), with R(a) = a + 1 and R(a + b) = 1. Sum the second inequality up to layer A, then the first from A to T. The layer A is counted twice when A &lt; T. The resulting lower bound, also valid for A = T, is')
eq('T ≥ M(T) ≥ (a + 1)(b + 1) − 1 + (a + 1).')
para('Substituting T yields w ≥ ab + a + 1. For w &gt; A the condition is automatic.')
h('Necessity of the size condition')
para('The same sum through n gives M(n) at least the sum of C(t) over all layers, plus C(A) minus C(n). There are only three clipped vertices at n, so C(n) ≤ 1. If w ≤ A, then C(A) ≥ a + 1 and the sum of the run counts is at most n − a.')
para('For w &gt; A, we need the bound n. If M stays zero there are no runs. Otherwise the first positive increment of M costs at least one before any old run exists. Summing the first inequality alone therefore gives a bound of n − 1 through layer n − 1. Adding C(n) gives n.')
para('Finally D(t) counts the pairs of nonnegative integers with sum t in [0, A] × [0, B]. Over t = 0 through n, all but three pairs occur. Thus the sum is (A + 1)(B + 1) − 3 = AB + n. Subtracting the run bound proves S ≥ AB + a.')
h('Corollary 5    Capacity at a fixed width')
para('Let w ≥ 2 and let d be the largest integer satisfying d(d + 1) &lt; w. Theorem 1 for a = b implies that the longest even input for majority with a free tie is 2(w − 1 + d). In particular width 1,024 permits 2,108 bits, compared with 2,046 for either fixed tie rule. This counts state labels and assumes free access to the input position.')
end()
page(4,'Constructing the program')
title('4    Compiling a schedule of merges')
para('We now construct a program that attains both bounds. A diagram specifies edge sets within the clipped intervals, subject only to the propagation rule of Lemma 4. We first explain why such a diagram is sufficient. We then give the edge sets explicitly.')
h('Lemma 6    From edges to gates')
para('In each layer keep a label x for each clipped vertex except the rightmost vertex of each marked run. A kept label x represents the vertex x and, if edge x is marked, also x + 1. Overlap is allowed. This gives exactly D(t) − C(t) labels. The start layer consists of label zero.')
para('At label x, on reading bit z, clip x + z to the next interval, obtaining y. Route to y if it is kept, or to y − 1 otherwise. Clipping a weight before adding z and clipping again has the same effect as adding z and clipping only at the end. This follows from the endpoint formulas. A weight below the left boundary cannot overtake that boundary in one step, and a weight above the right boundary stays above it.')
para('If x represents a second vertex, its successor clips to y or y + 1. In the latter case edge y must be marked by propagation, so y is kept and covers both successors. In the former case the routing rule covers their common value. Induction proves that every actual path is represented. At layer n the two forced answers clip to A − 2 and A, so a label never needs two different answers.')
h('The schedule')
para('Replace a cap greater than A by A. Henceforth w ≤ A, a = A − w and b = B − w. Write h = ab + a + 1 ≤ w. At each time t take the union of the following integer edge intervals, intersecting with [L, H − 1].')
eq('For t ≥ h,       [0, t − h].')
eq('For 1 ≤ k ≤ a and t ≥ w + k,       [w − h + k(b + 2), t − h + k(b + 1)].',11.4)
para('Every interval begins as a single edge and extends by one on the right in each following step. Thus the clipped union satisfies the propagation rule. Starting the first interval at h allows the construction to use the spare capacity before the peak. The other intervals are displaced by w − h to preserve their separation.')
h('Counting the runs')
para('For t = w + s with 0 ≤ s ≤ a + b, consider the indices max(0, s − b) through min(s, a), using index zero for the first interval. Each gives a distinct run end after clipping. To see this, the uncut right endpoint of interval k is t − h + k(b + 1). It is at least L. Its left endpoint is at most H − 1 because k(b + 1) ≤ a(b + 1) = h − 1 and k ≤ s.')
end()
page(5,'Attainment and comparison')
title('5    Tightness and the cost of symmetry')
para('For any selected k, the next interval, if present, begins at least two edges beyond its uncut right endpoint, since s ≤ b + k. Earlier intervals have smaller right endpoints. Clipping at H − 1 therefore leaves a run end for each selected index. This gives at least R(s) runs, precisely the number needed to keep the width at most w. Outside this time range D(t) already fits the cap.')
para('The schedule also has at least one run at every t from h through n. Before w the first interval supplies it. After w + a + b, interval a reaches H − 1, including when a = 0. Summing these guaranteed runs and the extra R(s) − 1 over the central range yields')
eq('n − h + 1 + (a + 1)(b + 1) − (a + b + 1) = n − a.')
para('Lemma 6 therefore gives at most AB + a reachable states in total. The lower bounds force equality, completing Theorem 1.')
h('Fixed tie rules')
para('An ordinary threshold on p + q − 1 bits returns one exactly when the number of ones is at least p, with p, q positive. At time t clip to [max(0, t − q), min(t, p)]. Distinct clipped weights are separated by a common suffix, so each requires its own state. Keeping the clipped count attains this bound at every layer. The peak is min(p, q) + 1. Summing by the same rectangle argument, this time excluding just the top corner, gives (p + 1)(q + 1) − 1.')
para('A symmetric completion of our partial function must answer uniformly on the tie. Taking (p, q) equal to (A − 1, B) or (A, B − 1) shows that the minimum peak is A and the smaller size is A(B + 1) − 1. Compared with this best symmetric completion, our program at a feasible w ≤ A saves A − w states at the peak and w − 1 in total.')
h('Example    Fourteen inputs with ties at seven')
tab(['Rule','Width','Total size','Tie inputs sent to 0 / 1'],[
    ['Fixed zero','8','71','3,432 / 0'],
    ['Free, cap 8','8','64','1,716 / 1,716'],
    ['Free, cap 7','7','65','3,094 / 338'],
    ['Free, cap 6','Infeasible','—','—']], [142,90,98,158])
cap('The tie counts are measured for the supplied transition tables. Other optimal programs may break ties differently. The objective imposes no balance condition.')
para('For a larger example, at 2,048 inputs we have A = B = 1,025 and r = 32. Freeing the tie reduces peak width from 1,025 to 994. The binary encoding drops from eleven bits to ten. The number of states alone does not determine gate area, energy or delay.',sz=10.3,ld=14.8)
end()
page(6,'Delayed queries')
title('6    An area formula for many queries')
para('We now allow any length n and any family Q of pairs of nonnegative integers (i, j) with i + j &lt; n. The program receives the query only after reading the last bit. For the selected pair it must output zero on at most i ones and one on at most j zeros. The transition maps are shared by all queries. Each query may have its own Boolean decoder.')
para('Take the union of the integer rectangles [0, i] × [0, j] over Q. Write H(k) for its column heights, so H(k) is the largest j + 1 among pairs with i ≥ k, or zero if there are none. The sequence is nonincreasing, and k + H(k) ≤ n for k from 0 through n. Write |H| for the sum of these heights.')
h('Theorem 7    Total size and the profile of every minimizer')
para('The minimum total size over all widths is n + 1 + |H|. For a nonincreasing list F ending in zero, let d(F) count its strict drops. Start with F at time n equal to H and compute the preceding lists by the rule')
eq('F(t − 1, k) = max(F(t, k) − 1, F(t, k + 1)),       0 ≤ k < t.',11.9)
para('Every program of minimum size has exactly 1 + d(F(t)) reachable states at each time t. Thus the largest entry of this prescribed profile is the least width compatible with minimum size. The recurrence also gives a direct gate construction.')
h('Proof    The lower bound')
para('For a particular program, define Z(t, k) as the smallest number of zeros on a path ending at a state also reached by a path with at most k ones. The paths need not coincide. Z(t) is nonincreasing and Z(t, t) = 0. Correctness is equivalent to Z(n, k) ≥ H(k) for every k. Indeed a state reached in both forced tails would make decoding impossible. If none exists, assign one precisely to states reached in the one-output tail.')
para('A state has a single minimum zero count. Each distinct value of Z(t) needs its own witnessing state, so U(t) ≥ 1 + d(Z(t)). Appending a zero or a one to both witnesses gives')
eq('Z(t + 1, k) ≤ Z(t, k) + 1,          Z(t + 1, k + 1) ≤ Z(t, k).')
para('Consequently the height in column k can increase only at a strict drop of the new list, and by at most one. The new final column is zero. The area increase is at most d(Z(t + 1)), hence at most U(t + 1) − 1. Summing from area zero proves S ≥ n + 1 + |Z(n)| ≥ n + 1 + |H|.')
h('Example    Two decoders')
para('At n = 8 take Q = {(4, 1), (1, 4)}. The two rectangles have areas ten each, sharing four cells. Their union has heights 5, 5, 2, 2, 2, then zeros. Thus the minimum size is 9 + 16 = 25. The layer sizes are 1, 1, 1, 2, 3, 4, 5, 5, 3. Run <b>python3 family.py 8 4,1 1,4</b> to obtain both decoders and the common gates.',sz=10.3,ld=14.8)
end()
page(7,'Uniqueness and construction')
title('7    When equality forces every layer')
h('Rigidity')
para('Equality in the lower bound requires Z(n) = H pointwise and U(t) = 1 + d(Z(t)) at every layer. At each step the preceding list must dominate the backward rule in Theorem 7, by the two inequalities for Z. Applying that rule to a list reduces its area by exactly the number of strict drops, since it subtracts one from the left entry of every strict drop and leaves every other entry unchanged. The discarded last entry is zero.')
para('Equality in the area increase now forces the preceding list to equal that backward rule pointwise. Induction gives Z(t) = F(t) for every layer. The state counts are therefore forced. This conclusion concerns layer sizes. State names and gate maps need not be unique.')
h('Attainment')
para('The backward rule preserves monotonicity, nonnegativity and the bound k + F(t, k) ≤ t. In particular F(0) is the single zero. At time t assign a state to the first index of each constant run in F(t). Label i promises at least i ones and at least F(t, i) zeros on all its paths. Label zero at the start satisfies these promises.')
para('On the next bit z, look up the constant run of F(t + 1) containing i + z and route to its first index. That index is at most i + z. The height of the run is at most F(t, i) + 1 when z = 0, and at most F(t, i) when z = 1. Thus both promises hold by induction. For query (i, j), return one on final labels larger than i. Every other label has height at least j + 1, so the decoder is correct.')
para('The number of labels is 1 + d(F(t)). Their sum is n + 1 + |H| by the area identity. The lower bound leaves no unused labels. This proves Theorem 7.')
h('Corollary 8    A single query of arbitrary gap')
para('For i ≤ j and n ≥ i + j + 1 the least size is n + 1 + (i + 1)(j + 1). The smallest width attaining it is exactly i + 2. For the upper bound ignore the first n − i − j − 1 bits and use the ordinary threshold i + 1 on the remaining bits. Neither forced tail can be changed to the opposite answer by this deletion.')
para('For necessity, start with H equal to j + 1 on indices 0 through i, zero thereafter. After r backward steps, 0 ≤ r ≤ i, its value at k ≤ i is j + 1 − max(0, k − i + r), by induction. All later entries vanish. At r = i there are i + 1 strict drops, counting the final jump to zero. Theorem 7 forces at least i + 2 states there.')
h('Computational consequence')
para('The backward lists have at most (n + 1)(n + 2)/2 entries in total. Scanning them once suffices to find both the profile and the minimum size. For a width cap below the largest profile entry, this method rules out attaining that size. Sections 10–11 decide whether a larger program fits the cap.',sz=10.3,ld=14.8)
end()
page(8,'A width constraint')
title('8    A lower bound at every width')
para('The area bound becomes more informative under a width cap if we account separately for cells away from the axes. Keep the notation Z(t, k) from Section 6. Define the interior area I(t) as the sum of max(0, Z(t, k) − 1) over 1 ≤ k ≤ t. For one query (i, j) correctness gives I(n) ≥ ij.')
h('Lemma 9    Charging interior growth')
para('Let r be the number of times t in [0, n − 1] with Z(t, 0) ≥ 2. For any width cap w ≥ 2 and any solved query with j ≥ 1,')
eq('ij ≤ r(w − 2),          r + 2 ≤ n,          S ≥ n + 3 + ij + r.')
para('To prove this, suppose the contribution at k ≥ 1 increases in step t to t + 1. Then Z(t, k) ≥ 1 and Z(t + 1, k) = Z(t, k) + 1. The one-bit extension inequality gives Z(t, k − 1) ≥ Z(t + 1, k). Thus k marks a distinct strict drop of Z(t) ending at a positive height. There must also be a final drop to zero. These increases are possible only at the r counted times, and their number at any one time is at most U(t) − 2.')
para('Summing gives I(n) ≤ r(w − 2). The first two layers at times 0 and 1 cannot be counted, so r ≤ n − 2. For size, reserve one state at each time. At the r counted times the number beyond this reservation is at least one plus the number of increasing interior columns. There are at least ij such increases in total.')
para('Two more states beyond the reservation are necessary. At time n we have Z(n, 0) ≥ j + 1 ≥ 2, so the last layer needs at least two states. The first time Z(t, 0) reaches two, the preceding height must have been one because the increase per step is at most one. That preceding layer has at least two states and was not counted among the r times. This proves all three bounds.')
h('Theorem 10    Width three')
para('For positive i and j, width three suffices exactly when n ≥ ij + 2. Among width-three programs of any such length the least size is')
eq('S = n + 3 + 2ij.')
para('Necessity follows from Lemma 9 with w = 3. The construction on the next page attains both bounds. In particular the excess over the unrestricted minimum is (i − 1)(j − 1), independent of n throughout the feasible range.')
h('Scope of the bound')
para('For w ≥ 4, the charging inequality is only a necessary condition. For example, i = j = 6, n = 14 and w = 6 permit r = 9 in Lemma 9. Yet Theorem 1 rules out a program, since a = b = 2 and ab + a + 1 = 7. Propagation of the runs adds a constraint that a count of available states alone misses.',sz=10.3,ld=14.8)
end()
page(9,'The narrow construction')
title('9    A three-state construction')
para('States 0, 1 and 2 carry lower bounds on the pair (ones, zeros). A row v is ready when those bounds are (0, v + 1), (i, v) and (i + 1, 0), respectively. Each gate below is specified by two strings. Character q, indexed from zero, gives the destination from state q.')
tab(['Gate','Input 0','Input 1','Role'],[
    ['First','000','222','Separate the first two weights'],
    ['Second','011','122','Initialize the interior state'],
    ['Extend','001','012','Extend the first row'],
    ['Turn','012','122','Begin the next row'],
    ['Advance','002','012','Advance inside a row'],
    ['Close','001','011','Merge the two high states']], [99,72,72,245],19)
para('The first two gates give bounds (0, 2), (1, 1), (2, 0). Each Extend gate keeps the first bound and increases the first coordinate of each remaining bound by one. After i − 1 extensions row 1 is ready. From row v the Turn gate gives (0, v + 2), (1, v + 1), (i + 1, 0). Each Advance raises the middle first coordinate by one until row v + 1 is ready. These claims follow by adding the bit counts on every incoming edge and taking coordinatewise minima.')
para('Row j is ready after ij + 1 bits. Close routes the low state to 0, the high state to 1 and the middle state according to the last bit. Decode state 1 as one. Thus state 0 has at least j + 1 zeros and state 1 at least i + 1 ones. The layer counts are bounded by 1, 2, then ij layers of 3 and a final 2. Extra leading bits can be ignored with one state each. This gives the stated size.')
h('An unbounded gap between the two width objectives')
para('Set i = j = m ≥ 1 and n = m² + 2. Three states suffice. By Corollary 8, every minimum-size program needs at least m + 2 states in some layer, and this is achievable. The minimum possible peak thus stays bounded while the peak forced by minimum total size grows without bound.')
tab(['m','Input bits','Size at width 3','Minimum size','Peak at min size'],[
    ['2','6','17','16','4'],
    ['5','27','80','64','7'],
    ['10','102','305','224','12'],
    ['100','10,002','30,005','20,204','102']], [50,88,117,107,126],18)
cap('The width-three construction is included in Narrow.lean. Separation.lean proves the required peak of every size minimizer for one query and the family with n = m² + 2.')
end()
page(10,'An arbitrary width cap')
title('10    Exact optimization by merging runs')
para('Theorem 7 specifies a unique optimal profile when there is room to attain the minimum size. We now solve the constrained optimization problem for any legal query family and positive width cap w. A layer of length t has a requirement H, a nonincreasing list indexed from zero through t with 0 ≤ H(k) ≤ t − k. Interpret H as the lower bound Z(t) ≥ H, with the comparison made separately at every index.')
h('Theorem 11    A finite recurrence')
para('For t = 0 the cost is one. Otherwise group consecutive constant runs of H into at most w nonempty blocks. Within each block, replace all heights by the first height in that block. Call the result F. Discard the grouping if any F(k) exceeds t − k. Write P(F) for the preceding list from Theorem 7. The minimum total size satisfies')
eq('C(t, H) = min  { 1 + d(F) + C(t − 1, P(F)) } .')
para('The minimum ranges over the retained groupings. An empty minimum is infinite. Applying the recurrence to the union heights at length n gives the minimum possible size under the cap, including for families with different gap lengths.')
h('Why grouping whole runs suffices')
para('Consider any program and its final list G = Z(t) ≥ H. It is nonincreasing and G(k) ≤ t − k, using a path of weight exactly k. We will find an allowed F between H and G with at most as many runs as G. This step matters because simply cutting G down to H can increase the number of runs.')
para('For index k let r be the last index in its H-run and let l be the first index in the G-run containing r. Set F(k) = H(l). This value is at least H(r) = H(k), and at most G(l) = G(r) ≤ G(k). Both index maps are nondecreasing. Thus F is nonincreasing, constant on every H-run, and has no more distinct values than G.')
para('At the start k of an F-run we have l ≥ k. Otherwise k is positive and the G-run starting at l also contains the last index of the preceding H-run, which is k − 1. This makes F(k − 1) = F(k), a contradiction. Consequently k ≤ l ≤ r and F(k) = H(k). These are exactly the groupings in the recurrence.')
para('The preceding layer satisfies Z(t − 1) ≥ P(G) ≥ P(F), and the current layer uses at least 1 + d(G) ≥ 1 + d(F) states. Induction shows that C(t, H) never exceeds the cost of a feasible program.')
h('Why the list stays within the triangle')
para('The final column of any valid list is zero. Filling a merged group with its first height may violate the bound at the last index of the group, even if it holds at the first. Checking every right endpoint suffices. The predecessor then satisfies the smaller triangle bound automatically, by the two terms in its definition.',sz=10.2,ld=14.8)
end()
page(11,'Construction and algorithm')
title('11    Constructing an optimal program')
para('<b>Attainment in Theorem 11.</b> Follow a sequence of groupings to time zero, then construct the gates in forward order. The labels at any layer are the first indices of the runs of the chosen list, with the promises from Section 7. If F is the chosen list for the next layer and G the one at the current layer, we have G ≥ P(F). For each current label k and bit z, use the run of F containing k + z.')
para('The next label is at most k + z. For a zero bit, its promised zero count F(k) is at most G(k) + 1. For a one bit, F(k + 1) is at most G(k). Thus the construction preserves both promises. Unused state labels can be assigned arbitrary transitions. There are at most 1 + d(F) reachable states in this new layer, and the final labels decode all queries as before. Together with the lower bound this proves equality.')
h('Computing the price of the width restriction')
para('The identity |P(F)| = |F| − d(F) lets us measure just the extra cost of the cap. A backward edge from H to P(F) has nonnegative weight |F| − |H|. Over an entire path, these weights sum to the total cost minus n + 1 + |H| for the original H. The shortest path therefore provides both a certificate of feasibility and a recipe for an optimal program. The implementation uses Dijkstra’s algorithm. A direct layer-by-layer dynamic program works as well.')
para('For fixed w this is polynomial in n. A list with r ≤ w runs at time t is determined by r − 1 breakpoints and r − 1 positive heights, since its last value is zero. There are at most (t + 1) raised to 2r − 2 such choices. After the initial layer, every search vertex is a predecessor of one of these lists. Each predecessor has at most 2w runs because the backward rule can change only the last entry of each run. Enumerating groupings and processing lists thus takes n to the power O(w) time for n ≥ 2, in addition to reading the queries. This is expensive when w grows.')
h('Two small examples')
tab(['Queries','n','Cap 3','Cap 4','Cap 5','Cap 6','Cap 7'],[
   ['(1, 4), (4, 1)','8','—','27','25','25','25'],
   ['(2, 6), (4, 3), (7, 1)','10','—','—','—','47','46']],
   [147,41,60,60,60,60,60])
cap('Entries are optimal total sizes. A dash denotes infeasibility. For the first row at width four, run python3 pareto.py 8 4 1,4 4,1. The output contains gates and both decoders.')
para('GridCost.pareto in Pareto.lean proves the recurrence as an equivalence for every total budget. The implementation uses the equivalent nonnegative edge costs. No claim is made that the Python priority queue or the running-time analysis has been verified in Lean.',sz=10.2,ld=14.5)
end()
page(12,'Context and reproducibility')
title('12    Scope and verification')
h('Related problems')
para('Brody and Verbin [1] study distinguishing distributions with small branching programs. Here both forced tails must be correct on every string, even one with extremely small probability. Wang [2] studies worst-case approximate counting and uses intervals of attainable counts. Our output is a single threshold bit, and we optimize over the completions of a partial function. An additive-error estimate of the whole count is a different requirement.')
para('Scholl et al. [3] exploit symmetry to optimize reduced decision diagrams. Kristensen and Miltersen [4] prove hardness for general partial truth tables. Here every bit has its own layer. Equal residual functions at different times contribute separately. The formulas do not apply to reduced diagrams with skipped levels.')
h('Proof and executable checks')
para('Run <b>sh verify.sh</b> with Lean 4.19.0, Std and Python 3.10 or later. The checker builds 29 modules in a fresh object directory and inspects 44 dependency reports. Tradeoff.lean gives the one-gap formulas. Family.lean and Separation.lean give the size result and the separation.')
para('The Python code constructs gates and propagates minimum and maximum path weights to check decoders and costs. The command <b>python3 machine.py 6 6</b> prints the fourteen-bit example. Add <b>--cap 8</b> to obtain the smaller total size.')
para('An independent check enumerates small programs using intervals of reachable weights. Delete contained intervals by redirecting their incoming transitions to a containing interval. Its continuation is valid on the entire interval because the required tails are ordered. The survivors are ordered by both endpoints. Each next state can cover a consecutive block, since any intermediate interval fits in the same hull. Any cover by blocks can be made disjoint by cutting at the end of a block covering the first remaining interval. Thus it suffices to try consecutive partitions and keep the least cumulative cost per frontier.')
para('The one-gap checks cover 238 optimization cases, 1,656 generated programs and 112,968 input trials. A separate check covers all 625 feasible query regions for lengths zero through six, retaining all minimum-size profiles. We additionally vary each small region’s width cap and check single queries separately. See pareto_checks.json for counts.',sz=10,ld=14)
h('References')
ref('[1] J. Brody and E. Verbin. <i>The Coin Problem, and Pseudorandomness for Branching Programs.</i> FOCS, 2010.', 'https://www.cs.swarthmore.edu/~brody/papers/CoinProblemFullVersion.pdf')
ref('[2] Y. Wang. <i>Tight Streaming Lower Bounds for Deterministic Approximate Counting.</i> SODA, 2025. arXiv:2406.12149.', 'https://arxiv.org/abs/2406.12149')
ref('[3] C. Scholl, S. Melchior, G. Hotz and P. Molitor. <i>Minimizing ROBDD Sizes of Incompletely Specified Boolean Functions by Exploiting Strong Symmetries.</i> Report 96-40, 1996.', 'https://www2.mathematik.uni-halle.de/reports/sources/1996/96-40report.pdf')
ref('[4] J. T. Kristensen and P. B. Miltersen. <i>Finding small OBDDs for incompletely specified truth tables is hard.</i> ECCC TR06-004, 2006.', 'https://eccc.weizmann.ac.il/report/2006/004/')
end()
c.save()
