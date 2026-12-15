import WordMiddle
namespace TripleSearch

namespace SwitchPoly

abbrev Poly := List Nat

def octic : List Int :=
  [58183580604514172068766883207426767851845531305542448358195704401,
   -169315284162692949629998853514306804522002876579340214805166934360,
   187976339846088257944033554693326692762679980903435716237025360252,
   -101742847794441633766251746904275799957740883857887556617104728872,
   27526896722107480322311208035842728511917753959411813835831635654,
   -3210207335175752539568911723896901913758116830124110448067346152,
   75923097695548986722596755890006033648313630669567323777820604,
   -537388934779278007350312941088623728427812196341676471901208,
   447594044134330300295316035888916677319285066362215429681]

def modP (p : Nat) : Poly := octic.map (fun a => (a % (p:Int)).toNat)
def A : Poly := [2,4,1,3,1]
def B : Poly := [4,15,11,17,1]
def C : Poly := [24,17,1]
def D : Poly := [1,26,19,26,21,27,1]

def times (p c : Nat) (xs : Poly) : Poly := xs.map (fun x => x*c%p)
def plus (p : Nat) (xs ys : Poly) : Poly :=
  (List.range (max xs.length ys.length)).map
    (fun i => (xs[i]?.getD 0 + ys[i]?.getD 0)%p)

def product (p : Nat) (xs ys : Poly) : Poly :=
  xs.foldr (fun a acc => plus p (times p a ys) (0::acc)) []

theorem split19 : modP 19 = times 19 5 (product 19 A B) := by decide
theorem split29 : modP 29 = times 29 16 (product 29 C D) := by decide

/-- Multiply a reduced polynomial by X modulo a monic polynomial f.
Vectors include their trailing zeros. -/
def shift (p : Nat) (f r : Poly) : Poly :=
  let m := f.length-1
  let t := p - r.getLast?.getD 0
  List.zipWith (fun a b => (a+t*b)%p) (0::r) (f.take m)

def ind (f : Poly) : Poly := 0::1::List.replicate (f.length-3) 0

def frob (p : Nat) (f r : Poly) : Poly :=
  r.foldr (fun a acc =>
    let w := (List.range p).foldl (fun v _ => shift p f v) acc
    ((w.head?.getD 0+a)%p)::w.tail) (List.replicate (f.length-1) 0)

def gap (p : Nat) (f : Poly) (n : Nat) : Poly :=
  let v := (List.range n).foldl (fun w _ => frob p f w) (ind f)
  plus p v (times p (p-1) (ind f))

#print axioms split19
#print axioms split29
/-- Check u*(X^(p^n)-X mod f) + v*f = 1 over the prime field. -/
def unitGap (p : Nat) (f : Poly) (n : Nat) (u v : Poly) : Bool :=
  let w := plus p (product p u (gap p f n)) (product p v f)
  w.head? == some 1 && w.tail.all (· == 0)

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem unitA2 : unitGap 19 A 2 [4, 12, 4, 18] [18, 2, 6] = true := by decide +kernel
theorem unitB2 : unitGap 19 B 2 [10, 14, 9, 12] [0, 14, 6] = true := by decide +kernel
theorem unitC1 : unitGap 29 C 1 [22, 6] [12] = true := by decide +kernel
theorem unitD2 : unitGap 29 D 2 [18, 4, 18, 4, 4, 8] [15, 7, 14, 11, 1] = true := by decide +kernel
theorem unitD3 : unitGap 29 D 3 [12, 8, 19, 3, 14, 13] [15, 15, 4, 7, 3] = true := by decide +kernel

/-- The only proper nonempty factor degrees allowed by the two
squarefree reductions have empty intersection. -/
theorem incompatible (n a c d : Nat) (h : 0<n) (k : n<8)
    (hc : c≤1)
    (x : n=4*a) (y : n=2*c+6*d) : False := by omega

#print axioms unitA2
#print axioms unitB2
#print axioms unitC1
#print axioms unitD2
#print axioms unitD3
#print axioms incompatible

end SwitchPoly
end TripleSearch
