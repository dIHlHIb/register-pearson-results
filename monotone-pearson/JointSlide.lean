import JointBound
namespace TripleSearch.Joint
open BlockError Coherent CorrelationKernel MarginRaw PatternBound Trace

def storeAt (u : Nat) (x : Seq) : Seq := fun i => if i<u then 0 else x (i-u)
def finalZero (m : Nat) (x : Seq) := ∀ i, m≤i → x i=0

theorem atRight (i u m : Nat) (x y : Seq) (ord : u≤i) :
    product (storeAt u x) y m i = Trains.inner m (i-u) y x := by
  apply congrSum;intro j _
  rw [storeAt,if_neg (by omega),show i+j-u=j+(i-u) by omega]

theorem atLeft (i u m : Nat) (x y : Seq) (ord : i<u) (zero : finalZero m y) :
    product (storeAt u x) y m i = Trains.inner m (u-i) x y := by
  let d := u-i
  let f : Seq := fun j => y j * storeAt u x (i+j)
  have first : total d f=0 := by
    have a : total d f=total d (fun _ => 0) := by
      apply congrSum;intro j hj
      unfold d at hj
      simp [f,storeAt,show i+j<u by omega]
    rw [a,Carrier.flat,Int.mul_zero]
  have last : total d (fun j => f (m+j))=0 := by
    have a : total d (fun j => f (m+j))=total d (fun _ => 0) := by
      apply congrSum;intro j _
      simp [f,zero (m+j) (by omega)]
    rw [a,Carrier.flat,Int.mul_zero]
  have whole : total (m+d) f=total m f := by rw [splitSum,last,Int.add_zero]
  change total m f=_
  rw [←whole,Nat.add_comm m d,splitSum,first,Int.zero_add]
  apply congrSum;intro j _
  unfold f d
  rw [storeAt,if_neg (by omega),show i+(u-i+j)-u=j by omega,
    Nat.add_comm (u-i) j,Int.mul_comm]

theorem trainEnd (s y : Seq) (n p : Nat) (pos : 0<p) (good : Trains.signs s n) :
    finalZero (n*p) (Trains.expand p s y) := by
  intro i hi
  have lt : n≤i/p := (Nat.le_div_iff_mul_le pos).2 hi
  rw [Trains.expand,good.2 _ lt,Int.zero_mul]

structure Hit where
  t : Nat
  word : Seq

def ideal (p i : Nat) (y : Seq) (h : Hit) :=
  if h.t≤i then Trains.slide p (i-h.t) y h.word
  else Trains.slide p (h.t-i) h.word y

def output (n p i : Nat) (s y : Seq) (h : Hit) :=
  product (storeAt h.t (Trains.expand p s h.word)) (Trains.expand p s y) (n*p) i

theorem one (a b y : Seq) (n p i : Nat) (pos : 0<p)
    (ha : Trains.signs a n) (hb : Trains.signs b n)
    (pair : ∀ i, 0<i → Trains.corr a n i+Trains.corr b n i=0)
    (h : Hit) :
    output n p i a y h + output n p i b y h=2*n*ideal p i y h := by
  unfold output ideal;split
  · next g =>
      rw [atRight _ _ _ _ _ g,atRight _ _ _ _ _ g]
      exact Trains.paired _ _ _ pos _ _ _ _ ha hb pair
  · next g =>
      rw [atLeft _ _ _ _ _ (by omega) (trainEnd a y n p pos ha),
          atLeft _ _ _ _ _ (by omega) (trainEnd b y n p pos hb)]
      exact Trains.paired _ _ _ pos _ _ _ _ ha hb pair

#print axioms atRight
#print axioms atLeft
#print axioms trainEnd
#print axioms one
end TripleSearch.Joint
