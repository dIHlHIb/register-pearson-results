import SharpAtom
namespace TripleSearch.Lag
open BlockError Coherent CorrelationKernel MarginRaw PatternBound Trace

theorem affine (a s : Int) (x : Seq) (bin : binary x) (n h t : Nat)
    (hp : 0<h) :
    let F := gap x (ap a s) n h t
    denom h*(F*F)≤numerator h*total n (sq (ap a s)) := by
  by_cases small : 2*n≤3*h
  · have u := short n h (by omega) (by omega)
    have v := Int.mul_le_mul_of_nonneg_right u (energyPos n (ap a s))
    rw [Int.mul_comm _ (denom h),Int.mul_assoc] at v
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left (unitCase x _ bin n h t)
      (Int.le_of_lt (positive (h:Int) (by omega)).1)) v
  by_cases pos : 0≤s
  · exact rising _ _ _ bin n h t hp (by omega) pos
  have u := rising (-a) (-s) x bin n h t hp (by omega) (by omega)
  have g (i : Nat) : ap (-a) (-s) i= -ap a s i := by simp [ap,Int.mul_neg];omega
  have v : gap x (ap (-a) (-s)) n h t= -gap x (ap a s) n h t := by
    have e (i : Nat) : product x (ap (-a) (-s)) n i= -product x (ap a s) n i := by
      simp only [product,g,Int.neg_mul]
      rw [←Int.neg_one_mul,←PatternBound.left]
      simp only [Int.neg_one_mul]
    rw [gap,e,e,gap];omega
  have q : sq (ap (-a) (-s))=sq (ap a s) := by
    funext j; simp only [sq,g,Int.neg_mul_neg]
  simpa only [v,q,Int.neg_mul_neg] using u

theorem piece (a s : Int) (x y : Seq) (bin : binary x) (n h t : Nat)
    (hp : 0<h) (valid : ∀ i, i<n → y i=a+i*s) :
    let F := gap x y n h t
    denom h*(F*F)≤numerator h*total n (sq y) := by
  have z (i : Nat) : product x y n i=product x (ap a s) n i := by
    apply congrSum;intro j hj;rw [valid j hj];rfl
  have g : total n (sq y)=total n (sq (ap a s)) := by
    apply congrSum;intro j hj;rw [sq,valid j hj];rfl
  simpa only [gap,z,g] using affine a s x bin n h t hp

theorem sqmag (x : Int) : mag x*mag x=x*x := by
  unfold mag;split
  · exact Int.neg_mul_neg _ _
  rfl

theorem glue (q k l e f a b : Int) (qp : 0<q) (k0 : 0≤k) (l0 : 0≤l) (e0 : 0≤e)
    (f0 : 0≤f) (p : q*(a*a)≤k*e) (r : q*(b*b)≤l*f) :
    q*((a+b)*(a+b))≤(k+l)*(e+f) := by
  have scaled (x m u : Int) (h : q*(x*x)≤m*u) : mag (q*x)*mag (q*x)≤m*(q*u) := by
    rw [sqmag,show q*x*(q*x)=q*(q*(x*x)) by ac_rfl,Int.mul_left_comm m q]
    exact Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt qp)
  have v := joinCap k l (q*e) (q*f) _ _ (mag (q*(a+b))) k0 l0
    (Int.mul_nonneg (by omega) e0) (Int.mul_nonneg (by omega) f0)
    (scaled _ _ _ p) (scaled _ _ _ r) (nn _)
    (by rw [Int.mul_add];unfold mag;split <;> split <;> split <;> omega)
  rw [sqmag,show q*(a+b)*(q*(a+b))=q*(q*((a+b)*(a+b))) by ac_rfl,
    ←Int.mul_add q,Int.mul_left_comm (k+l)] at v
  exact Int.le_of_mul_le_mul_left v qp

#print axioms affine
#print axioms piece
#print axioms glue
end TripleSearch.Lag
