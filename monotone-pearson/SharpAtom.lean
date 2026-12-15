import SharpSegments
namespace TripleSearch.Lag
open BlockError Coherent CorrelationKernel MarginRaw PatternBound Trace

def gap (x y : Seq) (n h t : Nat) := product x y n (t+h)-product x y n t

theorem unitCase (x y : Seq) (bin : binary x) (n h t : Nat) :
    gap x y n h t*gap x y n h t≤(n:Int)*total n (sq y) := by
  let g : Seq := fun i => y i*x (t+h+i)-y i*x (t+i)
  have e : gap x y n h t=total n g := by rw [gap,product,product,←Carrier.sub]
  rw [e]
  apply Int.le_trans (cauchy _ _)
  apply Int.mul_le_mul_of_nonneg_left _ (by omega)
  apply PatternBound.mono
  intro j _
  have p := RampEnergy.sqn (y j)
  rcases bin (t+h+j) with a|a <;> rcases bin (t+j) with b|b <;>
    simp only [g,sq,a,b,Int.mul_zero,Int.mul_one,Int.zero_sub,Int.sub_zero,Int.neg_mul_neg,
      Int.sub_self] <;> omega

theorem projected (a s : Int) (n h u v : Nat) (hp : 0<h) (big : 3*h≤2*n)
    (lo : u≤h) (hi : v≤h) :
    let F := tail (ap a s) n v-total u (ap a s)
    denom h*(F*F)≤numerator h*total n (sq (ap a s)) := by
  have sn := squareMono (show 0≤(2:Int) by decide) (show (2:Int)≤n by omega)
  exact project n (numerator h) (denom h) ((n:Int)*n-1) _ s _ _ _ _
    (by omega) (by omega) (positive _ (by omega)).1
    (PatternBound.energyPos _ _) (moment n h u v (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega))
    (squares _ _ _) (pairSum _ _ _ _ _ (by omega))

theorem oneSide (a s : Int) (x : Seq) (bin : binary x) (n h t : Nat)
    (hp : 0<h) (big : 3*h≤2*n) (inc : 0≤s) (ge : 0≤gap x (ap a s) n h t) :
    let F := gap x (ap a s) n h t
    denom h*(F*F)≤numerator h*total n (sq (ap a s)) := by
  have o := compare x (ap a s) bin (fun i j ij => monotone _ _ inc ij) h (n-h) t
  rw [Nat.add_sub_of_le (show h≤n by omega)] at o
  obtain ⟨u,v,l,r,e⟩ := o
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left (squareMono ge e)
    (Int.le_of_lt (positive (h:Int) (by omega)).1))
    (projected _ _ n h u v hp big l r)

theorem flipGap (x y : Seq) (n h t : Nat) : gap (Trace.flip x) y n h t= -gap x y n h t := by
  simp only [Trace.flip,gap,product,Int.mul_sub,Int.mul_one,Carrier.sub]
  omega

theorem rising (a s : Int) (x : Seq) (bin : binary x) (n h t : Nat)
    (hp : 0<h) (big : 3*h≤2*n) (inc : 0≤s) :
    let F := gap x (ap a s) n h t
    denom h*(F*F)≤numerator h*total n (sq (ap a s)) := by
  by_cases c : 0≤gap x (ap a s) n h t
  · exact oneSide a s x bin n h t hp big inc c
  have f : binary (Trace.flip x) := by
    intro i;unfold Trace.flip;rcases bin i with b|b <;> omega
  have u := oneSide a s (Trace.flip x) f n h t hp big inc (by rw [flipGap];omega)
  simpa only [flipGap,Int.neg_mul_neg] using u

#print axioms unitCase
#print axioms projected
#print axioms oneSide
#print axioms rising
end TripleSearch.Lag
