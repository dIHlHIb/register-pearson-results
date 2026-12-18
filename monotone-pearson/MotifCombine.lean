import MotifPrice
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


abbrev Data := Motif → Seq
def allPhases (d : List Motif) (g : Data) : Int :=
  (d.map (fun r => r.weight*total r.bits.length (g r))).sum

variable {p q t : Int} {g e : Data} {r : Motif}

theorem pricePhases (pos : 0<t) (g e : Seq) (k p q : Int)
    (h : ∀ i, i<r.bits.length → priced t ⟨g i,k,q*e i+p⟩) :
    let n := r.bits.length
    priced t ⟨total n g,(n:Int)*k,q*total n e+(n:Int)*p⟩ := by
  intro n
  suffices u : ∀ m : Nat, m≤n → priced t ⟨total m g,(m:Int)*k,q*total m e+(m:Int)*p⟩ from
    u n (by omega)
  intro m l
  induction m with
  | zero => simp [priced,total]
  | succ m ih =>
    obtain ⟨a,b,c⟩ := ih (by omega)
    obtain ⟨x,y,z⟩ := h m l
    unfold priced at *
    dsimp only at *
    rw [total,total,Int.natCast_succ,Int.add_mul _ 1 k,Int.add_mul _ 1 p,
      Int.one_mul,Int.one_mul,Int.mul_add q]
    rw [show q*total m e+q*e m+(m*p+p)=q*total m e+m*p+(q*e m+p) by omega]
    exact ⟨Int.add_nonneg a x,Int.add_nonneg b y,Lag.glue t _ _ _ _ _ _ pos a x b y c z⟩

theorem timesPrice (a b c w : Int) (l : 0≤w) (h : priced t ⟨a,b,c⟩) :
    priced t ⟨w*a,w*b,w*c⟩ := by
  obtain ⟨x,y,z⟩ := h
  refine ⟨Int.mul_nonneg l x,Int.mul_nonneg l y,?_⟩
  dsimp only at *
  have u := Int.mul_le_mul_of_nonneg_left z (RampEnergy.sqn w)
  rw [show t*(w*a*(w*a))=w*w*(t*(a*a)) by ac_rfl,
      show w*b*(w*c)=w*w*(b*c) by ac_rfl]
  exact u

def quoteAll (r : Motif) (p q : Int) (g e : Data) : Test :=
  ⟨r.weight*total r.bits.length (g r),r.weight*r.bits.length*r.bill,
    r.weight*(q*total r.bits.length (e r)+(r.bits.length:Int)*(p*(r.ceiling*r.ceiling)))⟩

theorem quoted (d : List Motif) (g e : Data) (p q : Int) :
    tallies (d.map (fun r => quoteAll r p q g e)) =
    ⟨allPhases d g,price d,q*allPhases d e+p*overhead d⟩ := by
  induction d with
  | nil => simp [tallies,price,allPhases,overhead,evaluate]
  | cons a d ih =>
    rw [List.map_cons,tallies,ih]
    simp only [quoteAll,price,allPhases,overhead,evaluate,List.map_cons,List.sum_cons,Int.mul_add]
    congr 1
    simp only [Int.mul_assoc,Int.mul_left_comm a.weight q,Int.mul_left_comm a.weight p,
      Int.mul_left_comm (a.bits.length:Int) p]
    omega


#print axioms quoted
end TripleSearch.Frame
