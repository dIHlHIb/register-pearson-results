import UniversalDictionary
namespace TripleSearch.Universal
open BlockError Coherent CorrelationKernel MarginRaw PatternBound Trace

open Ledger
def place (w q : Nat) (y : Seq) := pad q (cat w y zero)

theorem extra (w q r : Nat) (y : Seq) :
    total (q+(w+r)) (place w q y)=total w y ∧
    energy (place w q y) (q+(w+r))=energy y w := by
  have z : sq zero=zero := by funext i;simp [sq,zero]
  have e (k : Nat) : total k zero=0 := by rw [show zero=(fun _ => (0:Int)) from rfl,Carrier.flat,Int.mul_zero]
  unfold place pad energy
  rw [sqCat,sqCat,z,totalCat,totalCat,totalCat,totalCat,e,e]
  simp

theorem offset (w q r d : Nat) (x y : Seq) :
    product x (place w q y) (q+(w+r)) d = product x y w (q+d) := by
  have z (k : Nat) (x : Seq) : product x zero k d=0 := by
    simp [product,zero,Carrier.flat]
  unfold place pad
  have blank : product x (cat q zero (cat w y zero)) q d = product x zero q d := by
    apply congrSum;intro i hi;simp [cat,hi]
  have core : product (shift x q) (cat w y zero) w d=product x y w (q+d) := by
    apply congrSum;intro i hi;simp [cat,hi,shift,Nat.add_assoc]
  rw [splitProduct,blank,z,shiftCat,splitProduct,core,shiftCat,z,Int.add_zero,Int.zero_add]

theorem extend (b y : Seq) (w p k : Nat) (bin : binary b)
    (half : 2*total w b=(w:Int)) (ap : AP y w k) (zeroY : total w y=0) :
    let W := w+(p+p)
    let x := loop W (cat w b (cat p zero (fun _ => 1)))
    binary x ∧ (∀ j, j<w → x j=b j) ∧
    (∀ q, q≤p+p → AP (place w q y) W (k+2) ∧ total W (place w q y)=0 ∧
      energy (place w q y) W=energy y w ∧ ∀ i, product x (place w q y) W i=product x y w (q+i)) ∧
    ∀ i, 4*cov W (shift x i) (shift x i)=(W:Int)*W := by
  intro W x
  have bx : binary x := by
    intro i;unfold x loop cat;split
    · apply bin
    split
    · exact Or.inl rfl
    exact Or.inr rfl
  refine ⟨bx,?_,?_,?_⟩
  · intro j hj
    simp [x,loop,Nat.mod_eq_of_lt (show j<W by unfold W;omega),cat,hj]
  · intro q hq
    let r := p+p-q
    have len : W=q+(w+r) := by unfold W r;omega
    obtain ⟨l,u⟩ := extra w q r y
    rw [len]
    refine ⟨?_,l.trans zeroY,u,fun i => offset w q r i x y⟩
    rw [show k+2=1+(k+1) by omega]
    exact catAP (zeroAP q) (catAP ap (zeroAP r))
  intro i
  apply binaryCov (shift x i) (fun j => bx (i+j))
  unfold x
  rw [cyclic];unfold W;rw [totalCat,totalCat]
  rw [show zero=(fun _ => (0:Int)) from rfl,Carrier.flat,Carrier.flat,Int.mul_zero,Int.mul_one]
  omega

#print axioms extra
#print axioms offset
#print axioms extend
end TripleSearch.Universal
