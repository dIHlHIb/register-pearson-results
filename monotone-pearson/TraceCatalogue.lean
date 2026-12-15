import TraceCapacity
namespace TripleSearch.Trace
open BlockError Coherent CorrelationKernel

open Ledger MarginRaw

abbrev Run := Nat × Int

def span : List Run → Nat
  | [] => 0
  | r::rs => r.1+span rs

def signal : List Run → Seq
  | [] => zero
  | r::rs => cat r.1 (fun _ => r.2) (signal rs)

/-- All increments obtained by choosing one bit at each left boundary.
The final right bit is supplied by the caller. -/
def possible (prev finalBit : Int) : List Run → List Int
  | [] => [prev*finalBit]
  | r::rs =>
    let xs := possible r.2 finalBit rs
    xs ++ xs.map (fun v => prev-r.2+v)

def catalogue : List Run → List Int
  | [] => [0]
  | r::rs =>
    possible r.2 0 rs ++ (possible r.2 1 rs).map (fun v => v-r.2)

theorem size (rs : List Run) (a b : Int) : (possible a b rs).length=2^rs.length := by
  induction rs generalizing a with
  | nil => rfl
  | cons r rs ih =>
    simp only [possible,List.length_append,List.length_map,ih,List.length_cons,Nat.pow_succ]
    omega

theorem catalogueSize (rs : List Run) : (catalogue rs).length=2^rs.length := by
  cases rs with
  | nil => rfl
  | cons r rs =>
    simp only [catalogue,List.length_append,List.length_map,size,List.length_cons,Nat.pow_succ]
    omega

theorem headStep (r : Run) (rs : List Run) (x : Seq) (i : Nat) :
    diff (product x (signal (r::rs)) (span (r::rs))) i =
      r.2*(x (i+r.1)-x i)+diff (product (shift x r.1) (signal rs) (span rs)) i := by
  have z (t : Nat) : product x (signal (r::rs)) r.1 t=product x (fun _ => r.2) r.1 t := by
    apply congrSum;intro j hj;simp [signal,cat,hj]
  rw [diff,span,splitProduct,splitProduct,z,z,signal,shiftCat,←constantStep]
  unfold diff; omega

theorem tailStep (rs : List Run) (x : Seq) (bin : binary x) (i : Nat) (a b : Int)
    (last : x (i+span rs)=b) :
    a*x i+diff (product x (signal rs) (span rs)) i ∈ possible a b rs := by
  induction rs generalizing a x with
  | nil =>
    simp only [span,Nat.add_zero] at last
    simp [possible,span,diff,product,total,last]
  | cons r rs ih =>
    have l : shift x r.1 (i+span rs)=b := by
      rw [shift,Nat.add_left_comm];exact last
    have t := ih (shift x r.1) (fun _ => bin _) r.2 l
    rw [shift,Nat.add_comm r.1 i] at t
    rw [headStep,possible,List.mem_append,Int.mul_sub]
    rcases bin i with h|h
    · rw [h,Int.mul_zero,Int.mul_zero,Int.sub_zero,Int.zero_add];exact .inl t
    right
    apply List.mem_map.mpr
    exact ⟨_,t,by rw [h,Int.mul_one,Int.mul_one];omega⟩

theorem covers (rs : List Run) (x : Seq) (bin : binary x) (i : Nat)
    (fixed : total (span rs) (shift x (i+1))=total (span rs) (shift x i)) :
    diff (product x (signal rs) (span rs)) i ∈ catalogue rs := by
  cases rs with
  | nil => simp [catalogue,diff,product,span,total]
  | cons r rs =>
    have l : shift x r.1 (i+span rs)=x i := by
      rw [shift,Nat.add_left_comm]
      exact fixedCount _ _ _ fixed
    have t := tailStep rs (shift x r.1) (fun _ => bin _) i r.2 _ l
    rw [shift,Nat.add_comm r.1 i] at t
    rw [headStep,catalogue,List.mem_append,Int.mul_sub]
    rcases bin i with h|h
    · rw [h,Int.mul_zero,Int.sub_zero]
      rw [h] at t
      exact .inl t
    right
    rw [h] at t
    exact List.mem_map.mpr ⟨_,t,by rw [h,Int.mul_one];omega⟩

#print axioms catalogueSize
#print axioms headStep
#print axioms tailStep
#print axioms covers
end TripleSearch.Trace
