import MarginRows

/-! The reversed finite template has the same interior second
differences in opposite order. Its convolution samples are the original
window products, even at the first and last legal offsets. -/
namespace MarginRows
open EventMass CorrelationKernel

def rev (W : Nat) (y : Seq) : Seq := fun i => if i<W then y (W-1-i) else 0

variable {W n s : Nat} {y : Seq}

private theorem secondAt (x : Seq) (i : Nat) (hi : 2≤i) :
    d2 x i = (x i-x (i-1))-(x (i-1)-x (i-2)) := by
  rcases i with _|_|i
  · omega
  · omega
  · rfl

theorem reverseSecond (i : Nat) (low : 2≤i) (high : i<W) :
    d2 (rev W y) i=d2 y (W+1-i) := by
  rw [secondAt _ _ low,secondAt y _ (by omega)]
  simp only [rev,if_pos high,if_pos (show i-1<W by omega),if_pos (show i-2<W by omega)]
  rw [show W-1-(i-2)=W+1-i by omega,show W-1-(i-1)=W+1-i-1 by omega,
    show W-1-i=W+1-i-2 by omega]
  omega

theorem reverseShape (shape : Segments y W s) : Segments (rev W y) W s := by
  obtain ⟨cuts,len,cover⟩ := shape
  refine ⟨cuts.map (W-·),by simpa using len,?_⟩
  intro i lo hi nz
  rw [reverseSecond i lo hi] at nz
  rcases cover (W+1-i) (by omega) (by omega) nz with a|b
  · exact Or.inr (List.mem_map.mpr ⟨_,a,by omega⟩)
  · exact Or.inl (List.mem_map.mpr ⟨_,b,by omega⟩)

theorem reverseInput (steps : Steps y W) (shape : Segments y W s) :
    Budget (rev W y) n (4*s) 4 := by
  have tail (i : Nat) (hi : W≤i) : rev W y i=0 := if_neg (by omega)
  refine inputProfile (fun i lo _ => tailZero tail i lo) ?_ (reverseShape shape)
  intro i lo hi
  rw [reverseSecond i lo hi]
  exact steps.bounded _ (by omega) (by omega)

private theorem snoc (xs : List Int) (a : Int) : (xs++[a]).sum=xs.sum+a := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Int.add_assoc]

private theorem toTotal (f : Seq) (l : Nat) :
    ((List.range l).map f).sum=BlockError.total l f := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [List.range_succ,List.map_append,List.map_cons,List.map_nil,snoc,ih]
    rfl

theorem dot (x y : Seq) (W i : Nat) (wp : 0<W) :
    conv x (rev W y) (W-1+i)=BlockError.total W (fun j => x (i+j)*y j) := by
  induction i generalizing x with
  | zero =>
    rw [Nat.add_zero,conv_eq_sum,show W-1+1=W by omega,←toTotal]
    congr 1
    apply List.map_congr_left
    intro j mem
    have hi := List.mem_range.mp mem
    simp only [rev,if_pos (show W-1-j<W by omega),show W-1-(W-1-j)=j by omega,Nat.zero_add]
  | succ i ih =>
    rw [show W-1+(i+1)=W-1+i+1 by omega,conv]
    have off : rev W y (W-1+i+1)=0 := if_neg (by omega)
    rw [off,Int.mul_zero,Int.zero_add,ih]
    congr 1
    funext j
    rw [show i+j+1=i+1+j by omega]

#print axioms reverseSecond
#print axioms reverseInput
#print axioms dot
end MarginRows
