import BinaryPick
namespace BinaryPearson
open Coherent CorrelationKernel MarginRaw BlockError Carrier PieceSigns PatternBound PatternBound.Bounded
variable {r s W g J a m q i j n k P L d T b : Nat} {U A B : Int} {x y : Seq}

theorem gluePick (a : Pick x y n U) (b : Pick (shift x n) (shift y n) m A) :
    Pick x y (n+m) (U+A) := by
  obtain ⟨u,bu,tu,su,pu⟩ := a
  obtain ⟨v,bv,tv,sv,pv⟩ := b
  let c := fun i => if i<n then u i else v (i-n)
  have pair (f : Nat → Int → Int) : total (n+m) (fun i => f i (c i))=
      total n (fun i => f i (u i))+total m (fun i => f (n+i) (v i)) := by
    rw [splitSum]
    congr 1
    · apply congrSum; intro i hi; simp [c,hi]
    apply congrSum; intro i _; simp only [c,if_neg (show ¬n+i<n by omega),show n+i-n=i by omega]
  refine ⟨c,?_,?_,?_,?_⟩
  · intro i hi; unfold c; split
    · exact bu _ (by omega)
    have h := bv (i-n) (by omega)
    simp only [jumpAt,shift,←Nat.add_assoc,Nat.add_sub_of_le (show n≤i by omega)] at h
    exact h
  · have a : total (n+m) c=total n u+total m v := pair (fun _ x => x)
    rw [a,tu,tv]; simp [shift]; omega
  · have a : total (n+m) (sq c)=total n (sq u)+total m (sq v) := pair (fun _ x => x*x)
    rw [a]; exact Int.add_le_add su sv
  unfold value
  rw [pair (fun i a => a*y i),splitSum]
  apply Int.add_le_add pu
  simpa only [value,jumpAt,shift,Nat.add_assoc] using pv

theorem pickTemplate (parts : Parts y W s) (bin : bits W x) :
    Pick x y W (2*(s:Int)-mag (x W-x 0)) := by
  induction parts generalizing x with
  | single f m h => exact localPick bin h
  | @join f n m s head tail ih =>
    have l := localPick (x:=x) (fun i hi => bin i (by omega)) head
    have r := ih (x:=shift x (m+1)) (fun i hi => bin (m+1+i) (by omega))
    apply weaken (gluePick l r)
    simp only [shift,Nat.add_zero,Int.natCast_add,Int.natCast_one]
    unfold mag; (repeat' split) <;> omega

theorem pickText (parts : Parts x (W+1) r) (bin : bits W x) (y : Seq) :
    Pick x y W (2*(r:Int)-mag (x W-x 0)) := by
  refine ⟨jumpAt x,fun _ _ => .inr rfl,?_,?_,Int.le_refl _⟩
  · clear parts bin
    induction W with
    | zero => simp [total]
    | succ n ih => rw [total,ih,jumpAt]; omega
  have e : total W (sq (jumpAt x)) = walk x W := by
    apply congrSum; intro i hi
    unfold sq jumpAt
    rcases bin i (by omega) with l|l <;> rcases bin (i+1) (by omega) with u|u <;>
      rw [l,u] <;> decide
  rw [e]
  have t := binaryWalk parts bin
  have a := bin 0 (by omega)
  have b := bin W (by omega)
  unfold mag; split <;> omega

theorem selectedJumps (parts : Parts x (W+1) r) (shape : Parts y W s) (bin : bits W x) :
    Pick x y W (2*((min r s:Nat):Int)-mag (x W-x 0)) := by
  rcases Nat.le_total r s with t|t
  · rw [Nat.min_eq_left t]; exact pickText parts bin y
  rw [Nat.min_eq_right t]; exact pickTemplate shape bin

#print axioms pickTemplate
#print axioms pickText
#print axioms selectedJumps
end BinaryPearson
