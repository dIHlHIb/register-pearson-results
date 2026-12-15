import BinaryMix
namespace BinaryPearson
open Coherent CorrelationKernel MarginRaw BlockError Carrier PieceSigns PatternBound PatternBound.Bounded
variable {r s W g J a m q i j n k P L d T b : Nat} {U A B : Int} {x y : Seq}

open Pulses
variable {X S pad H p u v R : Nat}

/-- Insert H copies of the letter 1 just before p. -/
def insertOnes (x : Seq) (p H : Nat) : Seq :=
  fun j => if j<p then x j else if j<p+H then 1 else x (j-H)

theorem inserted (x : Seq) (f : Int → Int) (H : Nat) (lo : i≤p) (hi : p≤i+W) :
    total (W+H) (fun j => f (insertOnes x p H (i+j))) =
      total W (fun j => f (x (i+j))) + (H:Int)*f 1 := by
  let l := p-i
  let r := W-l
  have wd : W=l+r := by unfold r l; omega
  let F := fun j => f (insertOnes x p H (i+j))
  have a : total l F=total l (fun j => f (x (i+j))) := by
    apply congrSum; intro j hj
    simp [F,insertOnes,show i+j<p by unfold l at hj; omega]
  have b : total H (fun j => F (l+j))=total H (fun _ => f 1) := by
    apply congrSum; intro j hj
    simp [F,insertOnes,show i+(l+j)=p+j by unfold l; omega,show ¬p+j<p by omega,hj]
  have c : total r (fun j => F (l+(H+j)))=total r (fun j => f (x (i+(l+j)))) := by
    apply congrSum; intro j hj
    have e : i+(l+(H+j))=p+H+j := by unfold l; omega
    simp only [F,insertOnes,if_neg (show ¬i+(l+(H+j))<p by omega),
      if_neg (show ¬i+(l+(H+j))<p+H by omega),show i+(l+(H+j))-H=i+(l+j) by omega]
  change total (W+H) F=_
  rw [show W+H=l+(H+r) by omega,splitSum,splitSum H,a,b,c,wd,splitSum,Carrier.flat]
  omega

theorem insertedCuts (x : Seq) (p H : Nat) (fit : p≤n) (c : Pieces x n k) :
    Pieces (insertOnes x p H) (n+H) (k+2) := by
  obtain ⟨a,b,h⟩ := c
  let move := fun t => if t<p then t else t+H
  refine ⟨p::(p+H)::a.map move,by simp; omega,?_⟩
  intro j lo hi ne
  by_cases l : j=p
  · simp [l]
  by_cases r : j=p+H
  · simp [r]
  apply List.mem_cons_of_mem
  apply List.mem_cons_of_mem
  apply List.mem_map.mpr
  by_cases z : j<p
  · have q : x j≠x (j-1) := by
      simpa only [insertOnes,if_pos z,if_pos (show j-1<p by omega)] using ne
    by_cases t : j<n
    · exact ⟨j,h _ lo t q,by simp [move,z]⟩
    omega
  by_cases t : j<p+H
  · exfalso
    apply ne
    simp [insertOnes,z,t,show ¬j-1<p by omega,show j-1<p+H by omega]
  have q : x (j-H)≠x (j-H-1) := by
    simpa only [insertOnes,if_neg z,if_neg t,if_neg (show ¬j-1<p by omega),
      if_neg (show ¬j-1<p+H by omega),show j-1-H=j-H-1 by omega] using ne
  exact ⟨j-H,h _ (by omega) (by omega) q,by simp [move,show ¬j-H<p by omega]; omega⟩

theorem tailRaw (x : Seq) (size : u≤W) :
    BinaryPearson.dot W (shift x i) (tail W u) = total u (shift x (i+(W-u))) := by
  rw [behind (show W=W-u+u by omega) _ _ (fun _ => 1)
    (by intro j hj; simp [tail,Nat.not_le.mpr hj])
    (by intro j hj; simp [tail]),BinaryPearson.dot]
  unfold shift
  simp [Nat.add_assoc]

theorem tailInsert (x : Seq) (H : Nat) (size : u≤W) (l : i+(W-u)≤p) (r : p≤i+W) :
    BinaryPearson.dot (W+H) (shift (insertOnes x p H) i) (tail (W+H) (u+H)) =
      BinaryPearson.dot W (shift x i) (tail W u)+H := by
  rw [tailRaw _ (by omega),tailRaw _ size,show W+H-(u+H)=W-u by omega]
  have a := inserted x id H l (show p≤i+(W-u)+u by omega)
  simp only [id,Int.mul_one] at a
  exact a

theorem waveInsert (x : Seq) (H : Nat) (size : v≤W) (before : p≤i+(W-v)) :
    BinaryPearson.dot (W+H) (shift (insertOnes x p H) i) (wave (W+H) v) =
      BinaryPearson.dot W (shift x i) (wave W v) := by
  unfold BinaryPearson.dot
  rw [Nat.add_comm W H,splitSum]
  have z : total H (fun j => shift (insertOnes x p H) i j*wave (H+W) v j)=0 := by
    apply emptySum
    intro j hj
    simp [wave,show ¬ H+W-v≤j by omega]
  rw [z,Int.zero_add]
  apply congrSum
  intro j hj
  by_cases s : W-v≤j
  · simp only [shift,insertOnes,if_neg (show ¬i+(H+j)<p by omega),
      if_neg (show ¬i+(H+j)<p+H by omega),show i+(H+j)-H=i+j by omega,wave,
      if_pos (show H+W-v≤H+j by omega),if_pos s,
      show H+W-1-(H+j)=W-1-j by omega]
  simp [wave,s,show ¬ H+W-v≤H+j by omega]

#print axioms inserted
#print axioms insertedCuts
#print axioms tailInsert
#print axioms waveInsert
end BinaryPearson
