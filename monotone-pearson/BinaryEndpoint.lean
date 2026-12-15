import BinaryAlternation
namespace BinaryPearson
open Coherent CorrelationKernel MarginRaw BlockError Carrier PieceSigns PatternBound PatternBound.Bounded
variable {r s W g J a m q i j n k P L d T b : Nat} {U A B : Int} {x y : Seq}

def bits (n : Nat) (x : Seq) := ∀ i, i≤n → x i=0 ∨ x i=1
def flux (x y : Seq) : Seq := fun i => (x (i+1)-x i)*y i

theorem discreteIBP (x y : Seq) (n : Nat) :
    total (n+1) (flux x y)=x (n+1)*y n - x 0*y 0 +
      total n (fun j => x (j+1)*(y j-y (j+1))) := by
  induction n with
  | zero => simp [total,flux,Int.sub_mul]
  | succ n ih =>
    change total (n+1) (flux x y)+(x (n+1+1)-x (n+1))*y (n+1)=
      x (n+1+1)*y (n+1) - x 0*y 0 +
      (total n (fun j => x (j+1)*(y j-y (j+1)))+x (n+1)*(y n-y (n+1)))
    rw [ih,Int.sub_mul,Int.mul_sub]; omega

theorem endpoint (bin : bits (n+1) x) (ord : ordered y n) :
    mag (total (n+1) (flux x y)) ≤ mag (y 0)+mag (y n) := by
  have m : total n (fun j => y j-y (j+1))=y 0-y n := by
    clear bin ord
    induction n with
    | zero => simp [total]
    | succ n ih =>
      change total n (fun j => y j-y (j+1))+(y n-y (n+1))=_
      omega
  let f := fun j => x (j+1)*(y j-y (j+1))
  have a : (y 0-y n≤total n f ∧ total n f≤0) ∨
      (0≤total n f ∧ total n f≤y 0-y n) := by
    rcases ord with h|h
    · left
      constructor
      · rw [←m]
        apply mono
        intro i hi
        have u := h i hi
        rcases bin (i+1) (by omega) with v|v <;> simp [f,v] <;> omega
      have p := nonneg n (fun j => 0-f j) (by
        intro i hi
        have u := h i hi
        rcases bin (i+1) (by omega) with v|v <;> simp [f,v] <;> omega)
      rw [Carrier.sub,Carrier.flat,Int.mul_zero] at p; omega
    right
    constructor
    · apply nonneg
      intro i hi
      have u := h i hi
      rcases bin (i+1) (by omega) with v|v <;> simp [f,v] <;> omega
    rw [←m]
    apply mono
    intro i hi
    have u := h i hi
    rcases bin (i+1) (by omega) with v|v <;> simp [f,v] <;> omega
  rw [discreteIBP]
  change mag (x (n+1)*y n-x 0*y 0+total n f)≤_
  rcases bin 0 (by omega) with l|l <;> rcases bin (n+1) (by omega) with r|r <;>
    simp only [l,r,Int.zero_mul,Int.one_mul] <;> unfold mag <;>
    (repeat' split) <;> omega

def Capture (x y : Seq) (W k : Nat) :=
  ∃ b : Seq, (∀ i, i<W → b i=0 ∨ b i=1) ∧ total W b≤k ∧
    mag (total W (flux x y)) ≤ total W (fun i => b i*mag (y i))

theorem takeEnds (bin : bits (n+1) x) (ord : ordered y n) :
    Capture x y (n+1) 2 := by
  cases n with
  | zero =>
    refine ⟨fun _ => 1,fun _ _ => .inr rfl,by decide,?_⟩
    rcases bin 0 (by omega) with l|l <;> rcases bin 1 (by omega) with r|r <;>
      simp [total,flux,l,r] <;> unfold mag <;> (repeat' split) <;> omega
  | succ n =>
    let b := fun i => if i=0 ∨ i=n+1 then (1:Int) else 0
    have p (z : Seq) : total (n+1+1) (fun i => b i*z i)=z 0+z (n+1) := by
      rw [total,Nat.add_comm n 1,splitSum]
      have mid : total n (fun j => b (1+j)*z (1+j))=0 := by
        apply emptySum
        intro j hj
        simp only [b,if_neg (show ¬(1+j=0 ∨ 1+j=n+1) by omega),Int.zero_mul]
      rw [mid]; simp [b,total,Nat.add_comm]
    refine ⟨b,by intro i _; unfold b; split <;> simp,?_,?_⟩
    · have a := p (fun _ => 1)
      simp only [Int.mul_one] at a
      rw [a]; decide
    rw [p (fun i => mag (y i))]
    exact endpoint bin ord

#print axioms endpoint
#print axioms takeEnds
theorem joinCapture {l : Nat} (a : Capture x y n k)
    (b : Capture (shift x n) (shift y n) m l) : Capture x y (n+m) (k+l) := by
  obtain ⟨u,bu,tu,pu⟩ := a
  obtain ⟨v,bv,tv,pv⟩ := b
  let c := fun i => if i<n then u i else v (i-n)
  have pair (f : Seq) : total (n+m) (fun i => c i*f i)=
      total n (fun i => u i*f i)+total m (fun i => v i*f (n+i)) := by
    rw [splitSum]
    congr 1
    · apply congrSum; intro i hi; simp [c,hi]
    apply congrSum; intro i _; simp only [c,if_neg (show ¬n+i<n by omega),show n+i-n=i by omega]
  refine ⟨c,?_,?_,?_⟩
  · intro i hi; unfold c; split
    · exact bu _ (by omega)
    exact bv _ (by omega)
  · have p := pair (fun _ => 1)
    simp only [Int.mul_one] at p
    rw [p]; simp only [Int.natCast_add]; exact Int.add_le_add tu tv
  have z : (fun i => flux x y (n+i))=flux (shift x n) (shift y n) := by
    funext i; simp [flux,shift,Nat.add_assoc]
  rw [pair (fun i => mag (y i)),splitSum,z]
  have e (a b : Int) : mag (a+b)≤mag a+mag b := by
    unfold mag; split <;> split <;> split <;> omega
  exact Int.le_trans (e _ _) (Int.add_le_add pu pv)

theorem fromTemplate (p : Parts y W s) (bin : bits W x) : Capture x y W (2*s) := by
  induction p generalizing x with
  | single f m h => exact takeEnds bin h
  | @join f n m s head tail ih =>
    have l := takeEnds (x:=x) (fun i hi => bin i (by omega)) head
    have r := ih (x:=shift x (m+1)) (fun i hi => bin (m+1+i) (by omega))
    rw [show 2*(s+1)=2+2*s by omega]
    exact joinCapture l r

theorem binaryWalk (p : Parts x (n+1) r) (bin : bits n x) :
    walk x n≤2*(r:Int)-1 := by
  generalize z : n+1=w at p
  induction p generalizing n with
  | single f m h =>
    rw [show n=m by omega] at bin ⊢
    rw [walkMono h]
    rcases bin 0 (by omega) with a|a <;> rcases bin m (by omega) with b|b <;>
      rw [a,b] <;> decide
  | @join f v m s head tail ih =>
    have h := ih (n:=v) (fun i hi => bin (m+1+i) (by omega)) rfl
    have t : walk f m + mag (f m-f (m+1)) ≤ 2 := by
      rw [walkMono head]
      rcases bin 0 (by omega) with a|a <;> rcases bin m (by omega) with b|b <;>
        rcases bin (m+1) (by omega) with c|c <;> rw [a,b,c] <;> decide
    rw [show n=m+1+v by omega]
    have u : walk f (m+1+v)=walk f m+mag (f m-f (m+1))+walk (shift f (m+1)) v := by
      unfold walk; rw [splitSum,total]; simp [shift,Nat.add_assoc]
    rw [u]; omega

theorem fromText (p : Parts x (W+1) r) (bin : bits W x) (y : Seq) :
    Capture x y W (2*r) := by
  let b := fun i => mag (x i-x (i+1))
  refine ⟨b,?_,?_,?_⟩
  · intro i hi
    rcases bin i (by omega) with l|l <;> rcases bin (i+1) (by omega) with t|t <;>
      simp [b,l,t,mag]
  · have h := binaryWalk p bin
    change walk x W≤_; omega
  apply Int.le_trans (magSum _ _)
  apply mono
  intro i _
  dsimp only [flux,b]
  rw [magMul,show mag (x (i+1)-x i)=mag (x i-x (i+1)) by
    unfold mag; split <;> split <;> omega]
  exact Int.le_refl _

#print axioms fromTemplate
#print axioms fromText
end BinaryPearson
