import BinaryEndpoint
namespace BinaryPearson
open Coherent CorrelationKernel MarginRaw BlockError Carrier PieceSigns PatternBound PatternBound.Bounded
variable {r s W g J a m q i j n k P L d T b : Nat} {U A B : Int} {x y : Seq}

variable {z : Seq}

def value (n : Nat) (z y : Seq) := total n (fun i => z i*y i)
def jumpAt (x : Seq) : Seq := fun i => x (i+1)-x i
def Pick (x y : Seq) (n : Nat) (money : Int) :=
  ∃ z : Seq, (∀ i, i<n → z i=0 ∨ z i=jumpAt x i) ∧
    total n z=x n-x 0 ∧ total n (sq z)≤money ∧
    value n (jumpAt x) y≤value n z y

theorem singleTotal (z : Seq) (l : i<n) :
    total n (fun j => if j=i then z j else 0)=z i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [total]
    by_cases e : n=i
    · have t : total n (fun j => if j=i then z j else 0)=0 := by
        apply emptySum; intro j hj; simp [show j≠i by omega]
      rw [t,e]; simp
    simp [e,ih (by omega)]

theorem dropOne (n : Nat) (z : Seq) (l : i<n) :
    total n (fun j => if j=i then 0 else z j)=total n z-z i := by
  rw [←singleTotal z l,←Carrier.sub]
  apply congrSum; intro j _; split <;> simp

def put (z : Seq) (n : Nat) (c : Int) : Seq := fun j => if j=n then c else z j

theorem putSum (z : Seq) (n : Nat) (c : Int) (f : Nat → Int → Int) :
    total (n+1) (fun j => f j (put z n c j)) = total n (fun j => f j (z j)) + f n c := by
  rw [total,show put z n c n=c by simp [put]]
  congr 1
  apply congrSum; intro j hj; simp [put,show j≠n by omega]

theorem extend (h : Pick x y n A) :
    Pick x y (n+1) (A+jumpAt x n*jumpAt x n) := by
  obtain ⟨z,p,m,c,f⟩ := h
  refine ⟨put z n (jumpAt x n),?_,?_,?_,?_⟩
  · intro i hi
    by_cases e : i=n
    · right; simp [put,e]
    simp only [put,if_neg e]; exact p i (by omega)
  · have w := putSum z n (jumpAt x n) (fun _ j => j)
    change total (n+1) (put z n (jumpAt x n)) = _ at w
    rw [w]; unfold jumpAt; change total n z+_=_
    omega
  · rw [show total (n+1) (sq (put z n (jumpAt x n))) =
        total n (sq z)+jumpAt x n*jumpAt x n from putSum z n _ (fun _ j => j*j)]
    omega
  unfold value
  rw [putSum z n _ (fun i j => j*y i),total]
  exact Int.add_le_add_right f _

theorem cancelPair (p : ∀ i, i<n → z i=0 ∨ z i=jumpAt x i)
    (m : total n z=x n-x 0) (c : total n (sq z)≤A)
    (f : value n (jumpAt x) y≤value n z y)
    (step : jumpAt x n= -1) (l : i<n) (u : z i=1) (ord : y i≤y n) :
    Pick x y (n+1) (A-1) := by
  let v := fun j => if j=i then 0 else z j
  refine ⟨put v n 0,?_,?_,?_,?_⟩
  · intro j hj
    unfold put v
    split
    · exact .inl rfl
    split
    · exact .inl rfl
    exact p j (by omega)
  · have w := putSum v n 0 (fun _ j => j)
    change total (n+1) (put v n 0)=total n v+0 at w
    rw [w,show total n v=total n z-z i from dropOne n z l,u,m]
    unfold jumpAt at step; omega
  · have w : total n (sq v)=total n (sq z)-sq z i := by
      rw [←dropOne _ _ l]
      apply congrSum; intro j _; simp only [sq,v]; split <;> simp
    rw [show total (n+1) (sq (put v n 0))=total n (sq v)+0*0 from
      putSum v n _ (fun _ j => j*j),w,show sq z i=1 by simp [sq,u]]
    omega
  have w : total n (fun j => v j*y j)=value n z y-z i*y i := by
    unfold value
    rw [←dropOne n (fun j => z j*y j) l]
    apply congrSum; intro j _; unfold v; split <;> simp
  unfold value
  rw [putSum v n _ (fun i j => j*y i),w,total,step,u]
  unfold value at f ⊢
  simp only [Int.zero_mul,Int.one_mul,Int.neg_mul]
  omega

#print axioms cancelPair
theorem weaken (h : Pick x y n A) (e : A≤B) : Pick x y n B := by
  obtain ⟨z,p,m,c,f⟩ := h
  exact ⟨z,p,m,Int.le_trans c e,f⟩

theorem increasing (bin : bits n x)
    (ord : ∀ i j, i≤j → j<n → y i≤y j) :
    Pick x y n (x 0+x n) := by
  induction n with
  | zero =>
    have u := bin 0 (by omega)
    exact ⟨x,by intro i h; omega,by simp [total],by simp [total]; omega,Int.le_refl 0⟩
  | succ n ih =>
    have h := ih (fun i hi => bin i (by omega)) (fun i j l u => ord i j l (by omega))
    by_cases d : jumpAt x n= -1
    · obtain ⟨z,p,m,c,f⟩ := h
      by_cases has : ∃ i, i<n ∧ z i=1
      · obtain ⟨i,l,u⟩ := has
        apply weaken (cancelPair p m c f d l u (ord i n (by omega) (by omega)))
        unfold jumpAt at d; omega
      have b (i) (hi : i<n) : z i≤0 := by
        have u : z i≠1 := fun t => has ⟨i,hi,t⟩
        have a := p i hi
        have s := bin i (by omega)
        have t := bin (i+1) (by omega)
        unfold jumpAt at a; omega
      have l : total n z≤0 := by
        have l := mono n z (fun _ => 0) b
        rw [Carrier.flat,Int.mul_zero] at l; exact l
      have zero : total n (sq z)≤0 := by
        have e : total n (sq z)≤total n (fun i => 0-z i) := by
          apply mono
          intro i hi
          have a := p i hi
          have v := b i hi
          have w := bin i (by omega)
          have t := bin (i+1) (by omega)
          unfold jumpAt at a
          have r : z i= -1 ∨ z i=0 := by omega
          unfold sq; rcases r with r|r <;> rw [r] <;> decide
        rw [Carrier.sub,Carrier.flat,Int.mul_zero] at e
        have a := bin 0 (by omega)
        have v := bin (n+1) (by omega)
        unfold jumpAt at d
        omega
      have e : Pick x y n 0 := ⟨z,p,m,zero,f⟩
      apply weaken (extend e)
      rw [d]; have v := bin (n+1) (by omega); unfold jumpAt at d
      omega
    apply weaken (extend h)
    have v := bin (n+1) (by omega)
    have u := bin n (by omega)
    have c : jumpAt x n=0 ∨ jumpAt x n=1 := by unfold jumpAt at *; omega
    rcases c with e|e <;> rw [e] <;> unfold jumpAt at e <;> omega

theorem negatePick (h : Pick (fun i => 1-x i) (fun i => -y i) n A) :
    Pick x y n A := by
  obtain ⟨z,u,m,c,f⟩ := h
  refine ⟨fun i => 0-z i,?_,?_,?_,?_⟩
  · intro i hi
    have l := u i hi
    unfold jumpAt at *
    dsimp only at l ⊢
    omega
  · rw [Carrier.sub,Carrier.flat,Int.mul_zero,m]; dsimp only; omega
  · rw [show sq (fun i => 0-z i)=sq z by funext i; simp [sq,Int.neg_mul_neg]]; exact c
  have e : jumpAt (fun i => 1-x i)=(fun i => -jumpAt x i) := by
    funext j; unfold jumpAt; dsimp only; omega
  simpa only [value,e,Int.zero_sub,Int.neg_mul_neg,Int.neg_mul,Int.mul_neg,Int.neg_neg] using f

theorem transit {a : Seq} (h : ∀ i, i<n → a i≤a (i+1)) (l : i≤j) (u : j≤n) :
    a i≤a j := by
  induction j with
  | zero => rw [show i=0 by omega]; exact Int.le_refl _
  | succ j ih =>
    by_cases t : i=j+1
    · rw [t]; exact Int.le_refl _
    exact Int.le_trans (ih (by omega) (by omega)) (h _ (by omega))

theorem localPick (bin : bits (n+1) x) (o : ordered y n) :
    Pick x y (n+1) (2-mag (x (n+1)-x 0)) := by
  have a := bin 0 (by omega)
  have b := bin (n+1) (by omega)
  rcases o with h|h
  · apply weaken (increasing bin (fun _ _ l u => transit h l (by omega)))
    unfold mag; split <;> omega
  have v : bits (n+1) (fun i => 1-x i) := by
    intro i hi; have := bin i hi; dsimp only; omega
  have p : ∀ i, i<n → -y i≤ -y (i+1) := by intro i hi; have := h i hi; omega
  apply weaken (negatePick (y:=y) (increasing v
    (fun _ _ l u => transit (a:=fun i => -y i) p l (by omega))))
  dsimp only; unfold mag; split <;> omega

#print axioms localPick
end BinaryPearson
