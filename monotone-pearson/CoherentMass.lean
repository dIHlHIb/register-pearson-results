import Coherent
namespace Coherent
open BlockError CorrelationKernel Pulses MarginRaw PieceSigns

def shield (b : Nat) : Seq := fun k => if k+1<b then 1 else 0
def input (r P q b : Nat) :=
  signal (r*P) P (heights q b) (train P P (shield b))

theorem prefixTrain {P : Nat} (pos : 0<P) (n : Nat) (f g : Seq) (map : Int → Int)
    (zero : map 0=0) (rule : ∀ i, map (f i)=g i) :
    total n (fun i => map (train P P f i))=total (n/P) g := by
  induction n with
  | zero => rw [Nat.zero_div]; rfl
  | succ n ih =>
    rw [total,ih,train]
    have a := Nat.div_add_mod n P
    have c := Nat.mod_lt n pos
    have d := Nat.div_add_mod (n+1) P
    have e := Nat.mod_lt (n+1) pos
    have dc : n/P≤(n+1)/P := by
      apply Nat.le_of_not_gt; intro h
      have t := Nat.mul_le_mul_left P h
      rw [Nat.mul_succ] at t
      omega
    by_cases h : P-1≤n ∧ (n-(P-1))%P=0
    · have u := Nat.div_add_mod (n-(P-1)) P
      rw [h.2,Nat.add_zero] at u
      have j : (n-(P-1))/P=n/P := by
        apply Nat.le_antisymm <;> apply Nat.le_of_not_gt <;> intro bad <;>
          have t := Nat.mul_le_mul_left P bad <;> rw [Nat.mul_succ] at t <;> omega
      have next : (n+1)/P=n/P+1 := by
        rw [j] at u
        apply Nat.le_antisymm <;> apply Nat.le_of_not_gt <;> intro bad <;>
          have t := Nat.mul_le_mul_left P bad <;> simp only [Nat.succ_mul,Nat.mul_succ] at t <;> omega
      rw [if_pos h,j,rule,next,total.eq_2 _ (n/P)]
    · have same : (n+1)/P=n/P := by
        apply Nat.le_antisymm _ dc
        apply Nat.le_of_not_gt; intro bad
        have t := Nat.mul_le_mul_left P bad
        rw [Nat.mul_succ] at t
        have eq : n-(P-1)=P*(n/P) := by omega
        exact h ⟨by omega,by rw [eq,Nat.mul_mod_right]⟩
      rw [if_neg h,zero,Int.add_zero,same]

theorem guardPrefix {P : Nat} (pos : 0<P) (b n : Nat) (map : Int → Int)
    (zero : map 0=0) (one : map 1=1) :
    total n (fun i => map (train P P (shield b) i))=((min (n/P) (b-1):Nat):Int) := by
  rw [prefixTrain pos n _ (shield b) map zero (by intro k; unfold shield; split <;> assumption)]
  generalize n/P=k
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [total,ih,shield]
    split <;> omega

theorem prefixHead {P r : Nat} (pos : 0<P) (b q n : Nat) (small : n≤r*P)
    (map : Int → Int) (zero : map 0=0) (one : map 1=1) :
    total n (fun t => map (input r P q b t))=((min (n/P) (b-1):Nat):Int) := by
  rw [←guardPrefix pos b n map zero one]
  apply congrSum
  intro i hi
  rw [input,signal,if_pos (by omega)]

theorem windowTotal {P r : Nat} (pos : 0<P) (b q i : Nat) (fit : b≤r)
    (small : i<r*P) (map : Int → Int) (zero : map 0=0) (one : map 1=1) :
    total (r*P+q*P) (fun j => map (input r P q b (i+j))) =
      ((b-1-i/P:Nat):Int)+total (i/P+q) (fun j => map (heights q b j)) := by
  let x := input r P q b
  have first := prefixHead (r:=r) pos b q i (by omega) map zero one
  have full := prefixHead (r:=r) pos b q (r*P) (by omega) map zero one
  rw [Nat.mul_div_cancel _ pos, Nat.min_eq_right (by omega)] at full
  have t := splitSum i (r*P+q*P) (fun j => map (x j))
  rw [show i+(r*P+q*P)=r*P+(i+q*P) by omega,splitSum (r*P)] at t
  have tail : total (i+q*P) (fun j => map (x (r*P+j)))=
      total (i/P+q) (fun j => map (heights q b j)) := by
    rw [show i/P+q=(i+q*P)/P by rw [Nat.mul_comm q P,Nat.add_mul_div_left _ _ pos]]
    rw [←prefixTrain pos _ (heights q b) _ map zero (fun _ => rfl)]
    apply congrSum
    intro j _
    unfold x input signal
    rw [if_neg (by omega),Nat.add_sub_cancel_left]
  rw [tail] at t
  unfold x at t
  rw [first,full] at t
  generalize i/P=j at t ⊢
  omega

theorem count {P m q b r : Nat} (len : P=2*m) (pos : 0<P)
    (qp : 0<q) (fit : q≤b) (rp : 0<r) :
    outputs (input r P q b) (wave (r*P+q*P) (q*P)) (r*P+q*P) (r*P-1) 0 1=r*m := by
  let p := accepted (input r P q b) (wave (r*P+q*P) (q*P)) (r*P+q*P) 0 1
  have test (i) : p i=true ↔ i%2=0 := signTest len pos qp fit _ _ _
  have eq := alternating (r*P-1) p (fun i _ => test i)
  have a : p 0=true := (test 0).mpr rfl
  have size : r*P=2*(r*m) := by rw [len]; ac_rfl
  have nz := Nat.mul_pos rp pos
  have b : ¬p (r*P-1)=true := fun yes => by
    have := (test (r*P-1)).mp yes
    omega
  have cnt := runCount (r*P-1) p
  rw [eq,if_pos a,if_neg b] at cnt
  change runs (r*P-1) p=r*m
  omega
#print axioms prefixTrain
#print axioms windowTotal
#print axioms count
end Coherent
