import Coherent
namespace Coherent
open BlockError CorrelationKernel Pulses MarginRaw PieceSigns

def shield (b : Nat) : Seq := fun k => if k+1<b then 1 else 0
def spaced (S P q b : Nat) :=
  signal S P (heights q b) (train P P (shield b))

def input (r P q b : Nat) := spaced (r*P) P q b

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

theorem prefixHead {P S : Nat} (pos : 0<P) (b q n : Nat) (small : n≤S)
    (map : Int → Int) (zero : map 0=0) (one : map 1=1) :
    total n (fun t => map (spaced S P q b t))=((min (n/P) (b-1):Nat):Int) := by
  rw [←guardPrefix pos b n map zero one]
  apply congrSum
  intro i hi
  rw [spaced,signal,if_pos (by omega)]

theorem windowTotal {P S : Nat} (pos : 0<P) (b q i : Nat) (fit : b≤S/P)
    (small : i<S) (map : Int → Int) (zero : map 0=0) (one : map 1=1) :
    total (S+q*P) (fun j => map (spaced S P q b (i+j))) =
      ((b-1-i/P:Nat):Int)+total (i/P+q) (fun j => map (heights q b j)) := by
  let x := spaced S P q b
  have first := prefixHead (S:=S) pos b q i (by omega) map zero one
  have full := prefixHead (S:=S) pos b q S (by omega) map zero one
  rw [Nat.min_eq_right (by omega)] at full
  have t := splitSum i (S+q*P) (fun j => map (x j))
  rw [show i+(S+q*P)=S+(i+q*P) by omega,splitSum S] at t
  have tail : total (i+q*P) (fun j => map (x (S+j)))=
      total (i/P+q) (fun j => map (heights q b j)) := by
    rw [show i/P+q=(i+q*P)/P by rw [Nat.mul_comm q P,Nat.add_mul_div_left _ _ pos]]
    rw [←prefixTrain pos _ (heights q b) _ map zero (fun _ => rfl)]
    apply congrSum
    intro j _
    unfold x spaced signal
    rw [if_neg (by omega),Nat.add_sub_cancel_left]
  rw [tail] at t
  unfold x at t
  rw [first,full] at t
  generalize i/P=j at t ⊢
  omega

theorem count {P m q b r S : Nat} (len : P=2*m) (pos : 0<P)
    (qp : 0<q) (fit : q≤b) (rp : 0<r) :
    outputs (spaced S P q b) (wave (S+q*P) (q*P)) (S+q*P) (r*P-1) 0 1=r*m := by
  let p := accepted (spaced S P q b) (wave (S+q*P) (q*P)) (S+q*P) 0 1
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
