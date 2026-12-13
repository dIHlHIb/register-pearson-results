import PulseFamily
namespace Coherent
open BlockError CorrelationKernel Pulses MarginRaw PieceSigns

def signal (S P : Nat) (f head : Seq) : Seq :=
  fun i => if i<S then head i else train P P f (i-S)

def signed (i : Nat) : Int := if i%2=0 then 1 else -1

theorem splitSum (a b : Nat) (f : Seq) :
    total (a+b) f=total a f+total b (fun j => f (a+j)) := by
  induction b with
  | zero => simp [total]
  | succ b ih =>
    rw [Nat.add_succ,total.eq_2,ih,total.eq_2 _ b]
    omega

theorem congrSum (n : Nat) (f g : Seq) (same : ∀ i, i<n → f i=g i) :
    total n f=total n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total,total,same n (by omega),ih (by intro i h; exact same i (by omega))]

theorem emptySum (n : Nat) (f : Seq) (z : ∀ i, i<n → f i=0) :
    total n f=0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total,ih (fun i h => z i (by omega)),z n (by omega),Int.add_zero]

theorem coherent {P m : Nat} (len : P=2*m) (pos : 0<P)
    (S q i : Nat) (f head : Seq) :
    total (S+q*P) (fun j => signal S P f head (i+j)*wave (S+q*P) (q*P) j) =
      total q (fun k => f (i/P+k))*signed i := by
  induction q with
  | zero =>
    simp only [Nat.zero_mul,Nat.add_zero,total.eq_1,Int.zero_mul]
    apply emptySum
    intro j hj
    rw [wave,if_neg (by omega),Int.mul_zero]
  | succ q ih =>
    rw [Nat.succ_mul,←Nat.add_assoc,splitSum,total.eq_2 _ q,Int.add_mul]
    have join {a b c d : Int} (ac : a=c) (bd : b=d) : a+b=c+d := by omega
    apply join
    · rw [←ih]
      apply congrSum
      intro j hj
      unfold wave
      have eq : (S+q*P+P-1-j)%2=(S+q*P-1-j)%2 := by omega
      rw [eq,show S+q*P+P-(q*P+P)=S+q*P-q*P by omega]
    · have h := inner (W:=P) f len pos (Nat.le_refl _) (i+q*P)
      have div : (i+q*P)/P=i/P+q := by
        rw [Nat.mul_comm q P,Nat.add_mul_div_left _ _ pos]
      have mult : q*P%2=0 := by rw [len,Nat.mul_left_comm,Nat.mul_mod_right]
      have eq : (i+q*P)%2=i%2 := by omega
      rw [div,eq] at h
      unfold signed
      rw [←h]
      apply congrSum
      intro j hj
      unfold signal prod wave
      rw [if_neg (by omega),if_pos (by omega),if_pos (show P-P≤j by omega),
        show i+(S+q*P+j)-S=i+q*P+j by omega,
        show S+q*P+P-1-(S+q*P+j)=P-1-j by omega]

def heights (q b : Nat) : Seq := fun k => (2:Int)^((k+1-q)/b)

theorem keep {q b : Nat} (bp : 0<b) (fit : q≤b) (j k : Nat) :
    (2:Int)^(j/b) ≤ 2*heights q b (j+k) := by
  have h : j/b ≤ (j+k+1-q)/b+1 := by
    apply Nat.le_of_not_gt
    intro gt
    have w := Nat.mul_le_mul_right b gt
    have v := Nat.div_mul_le_self j b
    have u := Nat.mod_lt (j+k+1-q) bp
    have a := Nat.div_add_mod (j+k+1-q) b
    rw [Nat.mul_comm b] at a
    simp only [Nat.succ_mul,Nat.add_mul,Nat.one_mul] at w
    omega
  unfold heights
  rw [Int.mul_comm,←Int.pow_succ]
  have p {a c : Nat} (le : a≤c) : (2:Int)^a≤2^c := by
    induction c with
    | zero => rw [show a=0 by omega]; exact Int.le_refl _
    | succ c ih =>
      by_cases eq : a=c+1
      · rw [eq]; exact Int.le_refl _
      have := ih (by omega)
      have pos := (growth c).1
      rw [Int.pow_succ]
      omega
  exact p h

theorem gain {q b : Nat} (bp : 0<b) (fit : q≤b) (j : Nat) :
    (q:Int)*2^(j/b) ≤ 2*total q (fun k => heights q b (j+k)) := by
  suffices ∀ n : Nat, (n:Int)*2^(j/b)≤2*total n (fun k => heights q b (j+k)) from this q
  intro n
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,Int.natCast_succ,Int.add_mul,Int.one_mul]
    have := keep bp fit j n
    omega

theorem signTest {P m q b : Nat} (len : P=2*m) (pos : 0<P)
    (qp : 0<q) (fit : q≤b) (S i : Nat) (head : Seq) :
    accepted (signal S P (heights q b) head) (wave (S+q*P) (q*P))
      (S+q*P) 0 1 i=true ↔ i%2=0 := by
  let W := S+q*P
  have large : 0<q*P := Nat.mul_pos qp pos
  have wp : (0:Int)<W := by unfold W; omega
  have even : q*P=2*(q*m) := by rw [len]; ac_rfl
  have zero := (pattern (W:=W) even (by unfold W; omega)).1
  have gain0 := gain (by omega : 0<b) fit (i/P)
  have score := Int.mul_pos (show (0:Int)<q by omega) (growth (i/P/b)).1
  have plus := Int.mul_pos wp (show (0:Int)<total q (fun k => heights q b (i/P+k)) by omega)
  have ident : cov W (shift (signal S P (heights q b) head) i) (wave W (q*P)) =
      (W:Int)*(total q (fun k => heights q b (i/P+k))*signed i) := by
    rw [cov,zero,Int.mul_zero,Int.sub_zero]
    exact congrArg (fun z => (W:Int)*z) (coherent len pos S q i (heights q b) head)
  change MarginGap.test 0 1 _ (6*cov W _ (wave W (q*P)))=true ↔ _
  simp only [MarginGap.test,Int.mul_zero,Int.zero_mul,Int.one_mul,Int.sub_zero,
    Bool.and_eq_true,decide_eq_true_eq,ident,signed]
  split
  · rename_i yes
    simp only [Int.mul_one]
    have p : (0:Int)<6*((W:Int)*total q (fun k => heights q b (i/P+k))) := by omega
    have := Int.mul_pos p p
    omega
  · simp only [Int.mul_neg,Int.mul_one]
    omega

#print axioms coherent
#print axioms keep
#print axioms gain
#print axioms signTest
end Coherent
