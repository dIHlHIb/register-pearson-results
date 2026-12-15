import CarrierBlock
namespace Carrier
open Coherent CorrelationKernel BlockError MarginRaw PieceSigns
variable {A B P j k i m t r L W n S pad : Nat} {U h v z : Int} {x y a : Seq}

variable {T : Nat}

/-- Periodic shape with a variable height. -/
def series (A P : Nat) (U : Int) (a : Seq) : Seq :=
  fun i => if i%P=0 then U*a (i/P) else if A≤i%P then a (i/P) else 0

def gapText (S pad : Nat) (x : Seq) : Seq := fun i =>
  if i<S then x (i+1) else if i<S+pad then 0 else x (i+1-pad)

def packet (T A P j t : Nat) (U : Int) (a : Seq) (l : Nat) : Seq :=
  block A P t (U*a (T+j-l)) (a (T+j-l-1)) (a (T+j-l))

theorem erase (start : i≤S) (fit : S≤n)
    (pad : Nat) (f : Int → Int) (zero : f 0=0) (x : Seq) :
    total (n+pad) (fun k => f (gapText S pad x (i+k))) =
      total n (fun k => f (x (i+1+k))) := by
  let m := S-i
  let b := n-m
  have len : m+b=n := by unfold b m; omega
  have len' : m+(pad+b)=n+pad := by omega
  rw [←len',splitSum m (pad+b),splitSum pad b]
  have empty : total pad (fun k => f (gapText S pad x (i+(m+k))))=0 := by
    apply emptySum
    intro j h
    unfold gapText m
    rw [if_neg (by omega),if_pos (by omega),zero]
  rw [empty,Int.zero_add,←len,splitSum m b]
  congr 1
  · apply congrSum
    intro j h
    unfold gapText
    rw [if_pos (by unfold m at h; omega),show i+j+1=i+1+j by omega]
  apply congrSum
  intro j h
  unfold gapText
  rw [if_neg (by unfold m; omega),if_neg (by unfold m; omega),
    show i+(m+(pad+j))+1-pad=i+1+(m+j) by omega]

theorem atPeriod (hp : 0<P) (fit : k<P) (A P' : Nat) (U : Int) (a : Seq) :
    series A P U a (P'*P+k) =
      if k=0 then U*a P' else if A≤k then a P' else 0 := by
  have d : (P'*P+k)/P=P' := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ hp,Nat.div_eq_of_lt fit,Nat.zero_add]
  have m : (P'*P+k)%P=k := by
    rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt fit]
  rw [series,d,m]

theorem locate (a0 : 0<A) (room : A≤P) (short : t<P) (fit : k<P) (lt : L<T)
    (j : Nat) (U : Int) (a : Seq) :
    series A P U a ((T+j)*P+t-(L*P+k))=packet T A P j t U a L k := by
  have hp : 0<P := by omega
  have le := Nat.mul_le_mul_right P (show L+1≤T+j by omega)
  rw [Nat.succ_mul] at le
  unfold packet block
  by_cases h : k≤t
  · rw [show (T+j)*P+t-(L*P+k)=(T+j-L)*P+(t-k) by rw [Nat.sub_mul]; omega,
      atPeriod hp (by omega)]
    by_cases z : k=t
    · subst k
      simp
    rw [if_neg (by omega),if_neg z]
    split <;> split <;> first | rfl | omega
  rw [show (T+j)*P+t-(L*P+k)=(T+j-L-1)*P+(P+t-k) by
    rw [Nat.sub_mul,Nat.sub_mul,Nat.one_mul]; omega,atPeriod hp (by omega),
    if_neg (show P+t-k≠0 by omega),if_neg (show k≠t by omega),if_neg (show ¬k<t+1-A by omega)]
  unfold pastEnd
  split <;> split <;> first | rfl | omega

theorem moments (a0 : 0<A) (room : A≤P) (short : t<P) (start : j*P+t≤S) (fit : S≤T*P)
    (pad : Nat) (U : Int) (a : Seq) (f : Int → Int) (z : f 0=0) :
    total (T*P+pad) (fun k => f (gapText S pad (series A P U a) (j*P+t+k)))=
      total T (fun l => total P (fun k => f (packet T A P j t U a l k))) := by
  rw [erase start fit pad f z,mirror,groups]
  apply congrSum
  intro l hl
  apply congrSum
  intro k hk
  have h := Nat.mul_le_mul_right P (show l+1≤T by omega)
  rw [Nat.succ_mul] at h
  rw [show j*P+t+1+(T*P-1-(l*P+k))=(T+j)*P+t-(l*P+k) by rw [Nat.add_mul]; omega,
    locate a0 room short hk hl]

def Pattern (A P L S pad : Nat) (v z y : Seq) :=
  (∀ i, i<S+pad → y i≠0 → S≤i ∧ i<pad) ∧
  (∀ l k, l<L → k<P → y (S+pad+L*P-1-(l*P+k))=v l+mask A k*z l)

theorem dot (a0 : 0<A) (room : A≤P) (short : t<P) (start : j*P+t≤S)
    (del : S=r*P) (U : Int) (a : Seq) {v z : Seq} (pat : Pattern A P L S pad v z y) :
    total (S+pad+L*P) (fun k => gapText S pad (series A P U a) (j*P+t+k)*y k)=
      total L (fun l => total P (fun k => packet (r+L) A P j t U a l k*(v l+mask A k*z l))) := by
  rw [splitSum (S+pad) (L*P)]
  have silent : total (S+pad) (fun k => gapText S pad (series A P U a) (j*P+t+k)*y k)=0 := by
    apply emptySum
    intro i hi
    by_cases zero : y i=0
    · rw [zero,Int.mul_zero]
    have := pat.1 i hi zero
    rw [gapText,if_neg (by omega),if_pos (by omega),Int.zero_mul]
  rw [silent,Int.zero_add,mirror,groups]
  apply congrSum
  intro l hl
  apply congrSum
  intro k hk
  have h := Nat.mul_le_mul_right P (show l+1≤L by omega)
  rw [Nat.succ_mul] at h
  have eq : S+pad+(L*P-1-(l*P+k))=S+pad+L*P-1-(l*P+k) := by omega
  rw [eq,pat.2 l k hl hk,gapText,if_neg (by omega),if_neg (by omega)]
  rw [show j*P+t+(S+pad+L*P-1-(l*P+k))+1-pad=(r+L+j)*P+t-(l*P+k) by
    rw [Nat.add_mul,Nat.add_mul]; omega,locate a0 room short hk (show l<r+L by omega)]

#print axioms moments
#print axioms dot
end Carrier
