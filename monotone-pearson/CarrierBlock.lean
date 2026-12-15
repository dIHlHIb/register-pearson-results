import CoherentScale
namespace Carrier
open Coherent CorrelationKernel BlockError MarginRaw PieceSigns
variable {A B P j k i m t r L W n S pad : Nat} {U h v z : Int} {x y a : Seq}


theorem add (n : Nat) (f g : Seq) :
    total n (fun i => f i+g i)=total n f+total n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total,total,total,ih]; omega

theorem sub (n : Nat) (f g : Seq) :
    total n (fun i => f i-g i)=total n f-total n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total,total,total,ih]; omega

theorem factor (n : Nat) (f : Seq) (a : Int) :
    total n (fun i => f i*a)=total n f*a := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,total,ih,Int.add_mul]

theorem flat (n : Nat) (c : Int) : total n (fun _ => c)=(n:Int)*c := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,Int.natCast_succ,Int.add_mul,Int.one_mul]

theorem mirror (n : Nat) (f : Seq) :
    total n f=total n (fun i => f (n-1-i)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have head := splitSum 1 n f
    rw [Nat.add_comm 1 n] at head
    rw [head,total.eq_2 _ n,ih (fun i => f (1+i))]
    have eq : total n (fun i => f (1+(n-1-i)))=total n (fun i => f (n+1-1-i)) :=
      congrSum _ _ _ (fun i h => by rw [show 1+(n-1-i)=n+1-1-i by omega])
    rw [eq,total,total,Nat.add_sub_cancel,Nat.sub_self]
    omega

theorem groups (n P : Nat) (f : Seq) :
    total (n*P) f=total n (fun j => total P (fun i => f (j*P+i))) := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [Nat.succ_mul,splitSum,ih,total.eq_2 _ n]

theorem first (h : k≤n) (f : Seq) :
    total n (fun i => if i<k then f i else 0)=total k f := by
  have step : ∀ j, total (k+j) (fun i => if i<k then f i else 0)=total k f := by
    intro j
    induction j with
    | zero => exact congrSum _ _ _ (fun i m => if_pos m)
    | succ j ih => rw [Nat.add_succ,total,ih,if_neg (by omega),Int.add_zero]
  exact Nat.add_sub_of_le h ▸ step (n-k)

theorem alternating (n : Nat) : total n signed=((n%2:Nat):Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total,ih,signed]
    split <;> omega

def mask (A : Nat) : Seq := fun k => if k<A then signed k else 0

theorem clip (n A : Nat) :
    total n (mask A)=((min n A%2:Nat):Int) := by
  unfold mask
  by_cases h : A≤n
  · rw [first h,alternating,Nat.min_eq_right h]
  rw [Nat.min_eq_left (by omega),←alternating]
  exact congrSum _ _ _ (fun i m => if_pos (by omega))

def pastEnd (A P t : Nat) := min P (P+t+1-A)

def block (A P t : Nat) (u old fresh : Int) : Seq :=
  fun k => if k=t then u else if k<t+1-A then fresh else
    if t<k ∧ k<pastEnd A P t then old else 0

theorem component (a0 : 0<A) (room : A≤P) (short : t<P)
    (u old fresh : Int) (f : Seq) :
    total P (fun k => f k*block A P t u old fresh k)=
      f t*u + total (t+1-A) f*fresh + (total (pastEnd A P t) f-total (t+1) f)*old := by
  have head : t+1≤pastEnd A P t := by unfold pastEnd; omega
  have high : pastEnd A P t≤P := by unfold pastEnd; omega
  have p (i : Nat) :
      f i*block A P t u old fresh i =
        (if i<t+1 then f i*u else 0)-(if i<t then f i*u else 0) +
        (if i<t+1-A then f i*fresh else 0) +
        ((if i<pastEnd A P t then f i*old else 0)-(if i<t+1 then f i*old else 0)) := by
    unfold block
    by_cases a : i<t+1-A
    · simp [a,show i≠t by omega,show i<t+1 by omega,show i<t by omega,show i<pastEnd A P t by omega]
    by_cases b : i<t
    · simp [a,b,show i≠t by omega,show i<t+1 by omega,show t≥i by omega,
        show ¬t<i by omega,show i<pastEnd A P t by omega]
    by_cases c : i=t
    · subst i
      simp [a,show t<pastEnd A P t by omega]
    simp [a,b,c,show t<i by omega,show ¬i<t+1 by omega]
    split <;> simp
  rw [congrSum _ _ _ (fun i _ => p i),add,add,sub,sub,first (by omega),first (by omega),
    first (by omega),first high,first (by omega),total.eq_2 _ t,factor _ f fresh,
    factor _ f old,factor _ f old,Int.sub_mul]
  omega

def amount (A P t : Nat) (u old fresh : Int) : Int :=
  u+((P-A:Nat):Int)*old+((t+1-A:Nat):Int)*(fresh-old)

def spin (A t : Nat) (u old fresh : Int) : Int :=
  if t<A then (if t%2=0 then u-old else -u)
  else ((min (t+1-A) A%2:Nat):Int)*fresh

theorem mass (a0 : 0<A) (room : A≤P) (short : t<P)
    (u old fresh : Int) :
    total P (block A P t u old fresh)=amount A P t u old fresh := by
  have h := component a0 room short u old fresh (fun _ => 1)
  simp only [Int.one_mul,flat,Int.mul_one] at h
  have len : (pastEnd A P t:Int)-((t+1:Nat):Int)=((P-A:Nat):Int)-((t+1-A:Nat):Int) := by
    unfold pastEnd; omega
  rw [h,len,amount,Int.mul_sub,Int.sub_mul]
  omega

theorem oscillatory (a0 : 0<A) (even : A%2=0) (room : 2*A≤P) (short : t<P)
    (u old fresh : Int) :
    total P (fun k => mask A k*block A P t u old fresh k)=spin A t u old fresh := by
  have bound : A≤pastEnd A P t := by unfold pastEnd; omega
  rw [component a0 (by omega) short,clip,clip,clip,Nat.min_eq_right bound,even,spin]
  by_cases h : t<A
  · rw [if_pos h,mask,if_pos h,show t+1-A=0 by omega,Nat.min_eq_left (show t+1≤A by omega),signed]
    split
    · simp [show (t+1)%2=1 by omega,Int.sub_eq_add_neg]
    simp [show (t+1)%2=0 by omega]
  rw [if_neg h,mask,if_neg h,Nat.min_eq_right (show A≤t+1 by omega),even]
  simp

theorem squared (a0 : 0<A) (room : A≤P) (short : t<P)
    (u old fresh : Int) :
    total P (fun k => block A P t u old fresh k*block A P t u old fresh k)=
      amount A P t (u*u) (old*old) (fresh*fresh) := by
  rw [←mass a0 room short]
  apply congrSum
  intro i _
  unfold block
  split <;> first | rfl | skip
  split <;> first | rfl | skip
  split <;> simp

theorem product (a0 : 0<A) (even : A%2=0) (room : 2*A≤P) (short : t<P)
    (u old fresh v z : Int) :
    total P (fun k => block A P t u old fresh k*(v+mask A k*z))=
      amount A P t u old fresh*v+spin A t u old fresh*z := by
  have eq (x y : Int) : x*(v+y*z)=x*v+y*x*z := by
    rw [Int.mul_add,←Int.mul_assoc x y z,Int.mul_comm x y]
  simp only [eq]
  rw [add,factor,factor,mass a0 (by omega) short,oscillatory a0 even room short]

#print axioms product
#print axioms squared
end Carrier
