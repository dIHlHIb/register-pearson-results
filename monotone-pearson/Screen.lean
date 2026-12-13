import BlockError
import StrictSandwich
namespace Screen
open BlockError
abbrev Seq := Nat → Int

def trend (i : Nat) : Int := 4*i
def residual (x : Seq) : Seq := fun i => x i-trend i
def ok (x : Seq) := ∀ i, 3≤x (i+1)-x i ∧ x (i+1)-x i≤5

private theorem subTotal (n : Nat) (f g : Seq) :
    total n (fun i => f i-g i)=total n f-total n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total,ih]; omega

private theorem mulTotal (n : Nat) (c : Int) (f : Seq) :
    total n (fun i => c*f i)=c*total n f := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total,ih,Int.mul_add]

private theorem point (x y z q s : Int) :
    s*(x*y)-(x*(s*z+q)+z*(s*y-(s*z+q)))=s*((x-z)*(y-z))-q*(x-z) := by
  simp only [Int.sub_mul,Int.mul_sub,Int.add_mul,Int.mul_add,Int.mul_assoc,
    Int.mul_left_comm,Int.mul_comm]
  omega

def part (n a : Nat) (s : Int) (x y : Seq) :=
  let q := (a:Int)*total n (residual y)
  total n (fun i =>
    let y' := s*trend i+q
    x i*y'+trend i*(s*y i-y'))

theorem oneBlock (n a : Nat) (s : Int) (factor : s=(a:Int)*(n:Int))
    (x y : Seq) (hx : ok x) (hy : ok y) :
    let gap := s*total n (fun i => x i*y i)-part n a s x y;
    -(s*weight n) ≤ 12*gap ∧ 12*gap ≤ s*weight n := by
  intro gap
  have small (z : Seq) (h : ok z) : gentle n (residual z) := by
    intro i _
    have := h i
    unfold residual trend
    omega
  have bound := residualBound n _ _ (small x hx) (small y hy)
  let q := (a:Int)*total n (residual y)
  have sum := congrArg (total n) (funext (fun i => point (x i) (y i) (trend i) q s))
  rw [subTotal,mulTotal,subTotal,mulTotal,mulTotal] at sum
  have identity : gap=(a:Int)*cov n (residual x) (residual y) := by
    change gap=s*total n (fun i => residual x i*residual y i)-q*total n (residual x) at sum
    rw [sum,factor]
    unfold cov q
    simp only [Int.mul_sub,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  have lo := Int.mul_le_mul_of_nonneg_left (show -((n:Int)*weight n)≤
    12*cov n (residual x) (residual y) by omega) (Int.ofNat_nonneg a)
  have hi := Int.mul_le_mul_of_nonneg_left (show 12*cov n (residual x) (residual y)≤
    (n:Int)*weight n by omega) (Int.ofNat_nonneg a)
  rw [identity,factor]
  simp only [Int.mul_neg,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at lo hi ⊢
  omega

def move (x : Seq) (n : Nat) : Seq := fun i => x (n+i)
def volume : List (Nat × Nat) → Int
  | [] => 0
  | (n,_)::bs => weight n+volume bs
def size : List (Nat × Nat) → Nat
  | [] => 0
  | (n,_)::bs => n+size bs
def proxy (s : Int) : List (Nat × Nat) → Seq → Seq → Int
  | [],_,_ => 0
  | (n,a)::bs,x,y => part n a s x y + proxy s bs (move x n) (move y n)
def scaleOK (s : Int) (bs : List (Nat × Nat)) :=
  ∀ p ∈ bs, s=(p.2:Int)*(p.1:Int)

private theorem split (n k : Nat) (x y : Seq) :
    total (n+k) (fun i => x i*y i)=total n (fun i => x i*y i)+
    total k (fun i => move x n i*move y n i) := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [← Nat.add_assoc, total,ih,total]
    unfold move; omega

theorem many (bs : List (Nat × Nat)) (s : Int) (sc : scaleOK s bs)
    (x y : Seq) (hx : ok x) (hy : ok y) :
    let gap := s*total (size bs) (fun i => x i*y i) - proxy s bs x y;
    -(s*volume bs) ≤ 12*gap ∧ 12*gap≤s*volume bs := by
  induction bs generalizing x y with
  | nil => simp [size,total,volume,proxy]
  | cons p bs ih =>
    obtain ⟨n,a⟩ := p
    have moveOK (z : Seq) (h : ok z) : ok (move z n) := by
      intro i; exact h (n+i)
    have rest := ih (fun p hp => sc p (by simp [hp])) _ _ (moveOK x hx) (moveOK y hy)
    have first := oneBlock n a s (sc (n,a) (by simp)) x y hx hy
    simp only [size,proxy,volume,split,Int.mul_add]
    dsimp only at first rest
    omega

#print axioms oneBlock
#print axioms many
theorem certified (bs : List (Nat × Nat)) (s p q : Int) (hs : 0<s) (sc : scaleOK s bs)
    (x y : Seq) (hx : ok x) (hy : ok y) :
    let n := size bs
    let X := cov n x x
    let Y := cov n y y
    let c := cov n x y
    let v := 12*((n:Int)*proxy s bs x y-s*(total n x*total n y))
    let delta := (n:Int)*(s*volume bs)
    (PearsonGate.passes (12*s*p) q X Y (v-delta) → PearsonGate.passes p q X Y c) ∧
    (PearsonGate.passes p q X Y c → PearsonGate.passes (12*s*p) q X Y (v+delta)) := by
  intro n X Y c v delta
  have h := many bs s sc x y hx hy
  have lo := Int.mul_le_mul_of_nonneg_left h.1 (Int.ofNat_nonneg n)
  have hi := Int.mul_le_mul_of_nonneg_left h.2 (Int.ofNat_nonneg n)
  have gap : 12*s*c-v = (n:Int)*(12*(s*total n (fun i => x i*y i)-proxy s bs x y)) := by
    unfold c v cov
    simp only [Int.mul_sub,Int.mul_left_comm,Int.mul_comm,Int.mul_assoc]
    omega
  apply StrictSandwich.sandwich _ _ _ _ _ v delta _ (by omega)
  · rw [Int.mul_neg] at lo
    unfold delta
    unfold n at *
    omega
  · unfold delta
    unfold n at *
    omega

#print axioms certified
end Screen
