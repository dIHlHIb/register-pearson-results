import ProductBound
import OneNecessary

/-! A shared (position-independent) encoder packs the quotient sum and
    the parity of three remainders into one ordinary cyclic register. -/
namespace ParityFamily
open Counting Register

def encode (B x : Nat) := x/2+B*(x%2)
def decode (B y : Nat) := 2*(y%B)+y/B+1

private theorem read (B q j : Nat) (small : q<B) :
    decode B ((q+B*j)%(2*B)) = 2*q+j%2+1 := by
  let z := q+B*(j%2)
  have bp : 0<B := by omega
  have bit := Nat.mul_le_mul_left B (show j%2≤1 by omega)
  rw [Nat.mul_one] at bit
  have fits : z<2*B := by unfold z; omega
  have write : q+B*j=z+(2*B)*(j/2) := by
    calc _ = q+B*(j%2+2*(j/2)) := by rw [Nat.mod_add_div]
         _ = _ := by unfold z; rw [Nat.mul_add]; simp only [Nat.add_assoc]; congr 2 <;> ac_rfl
  rw [write, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt fits]
  simp only [decode,z,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small,
    Nat.add_mul_div_left q (j%2) bp, Nat.div_eq_of_lt small, Nat.zero_add]

/-- One and the same table works for every sender, for every odd n=2l+1. -/
theorem uniformWorks (l : Nat) :
    DetUpper.Works 3 (2*l+1) 1 (2*(3*l+1)) (fun _ => encode (3*l+1)) (decode (3*l+1)) := by
  intro x fit
  let B := 3*l+1
  let q := count 3 (fun i => x i / 2)
  let j := count 3 (fun i => x i % 2)
  have xa := fit 0 (by decide)
  have xb := fit 1 (by decide)
  have xc := fit 2 (by decide)
  have bound : q < B := by unfold q B; simp only [count,Nat.zero_add]; omega
  have tiny : j ≤ 3 := by unfold j; simp only [count,Nat.zero_add]; omega
  have agg : count 3 (fun i => encode B (x i)) = q+B*j := by
    unfold encode
    rw [add,scale]
  have trueSum : count 3 x = 2*q+j := by
    unfold j q
    simp only [count,Nat.zero_add]
    omega
  change count 3 x ≤ decode B ((count 3 (fun i => encode B (x i)))%(2*B))+1 ∧
    decode B ((count 3 (fun i => encode B (x i)))%(2*B)) ≤ count 3 x + 1
  rw [agg,read B q j bound,trueSum]
  omega

theorem common (n w : Nat) (hn : 3≤n) (eq : 3*n=2^w+1) :
    ∃ B, 2*B=2^w ∧ DetUpper.Works 3 n 1 (2^w) (fun _ => encode B) (decode B) := by
  cases w with
  | zero => simp only [Nat.pow_zero] at eq; omega
  | succ w =>
    rw [Nat.pow_succ] at eq ⊢
    let l := n/2
    have odd : 2*l+1=n := by unfold l; omega
    have order : 2*(3*l+1)=2^w*2 := by omega
    refine ⟨3*l+1,order,?_⟩
    have p := uniformWorks l
    rwa [odd,order] at p

/-- The register takes w bits, and fewer than w bits cannot work. -/
theorem optimalWidth (n w : Nat) (hn : 3≤n) (eq : 3*n=2^w+1) :
    Register.Feasible 3 n 1 (2^w) ∧ ∀ M, Register.Feasible 3 n 1 M → 2^w<2*M := by
  obtain ⟨B,_,ok⟩ := common n w hn eq
  refine ⟨Register.implements ⟨Nat.two_pow_pos w,_,_,ok⟩,?_⟩
  intro M good
  have product := ProductBound.lowerBound 3 n 1 M (by decide) good
  have positive := Register.nonempty good
  omega

/-- Odd widths 3,5,7,... give n=3,11,43,... by n ↦ 4n−1. -/
theorem family (k : Nat) : ∃ n, 3≤n ∧ 3*n=2^(2*k+3)+1 := by
  induction k with
  | zero => exact ⟨3,by decide,by decide⟩
  | succ k ih =>
    obtain ⟨n,hn,eq⟩ := ih
    refine ⟨4*n-1,by omega,?_⟩
    rw [show 2*(k+1)+3=(2*k+3)+2 by omega, Nat.pow_add]
    omega

#print axioms uniformWorks
#print axioms common
#print axioms optimalWidth
#print axioms family
end ParityFamily
