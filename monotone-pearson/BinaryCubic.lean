import BinaryAlternation
namespace BinaryPearson
open Coherent CorrelationKernel MarginRaw BlockError Carrier PieceSigns PatternBound PatternBound.Bounded
variable {r s W g J a m q i j n k P L d T b : Nat} {U A B : Int} {x y : Seq}


open VariationBudget in
theorem accumulate (n : Nat) (f : Nat → Nat) (D : Nat)
    (bound : ∀ i, i<n → f i≤D*(2^i*2^i)) :
    let k := VariationBudget.total f n
    let s := VariationBudget.total (fun i => 2^i*f i) n
    k*k*k≤32*D*(s*s) := by
  let K := VariationBudget.total f n
  let S := VariationBudget.total (fun i => 2^i*f i) n
  intro k s
  change K*K*K≤32*D*(S*S)
  by_cases zero : K=0
  · simp [zero]
  have tails (i j) (len : i+j≤n) :
      2^i*VariationBudget.total (fun h => f (i+h)) j≤
        VariationBudget.total (fun h => 2^(i+h)*f (i+h)) j := by
    induction j with
    | zero => simp [VariationBudget.total]
    | succ j ih =>
      rw [VariationBudget.total,VariationBudget.total,Nat.mul_add]
      exact Nat.add_le_add (ih (by omega))
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))
  have low (i) (le : i≤n) : VariationBudget.total f i≤D*(2^i*2^i) := by
    induction i with
    | zero => simp [VariationBudget.total]
    | succ i ih =>
      have := ih (by omega)
      have := bound i (by omega)
      rw [VariationBudget.total,Nat.pow_succ,show D*(2^i*2*(2^i*2))=
        4*(D*(2^i*2^i)) by rw [show 4=2*2 by decide]; ac_rfl]
      omega
  have ex : ∃ i, i≤n ∧ 2^i*K≤2*S ∧ K≤8*D*(2^i*2^i) := by
    have u := tails 0 n (by omega)
    simp only [Nat.zero_add,Nat.pow_zero,Nat.one_mul] at u
    change K≤S at u
    suffices ∀ i, i≤n → 2^i*K≤2*S → ∃ j, j≤n ∧ 2^j*K≤2*S ∧ K≤8*D*(2^j*2^j) from
      this 0 (by omega) (by simp; omega)
    intro i le
    generalize h : n-i=l
    induction l generalizing i with
    | zero =>
      have : i=n := by omega
      subst i
      intro t
      have p := low n (by omega)
      change K≤_ at p
      exact ⟨n,by omega,t,by rw [Nat.mul_assoc]; omega⟩
    | succ l ih =>
      intro t
      by_cases b : 2^(i+1)*K≤2*S
      · exact ih (i+1) (by omega) (by omega) b
      let j := n-(i+1)
      have len : i+1+j=n := by unfold j; omega
      have p := tails (i+1) j (by omega)
      have e := ScaleWindow.split f (i+1) j
      have r := ScaleWindow.split (fun h => 2^h*f h) (i+1) j
      rw [len] at e r
      change K=_ at e
      change S=_ at r
      have l := Nat.lt_of_mul_lt_mul_left
        (show 2^(i+1)*(2*VariationBudget.total (fun h => f (i+1+h)) j)<2^(i+1)*K by
          rw [Nat.mul_left_comm]; omega)
      have v := low (i+1) (by omega)
      rw [Nat.pow_succ,show D*(2^i*2*(2^i*2))=4*D*(2^i*2^i) by
        rw [show 4=2*2 by decide]; ac_rfl] at v
      rw [Nat.mul_assoc 4 D] at v
      exact ⟨i,by omega,t,by rw [Nat.mul_assoc 8 D]; omega⟩
  obtain ⟨i,_,t,c⟩ := ex
  have p := Nat.mul_le_mul_right (K*K) c
  have v := Nat.mul_le_mul_left (8*D) (Nat.mul_le_mul t t)
  rw [show 32=8*2*2 by decide]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
    (Nat.le_trans p (Nat.le_trans (Nat.le_of_eq (by ac_rfl))
      (Nat.le_trans v (Nat.le_of_eq (by ac_rfl)))))


/-- The marks are counts of windows on the side with absolute correlation
at least 1/g. A mark in level i uses a window with norm at most twice
2^i and absolute unnormalized score at least 2^i/(2g). -/
theorem cubic (wp : 0<W) (yp : 0<cov W y y) (short : n+n≤W)
    (g t : Nat) (s : Nat → Nat → Bool)
    (mark : ∀ i, i<t → ∀ j, j<n+1 → s i j=true →
      varAt W x j≤4*level W i ∧ Pays W i (cov W y y) g (prodAt W x y j)) :
    let f := fun i => hits (s i) (n+1)
    let k := VariationBudget.total f t
    let u := VariationBudget.total (fun i => 2^i*f i) t
    k*k*k≤32*(173056*(g*g))*(u*u) :=
  accumulate t _ _ (fun i hi => popular wp yp short _ (mark i hi))
#print axioms accumulate
#print axioms cubic

end BinaryPearson
