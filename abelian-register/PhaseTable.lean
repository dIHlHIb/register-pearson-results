import PlateauCore

/-! A bounded forward increment over every short interval, and one exact
increment over each full block, force a single translated grid. -/
namespace Slope
open UniqueSum UniqueSum.Group
variable {N r : Nat} {G : Type} [Group G] {d : G} {f : Nat → G}

def Phase (N r : Nat) (d : G) (f : Nat → G) :=
  ∃ h : Nat, h≤r ∧ ∀ x, x≤N → f x=mul d ((x+h)/(r+1))+f 0

theorem phaseTable (wide : r+1≤N)
    (step : ∀ i j, i≤j → j≤N → j≤i+(r+1) → f j=f i ∨ f j=d+f i)
    (period : ∀ i, i+(r+1)≤N → f (i+(r+1))=d+f i)
    (two : d+d≠0) : Phase N r d f := by
  have nz : d≠0 := by intro eq; exact two (by rw [eq,zero_add])
  have far : f (r+1) = d+f 0 := by simpa using period 0 (by omega)
  obtain ⟨k,hit,first⟩ := RegisterLower.least (fun i => f i=d+f 0) (r+1) far
  have limit := first (r+1) far
  have pos : 0<k := by
    apply Nat.lt_of_not_ge
    intro z
    have eq : k=0 := by omega
    rw [eq] at hit
    exact nz (cancelR d 0 (f 0) (by rw [zero_add]; exact hit.symm))
  let h := r+1-k
  have hk : h+k = r+1 := Nat.sub_add_cancel limit
  refine ⟨h,by omega,?_⟩
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro fit
    by_cases small : x<r+1
    · have ends := step 0 x (Nat.zero_le x) fit (by omega)
      by_cases early : x<k
      · rw [Nat.div_eq_of_lt (by omega : x+h<r+1),mul,zero_add]
        exact ends.resolve_right (fun late => Nat.not_le_of_gt early (first x late))
      · have q : (x+h)/(r+1)=1 := by
          rw [show x+h=(r+1)*1+(x-k) by rw [Nat.mul_one]; omega,
            Nat.mul_add_div (Nat.zero_lt_succ r),Nat.div_eq_of_lt (by omega : x-k<r+1)]
        rw [q,mul,mul,RegisterLower.rightZero]
        rcases step k x (by omega) fit (by omega) with same|more
        · exact same.trans hit
        · rcases ends with eq|eq
          · rw [hit,←add_assoc,eq] at more
            exact False.elim (two (cancelR _ _ (f 0) (by rw [zero_add]; exact more.symm)))
          · exact eq
    · let y := x-(r+1)
      have xy : y+(r+1)=x := Nat.sub_add_cancel (by omega)
      have jump := period y (by omega)
      rw [xy,ih y (by omega) (by omega)] at jump
      have q : (x+h)/(r+1)=(y+h)/(r+1)+1 := by
        rw [show x+h=(r+1)*1+(y+h) by rw [Nat.mul_one]; omega,
          Nat.mul_add_div (Nat.zero_lt_succ r),Nat.add_comm 1]
      rwa [q,mul,add_assoc]

#print axioms phaseTable
end Slope
