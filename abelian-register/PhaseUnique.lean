import PhaseExact

namespace Slope
open UniqueSum UniqueSum.Group
variable {N r : Nat} {G : Type} [Group G] {d d' : G} {f : Nat → G} {h k : Nat}

private theorem testOrigin (wide : r+1≤N) (small : h≤r)
    (form : ∀ x, x≤N → f x = mul d ((x+h)/(r+1))+f 0) :
    f (r+1)=d+f 0 := by
  have div : (r+1+h)/(r+1)=1 := by
    rw [Nat.add_div_left _ (by omega),Nat.div_eq_of_lt (by omega : h<r+1)]
  simpa only [div,mul,RegisterLower.rightZero] using form _ wide

private theorem orderedPhase (wide : r+1≤N) (nz : d≠0) (small : k≤r)
    (left : ∀ x, x≤N → f x=mul d ((x+h)/(r+1))+f 0)
    (right : ∀ x, x≤N → f x=mul d ((x+k)/(r+1))+f 0) : k≤h := by
  apply Nat.le_of_not_gt
  intro less
  let i := r+1-k
  have eq : i+k=r+1 := by unfold i; omega
  have a := left i (by omega)
  have b := right i (by omega)
  rw [Nat.div_eq_of_lt (by omega : i+h<r+1),mul,zero_add] at a
  rw [eq,Nat.div_self (by omega),mul,mul,RegisterLower.rightZero] at b
  exact nz (cancelR _ _ _ (b.symm.trans (a.trans (zero_add _).symm)))

/-- The generator and threshold can be recovered uniquely from any one
    complete table, as soon as a nonzero increment is observable. -/
theorem phaseUnique (wide : r+1≤N) (nz : d≠0) (small : h≤r) (other : k≤r)
    (left : ∀ x, x≤N → f x=mul d ((x+h)/(r+1))+f 0)
    (right : ∀ x, x≤N → f x=mul d' ((x+k)/(r+1))+f 0) : d=d' ∧ h=k := by
  have same : d=d' := cancelR _ _ _ ((testOrigin wide small left).symm.trans
    (testOrigin wide other right))
  subst d'
  exact ⟨rfl,Nat.le_antisymm (orderedPhase wide nz small right left)
    (orderedPhase wide nz other left right)⟩

#print axioms phaseUnique
end Slope
