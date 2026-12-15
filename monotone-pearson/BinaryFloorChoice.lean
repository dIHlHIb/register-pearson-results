import BinaryChoice
namespace BinaryPearson
open Coherent CorrelationKernel MarginRaw BlockError Carrier PieceSigns PatternBound PatternBound.Bounded
variable {r s W g J a m q i j n k P L d T b : Nat} {U A B : Int} {x y : Seq}

/-- D is the squared diameter and M an imposed energy floor after scaling. -/
def FloorTarget (r s W g J D M k : Nat) :=
  Target r s W g J k ∨ r*r*(g*g*D)≤k*M ∨ r*r*s*(g*g*D)≤k*k*M

theorem allocateFloor {D M : Nat}
    (rp : 0<r) (sp : 0<s) (wp : 0<W) (gp : 0<g) (jp : 0<J)
    (dp : 0<D) (mp : 0<M) (x : M≤r*(g*g*D)) (y : M≤s*(g*g*D)) (w : M≤W) :
    ∃ a m q, 0<a ∧ 0<m ∧ 0<q ∧ q≤a ∧ a≤r ∧ q*m≤2*s ∧ a*m≤W ∧
    a*m≤q*(g*g) ∧ a*(m*m)≤q*(g*g*(J*J)) ∧ M*m≤q*(g*g*D) ∧
    FloorTarget r s W g J D M (2*(a*m)) := by
  obtain ⟨a,n,b,same,ns,ap,np,bp,ba,ar,bn,aw,ab,aj,tgt⟩ := allocating rp sp wp gp jp
  let B := g*g*D
  have p : 0<B := Nat.mul_pos (Nat.mul_pos gp gp) dp
  have l : M≤a*B := by
    have t := Nat.le_mul_of_pos_right a p
    have sg := Nat.le_mul_of_pos_right s (Nat.mul_pos gp gp)
    by_cases c : a=r
    · rw [c]; exact x
    by_cases d : a=W
    · omega
    have e : a=s*(g*g) := by omega
    exact Nat.le_trans y (Nat.mul_le_mul_right _ (by omega))
  let ok := fun m => M*m≤a*B ∧ M*m*m≤s*B
  have easy : ok 1 := by simpa [ok] using And.intro l y
  obtain ⟨m,v,mn,⟨h₁,h₂⟩,last⟩ := selectCap _ n np easy
  obtain ⟨q,z,qa,qm,c⟩ := quota p (Nat.le_trans mn ns) h₁ h₂ (Nat.mul_pos mp v)
  have bm := Nat.le_trans (Nat.mul_le_mul_left b mn) bn
  refine ⟨a,m,max b q,ap,v,by omega,by omega,ar,?_,
    Nat.le_trans (Nat.mul_le_mul_left a mn) aw,?_,?_,?_,?_⟩
  · rcases Nat.le_total b q with r|r
    · rwa [Nat.max_eq_right r]
    rwa [Nat.max_eq_left r]
  · exact Nat.le_trans (Nat.mul_le_mul_left a mn)
      (Nat.le_trans ab (Nat.mul_le_mul_right _ (Nat.le_max_left _ _)))
  · exact Nat.le_trans (Nat.mul_le_mul_left a (Nat.mul_le_mul mn mn))
      (Nat.le_trans aj (Nat.mul_le_mul_right _ (Nat.le_max_left _ _)))
  · exact Nat.le_trans c (Nat.mul_le_mul_right _ (Nat.le_max_right _ _))
  rcases last with e|e
  · rw [e]; exact .inl tgt
  by_cases eq : a=r
  · clear same
    subst a
    have lim := Nat.mul_le_mul_left r (show m+1≤2*m by omega)
    rw [Nat.mul_left_comm r 2] at lim
    unfold ok at e
    right
    by_cases u : M*(m+1)≤r*B
    · right
      have h := Nat.mul_le_mul_left (r*r) (show s*B≤M*(m+1)*(m+1) by omega)
      have v' := Nat.mul_le_mul_right M (Nat.mul_le_mul lim lim)
      unfold B at h
      exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
        (Nat.le_trans h (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) v'))
    left
    have h := Nat.mul_le_mul_left r (show r*B≤M*(m+1) by omega)
    have v' := Nat.mul_le_mul_right M lim
    unfold B at h
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
      (Nat.le_trans h (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) v'))
  left
  have ha := Nat.le_mul_of_pos_right a v
  unfold Target
  omega

#print axioms allocateFloor
end BinaryPearson
