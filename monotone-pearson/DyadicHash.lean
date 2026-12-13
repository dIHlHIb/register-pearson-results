import Std

/-! Multiply, truncate, then reduce. Every true pair goes to exactly
    one of two slots. A spurious pair forces a short circular residue
    for the difference of its sum and the target. No randomness is
    needed in these deterministic statements. -/
namespace DyadicHash

def H (a D M x : Nat) := (a*x/D)%M

def Hit (a D M i j t : Nat) :=
  (H a D M i+H a D M j)%M=H a D M t ∨
  (H a D M i+H a D M j+1)%M=H a D M t

variable {a D M i j t : Nat}

theorem disjoint (z : Nat) (mp : 2≤M) : z%M≠(z+1)%M := by
  have lo := Nat.mod_lt z (by omega : 0<M)
  have eq := Nat.mod_add_mod_eq (a:=z) (b:=1) (c:=M)
  rw [Nat.mod_eq_of_lt (by omega : 1<M)] at eq
  split at eq <;> omega

theorem carry (x y : Nat) (dp : 0<D) :
    x/D+y/D=(x+y)/D ∨ x/D+y/D+1=(x+y)/D := by
  have h := Nat.mod_add_mod_eq (a:=x) (b:=y) (c:=D)
  have ax := Nat.div_add_mod x D
  have ay := Nat.div_add_mod y D
  have az := Nat.div_add_mod (x+y) D
  split at h
  · left
    apply Nat.eq_of_mul_eq_mul_left dp
    rw [Nat.mul_add]
    omega
  · right
    apply Nat.eq_of_mul_eq_mul_left dp
    rw [Nat.mul_succ,Nat.mul_add]
    omega

theorem always (dp : 0<D) (a M i j : Nat) : Hit a D M i j (i+j) := by
  unfold Hit H
  rw [Nat.mul_add a i j,←Nat.add_mod (a*i/D) (a*j/D) M]
  rw [show ((a*i/D)%M+(a*j/D)%M+1)%M=((a*i/D+a*j/D)+1)%M by
    rw [←Nat.mod_add_mod (_+_) M 1,←Nat.mod_add_mod (a*i/D+a*j/D) M 1,
      ←Nat.add_mod (a*i/D) (a*j/D) M]]
  rcases carry (a*i) (a*j) dp with c|c
  · left; rw [c]
  · right; rw [c]

theorem exactHit (dp : 0<D) (mp : 2≤M) (same : i+j=t) :
    let A := (H a D M i+H a D M j)%M=H a D M t
    let B := (H a D M i+H a D M j+1)%M=H a D M t
    (A ∧ ¬B) ∨ (B ∧ ¬A) := by
  subst t
  have distinct := disjoint (H a D M i+H a D M j) mp
  rcases always dp a M i j with c|c
  · exact Or.inl ⟨c,fun d => distinct (c.trans d.symm)⟩
  · exact Or.inr ⟨c,fun d => distinct (d.trans c.symm)⟩

theorem adjacent (dp : 0<D) (hit : Hit a D M i j t) :
    ∃ e f : Nat, e≤1 ∧ f≤1 ∧ (H a D M (i+j)+e)%M=(H a D M t+f)%M := by
  rcases always dp a M i j with left|left <;> rcases hit with right|right
  · exact ⟨0,0,by decide,by decide,by rw [←left,←right]⟩
  · exact ⟨1,0,by decide,by decide,by simp only [←left,←right,Nat.mod_add_mod,Nat.add_zero,Nat.mod_mod]⟩
  · exact ⟨0,1,by decide,by decide,by simp only [←left,←right,Nat.mod_add_mod,Nat.add_zero,Nat.mod_mod]⟩
  · exact ⟨0,0,by decide,by decide,by rw [←left,←right]⟩

private theorem cancelMod {x y z P : Nat} (pp : 0<P)
    (eq : (x+y)%P=(x+z)%P) : y%P=z%P := by
  have q := Nat.mod_add_mod_eq (a:=x) (b:=y) (c:=P)
  have r := Nat.mod_add_mod_eq (a:=x) (b:=z) (c:=P)
  have yl := Nat.mod_lt y pp
  have zl := Nat.mod_lt z pp
  split at q <;> split at r <;> omega

private theorem ordered {x y e f : Nat} (dp : 0<D) (mp : 2≤M) (le : y≤x)
    (ep : e≤1) (fp : f≤1) (eq : (H a D M x+e)%M=(H a D M y+f)%M) :
    a*(x-y)%(M*D)<2*D ∨ M*D<a*(x-y)%(M*D)+2*D := by
  let P := M*D
  let u := (a*y)%D+e*D
  let v := (a*x)%D+f*D
  have base : 2*D≤P := Nat.mul_le_mul_right D mp
  have pp : 0<P := by omega
  have small (z w : Nat) (wp : w≤1) : z%D+w*D<2*D := by
    have b := Nat.mul_le_mul_right D wp
    have := Nat.mod_lt z dp
    rw [Nat.one_mul] at b
    omega
  have us : u<2*D := small _ _ ep
  have vs : v<2*D := small _ _ fp
  have rel : (a*x+u)%P=(a*y+v)%P := by
    have xeq : a*x+u=(a*x/D+e)*D+((a*x)%D+(a*y)%D) := by
      have := Nat.div_add_mod (a*x) D
      rw [Nat.mul_comm D] at this
      unfold u
      rw [Nat.add_mul]
      omega
    have yeq : a*y+v=(a*y/D+f)*D+((a*x)%D+(a*y)%D) := by
      have := Nat.div_add_mod (a*y) D
      rw [Nat.mul_comm D] at this
      unfold v
      rw [Nat.add_mul]
      omega
    unfold H at eq
    rw [Nat.mod_add_mod,Nat.mod_add_mod] at eq
    unfold P
    rw [xeq,yeq,←Nat.mod_add_mod ((_+e)*D),←Nat.mod_add_mod ((_+f)*D),
      Nat.mul_mod_mul_right,Nat.mul_mod_mul_right,eq]
  rw [show a*x+u=a*y+(a*(x-y)+u) by rw [←Nat.add_assoc (a*y) (a*(x-y)) u,←Nat.mul_add a y (x-y),
      Nat.add_sub_of_le le]] at rel
  have get := cancelMod pp rel
  rw [←Nat.mod_add_mod (a*(x-y)) P u,Nat.mod_eq_of_lt (by omega : v<P)] at get
  change a*(x-y)%P<2*D ∨ P<a*(x-y)%P+2*D
  by_cases early : a*(x-y)%P+u<P
  · rw [Nat.mod_eq_of_lt early] at get
    omega
  · omega

theorem falseHit (dp : 0<D) (mp : 2≤M) (diff : i+j≠t) (hit : Hit a D M i j t) :
    let u := i+j-t+(t-(i+j))
    let z := a*u%(M*D)
    0<u ∧ (z<2*D ∨ M*D<z+2*D) := by
  obtain ⟨e,f,ep,fp,eq⟩ := adjacent dp hit
  dsimp only
  constructor
  · omega
  · by_cases le : t≤i+j
    · rw [Nat.sub_eq_zero_of_le le,Nat.add_zero]
      exact ordered dp mp le ep fp eq
    · have lt : i+j≤t := by omega
      rw [Nat.sub_eq_zero_of_le lt,Nat.zero_add]
      exact ordered dp mp lt fp ep eq.symm

#print axioms disjoint
#print axioms carry
#print axioms exactHit
#print axioms adjacent
#print axioms falseHit
end DyadicHash
