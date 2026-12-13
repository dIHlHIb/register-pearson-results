import CornerUpper

/-! Quantitative strictness of a supporting price away from the selected
cell size, both for full rectangles and for the byte-valued instance. -/
namespace Slope

def StrictPrice (N c r A C E : Nat) : Prop :=
  0<A ∧ 0<E ∧ 2*E≤C ∧ ∀ j : Nat, j≤N →
    (j=r ∨ A*r+C*c+E≤A*j+C*(N/(j+1)))

private theorem strictCross {x y a b : Nat} (xy : x<y) (ab : a<b) :
    x*b+y*a<x*a+y*b := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show x+1≤y by omega)
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le (show a+1≤b by omega)
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
  omega

private theorem strictLine {g z x y : Nat} (pos : 0<z) (other : x≠g) (area : g*z≤x*y) :
    g*z+g*z<x*z+g*y := by
  by_cases xs : x<g
  · have ys : z<y := by
      apply Nat.lt_of_not_ge
      intro opposite
      have := Nat.mul_le_mul_left x opposite
      have := Nat.mul_lt_mul_of_pos_right xs pos
      omega
    have := strictCross xs ys
    omega
  · have xbig : g<x := by omega
    by_cases ys : y<z
    · have := strictCross xbig ys
      omega
    · have := Nat.mul_lt_mul_of_pos_right xbig pos
      have := Nat.mul_le_mul_left g (show z≤y by omega)
      omega

theorem tangentStrict {N c r : Nat} (hc : 2≤c) (rect : (r+1)*(c+1)=N+1) :
    StrictPrice N c r (2*(c+1)) (2*(r+1)) 1 := by
  refine ⟨by omega,by decide,by omega,?_⟩
  intro j _
  by_cases equal : j=r
  · exact Or.inl equal
  right
  let q := N/(j+1)
  have area : (r+1)*(c+1)≤(j+1)*(q+1) := by
    have qr := Nat.div_add_mod N (j+1)
    have rem := Nat.mod_lt N (show 0<j+1 by omega)
    change (j+1)*q+N%(j+1)=N at qr
    rw [Nat.mul_succ (j+1) q,rect]
    omega
  have strict := strictLine (show 0<c+1 by omega) (show j+1≠r+1 by omega) area
  have h : (c+1)*r+(c+1)=(r+1)*(c+1) := by rw [Nat.succ_mul r (c+1),Nat.mul_comm r]
  have v : (r+1)*c+(r+1)=(r+1)*(c+1) := (Nat.mul_succ ..).symm
  rw [Nat.succ_mul j (c+1),Nat.mul_succ (r+1) q,Nat.mul_comm j (c+1)] at strict
  change 2*(c+1)*r+2*(r+1)*c+1≤2*(c+1)*j+2*(r+1)*q
  simp only [Nat.mul_assoc]
  omega

theorem priceByte : StrictPrice 255 7 31 1 4 1 := by
  refine ⟨by decide,by decide,by decide,?_⟩
  have table : ∀ j : Fin 256, j.val=31 ∨
      1*31+4*7+1≤1*j.val+4*(255/(j.val+1)) := by
    set_option maxRecDepth 8192 in decide
  intro j hj
  exact table ⟨j,by omega⟩

#print axioms tangentStrict
#print axioms priceByte
end Slope
