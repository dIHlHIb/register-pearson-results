import Corner
import ChipFrontier

/-! Cyclic witnesses for arbitrary alphabet corners, including the
infinite family in which the last quantization cell is full. -/
namespace Slope.Corner

private theorem blockCount (a b u v : Nat) :
    Counting.count (a+b) (fun i => if i<a then u else v)=a*u+b*v := by
  induction b with
  | zero =>
    simp only [Nat.add_zero,Nat.zero_mul]
    rw [← Counting.const]
    apply Nat.le_antisymm
    · exact Counting.mono _ _ _ (fun i hi => by simp [hi])
    · exact Counting.mono _ _ _ (fun i hi => by simp [hi])
  | succ b ih =>
    rw [Nat.add_succ,Counting.count,ih,if_neg (show ¬a+b<a by omega),Nat.succ_mul]
    omega

theorem upper {N : Nat} (p : Corner N) {t k D M : Nat} (hk : k≤t)
    (cap : p.c*t+1-k≤M) (err : p.r*t+p.jump*k≤2*D) : Register.Feasible t N D M := by
  let a := t-k
  have lanes : a+k=t := Nat.sub_add_cancel hk
  let c := fun i => if i<a then p.c else p.c-1
  let e := fun i => if i<a then p.r else p.r+p.jump
  have half (v : Nat) : v*(p.c-1)+v=v*p.c := by
    rw [← Nat.mul_succ,show (p.c-1).succ=p.c by have := p.levels; omega]
  have sizes : Counting.count t c+k=p.c*t := by
    change Counting.count t (fun i => if i<a then p.c else p.c-1)+k=_
    rw [← lanes,blockCount,Nat.add_assoc,half,Nat.mul_comm p.c,Nat.add_mul]
  have costs : Counting.count t e=p.r*t+p.jump*k := by
    change Counting.count t (fun i => if i<a then p.r else p.r+p.jump)=_
    rw [← lanes,blockCount,Nat.mul_add,Nat.mul_add]
    simp only [Nat.mul_comm,Nat.add_assoc]
  have normal : N≤(p.r+1)*p.c+p.r := by have := p.factor; have := p.fits; omega
  have clipped : N≤(p.r+1)*(p.c-1)+(p.r+p.jump) := by
    have := half (p.r+1)
    have := p.factor
    omega
  refine Register.implements ⟨by omega,_,_,ChipFrontier.clippedProtocol t N (p.r+1) D M c e
    (by omega) ?_ (by omega) (by omega)⟩
  intro i _
  by_cases h : i<a <;> simp [c,e,h,normal,clipped]

private theorem cross {x y a b : Nat} (xy : x≤y) (ab : a≤b) :
    x*b+y*a≤x*a+y*b := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le xy
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le ab
  simp only [Nat.mul_add,Nat.add_mul]
  omega

/-- Integer supporting line for a rectangle of area g*z. -/
private theorem tangent {x y g z : Nat} (area : g*z≤x*y) : g*z+g*z≤x*z+g*y := by
  by_cases xs : x≤g
  · by_cases ys : y≤z
    · have := Nat.mul_le_mul_left x ys
      have := Nat.mul_le_mul_right y xs
      omega
    · have := cross xs (show z≤y by omega)
      omega
  · by_cases ys : y≤z
    · have := cross (show g≤x by omega) ys
      omega
    · have := Nat.mul_le_mul_right z (show g≤x by omega)
      have := Nat.mul_le_mul_left g (show z≤y by omega)
      omega

/-- For N+1=g*(c+1), the levels are c, the cell width is g, and a clipped
lane contributes an extra g to the maximum residual. -/
def rectangle (c g : Nat) (hc : 2≤c) (hg : 1≤g) : Corner (g*(c+1)-1) where
  c := c
  r := g-1
  jump := g
  a := c+1
  b := g
  levels := hc
  factor := by
    have area := Nat.mul_pos hg (show 0<c+1 by omega)
    rw [Nat.sub_add_cancel hg,Nat.sub_add_cancel (by omega),Nat.mul_succ]
  positive := hg
  fits := by rw [Nat.sub_add_cancel hg]; exact Nat.le_refl _
  apos := by omega
  bpos := hg
  cheap := by rw [Nat.succ_mul]; omega
  support := by
    intro j _
    let n := g*(c+1)-1
    let q := n/(j+1)
    have pos := Nat.mul_pos hg (show 0<c+1 by omega)
    have area : g*(c+1)≤(j+1)*(q+1) := by
      have qr := Nat.div_add_mod n (j+1)
      have rem := Nat.mod_lt n (show 0<j+1 by omega)
      change (j+1)*q+n%(j+1)=n at qr
      rw [Nat.mul_succ (j+1) q]
      dsimp [n] at qr rem
      omega
    have line := tangent area
    have horizontal : (c+1)*(g-1)+(c+1)=g*(c+1) := by
      rw [← Nat.mul_succ,show (g-1).succ=g by omega,Nat.mul_comm]
    have vertical : g*c+g=g*(c+1) := (Nat.mul_succ ..).symm
    rw [Nat.succ_mul j (c+1),Nat.mul_succ g q] at line
    change (c+1)*(g-1)+g*c≤(c+1)*j+g*q
    rw [Nat.mul_comm (c+1) j]
    omega

#print axioms upper
#print axioms rectangle
end Slope.Corner
