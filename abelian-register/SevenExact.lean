import SlopeCover
import SevenSelect
import ChipFrontier

/-! At the 7t+1 threshold, a shift by five with k last positions
    capped at six is optimal even among arbitrary abelian protocols. -/
namespace Slope.Seven
open UniqueSum UniqueSum.Group Dual

private theorem lengthCert : Charge 255 3 14 198 (fun j => 1*j) := by
  set_option maxRecDepth 8192 in
    unfold Charge
    decide

private theorem stepCert : Charge 255 3 10 168 (steps 7 5) := by
  set_option maxRecDepth 8192 in
    unfold Charge
    decide

theorem test {t k D M : Nat} (pos : 0<k) (cap : M ≤ 7*t+1-k)
    (dense : 12*D+29*M ≤ 396*t+29)
    (many : 6*D+10*M+30*k ≤ 168*t+14)
    (ok : Register.Feasible t 255 D M) : 31*t+32*k ≤ 2*D := by
  have live := Register.nonempty ok
  obtain ⟨G,g,size,l,len,safe,v,r⟩ := witness ok
  obtain ⟨d,w,widths,vol,uses⟩ := Dual.lift (need:=6*k) safe r size lengthCert stepCert
    (by decide) (by omega) (by omega) (by omega)
  have room : 6*k≤helpers7 d l := uses
  have := lowerSix widths (by omega : w+k≤7*l.length) v room
  omega

theorem converse {t k D M : Nat} (cap : M ≤ 7*t+1-k)
    (range : 163*k ≤ 7*t+6) (ok : Register.Feasible t 255 D M) :
    31*t+32*k ≤ 2*D := by
  have live := Register.nonempty ok
  by_cases z : k=0
  · subst k
    obtain ⟨G,g,size,l,len,safe,v,r⟩ := witness ok
    have charge : 66*l.length ≤ total RowN.r l + 5*total q l := by
      suffices b : ∀ xs : List (Row G), 66*xs.length ≤ total RowN.r xs + 5*total q xs from b l
      intro xs
      induction xs with
      | nil => exact Nat.le_refl 0
      | cons a xs ih =>
        have := price a
        change 66*(xs.length+1) ≤ a.r+total RowN.r xs + 5*(q a+total q xs)
        omega
    have b := Nat.le_trans (baseGrow safe) (bound _)
    omega
  by_cases p : 31*t+32*k ≤ 2*D
  · exact p
  · exact test (by omega) cap (by omega) (by omega) ok

private theorem countBy (a b u v : Nat) :
    Counting.count (a+b) (fun i => if i<a then u else v) = a*u + b*v := by
  induction b with
  | zero =>
    have sub : ∀ i, i<a → (if i<a then u else v) = u := fun i hi => if_pos hi
    have upper := Counting.mono a (fun i => if i<a then u else v) (fun _ => u)
      (fun i hi => Nat.le_of_eq (sub i hi))
    have lower := Counting.mono a (fun _ => u) (fun i => if i<a then u else v)
      (fun i hi => Nat.le_of_eq (sub i hi).symm)
    simp only [Counting.const] at upper lower
    simpa using Nat.le_antisymm upper lower
  | succ b ih =>
    rw [Nat.add_succ,Counting.count,ih,if_neg (show ¬a+b<a by omega),Nat.succ_mul]
    omega

theorem shifted {t k D M : Nat} (hk : k≤t) (cap : 7*t+1-k≤M) (err : 31*t+32*k≤2*D) :
    Register.Feasible t 255 D M := by
  let a := t-k
  have lanes : a+k=t := Nat.sub_add_cancel hk
  let c := fun i => if i<a then 7 else 6
  let e := fun i => if i<a then 31 else 63
  have sizes : Counting.count t c = a*7+k*6 := lanes ▸ countBy a k 7 6
  have costs : Counting.count t e = a*31+k*63 := lanes ▸ countBy a k 31 63
  refine Register.implements ⟨by omega,_,_,ChipFrontier.clippedProtocol t 255 32 _ _ c e
    (by decide) ?_ (by omega) (by omega)⟩
  intro i _
  by_cases small : i<a <;> simp [c,e,small]

theorem exactRadius (t k D : Nat) (range : 163*k≤7*t+6) :
    Register.Feasible t 255 D (7*t+1-k) ↔ 31*t+32*k ≤ 2*D :=
  ⟨fun ok => converse (k:=k) (Nat.le_refl _) range ok,
   fun h => shifted (k:=k) (by omega) (by omega) h⟩

theorem exactStates (t k D : Nat) (range : 163*(k+1)≤7*t+6)
    (lo : 31*t+32*k ≤ 2*D) (hi : 2*D < 31*t+32*(k+1)) :
    Register.Optimal t 255 D (7*t+1-k) := by
  refine ⟨shifted (k:=k) (by omega) (by omega) lo,?_⟩
  intro M ok
  apply Nat.le_of_not_gt
  intro cost
  have b := converse (k:=k+1) (by omega : M≤7*t+1-(k+1)) range ok
  omega

theorem chip4096 : Register.Optimal 256 255 4096 1785 :=
  exactStates 256 8 4096 (by decide) (by decide) (by decide)

theorem chip1785 {D M : Nat} (hm : M≤1785) (ok : Register.Feasible 256 255 D M) :
    4096≤D := by
  have b := converse (k:=8) hm (by decide) ok
  omega

#print axioms test
#print axioms converse
#print axioms shifted
#print axioms exactRadius
#print axioms exactStates
#print axioms chip4096
#print axioms chip1785
end Slope.Seven
