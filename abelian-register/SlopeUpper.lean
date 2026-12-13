import ChipFrontier

/-! A common divisor of 29 with the last k lane outputs clipped to 7. -/
namespace Slope

theorem blockCount (a b u v : Nat) :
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

theorem clippedMany (t k : Nat) (hk : k≤t) :
    Register.Feasible t 255 (14*t+12*k) (8*t+1-k) := by
  let a := t-k
  have lanes : a+k=t := Nat.sub_add_cancel hk
  let c := fun i => if i<a then 8 else 7
  let e := fun i => if i<a then 28 else 52
  have caps : Counting.count t c = a*8+k*7 := lanes ▸ blockCount a k 8 7
  have residuals : Counting.count t e = a*28+k*52 := lanes ▸ blockCount a k 28 52
  refine Register.implements ⟨by omega,_,_,ChipFrontier.clippedProtocol t 255 29 _ _ c e
    (by decide) ?_ (by omega) (by omega)⟩
  intro i _
  by_cases cut : i<a <;> simp [c,e,cut]

theorem clippedFamily (t : Nat) (ht : 1≤t) :
    Register.Feasible t 255 (14*t+12) (8*t) := by
  simpa only [Nat.mul_one,Nat.add_sub_cancel] using clippedMany t 1 ht

#print axioms clippedMany
#print axioms clippedFamily
end Slope
