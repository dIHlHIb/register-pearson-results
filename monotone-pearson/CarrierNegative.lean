import CarrierCertificate

namespace Carrier
open CorrelationKernel BlockError MarginRaw PieceSigns
variable {x y : Seq} {W n k : Nat}

def invert (x : Seq) : Seq := fun i => -x i

theorem sameCuts (part : Pieces x n k) : Pieces (invert x) n k := by
  obtain ⟨c,h,f⟩ := part
  exact ⟨c,h,fun i l u ne => f i l u (fun e => ne (congrArg Neg.neg e))⟩

private theorem negSum (x : Seq) (n : Nat) : total n (invert x)= -total n x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total,total,ih]; unfold invert; omega

theorem negCov (x y : Seq) (W : Nat) : cov W x (invert y)= -cov W x y := by
  have e : (fun i => x i*invert y i)=invert (fun i => x i*y i) := by
    funext i
    exact Int.mul_neg _ _
  rw [cov,cov,e,negSum,negSum,Int.mul_neg,Int.mul_neg]
  omega

theorem sameNorm (x : Seq) (W : Nat) : cov W (invert x) (invert x)=cov W x x := by
  have e : (fun i => invert x i*invert x i)=(fun i => x i*x i) := by
    funext i
    exact Int.neg_mul_neg _ _
  rw [cov,cov,e,negSum,Int.neg_mul_neg]

def negative (x y : Seq) (W : Nat) (p q : Int) (i : Nat) :=
  MarginGap.belowZero p q (energy x y W i) (6*cov W (shift x i) y)

theorem complement {s t : Nat → Bool} (same : ∀ i, i≤n → t i=(!s i))
    (a : s 0=true) (b : s n=true) : runs n t+1=runs n s := by
  have eq : switches n t=switches n s := by
    clear b
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [switches,switches,ih (fun i h => same i (by omega)),same n (by omega),same _ (by omega)]
      cases s n <;> cases s (n+1) <;> rfl
  have l := runCount n t
  have r := runCount n s
  rw [eq,same _ (by omega),same _ (by omega),a,b] at l
  rw [a,b] at r
  simp at l r
  omega

namespace Data
variable (d : Data) {p q : Int} {G : Nat}

theorem negativeCount (fit : d.Fits) (rp : 0<d.rounds)
    (gp : 0<G) (pp : 0<p) (qp : 0<q) (side : q≤G*p)
    (guard : ∀ j, j<d.rounds → d.Guard G p q j) :
    let n := d.rounds*d.period-1
    runs n (negative d.text (invert d.template) d.width p q)=d.rounds*(d.phases/2) ∧
    ∀ i, i≤n → MarginGap.Gap G p q (energy d.text (invert d.template) d.width i)
      (-(6*cov d.width (shift d.text i) (invert d.template))) := by
  intro n
  have a := fit.large
  have b := fit.some
  have pos : 0<d.period := by omega
  have len := Nat.mul_pos rp pos
  obtain ⟨count,sep,norm⟩ := d.attain fit rp gp (by omega) qp side guard
  have mirror (i) : energy d.text (invert d.template) d.width i=energy d.text d.template d.width i :=
    by rw [energy,energy,sameNorm]
  have flip (i) (hi : i≤n) : negative d.text (invert d.template) d.width p q i=
      (!accepted d.text d.template d.width p q i) := by
    have vp := Int.mul_pos (norm i (by unfold n at hi; omega)).1 fit.positive
    rw [negative,accepted,mirror,negCov,Int.mul_neg]
    exact MarginGap.flip (by omega) (by omega) qp vp (sep i hi)
  constructor
  · have start : accepted d.text d.template d.width p q 0=true := by
      have h := (d.check fit rp pos (by omega) (by omega) qp side (guard 0 rp)).2.2.2
      simpa [valley,accepted] using h
    have stop : accepted d.text d.template d.width p q n=true := by
      have h := (d.check fit (show d.rounds-1<d.rounds by omega)
        (show d.period-1<d.period by omega) (by omega) (by omega) qp side (guard _ (by omega))).2.2.2
      have last : (d.rounds-1)*d.period+(d.period-1)=n := by
        have t := Nat.succ_mul (d.rounds-1) d.period
        rw [show (d.rounds-1).succ=d.rounds by omega] at t
        unfold n; omega
      have v : d.valley (d.period-1)=false := by simp [valley,show ¬d.period-1<d.phases by omega]
      rw [last,v] at h
      exact h
    exact Nat.add_right_cancel ((complement flip start stop).trans count)
  intro i hi
  rw [mirror,negCov,Int.mul_neg,Int.neg_neg]
  exact sep i hi

#print axioms negativeCount
#print axioms sameCuts
end Data
end Carrier
