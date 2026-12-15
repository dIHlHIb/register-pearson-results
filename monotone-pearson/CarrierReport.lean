import CarrierGuard
namespace Carrier
open Coherent CorrelationKernel BlockError MarginRaw PieceSigns
variable {A B P j k i m t r L W n S pad : Nat} {U h v z : Int} {x y a : Seq}

namespace Data
variable (d : Data)

theorem count {s : Nat → Bool} (fit : d.Fits) (rp : 0<d.rounds)
    (decisions : ∀ j, j<d.rounds → ∀ t, t<d.period → s (j*d.period+t)=(!d.valley t)) :
    runs (d.rounds*d.period-1) s=d.rounds*(d.phases/2)+1 := by
  have a := fit.even
  have b := fit.some
  have c := fit.large
  have next (j) (hj : j<d.rounds) (t) (ht : t+1<d.period) :
      runs (j*d.period+(t+1)) s=runs (j*d.period+t) s+
        (if t<d.phases ∧ t%2=1 then 1 else 0) := by
    rw [Nat.add_succ,runs,decisions j hj t (by omega),Nat.add_assoc (j*d.period) t 1,decisions j hj _ ht]
    by_cases h : t<d.phases ∧ t%2=1
    · have u : d.valley t=true := by simp [valley,h]
      have v : d.valley (t+1)=false := by simp [valley,show (t+1)%2≠1 by omega]
      rw [if_pos h,u,v]
      rfl
    have u : d.valley t=false := by simp [valley,h]
    rw [if_neg h,u]
    rfl
  have formula (j) (hj : j<d.rounds) (t) (ht : t<d.period) :
      runs (j*d.period+t) s=j*(d.phases/2)+1+min (t/2) (d.phases/2) := by
    induction j generalizing t with
    | zero =>
      induction t with
      | zero =>
        have zero := decisions 0 hj 0 ht
        have z : d.valley 0=false := by simp [valley]
        simp only [Nat.zero_mul,Nat.add_zero,z] at zero ⊢
        rw [runs,zero]
        change 1=0+1+min (0/2) (d.phases/2)
        omega
      | succ t ih =>
        rw [next 0 hj _ ht,ih (by omega)]
        split <;> omega
    | succ j ih =>
      induction t with
      | zero =>
        have bound : j<d.rounds := by omega
        have e := ih bound (d.period-1) (by omega)
        have prev := decisions j bound (d.period-1) (by omega)
        have now := decisions (j+1) hj 0 ht
        have no : d.valley (d.period-1)=false := by simp [valley,show ¬d.period-1<d.phases by omega]
        have eq : (j+1)*d.period+0=j*d.period+(d.period-1)+1 := by rw [Nat.succ_mul]; omega
        rw [eq] at now ⊢
        rw [runs,e,prev,no,now]
        change j*(d.phases/2)+1+min ((d.period-1)/2) (d.phases/2)+0=_
        rw [Nat.succ_mul]
        omega
      | succ t again =>
        rw [next _ hj _ ht,again (by omega)]
        split <;> omega
  have final := formula (d.rounds-1) (by omega) (d.period-1) (by omega)
  have len : d.rounds=d.rounds-1+1 := by omega
  have last : d.rounds*d.period-1=(d.rounds-1)*d.period+(d.period-1) := by
    conv => lhs; rw [len,Nat.succ_mul]
    omega
  rw [last,final]
  have mul := congrArg (fun x => x*(d.phases/2)) len
  dsimp only at mul
  rw [Nat.succ_mul] at mul
  omega

theorem attain {G : Nat} {p q : Int} (fit : d.Fits) (rp : 0<d.rounds)
    (gp : 0<G) (pp : 0≤p) (qp : 0<q) (side : q≤G*p)
    (guard : ∀ j, j<d.rounds → d.Guard G p q j) :
    outputs d.text d.template d.width (d.rounds*d.period-1) p q=d.rounds*(d.phases/2)+1 ∧
    separated d.text d.template d.width (d.rounds*d.period-1) G p q ∧
    ∀ i, i<d.rounds*d.period →
      let j := i/d.period
      let v := cov d.width (shift d.text i) (shift d.text i)
      0<v ∧ d.level j≤v ∧ v≤d.level j+d.steps (i%d.period)*d.slope j := by
  have large := fit.large
  have some := fit.some
  have pos : 0<d.period := by omega
  have n := Nat.mul_pos rp pos
  have yes (j) (hj : j<d.rounds) (t) (ht : t<d.period) :=
    d.check fit hj ht (by omega) pp qp side (guard j hj)
  refine ⟨d.count fit rp (fun j hj t ht => (yes j hj t ht).2.2.2),?_,?_⟩
  · intro i hi
    have g := (yes (i/d.period) ((Nat.div_lt_iff_lt_mul pos).mpr (by omega)) (i%d.period)
      (Nat.mod_lt _ pos)).2.2.1
    rwa [Nat.mul_comm (i/d.period),Nat.div_add_mod] at g
  intro i hi j v
  have sub := (Nat.div_lt_iff_lt_mul pos).mpr hi
  have h := yes (i/d.period) sub (i%d.period) (Nat.mod_lt _ pos)
  rw [Nat.mul_comm (i/d.period),Nat.div_add_mod] at h
  exact ⟨Int.lt_of_lt_of_le (guard _ sub).level h.1,h.1,h.2.1⟩

#print axioms count
#print axioms attain
end Data
end Carrier
