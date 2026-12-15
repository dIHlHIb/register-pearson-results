import CarrierCertificate
namespace Carrier
open Coherent CorrelationKernel BlockError MarginRaw PieceSigns

/-- Holding the base height for b whole periods charges at most one
template boundary per group, even when the text drifts every period. -/
theorem holdCuts {b n J : Nat} {x : Seq} (bp : 0<b) (bound : n≤J*b) (v : Seq)
    (hold : ∀ l, l<n → x l=v (l/b)) : Pieces x n J := by
  refine ⟨(List.range J).map (·*b),by simp,?_⟩
  intro l lo hi ne
  have p := Nat.div_mul_le_self l b
  have q : l/b<J := (Nat.div_lt_iff_lt_mul bp).mpr (by omega)
  refine List.mem_map.mpr ⟨l/b,List.mem_range.mpr q,?_⟩
  apply Nat.le_antisymm p
  apply Nat.le_of_not_gt
  intro small
  have le := (Nat.le_div_iff_mul_le bp).mpr (show l/b*b≤l-1 by omega)
  have u := (Nat.le_div_iff_mul_le bp).mpr
    (Nat.le_trans (Nat.div_mul_le_self (l-1) b) (show l-1≤l by omega))
  apply ne
  rw [hold l hi,hold _ (by omega),Nat.le_antisymm le u]

namespace Data
variable (d : Data) {u w p q : Int} {G : Nat}

theorem grouped {J b h c z : Nat} (fit : d.Fits) (rp : 0<d.rounds) (lp : 0<d.carrier)
    (geom : d.Geometric u w) (up : 0<u) (inc : u≤w)
    (gp : 0<G) (pp : 0≤p) (qp : 0<q) (side : q≤G*p)
    (first : d.Guard G p q 0)
    (limit : d.ceiling (d.rounds-1)≤(2:Int)^(2*h)*d.level 0)
    (bp : 0<b) (length : d.carrier≤J*b) (v : Seq)
    (hold : ∀ l, l<d.carrier → d.base l=v (l/b))
    (part : Pieces d.template (d.rounds*d.period+d.padding) c)
    (tail : ∀ l, z≤l → l<d.carrier → d.ripple l=0) :
    let n := d.rounds*d.period-1
    n≤d.width ∧
    Pieces d.text (d.width+n) (6*(d.span+d.rounds)+2) ∧
    Pieces d.template d.width (c+(J+z*d.period)+1) ∧
    outputs d.text d.template d.width n p q=d.rounds*(d.phases/2)+1 ∧
    separated d.text d.template d.width n G p q ∧
    0<d.level 0 ∧ ∀ i, i≤n →
      let v := cov d.width (shift d.text i) (shift d.text i)
      d.level 0≤v ∧ v≤(2:Int)^(2*h)*d.level 0 := by
  obtain ⟨a,b,_,r⟩ := d.certify fit rp lp geom up inc gp pp qp side first limit part tail
  exact ⟨a,b,d.groupedCuts fit (holdCuts bp length v hold) part tail,r⟩

#print axioms grouped
end Data
end Carrier
