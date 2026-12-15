import CarrierCuts
namespace Carrier
open Coherent CorrelationKernel BlockError MarginRaw PieceSigns
variable {A B P j k i m t r L W n S pad : Nat} {U h v z : Int} {x y a : Seq}

namespace Data
variable (d : Data) {u w p q : Int} {G : Nat}

def ceiling (j : Nat) : Int :=
  d.level j+((d.period-d.phases:Nat):Int)*d.slope j

private theorem boundMono {x y u w : Int} (pos : 0<u) (inc : u≤w) (low : 0≤x)
    (rel : Rel u w y x) : x≤y := by
  have b := Int.mul_le_mul_of_nonneg_right inc low
  unfold Rel at rel
  rw [←rel] at b
  exact Int.le_of_not_gt (fun z => Int.not_lt.mpr b (Int.mul_lt_mul_of_pos_left z pos))

private theorem between (geom : d.Geometric u w) (pos : 0<u) (inc : u≤w)
    (guards : ∀ j, j<d.rounds → d.Guard G p q j) (hi : i≤j) (fit : j<d.rounds) :
    d.level i≤d.level j ∧ d.ceiling i≤d.ceiling j := by
  induction j with
  | zero =>
    rw [show i=0 by omega]; omega
  | succ j ih =>
    by_cases eq : i=j+1
    · rw [eq]; omega
    have sub : j<d.rounds := by omega
    obtain ⟨a,b⟩ := ih (by omega) sub
    obtain ⟨_,lv,sl⟩ := d.powers geom fit
    have g := guards j sub
    have pp := Int.mul_pos pos pos
    have ww := Int.mul_le_mul inc inc (by omega) (by omega)
    have nn : 0≤d.slope j := Int.le_trans (Int.mul_nonneg (by omega) (RampEnergy.sqn _)) g.slope
    have cap : 0≤d.ceiling j := Int.add_nonneg (Int.le_of_lt g.level) (Int.mul_nonneg (by omega) nn)
    exact ⟨Int.le_trans a (boundMono pp ww (Int.le_of_lt g.level) lv),
      Int.le_trans b (boundMono pp ww cap (lv.plus (sl.left _)))⟩

/-- One-period test for all windows, including the compressed size,
    the squared norm ratio, separation, and the actual number of runs. -/
theorem certify {h c z : Nat} (fit : d.Fits) (rp : 0<d.rounds) (lp : 0<d.carrier)
    (geom : d.Geometric u w) (up : 0<u) (inc : u≤w)
    (gp : 0<G) (pp : 0≤p) (qp : 0<q) (side : q≤G*p)
    (first : d.Guard G p q 0)
    (limit : d.ceiling (d.rounds-1)≤(2:Int)^(2*h)*d.level 0)
    (part : Pieces d.template (d.rounds*d.period+d.padding) c)
    (tail : ∀ l, z≤l → l<d.carrier → d.ripple l=0) :
    let n := d.rounds*d.period-1
    n≤d.width ∧
    Pieces d.text (d.width+n) (6*(d.span+d.rounds)+2) ∧
    Pieces d.template d.width (c+(d.carrier+z*d.period)+1) ∧
    outputs d.text d.template d.width n p q=d.rounds*(d.phases/2)+1 ∧
    separated d.text d.template d.width n G p q ∧
    0<d.level 0 ∧ ∀ i, i≤n →
      let v := cov d.width (shift d.text i) (shift d.text i)
      d.level 0≤v ∧ v≤(2:Int)^(2*h)*d.level 0 := by
  intro n
  have guards := d.initial geom up (by omega) first
  have hp : 0<d.period := by have := fit.large; have := fit.some; omega
  have spanLen := fit.layout
  rw [span,Nat.add_mul] at spanLen
  obtain ⟨ans,sep,range⟩ := d.attain fit rp gp pp qp side guards
  refine ⟨by unfold n; omega,d.textCuts fit lp rp,d.patternCuts fit part tail,ans,sep,first.level,?_⟩
  intro i hi v
  have size : i<d.rounds*d.period := by have := Nat.mul_pos rp hp; unfold n at hi; omega
  have small := (Nat.div_lt_iff_lt_mul hp).mpr size
  obtain ⟨_,lo,hi⟩ := range i size
  have low := (d.between geom up inc guards (Nat.zero_le _) small).1
  have big := (d.between geom up inc guards
    (by omega : i/d.period≤d.rounds-1) (by omega)).2
  have g := guards _ small
  have nn : 0≤d.slope (i/d.period) :=
    Int.le_trans (Int.mul_nonneg (by omega) (RampEnergy.sqn _)) g.slope
  have := Int.mul_le_mul_of_nonneg_right (show d.steps (i%d.period)≤((d.period-d.phases:Nat):Int)
    by unfold steps; have := Nat.mod_lt i hp; omega) nn
  exact ⟨Int.le_trans low lo,Int.le_trans (Int.le_trans hi (Int.add_le_add_left this _))
    (Int.le_trans big limit)⟩

#print axioms certify
end Data
end Carrier
