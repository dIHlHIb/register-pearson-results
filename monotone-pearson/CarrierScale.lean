import CarrierReport
namespace Carrier
open Coherent CorrelationKernel BlockError MarginRaw PieceSigns
variable {A B P j k i m t r L W n S pad : Nat} {U h v z : Int} {x y a : Seq}


def Rel (u v x y : Int) := u*x=v*y

namespace Rel
variable {u w a b e f c m : Int}

theorem plus (l : Rel u w a b) (r : Rel u w e f) : Rel u w (a+e) (b+f) := by
  unfold Rel at *
  rw [Int.mul_add,Int.mul_add,l,r]

theorem diff (l : Rel u w a b) (r : Rel u w e f) : Rel u w (a-e) (b-f) := by
  unfold Rel at *
  rw [Int.mul_sub,Int.mul_sub,l,r]

theorem neg (l : Rel u w a b) : Rel u w (-a) (-b) := by
  unfold Rel at *
  rw [Int.mul_neg,Int.mul_neg,l]

theorem right (l : Rel u w a b) (c : Int) : Rel u w (a*c) (b*c) := by
  unfold Rel at *
  rw [←Int.mul_assoc,←Int.mul_assoc,l]

theorem left (l : Rel u w a b) (c : Int) : Rel u w (c*a) (c*b) := by
  rw [Int.mul_comm c a,Int.mul_comm c b]
  exact l.right c

theorem twice (l : Rel u w a b) (r : Rel u w e f) : Rel (u*u) (w*w) (a*e) (b*f) := by
  unfold Rel at *
  rw [show u*u*(a*e)=u*a*(u*e) by ac_rfl,
    show w*w*(b*f)=w*b*(w*f) by ac_rfl,l,r]

theorem sum {n : Nat} {f g : Seq} (h : ∀ i, i<n → Rel u w (f i) (g i)) :
    Rel u w (total n f) (total n g) := by
  induction n with
  | zero => simp [Rel,total]
  | succ n ih =>
    rw [total,total]
    exact (ih (fun i hi => h i (by omega))).plus (h n (by omega))

theorem le (l : Rel u w a b) (r : Rel u w e f) (up : 0<u) (wp : 0<w) (lt : b≤f) : a≤e := by
  unfold Rel at *
  have := Int.mul_le_mul_of_nonneg_left lt (Int.le_of_lt wp)
  rw [←l,←r] at this
  exact Int.le_of_not_gt (fun z => Int.not_lt.mpr this (Int.mul_lt_mul_of_pos_left z up))

theorem nonnegative (l : Rel u w a b) (up : 0<u) (wp : 0<w) (pos : 0≤b) : 0≤a :=
  Rel.le (by simp [Rel] : Rel u w 0 0) l up wp pos

theorem positive (l : Rel u w a b) (up : 0<u) (wp : 0<w) (pos : 0<b) : 0<a := by
  have z := Int.mul_pos wp pos
  unfold Rel at l
  rw [←l] at z
  exact Int.lt_of_mul_lt_mul_left (by rw [Int.mul_zero]; exact z) (Int.le_of_lt up)
end Rel

namespace Data
variable (d : Data) {u w G p q : Int}

def Geometric (u w : Int) :=
  ∀ i, i+1<d.span+d.rounds → Rel u w (d.height (i+1)) (d.height i)

theorem cells (geom : d.Geometric u w) (hj : j+1<d.rounds) (l : Nat) (hl : l<d.span) :
    Rel u w (d.peak (j+1) l) (d.peak j l) ∧
    Rel u w (d.earlier (j+1) l) (d.earlier j l) ∧
    Rel u w (d.recent (j+1) l) (d.recent j l) := by
  have now : Rel u w (d.recent (j+1) l) (d.recent j l) := by
    unfold recent
    rw [show d.span+(j+1)-l=d.span+j-l+1 by omega]
    exact geom _ (by omega)
  refine ⟨now.left d.spike,?_,now⟩
  unfold earlier
  rw [show d.span+(j+1)-l-1=d.span+j-l-1+1 by omega]
  exact geom _ (by omega)

theorem powers (geom : d.Geometric u w) (hj : j+1<d.rounds) :
    Rel u w (d.delta (j+1)) (d.delta j) ∧
    Rel (u*u) (w*w) (d.level (j+1)) (d.level j) ∧
    Rel (u*u) (w*w) (d.slope (j+1)) (d.slope j) := by
  have atSlot := d.cells geom hj
  have off : Rel u w (d.offset (j+1)) (d.offset j) := by
    apply Rel.sum
    intro i hi
    obtain ⟨a,b,_⟩ := atSlot i hi
    exact a.plus (b.left _)
  have diff : Rel u w (d.delta (j+1)) (d.delta j) := by
    apply Rel.sum
    intro i hi
    obtain ⟨_,b,c⟩ := atSlot i hi
    exact c.diff b
  refine ⟨diff,?_,?_⟩
  · apply Rel.diff _ (off.twice off)
    apply Rel.left
    apply Rel.sum
    intro i hi
    obtain ⟨a,b,_⟩ := atSlot i hi
    exact (a.twice a).plus ((b.twice b).left _)
  apply Rel.diff _ ((off.twice diff).left 2)
  apply Rel.left
  apply Rel.sum
  intro i hi
  obtain ⟨_,b,c⟩ := atSlot i hi
  exact (c.twice c).diff (b.twice b)

theorem propagate (geom : d.Geometric u w) (up : 0<u) (wp : 0<w)
    (hj : j+1<d.rounds) (prior : d.Guard G p q j) : d.Guard G p q (j+1) := by
  have slot (i) (hi : i<d.carrier) := d.cells geom hj i (by unfold span; omega)
  have base : Rel u w (d.base0 (j+1)) (d.base0 j) := by
    apply Rel.sum
    intro i hi
    obtain ⟨a,b,_⟩ := slot i hi
    exact (a.plus (b.left _)).right _
  have cost : Rel u w (d.baseC (j+1)) (d.baseC j) := (base.left _).left _
  have gain : Rel u w (d.gainC (j+1)) (d.gainC j) := by
    apply Rel.left
    apply Rel.left
    apply Rel.sum
    intro i hi
    obtain ⟨_,b,c⟩ := slot i hi
    exact (c.diff b).right _
  have dip : Rel u w (d.dipC (j+1)) (d.dipC j) := by
    apply Rel.left
    apply Rel.left
    apply base.plus
    apply Rel.sum
    intro i hi
    exact (slot i hi).1.neg.right _
  obtain ⟨del,lv,sl⟩ := d.powers geom hj
  have uu := Int.mul_pos up up
  have ww := Int.mul_pos wp wp
  refine ⟨?_,?_,lv.positive uu ww prior.level,
    ((del.twice del).left _).le sl uu ww prior.slope,
    cost.positive up wp prior.pos,gain.nonnegative up wp prior.gain,
    (lv.left _).le ((cost.twice cost).left _) uu ww prior.start,
    (sl.left _).le (((cost.twice gain).left 2).left _) uu ww prior.tangent,?_⟩
  · apply Rel.nonnegative _ up wp prior.even
    apply Rel.sum
    intro i hi
    obtain ⟨a,b,_⟩ := slot i hi
    exact (a.diff b).right _
  · apply Rel.nonnegative _ up wp prior.late
    apply Rel.sum
    intro i hi
    exact (slot i hi).2.2.right _
  rcases prior.fall with z|z
  · exact .inl (dip.le (by simp [Rel]) up wp z)
  have r := dip.left (G*q)
  exact .inr ((r.twice r).le ((lv.right _).left _) uu ww z)

theorem initial (geom : d.Geometric u w) (up : 0<u) (wp : 0<w)
    (first : d.Guard G p q 0) : ∀ j, j<d.rounds → d.Guard G p q j := by
  intro j
  induction j with
  | zero => exact fun _ => first
  | succ j ih => exact fun hj => d.propagate geom up wp hj (ih (by omega))

theorem geometricReport {G : Nat} (fit : d.Fits) (rp : 0<d.rounds)
    (geom : d.Geometric u w) (up : 0<u) (wp : 0<w)
    (gp : 0<G) (pp : 0≤p) (qp : 0<q) (side : q≤G*p)
    (first : d.Guard G p q 0) :
    outputs d.text d.template d.width (d.rounds*d.period-1) p q=d.rounds*(d.phases/2)+1 ∧
    separated d.text d.template d.width (d.rounds*d.period-1) G p q :=
  have cert := d.attain fit rp gp pp qp side (d.initial geom up wp first)
  ⟨cert.1,cert.2.1⟩

#print axioms initial
#print axioms geometricReport
end Data
end Carrier
