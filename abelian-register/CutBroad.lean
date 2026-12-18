import CutSurplus
namespace RegisterLimit.Readout.Cut
open RegisterLimit.Weighted RegisterLimit.Binary
variable {s t u v : List Row} {f g : Row} {x y a d z M w r : Int} {b c : Bool}
variable {n m k i j Q : Nat}

def radius (s : List Row) := 3*(s.length:Int)-28

def Broad (s : List Row) :=
  ∀ d : Int, -radius s≤d → d≤4*(s.length:Int) →
    Offer s d false (if d≤radius s then 51*(s.length:Int)+52*d else 51*(s.length:Int)+50*d)

theorem extend (a : Extra f g) (p : Broad s) (u : 12≤s.length) (b : Bool) :
    Broad (shear b f::shear b g::s) := by
  have l : 8≤radius s := by unfold radius;omega
  intro d lo hi
  rw [show radius (shear b f::shear b g::s)=radius s+6 by unfold radius;rw [List.length_cons,List.length_cons];omega] at *
  simp only [List.length_cons,Int.natCast_add,Int.natCast_one] at *
  by_cases k : d≤0
  · have r := (a.2.2.1.shear b).add (p (d+6) (by omega) (by unfold radius at *;omega))
    rw [show -6+(d+6)=d by omega] at r
    apply r.down;split <;> split <;> omega
  by_cases w : d≤radius s+6
  · have r := (a.2.2.2.1.shear b).add (p (d-6) (by omega) (by unfold radius at *;omega))
    rw [show 6+(d-6)=d by omega] at r
    apply r.down;split <;> split <;> omega
  have r := (a.2.2.2.2.shear b).add (p (d-8) (by omega) (by omega))
  rw [show 8+(d-8)=d by omega] at r
  apply r.down;split <;> split <;> omega

theorem Bulk.broad (e : Bulk s) (p : Bank t) (k : t.length=12) :
    ∃ b, Broad ((s++t).map (shear b)) := by
  induction e with
  | nil =>
    obtain ⟨b,r⟩ := p.buffer (by omega)
    refine ⟨b,?_⟩
    rw [List.nil_append]
    unfold Broad radius
    intro d l u
    have E : (t.map (shear b)).length=12 := by simpa
    have a := r d (by omega) u
    apply a.down;split <;> split <;> omega
  | cons a _ ih =>
    obtain ⟨b,q⟩ := ih
    exact ⟨b,extend a q (by rw [List.length_map,List.length_append];omega) b⟩

structure Setup (M : Int) (s : List Row) : Prop where
  big : 10*(s.length:Int)+128≤M
  even : 2 ∣ M
  lift : ∀ {x d : Int}, Delta s x d false →
    ∃ z, d%M=z%M ∧ -4*(s.length:Int)<z ∧ z<4*(s.length:Int) ∧
      -59*(s.length:Int)≤x-52*z ∧ x-52*z≤59*(s.length:Int) ∧
      (x≤(s.length:Int)+510 → -(51*(s.length:Int)-2)≤x-52*z) ∧
      (-(s.length:Int)-510≤x → x-52*z≤51*(s.length:Int)-2)

theorem Broad.bound (p : Broad t) (h : Sharp M (t++s)) (q : Delta s x d false)
    (e : d%M=z%M) (l : -radius t≤ -z) (u : -z≤4*(t.length:Int)) :
    x+(if -z≤radius t then -52*z else -50*z)+2≤51*(s.length:Int) := by
  obtain ⟨a,v,k⟩ := p (-z) l u
  have r := h (v.add q) (by rw [show -z+d=d-z by omega];exact congrDiff.mp e)
  rw [List.length_append,Int.natCast_add] at r
  split at * <;> omega

#print axioms Bulk.broad
end RegisterLimit.Readout.Cut
