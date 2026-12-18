import Deficit
namespace RegisterLimit.Binary
open UniqueSum UniqueSum.Group
open RegisterLower (Code msg Inputs)
open Counting (count)
open Weighted
attribute [local instance] small laneGroup dualGroup
variable {B N D t k J i j : Nat} {e : Code (Dual J)} {x : Inputs}

open Slope.Grid Readout Readout.Cut
open RegisterLower (Fits least)
variable {w : Nat → Mask} {dec : Dual J → Nat} {a b : Nat}
variable {n : Nat → Nat}

variable {P : Prop} {Q : Nat} {s : List Row} {C : Int}

theorem stillScarce (h : TightFit Q s) (sharp : Sharp (16*(Q:Int)) s)
    (p : Census s C k P) (l : C≤2) : P ∧ k≤20 := by
  have big := h.big
  obtain ⟨r,w,m,v,A⟩ := orderedAxis h
  obtain ⟨d,iv⟩ := unitWide m h
  have z : Sharp (16*(Q:Int)) (s.map (project Q r w)) :=
    sharp.projected v ⟨d,by rw [Int.mul_comm];exact iv⟩
  have tr : ∀ f, Traces f (project Q r w f) := by
    intro f i j _ _ x y
    simp [project,projected,x,y]
  have B : Large ((s.map (project Q r w)).map onBytes) (4*Q-190) Cut.Sized := by
    rw [List.map_map]
    exact A.map _ (fun f e => e f.bit)

  have P := (p.trace tr).trace onBytesTrace
  exact scarce (by omega) l P (sharpBytes z) (B.reduce (by omega) (fun _ e => e))

theorem smallScarce (h : Better s true) (l : Large s 190 Ordered)
    (p : Census s C k P) (q : C≤2) : P ∧ k≤20 := by
  have T : ∀ f, Traces f (normal f) := by
    intro f i j _ _ a b;simp [normal,coord,a,b]
  apply scarce (Q:=64) (by decide) q (p.trace T) _
    ((l.map normal (Q:=Cut.Sized) (fun f g => ⟨f,g,rfl⟩)).reduce (by decide) (fun _ u => u))
  have a : Gauge 1024 1 0 normal := by
    intro f
    refine ⟨rfl,?_⟩
    intro i j _ _
    simp [normal,coord,center10];omega
  obtain ⟨dec,v⟩ := h.fit
  have r : Sharp 1024 s := sharpWindow (n:=13054) (dec:=dec) v (by rw [h.size];decide)
  intro x d t w
  obtain ⟨z,g,k⟩ := a.back (by decide) t
  rw [List.length_map]
  apply r g
  rw [Int.dvd_iff_emod_eq_zero] at *
  simp at k;omega

theorem baseScarce (h : Better s true) (p : Census s C k P) (q : C≤2) : P ∧ k≤20 := by
  obtain ⟨a₀,A⟩ := calibrate h
  have e := p.trace (F:=scaleTable a₀) (by intro f i j _ _ v w;simp [scaleTable,v,w])
  obtain ⟨t,m,H,L,u,o,w,r,b₀,rfl⟩ := reframe A
  have F : Framed _ true := ⟨H,m,L,u,o,w⟩
  have j := e.trace (F:=shear b₀) (by intro f i j _ _ v w;simp [shear,v,w])
  have k' := j.trace (F:=scaleTable r) (by intro f i j _ _ v w;simp [scaleTable,v,w])
  obtain ⟨t,z,v,g⟩ := F.narrow
  have R := smallScarce z.toBetter (z.oriented (z.four v)) (C:=C) (P:=P) (k:=k)
  rcases g with rfl|⟨n,rfl⟩
  · exact R k' q
  exact R (k'.trace (F:=Readout.turn n) (by intro f i j _ _ v w;simp [Readout.turn,v,w])) q

#print axioms baseScarce
#print axioms stillScarce
end RegisterLimit.Binary
