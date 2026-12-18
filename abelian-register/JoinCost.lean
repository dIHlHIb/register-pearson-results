import SortCost
import Pile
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

variable {c : Nat} {s : List Row}

theorem Pile.trace (p : Pile s a b c) {F : Row → Row} (h : ∀ f, Traces f (F f)) :
    Pile (s.map F) a b c := by
  obtain ⟨u,v,w,r,q,l,k,m,U,V,W,R⟩ := p
  have z {n : Nat} {t : List Row} (j : ∀ f∈t, Few f n) : ∀ f∈t.map F, Few f n := by
    intro f g
    obtain ⟨i,b,rfl⟩ := List.mem_map.mp g
    exact (j i b).trace (h i)
  refine ⟨_,_,_,_,?_,by simpa using l,by simpa using k,by simpa using m,z U,z V,z W,z R⟩
  simpa only [List.map_append] using q.map F

theorem Pile.sorted (p : Pile s a b c) (h : Patterns a b c) : Cut.Sorted s := by
  obtain ⟨u,v,w,r,q,l,k,m,U,V,W,R⟩ := p
  have F := baseline W (y:=63) (by decide)
  unfold Patterns at h
  cases u with
  | nil =>
    simp only [List.length_nil,List.nil_append] at l q
    cases v with
    | nil => simp at k;omega
    | cons f v =>
      rw [List.length_cons] at k
      have G := baseline (s:=v) (n:=6) (fun g t => V g (List.mem_cons_of_mem _ t)) (y:=42) (by decide)
      have E := G.add F
      refine ⟨f,v++w,r,by rw [List.append_assoc];exact q,by rw [List.length_append];omega,R,?_⟩
      have A := V f (List.mem_cons_self ..)
      by_cases a : w.length=0
      · exact .inl ⟨A,E.down (by rw [List.length_append];omega)⟩
      exact .inr (.inl ⟨A,E.down (by rw [List.length_append];omega)⟩)
  | cons f u =>
    rw [List.length_cons] at l
    have E : u=[] := List.eq_nil_of_length_eq_zero (by omega)
    have B : v=[] := List.eq_nil_of_length_eq_zero (by omega)
    subst u;subst v
    exact ⟨f,w,r,q,by omega,R,.inr (.inr ⟨U f (List.mem_cons_self ..),F.down (by omega)⟩)⟩

theorem noBright (h : Better s true) (l : Large s 190 Ordered)
    (p : Pile s a b c) (q : Patterns a b c) : False := by
  have T : ∀ f, Traces f (normal f) := by
    intro f i j _ _ a b;simp [normal,coord,a,b]
  apply ((p.trace T).sorted q).no (Q:=64) (by decide)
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

theorem noPile (h : Better s true) (p : Pile s a b c) (q : Patterns a b c) : False := by
  obtain ⟨a₀,A⟩ := calibrate h
  have e := p.trace (F:=scaleTable a₀) (by intro f i j _ _ v w;simp [scaleTable,v,w])
  obtain ⟨t,m,H,L,u,o,w,r,b₀,rfl⟩ := reframe A
  have F : Framed _ true := ⟨H,m,L,u,o,w⟩
  have j := e.trace (F:=shear b₀) (by intro f i j _ _ v w;simp [shear,v,w])
  have k := j.trace (F:=scaleTable r) (by intro f i j _ _ v w;simp [scaleTable,v,w])
  obtain ⟨t,z,v,g⟩ := F.narrow
  have R := noBright z.toBetter (z.oriented (z.four v)) (a:=a) (b:=b) (c:=c)
  rcases g with rfl|⟨n,rfl⟩
  · exact R k q
  exact R (k.trace (F:=Readout.turn n) (by intro f i j _ _ v w;simp [Readout.turn,v,w])) q

#print axioms noPile
end RegisterLimit.Binary
