import LiftCluster
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat}

variable {Q : Nat} {p q : List Duo} {i j : Duo}

/-- Eight matching changes force an exact residue of 40 and low bits 5.
    The main lane may be arbitrarily long. -/
theorem octet (h : Calibrated Q s) (p : Within t s) (l : t.length=8)
    (all : ∀ f∈t, Outlying Q n b f) :
    n=5 ∧ ∃ d, Offset t d false ∧ d%(16*(Q:Int))=40%(16*(Q:Int)) := by
  cases t with
  | nil => contradiction
  | cons f t =>
    have L : t.length=7 := by rw [List.length_cons] at l;omega
    obtain ⟨a,u,r,lo,hi⟩ := all f (by simp)
    obtain ⟨d,e,v,m,i,o,E,cost⟩ := cluster h p u r (fun g k => all g (List.mem_cons_of_mem _ k))
    rw [L] at v m o E cost
    change Offset t d b at v
    change d%(16*(Q:Int))=(7*a+e)%(16*(Q:Int)) at m
    have w : Offset (f::t) (a+d) false := by simpa using u.add v
    have y := congrPlus (show a%(16*(Q:Int))=a%(16*(Q:Int)) from rfl) m
    rw [show a+(7*a+e)=8*a+e by omega] at y
    have A := congrDown y (show (8:Int) ∣ 16*(Q:Int) from ⟨2*Q,by omega⟩)
    obtain ⟨z,eq,j,k⟩ := w.short h p (by omega) (by omega)
    rw [l] at j k
    have B := congrDown eq (show (8:Int) ∣ 16*(Q:Int) from ⟨2*Q,by omega⟩)
    have y' : (8*a)%(16*(Q:Int))=(z-e)%(16*(Q:Int)) := by
      apply congrDiff.mpr
      rw [show 8*a-(z-e)=8*a+e-z by omega]
      exact congrDiff.mp (y.symm.trans eq)
    have Z : 8*((z-e)/8)=z-e := by omega
    have W : a%(2*(Q:Int))=((z-e)/8)%(2*(Q:Int)) := by
      apply shrinkEight
      rw [Z,show 8*(2*(Q:Int))=16*Q by omega];exact y'
    have V : a%(2*(Q:Int))=(z-e)/8 := by
      apply nearUnique (R:=2*(Q:Int))
      · rw [Int.emod_emod];exact W
      · have := h.big;omega
      have := h.big;omega
    have C := cost lo (by omega)
    have R : (a%(2*(Q:Int)))%8=a%8 := Int.emod_emod_of_dvd _ (downEight h)
    have N : n=5 := by
      apply Classical.byContradiction
      intro ne
      have := C.2 ne
      omega
    exact ⟨N,a+d,w,by rw [eq,show z=40 by omega]⟩

theorem noSixteen (h : Calibrated Q s) (e : Large s 16 (Outlying Q n b)) : False := by
  obtain ⟨t,p,l,u⟩ := e
  have v : Within (t.take 8) s := (show Within (t.take 8) t from
    ⟨t.drop 8,by rw [List.take_append_drop]⟩).trans p
  have w : Within (t.drop 8) s := (show Within (t.drop 8) t from
    ⟨t.take 8,List.perm_append_comm.trans (by rw [List.take_append_drop])⟩).trans p
  obtain ⟨_,x,a,r⟩ := octet (n:=n) (b:=b) h v (by simp [l]; decide) (fun _ m => u _ (List.mem_of_mem_take m))
  obtain ⟨_,y,c,q⟩ := octet (n:=n) (b:=b) h w (by simp [l]) (fun _ m => u _ (List.mem_of_mem_drop m))
  have z : Offset t (x+y) false := by simpa using a.add c
  have R := congrPlus r q
  have := congrDown R (show (8:Int) ∣ 16*(Q:Int) from ⟨2*Q,by omega⟩)
  obtain ⟨d,m,k,j⟩ := z.short h p (by omega) (by omega)
  rw [l] at k j
  have := h.big
  have := nearUnique (R.symm.trans m) (by omega) (by omega)
  omega

#print axioms noSixteen
end RegisterLimit.Readout
