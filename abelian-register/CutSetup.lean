import CutBroad
namespace RegisterLimit.Readout.Cut
open RegisterLimit.Weighted RegisterLimit.Binary
variable {s t u v : List Row} {f g : Row} {x y a d z M w r : Int} {b c : Bool}
variable {n m k i j Q : Nat}

theorem Broad.setup (p : Broad t) (h : Sharp M (t++s))
    (size : M=4*((t.length:Int)+s.length)) (big : 10*(s.length:Int)+128≤M) :
    Setup M s := by
  refine ⟨big,by omega,?_⟩
  intro x d q
  have a := Int.emod_nonneg d (show M≠0 by omega)
  have b := Int.emod_lt_of_pos d (show M>0 by omega)
  let z := d%M
  have e : d%M=z%M := (Int.emod_emod _ _).symm
  have v : d%M=(z-M)%M := e.trans (congrDiff.mpr (by rw [show z-(z-M)=M by omega];exact Int.dvd_refl _))
  have l : 4*(s.length:Int)≤radius t := by unfold radius;omega
  have C : z<4*(s.length:Int) ∨ M-z<4*(s.length:Int) := by
    apply Classical.byContradiction;intro no
    have r := p.bound h q.flip (congrMinus e) (by unfold z;omega) (by omega)
    have u := p.bound h q v (by unfold z;omega) (by unfold z at *;omega)
    split at r <;> split at u <;> unfold z at * <;> omega
  obtain ⟨w,y,L,U⟩ : ∃ w : Int, d%M=w%M ∧ -4*(s.length:Int)<w ∧ w<4*(s.length:Int) := by
    rcases C with c|c
    · exact ⟨_,e,by unfold z at *;omega,c⟩
    exact ⟨_,v,by omega,by unfold z at *;omega⟩
  have r := p.bound h q.flip (congrMinus y) (by omega) (by omega)
  have u := p.bound h q y (by omega) (by omega)
  refine ⟨_,y,L,U,?_,?_,?_,?_⟩ <;> split at r <;> split at u <;> omega

def Near (M B d : Int) := ∃ z, d%M=z%M ∧ -B≤z ∧ z≤B

theorem Near.add (p : Near M a d) (q : Near M x y) : Near M (a+x) (d+y) := by
  obtain ⟨z,e,l,u⟩ := p
  obtain ⟨w,v,r,k⟩ := q
  exact ⟨_,congrPlus e v,by omega,by omega⟩

theorem unique (e : d%M=z%M) (l : d-z<M) (r : z-d<M) : d=z := by
  by_cases k : d<z
  · have w := Int.dvd_iff_emod_eq_zero.mp (congrDiff.mp e.symm)
    rw [Int.emod_eq_of_lt (by omega) r] at w;omega
  have w := Int.dvd_iff_emod_eq_zero.mp (congrDiff.mp e)
  rw [Int.emod_eq_of_lt (by omega) l] at w;omega



#print axioms Broad.setup
end RegisterLimit.Readout.Cut
