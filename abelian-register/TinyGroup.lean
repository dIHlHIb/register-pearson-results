import TinyPrice
namespace RegisterLimit.Readout.Cut
open RegisterLimit.Weighted RegisterLimit.Binary
variable {s t u v : List Row} {f g : Row} {x y a d z M w r : Int} {b c : Bool}
variable {n m k i j Q : Nat}

theorem crews (h : Large s (2*n+16) GoodTag) :
    ∃ t u, (t++u).Perm s ∧ Crew n t ∧ t.length=2*n := by
  induction n generalizing s with
  | zero => exact ⟨[],s,List.Perm.refl _,.nil,rfl⟩
  | succ n ih =>
    obtain ⟨f,g,t,m,p⟩ := twinPair h (by omega)
    obtain ⟨a,b,r,k,l⟩ := ih (s:=t) (h.after (t:=[f,g]) (u:=t) m (by simp;omega))
    exact ⟨f::g::a,b,((r.cons g).cons f).trans m,.cons p k,by simp [l];omega⟩


theorem extras (h : Large s (2*n+4) Sized) :
    ∃ t u, (t++u).Perm s ∧ Extras n t ∧ t.length=2*n := by
  induction n generalizing s with
  | zero => exact ⟨[],s,List.Perm.refl _,.nil,rfl⟩
  | succ n ih =>
    obtain ⟨f,g,t,m,p⟩ := sparePair h (by omega)
    obtain ⟨a,b,r,k,l⟩ := ih (s:=t) (h.after (t:=[f,g]) (u:=t) m (by simp;omega))
    exact ⟨f::g::a,b,((r.cons g).cons f).trans m,.cons p k,by simp [l];omega⟩


theorem Full.bound (p : Full t 180) (len : t.length=180) (h : Sharp M (t++s)) (q : Delta s x d false)
    (e : d%M=z%M) (l : -400≤ -z) (u : -z≤720) :
    x+(if -z≤(120:Int) then -52*z else -50*z)+2≤51*(s.length:Int) := by
  obtain ⟨a,v,k⟩ := p (-z) l u
  have r := h (v.add q) (by rw [show -z+d=d-z by omega];exact congrDiff.mp e)
  rw [List.length_append,Int.natCast_add] at r
  split at * <;> omega


theorem Full.setup (p : Full t 180) (h : Sharp 1024 (t++s)) (len : t.length=180) (k : s.length=76) :
    Setup 1024 s := by
  refine ⟨by omega,by omega,?_⟩
  intro x d q
  have a := Int.emod_nonneg d (show (1024:Int)≠0 by omega)
  have b := Int.emod_lt_of_pos d (show (1024:Int)>0 by omega)
  let z := d%1024
  have e : d%1024=z%1024 := (Int.emod_emod _ _).symm
  have v : d%1024=(z-1024)%1024 := e.trans (congrDiff.mpr (by rw [show z-(z-1024)=1024 by omega];exact Int.dvd_refl _))

  have C : z<4*(s.length:Int) ∨ 1024-z<4*(s.length:Int) := by
    apply Classical.byContradiction;intro no
    have r := p.bound len h q.flip (congrMinus e) (by unfold z;omega) (by omega)
    have u := p.bound len h q v (by unfold z;omega) (by unfold z at *;omega)
    split at r <;> split at u <;> unfold z at * <;> omega
  obtain ⟨w,y,L,U⟩ : ∃ w : Int, d%1024=w%1024 ∧ -4*(s.length:Int)<w ∧ w<4*(s.length:Int) := by
    rcases C with c|c
    · exact ⟨_,e,by unfold z at *;omega,c⟩
    exact ⟨_,v,by omega,by unfold z at *;omega⟩
  have r := p.bound len h q.flip (congrMinus y) (by omega) (by omega)
  have u := p.bound len h q y (by omega) (by omega)
  refine ⟨_,y,L,U,?_,?_,?_,?_⟩ <;> split at r <;> split at u <;> omega

#print axioms Full.setup
end RegisterLimit.Readout.Cut
