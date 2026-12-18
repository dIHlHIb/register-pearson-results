import LiftTeam
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat}

variable {Q : Nat} {p q : List Duo} {i j : Duo}

/-- The selected block has two useful comparisons, one with no displacement
    and one that toggles just the top bit when n=Q. -/
theorem twoPaths (h : Calibrated Q s) (p : Within t s) (len : 2*n+3≤t.length)
    (all : ∀ f∈t, Cooperative Q f) :
    ∃ v, Within v t ∧ v.length=2*n ∧
      (∃ x, Same v x (102*(n:Int)) ∧ x%(16*(Q:Int))=0) ∧
      (∃ y, Same v y (510*(n:Int)) ∧ y%(16*(Q:Int))=(8*(n:Int))%(16*(Q:Int))) := by
  induction n generalizing t with
  | zero =>
    exact ⟨[],⟨t,List.Perm.refl _⟩,rfl,
      ⟨0,⟨_,_,_,_,_,.nil,.nil,rfl,by simp⟩,Int.zero_emod _⟩,
      0,⟨_,_,_,_,_,.nil,.nil,rfl,by simp⟩,by simp⟩
  | succ n ih =>
    obtain ⟨f,g,u,r,⟨d,a,b⟩,c,o,k⟩ := chooseTeam h p (by omega) all
    have w : Within u t := ⟨[f,g],List.perm_append_comm.trans r⟩
    have L := r.length_eq
    rw [List.length_cons,List.length_cons] at L
    obtain ⟨v,⟨z,e⟩,l,⟨x,m,i⟩,y,j,q⟩ := ih (w.trans p) (by omega) (fun _ e => all _ (w.sub e))
    refine ⟨f::g::v,⟨z,((e.cons g).cons f).trans r⟩,by simp [l];omega,
      ⟨d+x,?_,by rw [Int.add_emod,b,i,Int.add_zero,Int.zero_emod]⟩,c+y,?_,?_⟩
    · rw [show 102*((n+1:Nat):Int)=102+102*(n:Int) by omega];exact a.append m
    · rw [show 510*((n+1:Nat):Int)=510+510*(n:Int) by omega];exact o.append j
    rw [show 8*((n+1:Nat):Int)=8+8*(n:Int) by omega]
    exact congrPlus (k.trans (Int.emod_eq_of_lt (by decide)
      (show (8:Int)<16*Q by have := h.big;omega)).symm) q

def Forced (n : Nat) :=
  ∀ t : List Row, t.length=n → ∃ d, Same t d (51*(n:Int)-2) ∧ 4*(n:Int) ∣ d

theorem mergeHalf (h : Calibrated Q s) (ih : Forced (2*Q))
    (better : ∃ dec, Window (16*(Q:Int)) s dec (204*Q-3)) : False := by
  obtain ⟨t,p,l,a⟩ := goodRows h
  obtain ⟨v,r,k,⟨x,m,i⟩,y,j,q⟩ := twoPaths (n:=Q) h p (by omega) a
  obtain ⟨u,w⟩ := r.trans p
  have b := h.big
  have f := h.size
  have g := w.length_eq;rw [List.length_append] at g
  obtain ⟨d,o,E⟩ := ih u (by omega)
  rw [show 4*((2*Q:Nat):Int)=8*(Q:Int) by omega] at E
  obtain ⟨dec,good⟩ := better
  have ok : Window (16*(Q:Int)) (v++u) dec (204*Q-3) :=
    fun _ _ _ p => good _ _ _ (permInc w _ _ _ p)
  have stop {a z : Int} (t : Same (v++u) z a) (p : 204*(Q:Int)-2≤a)
      (c : (16*(Q:Int)) ∣ z) : False := by
    obtain ⟨_,_,_,_,_,X,Y,rfl,_⟩ := t
    have e := ok _ _ _ X
    have := ok _ _ _ Y
    rw [congrDiff.mpr c] at e
    omega
  by_cases e : (16*(Q:Int)) ∣ d
  · exact stop (m.append o) (by omega) (Int.dvd_add (Int.dvd_iff_emod_eq_zero.mpr i) e)
  apply stop (j.append o) (by omega)
  have A := carryPair (x:=8*(Q:Int)) (a:=8*(Q:Int)) ⟨0,by omega⟩
    (notDouble E (by rw [show 2*(8*(Q:Int))=16*Q by omega];exact e))
  rw [show 2*(8*(Q:Int))=16*Q by omega] at A
  rw [Int.dvd_iff_emod_eq_zero,congrPlus q (show d%(16*(Q:Int))=d%(16*(Q:Int)) from rfl)]
  exact Int.dvd_iff_emod_eq_zero.mp A

#print axioms mergeHalf
end RegisterLimit.Readout
