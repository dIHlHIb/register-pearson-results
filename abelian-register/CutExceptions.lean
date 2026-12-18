import CutReserve
namespace RegisterLimit.Readout.Cut
open RegisterLimit.Weighted RegisterLimit.Binary
variable {s t u v : List Row} {f g : Row} {x y a d z M w r : Int} {b c : Bool}
variable {n m k i j Q : Nat}

variable {A : Int} {B : Bool}

def Break (Q n : Nat) (f : Row) :=
  Thin f ∧ ∃ i j, i≤255 ∧ j≤255 ∧
    n=4*(xor (f.bit i) (f.bit j)).toNat+2*(flip f).toNat+((f.m i-f.m j)%2).toNat ∧
    51+52*nearGrade Q (f.m i-f.m j)<(i:Int)-j

theorem conflict (r : Ruler Q A B s) (fit : ExactFit Q s) (m : Reserves Q s)
    (p : Within [f,g] s) (e : Break Q n f) (u : Break Q n g) : False := by
  obtain ⟨k,i,j,I,J,y,L⟩ := e
  obtain ⟨l,o,z,O,Z,q,G⟩ := u
  have C : xor (f.bit i) (f.bit j)=xor (g.bit o) (g.bit z) ∧ flip f=flip g ∧
      (f.m i-f.m j)%2=(g.m o-g.m z)%2 := by
    have d := y.symm.trans q
    have E (b : Bool) : b.toNat≤1 := by cases b <;> decide
    have D (b c : Bool) : b.toNat=c.toNat → b=c := by cases b <;> cases c <;> decide
    have := E (xor (f.bit i) (f.bit j));have := E (xor (g.bit o) (g.bit z))
    have := E (flip f);have := E (flip g)
    exact ⟨D _ _ (by omega),D _ _ (by omega),by omega⟩
  have v := Offset.single f I J
  rw [C.1] at v
  obtain ⟨d,a,b,h,w⟩ := nearPair r p v (Offset.single g O Z) C.2.2
  have Y := congrDown (unscale r h) (show 2 ∣ 2*(Q:Int) from ⟨Q,rfl⟩)
  have R := (Delta.one f I J).add (Delta.one g O Z)
  rw [C.1,Bool.xor_self] at R
  obtain ⟨_,_,_,_,c,t,U,V,X,H,K⟩ := R
  have S : Same [f,g] (f.m i-f.m j+(g.m o-g.m z)) ((i:Int)-j+((o:Int)-z)) := by
    have : c=t := by revert K;cases c <;> cases t <;> decide
    subst t
    exact ⟨_,_,_,_,_,U,V,H.symm,by omega⟩
  let D := team f g k l C.2.1
  have T : TopPath Q 1 [f,g] := by
    refine ⟨D.step,show FullPair D from teamFull,?_⟩
    rw [r.cal.law D p]
    exact (Int.emod_eq_of_lt (by decide) (show (8:Int)<16*Q by have := r.cal.big;omega)).symm
  have := pairBudget r fit p m T S a b (by omega) h
  omega

def Priced (Q : Nat) (f : Row) := Thin f ∧
  ∀ i j : Nat, i≤255 → j≤255 → (i:Int)-j≤51+52*nearGrade Q (f.m i-f.m j)

theorem mostly (r : Ruler Q A B s) (fit : ExactFit Q s) (m : Reserves Q s) :
    Large s (4*Q-53) (Priced Q) := by
  have := r.cal.big
  have a : Large s (4*Q-45) Thin :=
    Large.obtainMany (by have := r.cal.limit (Within.refl _);have := r.cal.size;omega)
  refine (a.refine (k:=4*Q-53) (m:=9) (Q:=Priced Q) ?_ (by omega)).reduce (Nat.le_refl _) (fun _ z => z.2)
  intro e
  have p : Large s 9 (fun f => ∃ n, n<8 ∧ Break Q n f) := by
    refine e.reduce (Nat.le_refl _) ?_
    rintro f ⟨k,l⟩
    apply Classical.byContradiction;intro w
    refine l ⟨k,?_⟩
    intro i j I J
    apply Int.le_of_not_gt;intro no
    apply w
    refine ⟨_,?_,k,i,j,I,J,rfl,no⟩
    cases xor (f.bit i) (f.bit j) <;> cases flip f <;> simp <;> omega
  obtain ⟨n,_,v,d,c,b⟩ := chooseClass (m:=2) p (by decide)
  match v with
  | [f,g] => exact conflict r fit m d (b f (by simp)) (b g (by simp))
  | [] | [_] | _::_::_::_ => simp at c

#print axioms mostly
end RegisterLimit.Readout.Cut
