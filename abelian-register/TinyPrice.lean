import TinyEven
namespace RegisterLimit.Readout.Cut
open RegisterLimit.Weighted RegisterLimit.Binary
variable {s t u v : List Row} {f g : Row} {x y a d z M w r : Int} {b c : Bool}
variable {n m k i j Q : Nat}

def Full (s : List Row) (n : Nat) :=
  ∀ x : Int, -400≤x → x≤4*(n:Int) →
    Offer s x false (if x≤120 then 51*(n:Int)+52*x else 51*(n:Int)+50*x)

theorem Crew.full (h : Crew 70 s) : ∃ b, Full (s.map (shear b)) 140 := by
  cases h with
  | @cons _ s f g a p =>
    obtain ⟨b,i,j⟩ := a.odds
    have u : Offer [shear b f,shear b g] 1 false 154 := by
      have := i.shear b;simpa [wire] using this
    have v : Offer [shear b f,shear b g] 7 false 458 := by
      have := j.shear b;simpa [wire] using this
    have H : EvenList (s.map (shear b)) 69 := p.even (by decide) b
    refine ⟨b,?_⟩
    intro x l w
    by_cases e : x%2=0
    · by_cases y : x≤552
      · have R := ((a.twist b).zero).add (H (d:=x-0) (by omega) (by omega) (by omega))
        rw [show (0:Int)+(x-0)=x by omega] at R
        apply R.down;split <;> first | omega | (split <;> omega)
      · have R := ((a.twist b).eight).add (H (d:=x-8) (by omega) (by omega) (by omega))
        rw [show (8:Int)+(x-8)=x by omega] at R
        apply R.down;split <;> first | omega | (split <;> omega)
    by_cases r : x≤553
    · have R := (u).add (H (d:=x-1) (by omega) (by omega) (by omega))
      rw [show (1:Int)+(x-1)=x by omega] at R
      apply R.down;split <;> first | omega | (split <;> omega)
    · have R := (v).add (H (d:=x-7) (by omega) (by omega) (by omega))
      rw [show (7:Int)+(x-7)=x by omega] at R
      apply R.down;split <;> first | omega | (split <;> omega)

def Spare (f g : Row) := Sized f ∧ Sized g ∧ Offer [f,g] 0 false 102 ∧ Offer [f,g] 8 false 510

theorem sparePair (h : Large s n Sized) (l : 5≤n) :
    ∃ f g t, (f::g::t).Perm s ∧ Spare f g := by
  let A (i : Nat) (f : Row) := Sized f ∧ ∃ b c : Bool, b.toNat+2*c.toNat=i ∧ Offer [f] 0 b 51 ∧ Offer [f] 4 c 255
  have t : Large s n (fun f => ∃ i, i<4 ∧ A i f) := by
    apply h.reduce (Nat.le_refl _)
    intro f p
    obtain ⟨b,c,w⟩ := p.spare
    exact ⟨_,by cases b <;> cases c <;> decide,p,b,c,rfl,w⟩
  obtain ⟨i,_,u,⟨v,w⟩,m,b⟩ := chooseClass (m:=2) t (by omega)
  match u with
  | [f,g] =>
    obtain ⟨F,B,C,r,p,q⟩ := b f (by simp)
    obtain ⟨G,U,V,k,P,Q⟩ := b g (by simp)
    have J : B=U ∧ C=V :=
      (show ∀ b c u v : Bool, b.toNat+2*c.toNat=u.toNat+2*v.toNat →
        b=u ∧ c=v by decide) _ _ _ _ (r.trans k.symm)
    obtain ⟨rfl,rfl⟩ := J
    exact ⟨_,_,v,w,F,G,doubled p P,doubled q Q⟩
  | [] | [_] | _::_::_::_ => simp at m

inductive Extras : Nat → List Row → Prop
  | nil : Extras 0 []
  | cons {n s f g} (p : Spare f g) (q : Extras n s) : Extras (n+1) (f::g::s)

theorem Extras.full (h : Extras n s) (e : Full (t.map (shear b)) 140) :
    Full ((s++t).map (shear b)) (140+2*n) := by
  induction h with
  | nil => exact e
  | @cons n s f g p _ ih =>
    intro x l u
    by_cases a : x≤4*(140+2*(n:Int))
    · have r := (p.2.2.1.shear b).add (ih x l (by omega))
      rw [Int.zero_add] at r
      apply r.down;split <;> first | omega | (split <;> omega)
    have r := (p.2.2.2.shear b).add (ih (x-8) (by omega) (by omega))
    rw [show 8+(x-8)=x by omega] at r
    apply r.down;split <;> first | omega | (split <;> omega)

#print axioms Crew.full
end RegisterLimit.Readout.Cut
