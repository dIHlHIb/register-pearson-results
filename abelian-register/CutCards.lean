import CutGauge
namespace RegisterLimit.Readout.Cut
open RegisterLimit.Weighted RegisterLimit.Binary
variable {s t u v : List Row} {f g : Row} {x y a d z M w r : Int} {b c : Bool}
variable {n m k i j Q : Nat}

def Offer (s : List Row) (d : Int) (b : Bool) (x : Int) :=
  ∃ y, Delta s y d b ∧ x≤y

theorem Offer.add (p : Offer s d b x) (q : Offer t z c y) :
    Offer (s++t) (d+z) (xor b c) (x+y) := by
  obtain ⟨_,p,r⟩ := p
  obtain ⟨_,q,l⟩ := q
  exact ⟨_,p.add q,by omega⟩

theorem Offer.down (p : Offer s d b x) (k : y≤x) : Offer s d b y := by
  obtain ⟨_,p,r⟩ := p
  exact ⟨_,p,by omega⟩

theorem Offer.shear (p : Offer s d b x) (r : Bool) :
    Offer (s.map (Readout.shear r)) d (xor b (wire r d)) x := by
  obtain ⟨v,⟨_,_,z,w,_,_,p,q,l,rfl,rfl⟩,h⟩ := p
  refine ⟨v,⟨_,_,_,_,_,_,runShear r p,runShear r q,l,rfl,?_⟩,h⟩
  rw [xorSwap,←wireAdd,show wire r (z+w)=wire r (z-w) by unfold wire;rw [show (z+w)%2=(z-w)%2 by omega]]

structure Card where
  neg : Bool
  zero : Bool
  one : Bool
  two : Bool
  three : Bool
  four : Bool

def Card.id (k : Card) := k.neg.toNat + 2*k.zero.toNat + 4*k.one.toNat +
    8*k.two.toNat + 16*k.three.toNat + 32*k.four.toNat

theorem Card.number (k : Card) : k.id < 64 := by
  have u (b : Bool) : b.toNat≤1 := by cases b <;> decide
  unfold Card.id
  have := u k.neg;have := u k.zero;have := u k.one;have := u k.two
  have := u k.three;have := u k.four;omega

theorem Card.unique {k j : Card} (h : k.id=j.id) : k=j := by
  have u (b : Bool) : b.toNat≤1 := by cases b <;> decide
  have K (b c : Bool) : b.toNat=c.toNat → b=c := by cases b <;> cases c <;> decide
  have := u k.neg;have := u k.zero;have := u k.one;have := u k.two
  have := u k.three;have := u k.four
  have := u j.neg;have := u j.zero;have := u j.one;have := u j.two
  have := u j.three;have := u j.four
  unfold Card.id at h
  suffices k.neg=j.neg ∧ k.zero=j.zero ∧ k.one=j.one ∧ k.two=j.two ∧ k.three=j.three ∧ k.four=j.four by
    cases k;cases j;simp_all
  refine ⟨K _ _ ?_,K _ _ ?_,K _ _ ?_,K _ _ ?_,K _ _ ?_,K _ _ ?_⟩ <;> omega

structure Shows (f : Row) (k : Card) : Prop where
  law : Aligned52 f.m
  neg : Offer [f] (-1) k.neg (-1)
  zero : Offer [f] 0 k.zero 51
  one : Offer [f] 1 k.one 103
  two : Offer [f] 2 k.two 155
  three : Offer [f] 3 k.three 207
  four : Offer [f] 4 k.four 255
  peak : Offer [f] 3 (xor k.four (xor k.zero k.one)) 203

theorem deal (h : Aligned52 f.m) : ∃ k, Shows f k := by
  have law := h
  obtain ⟨a,l,p⟩ := h
  let V (j : Nat) := if a=0 then j else 255-j
  let F (x y : Nat) := xor (f.bit (V x)) (f.bit (V y))
  have offer (i j : Nat) (hi : i≤255) (hj : j≤255) :
      Offer [f] ((i:Int)/52-j/52) (F i j) ((i:Int)-j) := by
    rcases l with e|e
    · refine ⟨_,?_,Int.le_refl _⟩
      have g := Delta.one f hi hj
      rw [p _ hi,p _ hj,e,Int.natCast_zero,Int.add_zero,Int.add_zero] at g
      simpa only [F,V,e,if_true] using g
    · have g := Delta.one f (i:=255-j) (j:=255-i) (by omega) (by omega)
      rw [p _ (by omega),p _ (by omega),e,
        show ((↑(255-j):Int)+(4:Nat))/52-((↑(255-i):Int)+(4:Nat))/52=(i:Int)/52-j/52 by omega,
        Bool.xor_comm] at g
      exact ⟨_,by simpa only [F,V,e,show ¬(4:Nat)=0 by decide,if_false] using g,by omega⟩
  refine ⟨⟨F 51 52,F 103 52,F 103 0,F 155 0,F 207 0,F 255 0⟩,law,
    offer 51 52 (by decide) (by decide), offer 103 52 (by decide) (by decide),
    offer 103 0 (by decide) (by decide),offer 155 0 (by decide) (by decide),
    offer 207 0 (by decide) (by decide),offer 255 0 (by decide) (by decide),?_⟩
  change Offer [f] 3 (xor (F 255 0) (xor (F 103 52) (F 103 0))) 203
  have k : xor (F 255 0) (xor (F 103 52) (F 103 0)) = F 255 52 := by
    unfold F;cases f.bit (V 255) <;> cases f.bit (V 0) <;>
      cases f.bit (V 103) <;> cases f.bit (V 52) <;> decide
  rw [k]
  exact offer 255 52 (by decide) (by decide)

#print axioms deal
end RegisterLimit.Readout.Cut
