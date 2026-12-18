import CutCross
namespace RegisterLimit.Readout.Cut
open RegisterLimit.Weighted RegisterLimit.Binary
variable {s t u v : List Row} {f g : Row} {x y a d z M w r : Int} {b c : Bool}
variable {n m k i j Q : Nat}

theorem threeUnits (p : Active f) (b : Bool) : Pay f b 3 := by
  apply Classical.byContradiction;intro h
  cases b
  · have n (i j : Nat) (l : i≤8) (u : i+4≤j) (v : j≤8) : f.bit i≠f.bit j := by
      intro r
      have := same h (by omega) (by omega) r
      unfold R at *;omega
    have a := n 0 4 (by decide) (by decide) (by decide)
    have c := n 0 8 (by decide) (by decide) (by decide)
    exact n 4 8 (by decide) (by decide) (by decide) (two a c.symm).symm
  obtain ⟨i,l,u⟩ := p
  have v := cross h l (by decide) u
  have k := cross h l (by decide : 6≤255)
    (show f.bit i≠f.bit 6 by
      have e : f.bit 6=f.bit 0 := by
        apply Classical.byContradiction;intro z
        have := cross h (by decide) (by decide) z
        unfold R at *;omega
      rw [e];exact u)
  unfold R at *;omega

def Earn (s : List Row) (b : Bool) (w a : Int) :=
  ∃ x d, Delta s x d b ∧ w≤x-52*d ∧ -(s.length:Int)-a≤x

theorem Pay.earn (p : Pay f b w) : Earn [f] b w 255 := by
  obtain ⟨i,j,l,u,rfl,a⟩ := p
  exact ⟨_,_,Delta.one f l u,by unfold R at a;omega,by simp;omega⟩

theorem Earn.add (p : Earn s b x a) (q : Earn t c y d) : Earn (s++t) (xor b c) (x+y) (a+d) := by
  obtain ⟨_,_,k,l,m⟩ := p
  obtain ⟨_,_,v,w,n⟩ := q
  exact ⟨_,_,k.add v,by omega,by rw [List.length_append];omega⟩

theorem Earn.bound (p : Earn s false x a) (q : Linear s) (u : a≤510) : x+2≤51*(s.length:Int) := by
  obtain ⟨_,_,k,l,m⟩ := p
  have := (q k).2 (by omega);omega

theorem earnAll (s : List Row) : ∃ b, Earn s b (51*(s.length:Int)) 0 := by
  induction s with
  | nil => exact ⟨_,_,_,.nil,by simp,by simp⟩
  | cons f t ih =>
    obtain ⟨i,j,l,u,b,w⟩ := common51 f
    have r : Earn [f] (xor (f.bit i) (f.bit j)) 51 0 :=
      ⟨_,_,Delta.one f l u,by unfold R at w;omega,by simp;omega⟩
    obtain ⟨c,q⟩ := ih
    rw [List.length_cons,Int.natCast_add,Int.natCast_one,Int.mul_add,Int.mul_one,Int.add_comm]
    exact ⟨_,r.add q⟩

theorem Linear.perm (p : Linear s) (u : t.Perm s) : Linear t := by
  intro x d h;rw [u.length_eq];exact p (h.perm u)

theorem hasActive (h : Linear (f::s)) (a : Small f) : Active f := by
  apply Classical.byContradiction;intro k
  have v : f.bit 255=f.bit 0 := Classical.byContradiction fun e => k ⟨255,by decide,e⟩
  have A : Pay f false 99 := ⟨255,0,by decide,by decide,by simp [v],
    by have := a _ _ (by decide) (by decide) v;unfold R;omega⟩
  by_cases u : ∃ g∈s,Active g
  · obtain ⟨g,m,l⟩ := u
    obtain ⟨t,z⟩ := Within.pick m
    obtain ⟨b,w⟩ := earnAll t
    have r := A.earn.add ((threeUnits l b).earn.add w)
    rw [Bool.xor_self,Bool.xor_false] at r
    have K := r.bound (h.perm (z.cons f)) (by decide)
    simp only [List.length_append,List.length_cons,List.length_nil] at K;omega
  have g : Earn s false (51*(s.length:Int)) 0 := by
    obtain ⟨b,x,d,⟨_,_,_,_,_,_,p,q,r,w,rfl⟩,l⟩ := earnAll s
    exact ⟨x,d,⟨_,_,_,_,_,_,p,q,r,w,by rw [p.fixed q (fun g m r => u ⟨g,m,r⟩),Bool.xor_self]⟩,l⟩
  have := (A.earn.add g).bound h (by decide)
  simp at this;omega

#print axioms hasActive
end RegisterLimit.Readout.Cut
