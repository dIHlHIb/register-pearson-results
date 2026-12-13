import SlopeSpan
import SlopeRescue

/-! Simultaneously use several low-width senders. A deficiency of k
    levels can be charged to at most k of them, with no row reused. -/
namespace Slope
open UniqueSum UniqueSum.Group
variable {G : Type} [Group G]

private theorem selectRows {l : List (Row G)} {w : Nat} {d : G}
    (h : Widths d l w) (k : Nat) (hk : k=0 ∨ w+k ≤ 8*l.length) :
    ∃ hi rest, l.Perm (hi ++ rest) ∧ hi.length ≤ k ∧
    ∃ z, z ≤ 7*hi.length ∧
      52*l.length+21*k+29*z ≤ 3*w+255*hi.length+total RowN.r rest ∧
      ∃ u v, Path hi (mul d z) u v ∧ v+255*hi.length ≤ u := by
  induction h generalizing k with
  | nil =>
    have z : k=0 := by simp at hk; omega
    subst k
    exact ⟨[],[],List.Perm.refl _,by simp,0,by simp,by simp [total],0,0,Path.nil,by simp⟩
  | @cons a l n w low cap more ih =>
    rw [List.length_cons] at hk ⊢
    by_cases take : n<8 ∧ 0<k
    · obtain ⟨hi,r,p,size,z,cost,budget,u,v,t,qv⟩ := ih (k-(8-n)) (by omega)
      obtain ⟨i,le,s⟩ := fullStep a d n cap
      refine ⟨a::hi,r,p.cons _,by simp only [List.length_cons]; omega,
        i+z,by simp only [List.length_cons]; omega,?_,255+u,0+v,?_,?_⟩
      · rw [List.length_cons]
        omega
      · rw [mul_add]
        exact Path.cons s t
      · rw [List.length_cons]
        omega
    · obtain ⟨hi,r,p,size,z,cost,budget,u,v,t,qv⟩ := ih k (by omega)
      have price := localPrice a
      refine ⟨hi,a::r,(p.cons a).trans List.perm_middle.symm,size,z,cost,?_,u,v,t,qv⟩
      change _ ≤ 3*(n+w)+255*hi.length+(a.r+total RowN.r r)
      omega

theorem manyLower {l : List (Row G)} {w k D : Nat} {d : G}
    (h : Widths d l w) (hk : w+k ≤ 8*l.length)
    (v : Valid l D) (hh : 8*k ≤ helpers d l) : 14*l.length+12*k ≤ D := by
  obtain ⟨hi,rest,perm,size,z,c,b,p⟩ := selectRows h k (Or.inr hk)
  exact rescueMany v hh perm size ⟨z,c,by omega,p⟩

#print axioms manyLower
end Slope
