import ReadPick
namespace RegisterLimit.Readout
variable {s t : List Row} {f : Row} {x y z w K U : Int} {b c : Bool}
variable {V : Bool → Int} {D : Nat}

variable {R : Int}

theorem Tight.cap (p : Tight s U) (q : Seen s U R false) : R≤13052 := by
  obtain ⟨x,y,z,w,b,c,l,r,e,rfl⟩ := q
  have eq : b=c := by cases b <;> cases c <;> first | rfl | contradiction
  subst c;exact p _ _ _ _ _ l r

theorem impossible (len : s.length=256) (u : Narrow s) (p : Tight s U) (kind : U=51 ∨ U=52) :
    False := by
  obtain ⟨M,R,b,⟨x,y,z,w,c,d,l,r,a⟩,price,seen,h⟩ := choose s U
  have sum : M≤1023 := by rw [←a];exact u _ _ _ _ _ _ l r
  cases b with
  | false =>
    have := p.cap seen
    rw [len] at price
    unfold Price at price
    rcases kind with eq|eq <;> subst U <;> omega
  | true =>
    obtain ⟨f,K,T,fits,fee,turn⟩ := h rfl
    have localCap : Only f U (13052-T) := by
      intro i j a d e
      have := p.cap (turn _ _ a d e)
      omega
    have bounds := special fits localCap kind
    rw [len] at fee
    unfold Price at fee
    rcases kind with eq|eq <;> subst U <;> omega

theorem affineLower (ok : Works s U V D) (len : s.length=256) (pos : 0≤U) : 6527≤D := by
  by_cases e : D≤6526
  · obtain ⟨t,l,r,q,u⟩ := reduce ok pos len e
    exact False.elim (impossible l r q u)
  omega
#print axioms impossible
#print axioms affineLower

end RegisterLimit.Readout
