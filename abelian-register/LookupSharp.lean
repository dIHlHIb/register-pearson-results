import MixBill
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat}

namespace Exact
theorem impossible (h : Better s) : False := by
  obtain ⟨_,A⟩ := calibrate h
  obtain ⟨_,q,H,l,u,o,w,_⟩ := reframe A
  have F : Framed _ := ⟨H,q,l,u,o,w⟩
  obtain ⟨t,k,v,_⟩ := F.narrow
  rcases structureCases k (k.oriented (k.four v)) with
    ⟨a,b,j,x,y,r⟩|⟨a,b,j,r,y⟩
  · exact noStack j x y r
  exact noMix j r y
end Exact

/-- Every collection of 256 row tables has a common observation for two
    ordinary input sums at least 13054 apart. No decoder is assumed. -/
theorem lookupCollision (n : s.length=256) :
    ∃ x y z w b, Run s x z b ∧ Run s y w b ∧ z%1024=w%1024 ∧ 13054≤x-y := by
  classical
  apply Classical.byContradiction;intro no
  let P (z : Int) (b : Bool) (i : Nat) := ∃ u, Run s i u b ∧ u%1024=z
  have lo (z : Int) (b : Bool) :
      ∃ y : Int, ∀ x u, Run s x u b → u%1024=z → 0≤x-y ∧ x-y≤13053 := by
    by_cases p : ∃ i, P z b i
    · obtain ⟨i,h⟩ := p
      obtain ⟨j,⟨a,v,w⟩,e⟩ := RegisterLower.least (P z b) i h
      refine ⟨j,?_⟩
      intro x u X h
      have g := (inputRange X).1
      have m := e x.toNat ⟨u,by rwa [Int.toNat_of_nonneg g],h⟩
      have q : ¬13054≤x-j := fun k => no ⟨_,_,_,_,_,X,v,h.trans w.symm,k⟩
      omega
    refine ⟨0,?_⟩
    intro x u X h
    have g := (inputRange X).1
    exact False.elim (p ⟨x.toNat,u,by rwa [Int.toNat_of_nonneg g],h⟩)
  exact Exact.impossible (s:=s) ⟨n,fun z b => Classical.choose (lo z b),
    fun _ _ _ p => Classical.choose_spec (lo _ _) _ _ p rfl⟩

theorem schemeSize : scheme.length=256 := by
  rw [scheme,List.length_cons,List.length_cons,List.length_replicate]

/-- Sharp threshold for interval length, including odd lengths. -/
theorem diameterExact (B : Nat) :
    (∃ s : List Row, s.length=256 ∧
      ∀ x y z w b, Run s x z b → Run s y w b → z%1024=w%1024 → x-y≤B) ↔ 13054≤B := by
  constructor
  · rintro ⟨s,n,p⟩
    obtain ⟨_,_,_,_,_,r,t,m,u⟩ := lookupCollision n
    have := p _ _ _ _ _ r t m;omega
  intro a
  refine ⟨scheme,schemeSize,?_⟩
  intro x y z w b p q e
  have k := sharp _ _ _ p
  have := sharp _ _ _ q
  rw [e] at k;omega

/-- Unrestricted lookup tables on the sum in C1024 × C2 cannot beat 6527. -/
theorem lookupLower {D : Nat} {dec : Decoder} (n : s.length=256) (ok : Fits s dec D) :
    6527≤D := by
  apply Nat.le_of_not_gt
  intro h
  apply Exact.impossible (s:=s)
  refine ⟨n,fun z b => dec z b-D,?_⟩
  intro x z b p
  have := ok _ _ _ p;simp only [Bool.false_eq_true,if_false];omega

/-- Exact minimax absolute error, with arbitrary byte encoders and an arbitrary
    integer-valued lookup decoder. -/
theorem lookupExact (D : Nat) :
    (∃ (s : List Row) (dec : Decoder), s.length=256 ∧ Fits s dec D) ↔ 6527≤D := by
  constructor
  · rintro ⟨s,d,n,p⟩;exact lookupLower n p
  intro h
  refine ⟨scheme,fun z b => 51*z+bias b,schemeSize,?_⟩
  intro x z b p
  have := sharp _ _ _ p
  dsimp only;omega

#print axioms lookupCollision
#print axioms diameterExact
#print axioms lookupLower
#print axioms lookupExact
end RegisterLimit.Readout
