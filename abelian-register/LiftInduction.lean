import LiftHalf
import LookupSharp
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat}

theorem forcedDouble {Q : Nat} (big : 128≤Q) (dim : ∃ j : Nat, Q=2^j)
    (ih : Forced (2*Q)) : Forced (4*Q) := by
  classical
  intro s n
  apply Classical.byContradiction;intro no
  let P (z : Int) (b : Bool) (i : Nat) := ∃ u, Run s i u b ∧ u%(16*(Q:Int))=z
  have lo (z : Int) (b : Bool) :
      ∃ y : Int, ∀ x u, Run s x u b → u%(16*(Q:Int))=z → 0≤x-y ∧ x-y≤(204*Q-3:Nat) := by
    by_cases p : ∃ i, P z b i
    · obtain ⟨i,h⟩ := p
      obtain ⟨j,⟨a,v,w⟩,e⟩ := RegisterLower.least (P z b) i h
      refine ⟨j,?_⟩
      intro x u X h
      have g := (inputRange X).1
      have m := e x.toNat ⟨u,by rwa [Int.toNat_of_nonneg g],h⟩
      have q : ¬204*(Q:Int)-2≤x-j := fun k =>
        no ⟨_,⟨_,_,_,_,_,X,v,rfl,by omega⟩,by
          rw [show 4*((4*Q:Nat):Int)=16*Q by omega];exact congrDiff.mp (h.trans w.symm)⟩
      omega
    refine ⟨0,?_⟩
    intro x u X h
    have g := (inputRange X).1
    exact False.elim (p ⟨x.toNat,u,by rwa [Int.toNat_of_nonneg g],h⟩)
  have g : TightFit Q s := ⟨dim,big,n,fun z b => Classical.choose (lo z b),
    fun _ _ _ p => by dsimp only;have := Classical.choose_spec (lo _ _) _ _ p rfl;omega⟩
  obtain ⟨r,a,e,h⟩ := wideCalibrate g
  apply mergeHalf h ih
  refine ⟨fun y b => Classical.choose (lo (a*y%(16*(Q:Int))) b),?_⟩
  intro x d b p
  obtain ⟨l,q,rfl⟩ := scaleBack p
  dsimp only
  rw [undoWide e]
  exact Classical.choose_spec (lo _ _) _ _ q rfl

/-- No decoder is assumed. Two input sums in one fiber must differ by
    at least 51 times the number of rows, minus two. -/
theorem dyadicForced (k : Nat) (big : 8≤k) : Forced (2^k) := by
  induction k with
  | zero => contradiction
  | succ k ih =>
    by_cases h : k=7
    · subst k
      intro t l
      obtain ⟨x,y,z,w,b,u,v,e,d⟩ := lookupCollision (s:=t) l
      exact ⟨_,⟨x,y,z,w,b,u,v,rfl,d⟩,congrDiff.mp e⟩
    have n : 2^k=2*2^(k-1) := by rw [←Nat.pow_succ',show (k-1).succ=k by omega]
    have p := ih (by omega)
    rw [n] at p
    rw [Nat.pow_succ,n,show 2*2^(k-1)*2=4*2^(k-1) by omega]
    exact forcedDouble (Nat.pow_le_pow_right (by decide : 0<2) (show 7≤k-1 by omega))
      ⟨_,rfl⟩ p

#print axioms dyadicForced
end RegisterLimit.Readout
