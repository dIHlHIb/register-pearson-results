import WordRoute
namespace TripleSearch

namespace Replace
open Mode

variable {q : Nat → Mode} {x : Nat → Bool} {n j : Nat}

theorem noExtra (h : legal q x n) (l : 0<j) (r : j+1<n) :
    cost (route q x n (x j)) n ≤ cost q n := by
  have a : cost q 1 + tick (marker (q 0) (x 0) (x j)) ≤ cost q (j+1) := by
    unfold marker
    split
    · exact payLeft h l (by omega) (by assumption)
    exact costMono q (by omega)
  have b : cost q (j+1) + tick (marker (q n) (x n) (x j)) ≤ cost q n := by
    unfold marker
    split
    · exact payRight h r (by assumption)
    exact costMono q (by omega)
  rw [priceRoute q x (by omega)]
  rw [cost,cost,Nat.zero_add] at a
  omega

/-- Replacement of all unfixed sites by a desired bit. The path
still has the given modes and preserves a required incoming bit. -/
def trims (q : Nat → Mode) (x : Nat → Bool) (n : Nat)
    (q' : Nat → Mode) (y : Nat → Bool) :=
  legal q' y n ∧ q' 0=q 0 ∧ q' n=q n ∧ y n=x n ∧
    (q 0=same → y 0=x 0) ∧ cost q' n ≤ cost q n ∧
    ∃ v, ∀ i, 0<i → i+1<n → y i=v

theorem target (h : legal q x n) (hn : 3≤n) (v : Bool) :
    ∃ q' y, trims q x n q' y ∧ ∀ i, i<n → y i=x i ∨ y i=v := by
  by_cases p : ∃ j, 0<j ∧ j+1<n ∧ x j=v
  · obtain ⟨j,l,r,rfl⟩ := p
    refine ⟨route q x n (x j),train q x n (x j),?_,?_⟩
    · refine ⟨routeLegal q x hn _,by simp [route],by simp [route,show n≠0 by omega],
        by simp [train,show n≠0 by omega],?_,noExtra h l r,x j,?_⟩
      · intro a; simp [train,tip,a]
      intro i u t
      simp [train,show i≠0 by omega,show i≠n by omega,show i+1≠n by omega]
    intro i hi
    by_cases a : i=0
    · subst i; by_cases z : q 0=same <;> simp [train,tip,z]
    by_cases b : i+1=n
    · have c := (h i hi).2.2
      rw [b] at c
      by_cases z : q n=same
      · exact Or.inl (by simp [train,tip,a,b,z,show i≠n by omega,c z])
      exact Or.inr (by simp [train,tip,a,b,z,show i≠n by omega])
    exact Or.inr (by simp [train,a,b,show i≠n by omega])
  refine ⟨q,x,⟨h,rfl,rfl,rfl,fun _ => rfl,Nat.le_refl _,!v,?_⟩,fun _ _ => .inl rfl⟩
  intro i a b
  have u : x i≠v := fun e => p ⟨i,a,b,e⟩
  cases c : x i <;> cases v <;> simp_all

def ones (x : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => ones x n + (x n).toNat

theorem squeeze {y : Nat → Bool} (x : Nat → Bool)
    (p : ∀ i, i<n → (y i).toNat ≤ (x i).toNat) : ones y n ≤ ones x n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [ones,ones]
    exact Nat.add_le_add (ih (fun i u => p _ (by omega))) (p n (by omega))

theorem bracketCounts (h : legal q x n) (hn : 3≤n) :
    (∃ q' y, trims q x n q' y ∧ ones y n≤ones x n) ∧
    (∃ q' y, trims q x n q' y ∧ ones x n≤ones y n) := by
  obtain ⟨a,u,p,t⟩ := target h hn false
  obtain ⟨b,v,r,s⟩ := target h hn true
  refine ⟨⟨a,u,p,squeeze x ?_⟩,⟨b,v,r,squeeze v ?_⟩⟩
  · intro i hi; rcases t i hi with e|e <;> simp [e]
  intro i hi
  rcases s i hi with e|e
  · rw [e]; exact Nat.le_refl _
  rw [e]; cases x i <;> decide

#print axioms noExtra
#print axioms target
#print axioms bracketCounts
end Replace
end TripleSearch
