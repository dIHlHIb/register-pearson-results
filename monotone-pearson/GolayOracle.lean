import GolayProfile
namespace TripleSearch

namespace Trains

/-- An adaptive query may return a Boolean or an exact numerical
value. The output only needs to say whether any position passed. -/
inductive Search (A : Type) (N : Nat) where
  | stop (b : Bool)
  | probe (i : Fin N) (next : A → Search A N)

variable {A : Type} {N : Nat}

def answer : Search A N → (Fin N → A) → Bool
  | .stop b,_ => b
  | .probe i next,x => answer (next (x i)) x

def path : Search A N → (Fin N → A) → List Nat
  | .stop _,_ => []
  | .probe i next,x => i.val :: path (next (x i)) x

theorem separates (t : Search A N) (x y : Fin N → A) (diff : answer t x≠answer t y) :
    ∃ i : Fin N, i.val ∈ path t x ∧ x i≠y i := by
  induction t with
  | stop => exact False.elim (diff rfl)
  | probe i next ih =>
    by_cases h : x i=y i
    · simp only [answer,←h] at diff
      obtain ⟨j,p,q⟩ := ih (x i) diff
      exact ⟨j,by simp [path,p],q⟩
    exact ⟨i,by simp [path],h⟩

def cover (r : Nat) (is : List Nat) :=
  is.flatMap fun i => (List.range (2*r-1)).map (fun j => i+j+1-r)

theorem cost (r : Nat) (is : List Nat) :
    (cover r is).length=is.length*(2*r-1) := by
  induction is with
  | nil => simp [cover]
  | cons i is ih =>
    unfold cover at *
    rw [List.flatMap_cons,List.length_append,List.length_map,List.length_range,ih,
      List.length_cons,Nat.succ_mul is.length,Nat.add_comm (2*r-1)]

def gap (i j : Nat) := i-j+(j-i)

theorem countRange (n : Nat) (is : List Nat) (h : List.range n ⊆ is) :
    n≤is.length := by
  induction n generalizing is with
  | zero => omega
  | succ n ih =>
    have u : n ∈ is := h (List.mem_range.mpr (by omega))
    have v : List.range n ⊆ is.erase n := by
      intro i hi
      have lt := List.mem_range.mp hi
      apply (List.mem_erase_of_ne (by omega : i≠n)).mpr
      exact h (List.mem_range.mpr (by omega))
    have w := ih _ v
    rw [List.length_erase_of_mem u] at w
    have p : 0<is.length := List.length_pos_of_mem u
    omega

theorem needed (t : Search A N) (x : Fin N → A) (alt : Fin N → Fin N → A)
    (r : Nat) (same : ∀ u i, r≤gap i.val u.val → x i=alt u i)
    (diff : ∀ u, answer t x≠answer t (alt u)) :
    N≤(path t x).length*(2*r-1) := by
  have sub : List.range N ⊆ cover r (path t x) := by
    intro j hj
    let u : Fin N := ⟨j,List.mem_range.mp hj⟩
    obtain ⟨i,p,q⟩ := separates t x (alt u) (diff u)
    have h : gap i.val j<r := Nat.lt_of_not_ge (fun h => q (same u i h))
    unfold gap at h
    apply List.mem_flatMap.mpr
    exact ⟨i.val,p,List.mem_map.mpr ⟨j+r-1-i.val,List.mem_range.mpr (by omega),by omega⟩⟩
  have h := countRange _ _ sub
  rwa [cost] at h

theorem allStarts (t : Search Bool N)
    (ok : answer t (fun _ => false)=false)
    (hit : ∀ u : Fin N, answer t (fun i => decide (i=u))=true) :
    N≤(path t (fun _ => false)).length := by
  have h := needed t (fun _ => false) (fun u i => decide (i=u)) 1
    (fun u i e => by
      have ne : i≠u := by intro p; subst i; unfold gap at e; omega
      simp [ne])
    (fun u => by rw [ok,hit]; decide)
  simpa using h

/-- An arbitrary encoding of a common baseline and signal. -/
theorem numerical (t : Search A N) (f : Int → A)
    (diff : ∀ u : Fin N, answer t (fun _ => f 0) ≠
      answer t (fun i => f (signal profile (gap i.val u.val)))) :
    N≤(path t (fun _ => f 0)).length * 16777215 :=
  needed t _ (fun u i => f (signal profile (gap i.val u.val))) 8388608
    (fun _ _ e => by dsimp; rw [(side _ (by omega)).2 e]) diff

#print axioms separates
#print axioms cost
#print axioms countRange
#print axioms needed
#print axioms allStarts
#print axioms numerical
end Trains
end TripleSearch
