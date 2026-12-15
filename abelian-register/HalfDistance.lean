import HalfExact
namespace RegisterLimit.Readout
variable {s t : List Row} {f : Row} {x y z w K U : Int} {b c : Bool}
variable {V : Bool → Int} {D : Nat}

variable {v d e u M : Int}
variable {g : Row} {i j a k : Nat}

open Classical

theorem permInc (p : s.Perm t) : Inc s t := by
  induction p with
  | nil => exact fun _ _ _ l => l
  | cons _ _ ih => exact ih.add _
  | swap => exact fun _ _ _ l => l.swap
  | trans _ _ ih jh => exact fun _ _ _ l => jh _ _ _ (ih _ _ _ l)

noncomputable def missing (P : Row → Prop) : List Row → Nat
  | [] => 0
  | g::l => missing P l + if P g then 0 else 1

theorem tally {P : Row → Prop} (p : s.Perm t) : missing P s=missing P t := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [missing,ih]
  | swap => simp only [missing];omega
  | trans _ _ ih jh => exact ih.trans jh

theorem gather {P : Row → Prop} (n : Nat) (h : n+missing P s≤s.length) :
    ∃ t r : List Row, (t++r).Perm s ∧ r.length=n ∧ ∀ g∈r,P g := by
  induction s generalizing n with
  | nil =>
    have e : n=0 := by simp [missing] at h;omega
    exact ⟨[],[],.nil,e.symm,by simp⟩
  | cons f s ih =>
    rw [List.length_cons,missing] at h
    by_cases u : n+missing P s≤s.length
    · obtain ⟨t,r,m,l,a⟩ := ih n u
      exact ⟨f::t,r,m.cons f,l,a⟩
    have p : P f := by split at h <;> first | assumption | omega
    have b : missing P s≤s.length := by
      clear h u ih
      induction s with
      | nil => simp [missing]
      | cons g t h => rw [missing,List.length_cons];split <;> omega
    obtain ⟨t,r,m,l,a⟩ := ih (n-1) (by omega)
    refine ⟨t,f::r,List.perm_middle.trans (m.cons f),by rw [List.length_cons];omega,?_⟩
    intro g k
    rcases List.mem_cons.mp k with rfl|o
    · exact p
    exact a g o

theorem pinDichotomy {dec : Decoder} (n : s.length=256) (ok : Fits s dec D) (better : D≤6526) :
    (∀ g∈s, ¬Five g) ∨ 129≤missing Ends s := by
  by_cases h : ∃ g∈s,Five g
  · right
    obtain ⟨g,k,u⟩ := h
    let t := s.erase g
    have m : s.Perm (g::t) := List.perm_cons_erase k
    have e : Ends g := ⟨u 0 (by decide) (by decide),u 4 (by decide) (by decide)⟩
    have l := m.length_eq
    rw [List.length_cons] at l
    have c := tally (P:=Ends) m
    rw [missing,if_pos e] at c
    by_cases j : 129≤missing Ends s
    · exact j
    obtain ⟨a,r,w,o,f⟩ := gather (P:=Ends) (s:=t) 127 (by omega)
    have pi : (a++(r++[g])).Perm s := by
      rw [←List.append_assoc]
      exact (w.append_right [g]).trans (List.perm_append_comm.trans m.symm)
    have size := w.length_eq
    rw [List.length_append] at size
    have q : Fits (a++(r++[g])) dec D := fun _ _ _ l => ok _ _ _ (permInc pi _ _ _ l)
    have := pinLower (by omega) o f u q
    omega
  exact .inl (fun g l a => h ⟨g,l,a⟩)
#print axioms pinDichotomy
end RegisterLimit.Readout
