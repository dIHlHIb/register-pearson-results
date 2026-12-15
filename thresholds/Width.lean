import Paths
namespace GridCost
variable {w : Nat} [NeZero w] {s : List (Gate w)} {g : Gate w}
variable {A B t i j k a b u v : Nat}

def Witness (s : List (Gate w)) (A B k : Nat) (q : Fin w) :=
  ∃ x y c d, Reach s q x y ∧ Reach s q c d ∧ x≤k ∧ k≤c ∧
    (Edge s A B k → k<c)

theorem witness (s : List (Gate w)) (A B k : Nat) :
    ∃ q, k≤s.length → Witness s A B k q := by
  by_cases e : Edge s A B k
  · obtain ⟨_,_,q,x,y,c,d,l,r,u,v⟩ := e
    exact ⟨q, fun _ => ⟨_,_,_,_,l,r,u,by omega,fun _ => v⟩⟩
  by_cases z : k≤s.length
  · obtain ⟨q,p⟩ := walk s k z
    exact ⟨q, fun _ => ⟨_,_,_,_,p,p,Nat.le_refl _,Nat.le_refl _,fun h => (e h).elim⟩⟩
  exact ⟨0,fun h => (z h).elim⟩

theorem ordered (h : Safe s A B) {q : Fin w} (l : Witness s A B i q)
    (r : Witness s A B j q) (e : i<j)
    (u : kept (s.length-B) (min s.length A) (Edge s A B) i)
    (v : kept (s.length-B) (min s.length A) (Edge s A B) j) : False := by
  obtain ⟨x,y,_,_,p,_,a,_,_⟩ := l
  obtain ⟨_,_,c,d,_,f,_,b,z⟩ := r
  obtain ⟨m,n,_⟩ := u
  obtain ⟨_,o,no⟩ := v
  have := f.total
  have near : j=i+1 := by
    by_cases eq : j=i+1
    · exact eq
    have := h _ _ _ _ _ p f (by omega) (by omega)
    omega
  subst j
  have ei : Edge s A B i := ⟨m,by omega,_,_,_,_,_,p,f,a,by omega⟩
  apply no
  refine ⟨by omega,ei,?_⟩
  intro ej
  have := z ej
  have zz := ej.2.1
  have := h _ _ _ _ _ p f (by omega) (by omega)
  omega

theorem mapCnt {P Q : Nat → Prop} (f : Nat → Nat) (r : ∀ i, i<a → P i →
    f i<b ∧ Q (f i)) (h : ∀ i j, i<a → j<a → P i → P j → f i=f j → i=j) :
    cnt a P ≤ cnt b Q := by
  apply embed (fun k => cnt (f k) Q)
  · intro k l e
    exact rankLt (r k l e).2 (r k l e).1
  intro i j x y u v d
  apply h i j x y u v
  rcases Nat.lt_trichotomy (f i) (f j) with l|l|l
  · have := rankLt (r i x u).2 l;omega
  · exact l
  have := rankLt (r j y v).2 l;omega

def present (s : List (Gate w)) (i : Nat) :=
  ∃ (q : Fin w) (x y : Nat), q.val=i ∧ Reach s q x y

noncomputable def used (s : List (Gate w)) := cnt w (present s)

noncomputable def size : List (Gate w) → Nat
  | [] => used ([] : List (Gate w))
  | g::s => size s + used (g::s)

theorem sizeEmpty : size ([] : List (Gate w)) = 1 := by
  rw [size,used]
  have l : 0<w := Nat.pos_of_ne_zero (NeZero.ne w)
  have p : present ([] : List (Gate w)) 0 := ⟨0,0,0,rfl,.start⟩
  have lo := rankLt p l
  rw [cnt] at lo
  have hi : cnt w (present ([] : List (Gate w))) ≤ 1 := by
    apply embed id
    · rintro i _ ⟨q,x,y,e,r⟩
      cases r;subst i;exact Nat.zero_lt_succ _
    exact fun _ _ _ _ _ _ e => e
  omega

theorem usedLower (h : Safe s A B) (len : s.length ≤ A+B) :
    min s.length A + 1 - (s.length-B) ≤ used s + cnt s.length (ends (Edge s A B)) := by
  let P := kept (s.length-B) (min s.length A) (Edge s A B)
  have c : cnt (s.length+1) P + cnt s.length (ends (Edge s A B))
      = min s.length A + 1 - (s.length-B) :=
    census (by omega) (by omega) (fun k e => ⟨e.1,e.2.1⟩)
  rw [←c]
  apply Nat.add_le_add_right
  let f (k) := Classical.choose (witness s A B k)
  have spec (k) := Classical.choose_spec (witness s A B k)
  apply mapCnt (fun k => (f k).val)
  · intro k a _
    refine ⟨(f k).isLt,?_⟩
    obtain ⟨_,_,_,_,p,_,_⟩ := spec k (by omega)
    exact ⟨f k,_,_,rfl,p⟩
  intro i j a b u v eq
  have l : Witness s A B i (f i) := spec i (by omega)
  have r : Witness s A B j (f j) := spec j (by omega)
  rw [show f i=f j from Fin.ext eq] at l
  rcases Nat.lt_trichotomy i j with e|e|e
  · exact (ordered h l r e u v).elim
  · exact e
  exact (ordered h r l e v u).elim

#print axioms usedLower

theorem width (h : Safe s A B) (len : s.length ≤ A+B) :
    min s.length A + 1 - (s.length-B) ≤ w + cnt s.length (ends (Edge s A B)) := by
  have usedBound : used s ≤ w := by
    apply embed id
    · exact fun _ a _ => a
    exact fun _ _ _ _ _ _ e => e
  exact Nat.le_trans (usedLower h len) (Nat.add_le_add_right usedBound _)

#print axioms width

end GridCost
