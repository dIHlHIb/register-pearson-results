import Rigidity
import Compiler
namespace GridCost
variable {n k i j w : Nat} {H F : Nat → Nat}
variable [NeZero w] {s : List (Gate w)} {g : Gate w}

def Record (H : Nat → Nat) (q : Fin w) (x y : Nat) :=
  ∃ i, headAt H i ∧ cnt i (headAt H)=q.val ∧ i≤x ∧ H i≤y

theorem nameUnique (a : headAt H i) (b : headAt H j)
    (e : cnt i (headAt H)=cnt j (headAt H)) : i=j := by
  rcases Nat.lt_trichotomy i j with l|l|l
  · have := rankLt a l;omega
  · exact l
  have := rankLt b l;omega

theorem handoff (room : cnt (n+1) (fall H)+1≤w) (q : Fin w) (b : Bool) :
    ∃ r : Fin w, ∀ x y, x≤n → Record (back H) q x y →
      Record H r (x+val b) (y+val (!b)) := by
  by_cases act : ∃ i, headAt (back H) i ∧ cnt i (headAt (back H))=q.val ∧ i≤n
  · obtain ⟨i,p,l,u⟩ := act
    obtain ⟨j,d,e,f⟩ := representative H (i+val b)
    have vb : val b≤1 := by cases b <;> decide
    have t := rankLt d (by omega : j<n+1+1)
    rw [headCount] at t
    refine ⟨⟨cnt j (headAt H),by omega⟩,?_⟩
    rintro x y _ ⟨k,m,r,a,z⟩
    have := nameUnique m p (r.trans l.symm)
    subst k
    refine ⟨_,d,rfl,by omega,?_⟩
    unfold back at z
    cases b <;> simp [val] at f ⊢ <;> omega
  refine ⟨0,?_⟩
  rintro x y z ⟨k,m,r,a,_⟩
  exact (act ⟨_,m,r,by omega⟩).elim

def Sound (s : List (Gate w)) (H : Nat → Nat) :=
  ∀ q x y, Reach s q x y → Record H q x y

theorem lastBound (h : Sound s H) : used s ≤ cnt s.length (fall H)+1 := by
  rw [←headCount]
  apply embed id
  · rintro _ _ ⟨q,x,y,e,r⟩
    obtain ⟨k,p,f,m,_⟩ := h q x y r
    have := r.total
    rw [id_eq,←e,←f];exact rankLt p (by omega)
  exact fun _ _ _ _ _ _ u => u

theorem correct (v : Valid s.length H) (h : Sound s H) : Covers s H := by
  intro k l
  obtain ⟨q,x,y,c,p,f,e⟩ := attain s k
  obtain ⟨i,a,r,m,_⟩ := h q _ _ p
  obtain ⟨j,b,z,_,u⟩ := h q _ _ f
  have := nameUnique a b (r.trans z.symm)
  exact Nat.le_trans (v.ordered (by omega : j≤k) l) u

theorem synth (v : Valid n H) (cap : Fits w n H) :
    ∃ s : List (Gate w), s.length=n ∧ Sound s H ∧ size s ≤ n+1+total H (n+1) := by
  induction n generalizing H with
  | zero =>
    refine ⟨[],rfl,?_,by rw [sizeEmpty];omega⟩
    intro q x y p
    cases p
    exact ⟨0,.inl rfl,rfl,by omega,by rw [v.zero];omega⟩
  | succ n ih =>
    rw [Fits] at cap
    obtain ⟨s,l,h,c⟩ := ih v.prev cap.2
    let g : Gate w := fun q b => Classical.choose (handoff cap.1 q b)
    have ok : Sound (g::s) H := by
      intro q x y p
      cases p with
      | one f =>
        have := f.total
        exact Classical.choose_spec (handoff cap.1 _ true) _ _ (by omega) (h _ _ _ f)
      | zero f =>
        have := f.total
        exact Classical.choose_spec (handoff cap.1 _ false) _ _ (by omega) (h _ _ _ f)
    have z := lastBound ok
    rw [List.length_cons,l] at z
    refine ⟨g::s,by simp [l],ok,?_⟩
    rw [size,slope v];omega

theorem jointOptimum (v : Valid n H) :
    (∃ s : List (Gate w), s.length=n ∧ Answers s H ∧ size s=n+1+total H (n+1)) ↔
    Fits w n H := by
  constructor
  · rintro ⟨s,l,h,c⟩
    subst n;exact (rigidity v (equivalent.mp h) (by omega)).1
  intro cap
  obtain ⟨s,l,h,c⟩ := synth v cap
  subst n
  have p := correct v h
  have := optimalLower p
  exact ⟨s,rfl,equivalent.mpr p,by omega⟩

theorem unlimited (v : Valid n H) (u : n+1≤w) :
    ∃ s : List (Gate w), s.length=n ∧ Answers s H ∧ size s=n+1+total H (n+1) :=
  (jointOptimum v).mpr (wideEnough H u)

#print axioms optimalLower
#print axioms jointOptimum
#print axioms unlimited
end GridCost
