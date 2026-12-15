import Compiler
import Width
import Bands
namespace GridCost
variable {w : Nat} [NeZero w] {s : List (Gate w)} {g : Gate w}
variable {A B t i j k a b u v : Nat}
variable {E : Nat → Nat → Prop}

def Slim (A B : Nat) (E : Nat → Nat → Prop) (f : Nat → Nat) :=
  ∀ t, t+1≤A+B → f t ≤ cnt t (ends (E t))

theorem atLayer {f : Nat → Nat} (h : Diagram w A B E) (p : Slim A B E f) (_l : s.length=t)
    (u : t+1≤A+B) (inv : ∀ q x y, Reach s q x y → Label A B E t q x) :
    used s + f t ≤ rangeSize A B t := by
  have c := census (E:=E t) (t:=t) (L:=t-B) (H:=min t A)
    (by omega) (by omega) (h.edge t)
  have r : used s ≤ cnt (t+1) (kept (t-B) (min t A) (E t)) := by
    apply embed id
    · rintro i _ ⟨q,x,y,e,r⟩
      obtain ⟨k,v,d,_⟩ := inv _ _ _ r
      have := v.2.1
      rw [id_eq,←e,←d]
      exact rankLt v (by omega)
    exact fun _ _ _ _ _ _ e => e
  have := p t u
  unfold rangeSize;omega

theorem slimBuild {f : Nat → Nat} (p : Slim A B E f) (h : Diagram w A B E) (u : t+1≤A+B) :
    ∃ s : List (Gate w), s.length=t ∧ size s + total f (t+1) ≤ total (rangeSize A B) (t+1) ∧
      ∀ q x y, Reach s q x y → Label A B E t q x := by
  induction t with
  | zero =>
    have inv : ∀ q x y, Reach ([] : List (Gate w)) q x y → Label A B E 0 q x := by
      intro q x y r
      cases r
      exact ⟨0,by simp [live,kept],rfl,.inl (by simp [clamp])⟩
    refine ⟨[],rfl,?_,inv⟩
    rw [size];simp only [total,Nat.zero_add]
    exact atLayer h p rfl u inv
  | succ t ih =>
    obtain ⟨s,len,bound,inv⟩ := ih (by omega)
    have ht : t+1≤A+B := by omega
    let g : Gate w := fun q b => Classical.choose (dest h ht q b)
    have valid : ∀ q x y, Reach (g::s) q x y → Label A B E (t+1) q x := by
      intro q x y r
      cases r with
      | one r =>
        have := r.total
        exact Classical.choose_spec (dest h ht _ true) _ (by omega) (inv _ _ _ r)
      | zero r =>
        have := r.total
        exact Classical.choose_spec (dest h ht _ false) _ (by omega) (inv _ _ _ r)
    have l : (g::s).length=t+1 := by simp [len]
    refine ⟨g::s,l,?_,valid⟩
    have := atLayer h p l u valid
    rw [size,total,total.eq_2 (rangeSize A B) (t+1)];omega

theorem slimCompile {f : Nat → Nat} (p : Slim A B E f) (h : Diagram w A B E)
    (len : t+2=A+B) (u : 2≤A) (v : 2≤B) :
    ∃ s : List (Gate w), s.length=t ∧ size s + total f (t+1) ≤ A*B+t ∧ Solves s A B := by
  obtain ⟨s,l,b,f⟩ := slimBuild p h (by omega : t+1≤A+B)
  rw [area len u v] at b
  refine ⟨s,l,b,separation.mpr ?_⟩
  intro q x y c d r z m n
  obtain ⟨i,li,ei,pi⟩ := f _ _ _ r
  obtain ⟨j,lj,ej,pj⟩ := f _ _ _ z
  have := codeInj li lj (ei.trans ej.symm)
  have := z.total
  unfold Carries clamp at pi pj
  omega

#print axioms slimCompile

theorem compile (h : Diagram w A B E) (len : t+2=A+B) :
    ∃ s : List (Gate w), s.length=t ∧ Solves s A B := by
  have p : Slim A B E (fun _ => 0) := fun _ _ => Nat.zero_le _
  obtain ⟨s,l,_,f⟩ := slimBuild p h (by omega : t+1≤A+B)
  refine ⟨s,l,separation.mpr ?_⟩
  intro q x y c d u v e z
  obtain ⟨i,li,ei,pi⟩ := f _ _ _ u
  obtain ⟨j,lj,ej,pj⟩ := f _ _ _ v
  have := codeInj li lj (ei.trans ej.symm)
  have := v.total
  unfold Carries clamp at pi pj
  omega

end GridCost
