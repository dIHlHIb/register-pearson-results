import Tradeoff
namespace GridCost
variable {w : Nat} [NeZero w] {s : List (Gate w)} {g : Gate w}
variable {A B t i j k a b u v : Nat}

/-- A fixed answer at the tie gives an ordinary threshold. The desired
    output is true exactly when at least A ones occur, for length A+B-1. -/
def Strict (s : List (Gate w)) (A B : Nat) :=
  ∀ q x y c d, Reach s q x y → Reach s q c d → x<A → d<B → c≤x

theorem strictPrev (h : Strict (g::s) A B) (l : s.length+2≤A+B) : Strict s A B := by
  intro q x y c d p r u v
  by_cases e : x+1<A
  · have := h _ _ _ _ _ (.one p) (.one r) e v;omega
  by_cases z : d+1<B
  · exact h _ _ _ _ _ (.zero p) (.zero r) u z
  have := r.total;omega

theorem strictCount (h : Strict s A B) : cnt s.length (ends (Edge s A B))=0 := by
  have none (k) : ¬ Edge s A B k := by
    rintro ⟨l,r,q,x,y,c,d,p,f,u,v⟩
    have := f.total
    have := h q _ _ _ _ p f (by omega) (by omega)
    omega
  have z (n) : cnt n (ends (Edge s A B))=0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [cnt,ih,if_neg (fun e => none _ e.1)]
  exact z _

theorem strictLower (h : Strict s A B) (l : s.length+1≤A+B) :
    total (rangeSize A B) (s.length+1) ≤ size s ∧
    ∀ t, t≤s.length → rangeSize A B t ≤ w := by
  induction s with
  | nil =>
    rw [sizeEmpty]
    have := Nat.pos_of_ne_zero (NeZero.ne w)
    simp [rangeSize,total];omega
  | cons g s ih =>
    have p : Safe (g::s) A B := by
      intro q x y c d u v e f
      have := h q x y c d u v (by omega) (by omega);omega
    have d := usedLower p (by omega)
    have e := width p (by omega)
    rw [strictCount h] at d e
    rw [List.length_cons] at l d e ⊢
    obtain ⟨r,b⟩ := ih (strictPrev h l) (by omega)
    constructor
    · rw [size,total];unfold rangeSize at *;omega
    intro t u
    by_cases z : t≤s.length
    · exact b t z
    unfold rangeSize;omega

theorem lastArea (l : t+1=A+B) :
    total (rangeSize A B) (t+1)+1=(A+1)*(B+1) := by
  have e := bandFull (a:=A+1) (b:=B+1) (n:=t+3) (by omega)
  rw [shiftTotal,total] at e
  unfold rangeSize at *;omega

theorem fixedLower (h : Solves s (A+1) (B+1)) (l : s.length+1=A+B)
    (a : 0<A) (b : 0<B) :
    min A B+1≤w ∧ (A+1)*(B+1) ≤ size s+1 := by
  have f : Strict s A B := by
    intro q x y c d p r u v
    exact (separation.mp h q _ _ _ _ p r (by omega) (by omega)).elim
  obtain ⟨z,e⟩ := strictLower f (by omega)
  specialize e (min A B) (by omega)
  unfold rangeSize at e
  have := lastArea l;omega

theorem fixedTight (room : min A B+1≤w) (l : t+1=A+B)
    (a : 0<A) (b : 0<B) :
    ∃ s : List (Gate w), s.length=t ∧ Solves s (A+1) (B+1) ∧
      size s+1=(A+1)*(B+1) := by
  have h : Diagram w A B (fun _ _ => False) := by
    constructor
    · exact fun _ _ e => e.elim
    · exact fun _ _ _ e => e.elim
    intro n u
    have := census (E:=fun _ => False) (H:=min n A) (L:=n-B)
      (t:=n) (by omega) (by omega) (fun _ e => e.elim)
    omega
  have p : Slim A B (fun _ _ => False) (fun _ => 0) := fun _ _ => Nat.zero_le _
  obtain ⟨s,len,c,inv⟩ := slimBuild p h (by omega : t+1≤A+B)
  have good : Solves s (A+1) (B+1) := by
    apply separation.mpr
    intro q x y z d u v e f
    obtain ⟨i,li,ei,pi⟩ := inv _ _ _ u
    obtain ⟨j,lj,ej,pj⟩ := inv _ _ _ v
    have := codeInj li lj (ei.trans ej.symm)
    have := v.total
    simp only [Carries,false_and,or_false,clamp] at pi pj
    omega
  have := (fixedLower good (by omega) a b).2
  have := lastArea l
  exact ⟨s,len,good,by omega⟩

#print axioms fixedTight
#print axioms fixedLower
end GridCost
