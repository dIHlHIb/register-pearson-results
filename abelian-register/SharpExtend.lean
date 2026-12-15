import SharpRay
namespace WordSum
open UniqueSum UniqueSum.Group
open Slope (mul mul_add delta delta_eq delta_spec cancelR imageLower imageExhaust shortCover)
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G]
variable {A B C : G → Prop} {a b : Row G} {l r t : List (Row G)}
  {d e : G} {i j n m k L J : Nat}

/-- Consecutive translates that touch or overlap have no gap.
A first return to zero is ruled out by the two summands. -/
private theorem advance {u v : Nat} (f : Free d (L+u))
    (h : ∀ x, ray d (L+u) x → plus (ray d L) B x)
    (ok : apart (ray d L) B) (fit : v≤u+L+1)
    (g : B (mul d v)) (nz : mul d v≠0) :
    Free d (L+v) ∧ ∀ x, ray d (L+v) x → plus (ray d L) B x := by
  have cover (i : Nat) (p : L+u<i) (q : i≤L+v) :
      ∃ x, ray d L x ∧ x+mul d v=mul d i :=
    ⟨_,⟨i-v,by omega,rfl⟩,by rw [←mul_add,Nat.sub_add_cancel (by omega)]⟩
  constructor
  · intro i pi qi eq
    by_cases le : i≤L+u
    · exact f i pi le eq
    obtain ⟨x,hx,e⟩ := cover i (by omega) qi
    exact nz (ok x _ hx g (e.trans eq)).2
  rintro _ ⟨i,hi,rfl⟩
  by_cases le : i≤L+u
  · exact h _ ⟨_,le,rfl⟩
  obtain ⟨x,hx,e⟩ := cover i (by omega) hi
  exact ⟨_,_,hx,g,e⟩

private theorem beginRay (bz : B 0) :
    ∀ x, ray d (L+0) x → plus (ray d L) B x :=
  fun _ hx => ⟨_,_,hx,bz,rightZero _⟩

theorem stride (f : Free d L) (g : Free (mul d k) J) (ok : apart (ray d L) (ray (mul d k) J))
    (small : k≤L+1) :
    Free d (L+J*k) ∧ plus (ray d L) (ray (mul d k) J)=ray d (L+J*k) := by
  have run (j : Nat) (h : j≤J) : Free d (L+j*k) ∧
      ∀ x, ray d (L+j*k) x → plus (ray d L) (ray (mul d k) J) x := by
    induction j with
    | zero => rw [Nat.zero_mul]; exact ⟨f,beginRay (origin _ _)⟩
    | succ j ih =>
      obtain ⟨a,b⟩ := ih (by omega)
      apply advance a b ok (by rw [Nat.succ_mul]; omega)
      · exact ⟨_,h,(mulTimes _ _ _).symm⟩
      rw [←mulTimes]
      exact g _ (by omega) h
  obtain ⟨a,b⟩ := run J (by omega)
  refine ⟨a,?_⟩
  funext x; apply propext
  refine ⟨?_,b _⟩
  rintro ⟨_,_,⟨i,hi,rfl⟩,⟨j,hj,rfl⟩,rfl⟩
  exact ⟨_,Nat.add_le_add hi (Nat.mul_le_mul_right _ hj),by rw [mulTimes,mul_add]⟩

theorem contained (h : Coords a d n) : ∀ x, a.set x → ray d n x := by
  obtain ⟨c,z,rfl,s,p⟩ := h
  rintro x (rfl|⟨i,j,ij,u,e⟩)
  · exact origin _ _
  have g := s i j ij u
  have t : c j≤c a.n := by
    by_cases b : j=a.n
    · simp [b]
    exact Nat.le_of_lt (s _ _ (by omega) (by omega))
  refine ⟨c j-c i,by omega,?_⟩
  apply cancelR _ _ (a.p i)
  rw [←e,p j u,p i (by omega),←mul_add,Nat.sub_add_cancel (by omega)]

private theorem traverse (f : Free d L) (ok : apart (ray d L) a.set)
    (steps : ∀ i, i<a.n → ray d L (delta (a.p (i+1)) (a.p i)))
    (j : Nat) (hj : j≤a.n) :
    ∃ c : Nat → Nat, c 0=0 ∧ (∀ i k, i<k → k≤j → c i<c k) ∧
      (∀ i, i≤j → a.p i=mul d (c i)) ∧ Free d (L+c j) ∧
      ∀ x, ray d (L+c j) x → plus (ray d L) a.set x := by
  induction j with
  | zero =>
    exact ⟨fun _ => 0,rfl,fun i k h g => by omega,fun i h => by
      rw [show i=0 by omega,a.start]; rfl,f,beginRay (base _)⟩
  | succ j ih =>
    obtain ⟨c,z,s,p,u,b⟩ := ih (by omega)
    obtain ⟨k,hk,e⟩ := steps j hj
    have t := (delta_eq _ _ _).mp e
    have eq : a.p (j+1)=mul d (c j+k) := by
      rw [t,p j (by omega),mul_add,add_comm]
    have pos : 0<k := by
      by_cases zero : k=0
      · rw [zero,show mul d 0=0 from rfl,zero_add] at t
        exact (a.distinct _ _ (by omega) hj t.symm).elim
      omega
    have v := (rowWalk a).belongs (show 0<j+1 by omega) hj
    change a.set (a.p (j+1)) ∧ a.p (j+1)≠0 at v
    rw [eq] at v
    have more := advance u b ok (v:=c j+k) (by omega) v.1 v.2
    let r (i : Nat) := if i≤j then c i else c j+k
    refine ⟨r,by simp [r,z],?_,?_,by simpa [r,show ¬j+1≤j by omega] using more⟩
    · intro i l il hl
      unfold r
      rw [if_pos (show i≤j by omega)]
      split
      · exact s _ _ il (by omega)
      by_cases b : i=j
      · rw [b]; omega
      have := s i j (by omega) (by omega)
      omega
    intro i hi
    unfold r
    split
    · exact p _ (by omega)
    rwa [show i=j+1 by omega]

theorem extension (f : Free d L) (ok : apart (ray d L) a.set)
    (small : card (plus (ray d L) a.set)<2*L+a.n+1) :
    ∃ w, Coords a d w ∧ Free d (L+w) ∧ plus (ray d L) a.set=ray d (L+w) := by
  have steps (i) (h : i<a.n) : ray d L (delta (a.p (i+1)) (a.p i)) := by
    apply Classical.byContradiction
    exact fun no => (Nat.not_le_of_lt small)
      ((path f).armsLower (rowWalk a) (origin _ _) (base _) ok h no)
  obtain ⟨c,z,s,p,f,b⟩ := traverse f ok steps a.n (by omega)
  have lift : Coords a d (c a.n) := ⟨c,z,rfl,s,p⟩
  refine ⟨_,lift,f,?_⟩
  funext x; apply propext
  refine ⟨?_,b _⟩
  rintro ⟨_,y,⟨i,hi,rfl⟩,hy,rfl⟩
  obtain ⟨j,hj,rfl⟩ := contained lift _ hy
  exact ⟨_,Nat.add_le_add hi hj,(mul_add _ _ _).symm⟩

#print axioms stride
#print axioms extension

end WordSum
