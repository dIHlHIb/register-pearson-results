import ScaleAverage
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


/-- Each affine piece has bounded length or has been zeroed. -/
inductive Cover (L : Nat) : Seq → Nat → Nat → Prop
  | nil (x : Seq) : Cover L x 0 0
  | push {x : Seq} {m n k : Nat} :
      ((m≤L ∧ AP x m 1) ∨ (∀ i, i<m → x i=0)) →
      Cover L (shift x m) n k → Cover L x (m+n) (k+1)

variable {x y : Seq} {n m k l L : Nat}

theorem Cover.change (p : Cover L x n k) (h : ∀ i, i<n → x i=y i) : Cover L y n k := by
  induction p generalizing y with
  | nil => exact .nil _
  | @push x m n k g _ ih =>
    apply Cover.push _ (ih (fun i r => h (m+i) (by omega)))
    rcases g with ⟨v,a⟩|z
    · exact .inl ⟨v,changeAP a (fun i t => h i (by omega))⟩
    right;intro i t;rw [←h i (by omega),z i t]

theorem Cover.join (p : Cover L x n k) (q : Cover L (shift x n) m l) :
    Cover L x (n+m) (k+l) := by
  induction p with
  | nil => rw [start] at q;simpa
  | @push x u n j g _ ih =>
    rw [Nat.add_assoc,show j+1+l=j+l+1 by omega]
    exact Cover.push g (ih (by rwa [move]))

theorem Cover.cat (p : Cover L x n k) (q : Cover L y m l) :
    Cover L (Ledger.cat n x y) (n+m) (k+l) :=
  Cover.join (p.change (by intro i z;simp [Ledger.cat,z])) (by rwa [shiftCat])

theorem Cover.singleton (p : (n≤L ∧ AP x n 1) ∨ (∀ i, i<n → x i=0)) :
    Cover L x n 1 := by
  have g := Cover.push p (.nil (shift x n))
  rwa [Nat.add_zero] at g

theorem Cover.front (p : Cover L x n k) (T : Nat) :
    ∃ i gap j u r v, n=i+gap+r ∧ k=j+u+v ∧ j≤T ∧ i≤T*L ∧ AP x i j ∧
      (∀ t, t<gap → shift x i t=0) ∧ Cover L (shift x (i+gap)) r v ∧
      (j=T ∨ u=1 ∨ v=0) := by
  induction p generalizing T with
  | nil => exact ⟨0,0,0,0,0,0,rfl,rfl,by omega,by omega,.nil _,by intros;omega,.nil _,by omega⟩
  | @push x m n k g a ih =>
    cases T with
    | zero =>
      refine ⟨0,0,0,0,m+n,k+1,by omega,by omega,by omega,by omega,.nil _,by intros;omega,?_,by omega⟩
      rw [Nat.zero_add,start];exact .push g a
    | succ T =>
      rcases g with ⟨l,p⟩|z
      · obtain ⟨i,d,j,u,r,v,h,y,b,c,s,q,f,w⟩ := ih T
        refine ⟨m+i,d,1+j,u,r,v,by omega,by omega,by omega,by rw [Nat.succ_mul];omega,.join p s,?_,?_,by omega⟩
        · rwa [move] at q
        rw [move,←Nat.add_assoc] at f;exact f
      refine ⟨0,m,0,1,n,k,by omega,by omega,by omega,by omega,.nil _,?_,?_,by omega⟩
      · rwa [start]
      rwa [Nat.zero_add]


#print axioms Cover.front
end TripleSearch.Frame
