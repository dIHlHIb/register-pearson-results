import AxisPack
namespace RegisterLimit
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add cancelR delta delta_spec delta_eq)
variable {G : Type} [Group G] {S : G → Prop} {u j k : Nat} {g x y : G}
variable {f : G → Nat} {v w m n a b : Nat} {A B : G → Prop}

omit [Group G] in
theorem labelList (l : List G) :
    ∃ f : G → Nat, (∀ x∈l, f x<l.length) ∧ ∀ x∈l, ∀ y∈l, f x=f y → x=y := by
  classical
  induction l with
  | nil => exact ⟨fun _ => 0,by simp,by simp⟩
  | cons z l ih =>
    obtain ⟨f,h,j⟩ := ih
    refine ⟨fun x => if x=z then 0 else f x+1,?_,?_⟩
    · intro x hx
      dsimp only; rw [List.length_cons]
      split
      · omega
      next ne => have := h _ ((List.mem_cons.mp hx).resolve_left ne); omega
    intro x hx y hy
    dsimp only; split <;> split
    · intro; solve | subst_vars; rfl
    · omega
    · omega
    next h₁ h₂ =>
      intro e
      exact j _ ((List.mem_cons.mp hx).resolve_left h₁) _
        ((List.mem_cons.mp hy).resolve_left h₂) (by omega)

inductive Way (S : G → Prop) (f : G → Nat) : Nat → G → Nat → Prop
  | nil : Way S f 0 0 0
  | cons {x y : G} {n v : Nat} : S x → Way S f n y v → Way S f (n+1) (x+y) (f x+v)

theorem Way.ball (p : Way S f n x v) : Ball S n x := by
  induction p with
  | nil => exact .zero
  | cons h _ ih => exact .cons h ih

theorem Ball.weigh (p : Ball S n x) (f : G → Nat) : ∃ v, Way S f n x v := by
  induction p with
  | zero => exact ⟨0,.nil⟩
  | cons h _ ih => obtain ⟨v,hv⟩ := ih; exact ⟨_,.cons h hv⟩

theorem Way.limit (p : Way S f n x v) (h : ∀ x, f x≤b) : v≤n*b := by
  induction p with
  | nil => simp
  | @cons x _ _ _ _ _ ih => rw [Nat.succ_mul]; have := h x; omega

theorem Way.sub (h : ∀ x, A x → B x) (p : Way A f n x v) : Way B f n x v := by
  induction p with
  | nil => exact .nil
  | cons a _ ih => exact .cons (h _ a) ih

theorem Way.join (p : Way S f n x v) (q : Way S f m y w) :
    Way S f (n+m) (x+y) (v+w) := by
  induction p with
  | nil => simpa only [Nat.zero_add,zero_add]
  | cons a _ ih => rw [Nat.succ_add,add_assoc,Nat.add_assoc]; exact .cons a ih

theorem Way.partition (p : Way S f n x v) (P : G → Prop) :
    ∃ i y r j z t, Way (fun x => S x ∧ P x) f i y r ∧ Way (fun x => S x ∧ ¬P x) f j z t ∧
       i+j=n ∧ y+z=x ∧ r+t=v := by
  induction p with
  | nil => exact ⟨0,0,0,0,0,0,.nil,.nil,rfl,zero_add _,rfl⟩
  | @cons a _ _ _ ha _ ih =>
    obtain ⟨i,y,r,j,z,t,q,s,h,e,b⟩ := ih
    by_cases k : P a
    · exact ⟨_,_,_,_,_,_,.cons ⟨ha,k⟩ q,s,by omega,by rw [add_assoc,e],by omega⟩
    exact ⟨_,_,_,_,_,_,q,.cons ⟨ha,k⟩ s,by omega,
      by rw [←add_assoc,add_comm y,add_assoc,e],by omega⟩

def Best (S : G → Prop) (f : G → Nat) (n : Nat) (x : G) (v : Nat) :=
  ∀ i z, Way S f i x z → n≤i ∧ (n=i → z≤v)

theorem maxWay (p : Ball S n x) (short : ∀ i, Ball S i x → n≤i)
    (h : ∀ x, f x≤b) : ∃ v, Way S f n x v ∧ Best S f n x v := by
  obtain ⟨w,hw⟩ := p.weigh f
  have cap := hw.limit h
  obtain ⟨k,⟨v,hv,d⟩,mn⟩ := RegisterLower.least
    (fun k => ∃ a, Way S f n x a ∧ k+a=n*b) (n*b-w) ⟨w,hw,by omega⟩
  refine ⟨_,hv,fun i z q => ⟨short _ q.ball,?_⟩⟩
  intro e
  subst i
  have j := q.limit h
  have := mn (n*b-z) ⟨z,q,by omega⟩
  omega

theorem Best.left (p : Best S f (n+m) (x+y) (v+w)) (q : Way S f m y w) :
    Best S f n x v := by
  intro i z r
  have t := p _ _ (r.join q)
  omega

#print axioms maxWay
end RegisterLimit
