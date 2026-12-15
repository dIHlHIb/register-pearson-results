import WeightBool
namespace RegisterLimit.Weighted
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add delta delta_eq delta_spec)
variable {G : Type} [Group G] {g h x : G} {F Q : G → Bool} {j k m n w b r : Nat}

variable {W U : V G → Prop}
def Closed (W : V G → Prop) := ∀ A B, W A → W B → W (plusV A B)
def Chain (W : V G → Prop) (n : Nat) := ∃ (A : Nat → V G) (y : Nat → G),
  (∀ i, i<n → W (A i)) ∧ (∀ i, i<n → A i (y i)=true) ∧
  ∀ i l, i<l → l<n → A i (y l)=false

omit [Group G] in
theorem Chain.incl (c : Chain W n) (sub : ∀ a, W a → U a) : Chain U n := by
  obtain ⟨A,y,p,q,s⟩ := c
  exact ⟨A,y,fun i h => sub _ (p _ h),q,s⟩

omit [Group G] in
theorem lowerBit (c : Chain W (n+1)) (f : V G → Bool)
    (close : Closed W) (keep : ∀ A, W A → f A=false → U A)
    (add : ∀ A B, f (plusV A B)=xor (f A) (f B)) : Chain U n := by
  obtain ⟨A,y,p,q,s⟩ := c
  have goal : ∃ a, a≤n ∧ (∀ l, l<a → f (A l)=false) ∧
      (∀ l, a<l → l≤n → f (A l)=true → f (A a)=true) := by
    by_cases ex : ∃ j, j≤n ∧ f (A j)=true
    · obtain ⟨i,hi⟩ := ex
      obtain ⟨a,⟨le,ok⟩,best⟩ := RegisterLower.least (fun x => x≤n ∧ f (A x)=true) i hi
      exact ⟨a,le,fun l d => Bool.eq_false_iff.mpr (fun e =>
        Nat.not_le_of_lt d (best l ⟨by omega,e⟩)),fun _ _ _ _ => ok⟩
    exact ⟨n,by omega,fun l d => Bool.eq_false_iff.mpr (fun e => ex ⟨l,by omega,e⟩),
      fun l _ _ _ => by omega⟩
  obtain ⟨a,le,pre,post⟩ := goal
  let pick (i : Nat) := if i<a then i else i+1
  have bound (i) (e : i<n) : pick i<n+1 := by unfold pick;split <;> omega
  have lt (i l) (e : i<l) : pick i<pick l := by unfold pick;split <;> split <;> omega
  let R (i : Nat) := if f (A (pick i)) then plusV (A (pick i)) (A a) else A (pick i)
  have eval (i l) (d : i≤l) (e : l<n) : R i (y (pick l))=A (pick i) (y (pick l)) := by
    unfold R
    split
    · rename_i u
      have h : a<pick i := by
        by_cases o : i<a
        · rw [show pick i=i from if_pos o,pre i o] at u;contradiction
        simp only [pick,if_neg o];omega
      have v : a<pick l := if eq : i=l then eq ▸ h else Nat.lt_trans h (lt _ _ (by omega))
      simp [plusV,s a _ v (bound l e)]
    rfl
  refine ⟨R,fun i => y (pick i),?_,fun i d => (eval i i (by omega) d).trans (q _ (bound i d)),
    fun i l d e => (eval i l (by omega) e).trans (s _ _ (lt i l d) (bound l e))⟩
  intro i hi
  have v := bound i hi
  unfold R
  split
  · rename_i u
    have h : a<pick i := by
      by_cases o : i<a
      · rw [show pick i=i from if_pos o,pre i o] at u;contradiction
      simp only [pick,if_neg o];omega
    apply keep _ (close _ _ (p _ v) (p a (by omega)))
    rw [add,u,post _ h (by omega) u];rfl
  · exact keep _ (p _ v) (Bool.eq_false_iff.mpr (by assumption))

variable {S : G → Prop}
def Still (S : G → Prop) (F : V G) := ∀ u, S u → dr u F=nilV
def Panel (g : G) (S : G → Prop) :=
  ∀ y, ∃ i u, S u ∧ (y=mul g i ∨ y=mul g i+u)

theorem Still.lin {T : V G → V G} (p : Still S F) (t : Lin T) : Still S (T F) := by
  intro u hu;rw [←t.step,p _ hu,t.base]
theorem Still.plus (p : Still S F) (q : Still S Q) : Still S (plusV F Q) := by
  intro u hu;rw [(drLin _).add,p _ hu,q _ hu,cancelV]

theorem stable (ax : Panel g S) (a : dr g F=nilV) (c : Still S F) (x : G) :
    F x=F 0 := by
  have fs (y : G) : F (y+g)=F y := congrFun (eqV a).symm y
  have p (i : Nat) : F (mul g i)=F 0 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [mul,add_comm,fs,ih]
  obtain ⟨i,u,hu,e|e⟩ := ax x
  · exact e.symm ▸ p i
  rw [e,show F (mul g i+u)=F (mul g i) from congrFun (eqV (c _ hu)).symm _,p]

theorem vanish (ax : Panel g S) (a : dr g F=nilV) (c : Still S F)
    (d : F 0=false) : F=nilV := by
  funext x;exact (stable ax a c x).trans d

theorem countBits (ax : Panel g S) (close : Closed W)
    (T : V G → V G) (lin : Lin T) (inv : ∀ A, W A → Still S (T A))
    (base : ∀ n, Chain (fun A => W A ∧ T A=nilV) n → n≤b)
    (c : Chain (fun A => W A ∧ powD g m (T A)=nilV) n) : n≤m+b := by
  induction m generalizing n with
  | zero => have := base n c;omega
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      have a : Chain (fun A => W A ∧ powD g m (T A)=nilV) n := by
        apply lowerBit c (fun A => powD g m (T A) 0)
        · rintro A B ⟨p,u⟩ ⟨q,v⟩
          refine ⟨close A B p q,?_⟩
          rw [lin.add,(powLin _ _).add,u,v,cancelV]
        · rintro A ⟨p,u⟩ v
          exact ⟨p,vanish ax u ((inv A p).lin (powLin _ _)) v⟩
        intro A B;rw [lin.add,(powLin _ _).add];rfl
      have := ih a
      omega

end RegisterLimit.Weighted
