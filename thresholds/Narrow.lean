import Charge
namespace GridCost
namespace Narrow

abbrev State := Fin 3
abbrev G := Gate 3
variable {s : List G} {q : State} {u v i j n : Nat}
structure Box where
  left : Nat
  x : Nat
  y : Nat
  right : Nat

def Meets (z : Box) (q : State) (a b : Nat) :=
  (q=0 → z.left≤b) ∧ (q=1 → z.x≤a ∧ z.y≤b) ∧ (q=2 → z.right≤a)

def Holds (s : List G) (z : Box) :=
  ∀ q a b, Reach s q a b → Meets z q a b

def Legal (g : G) (z z' : Box) :=
  ∀ q a b, Meets z q a b →
    Meets z' (g q false) a (b+1) ∧ Meets z' (g q true) (a+1) b

theorem step {z z' : Box} {g : G} (p : Holds s z) (v : Legal g z z') :
    Holds (g::s) z' := by
  intro r i j h
  cases h with
  | one l => exact (v _ _ _ (p _ _ _ l)).2
  | zero l => exact (v _ _ _ (p _ _ _ l)).1

def first : G := fun _ u => if u then 2 else 0
def second : G := fun q u => if u then (if q=0 then 1 else 2) else (if q=0 then 0 else 1)
def east : G := fun q u => if q=1 then (if u then 1 else 0) else q
def turnN : G := fun q u => if q=0 then 0 else if u then q else if q=2 then 1 else 0
def turnE : G := fun q u => if q=2 then 2 else if u then (if q=0 then 1 else 2) else q

theorem startTwo : Holds [second,first] ⟨2,1,1,2⟩ := by
  intro q a b p
  cases p with
  | one t | zero t =>
    cases t with
    | one l | zero l => cases l;unfold Meets;decide

theorem splitState (q : State) : q=0 ∨ q=1 ∨ q=2 :=
  (show ∀ r : Fin 3, r=0 ∨ r=1 ∨ r=2 by decide) q

def Ready (s : List G) (u v : Nat) := Holds s ⟨v+1,u,v,u+1⟩

theorem baseRow (u : Nat) (hu : 0<u) : ∃ s : List G, s.length=u+1 ∧ Ready s u 1 := by
  induction u with
  | zero => omega
  | succ u ih =>
    by_cases l : u=0
    · subst u;exact ⟨_,rfl,startTwo⟩
    obtain ⟨s,m,h⟩ := ih (by omega)
    have ok : Legal turnN ⟨1+1,u,1,u+1⟩ ⟨1+1,u+1,1,u+1+1⟩ := by
      intro q a b t
      rcases splitState q with rfl|rfl|rfl <;> simp [Meets,turnN] at * <;> omega
    exact ⟨turnN::s,by rw [List.length_cons,m],step h ok⟩

theorem incRow (hu : 0<u) (h : Ready s u v) (a : Nat) :
    Holds (List.replicate a east++(turnE::s)) ⟨v+2,a+1,v+1,u+1⟩ := by
  induction a with
  | zero =>
    have ok : Legal turnE ⟨v+1,u,v,u+1⟩ ⟨v+2,1,v+1,u+1⟩ := by
      intro q i j m
      rcases splitState q with rfl|rfl|rfl <;> simp [Meets,turnE] at * <;> omega
    exact step h ok
  | succ a ih =>
    rw [List.replicate_succ,List.cons_append]
    apply step ih
    intro q i j m
    rcases splitState q with rfl|rfl|rfl <;> simp [Meets,east] at * <;> omega

theorem anyGrid (hu : 0<u) (hv : 0<v) :
    ∃ s : List G, s.length=v*u+1 ∧ Ready s u v := by
  induction v with
  | zero => omega
  | succ v ih =>
    by_cases l : v=0
    · subst v;rw [Nat.one_mul];exact baseRow u hu
    obtain ⟨s,m,h⟩ := ih (by omega)
    have x := incRow hu h (u-1)
    rw [show u-1+1=u by omega] at x
    exact ⟨_,by rw [List.length_append,List.length_replicate,List.length_cons,m,
      Nat.succ_mul];omega,x⟩


def close : G := fun q b => if q=0 then 0 else if q=2 then 1 else if b then 1 else 0

theorem finishRow (h : Ready s i j) : Solves (close::s) (i+2) (j+2) := by
  refine ⟨fun q => decide (q≠0),?_⟩
  intro q x y r
  cases r with
  | @one _ _ q a b p | @zero _ _ q a b p =>
    have z := h _ _ _ p
    rcases splitState q with rfl|rfl|rfl <;> simp [close,Meets] at * <;> omega

theorem justTwo (s : List G) : used (close::s) ≤ 2 := by
  apply embed id
  · rintro _ _ ⟨q,_,_,e,r⟩
    rw [←e,id_eq]
    cases r <;> unfold close <;> repeat' first | split | decide
  exact fun _ _ _ _ _ _ h => h

theorem boundThree (s : List G) (l : 0<s.length) : size s ≤ 3*s.length := by
  induction s with
  | nil => simp at l
  | cons g s ih =>
    rw [size,List.length_cons]
    by_cases e : s=[]
    · subst s
      have c : used [g] ≤ 2 := by
        have test (i : Nat) (p : present [g] i) :
            i=(g 0 false).val ∨ i=(g 0 true).val := by
          obtain ⟨_,_,_,z,r⟩ := p
          cases r with
          | one f | zero f => cases f;omega
        apply embed (fun i => if i=(g 0 false).val then 0 else 1)
        · intro i _ _;split <;> omega
        intro i j _ _ a b z
        have := test _ a;have := test _ b
        split at z <;> split at z <;> omega
      rw [sizeEmpty,List.length_nil];omega
    have := capUsed (g::s)
    specialize ih (List.length_pos_iff.mpr e);omega

theorem threeOptimal (a : 0<i) (b : 0<j) (l : i*j+2≤n) :
    ∃ s : List G, s.length=n ∧ Solves s (i+2) (j+2) ∧ size s=n+3+2*(i*j) := by
  obtain ⟨s,e,r⟩ := anyGrid a b
  rw [Nat.mul_comm] at e
  have u := finishRow r
  let k := n-(i*j+2)
  have len : ((close::s)++idle 3 k).length=n := by simp [e,k];omega
  have h : Solves ((close::s)++idle 3 k) (i+2) (j+2) := by
    obtain ⟨f,d⟩ := u
    refine ⟨f,?_⟩
    intro q x y p
    obtain ⟨_,_,f,m,v⟩ := project p
    exact ⟨fun _ => (d _ _ _ f).1 (by omega),fun _ => (d _ _ _ f).2 (by omega)⟩
  have lo := threeLower h b
  have top := extendSize (close::s) k
  rw [size.eq_2 close s] at top
  have := justTwo s
  have := boundThree s (by omega)
  refine ⟨_,len,h,?_⟩
  unfold k at *;omega

#print axioms threeOptimal
end Narrow
end GridCost
