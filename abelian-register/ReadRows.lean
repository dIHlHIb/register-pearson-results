import Std
namespace RegisterLimit.Readout
structure Row where
  m : Nat → Int
  bit : Nat → Bool

inductive Run : List Row → Int → Int → Bool → Prop
  | nil : Run [] 0 0 false
  | cons {f : Row} {t : List Row} {x z : Int} {b : Bool}
      (i : Nat) (hi : i≤255) (p : Run t x z b) :
      Run (f::t) (i+x) (f.m i+z) (xor (f.bit i) b)

variable {s t : List Row} {f : Row} {x y z w K U : Int} {b c : Bool}

/-- Native modular format. The multiplier is common to both values of
    the parity bit. The biases are independent signed integers. -/
def Works (t : List Row) (U : Int) (V : Bool → Int) (D : Nat) :=
  ∀ x z b, Run t x z b →
    -(D:Int)≤x-U*(z%1024)-V b ∧ x-U*(z%1024)-V b≤D

theorem uniform (t : List Row) (i : Nat) (hi : i≤255) :
    ∃ z b, Run t (t.length*i : Int) z b := by
  induction t with
  | nil => exact ⟨0,false,by simp;exact Run.nil⟩
  | cons f t ih =>
    obtain ⟨z,b,p⟩ := ih
    rw [List.length_cons,Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul,Int.add_comm]
    exact ⟨_,_,.cons i hi p⟩

theorem Run.swap (p : Run (g::f::s) x z b) : Run (f::g::s) x z b := by
  cases p with
  | cons i hi tail =>
    cases tail with
    | cons j hj u =>
      rw [Int.add_left_comm,Int.add_left_comm (g.m i),Bool.xor_left_comm]
      exact Run.cons j hj (Run.cons i hi u)

def Active (f : Row) := ∃ i, i≤255 ∧ f.bit i≠f.bit 0

theorem reroute (m : f∈s) :
    ∃ t, t.length+1=s.length ∧ ∀ x z b, Run (f::t) x z b → Run s x z b := by
  induction s with
  | nil => simp at m
  | cons g l ih =>
    rcases List.mem_cons.mp m with rfl|e
    · exact ⟨l,rfl,fun _ _ _ p => p⟩
    obtain ⟨t,a,q⟩ := ih e
    refine ⟨g::t,by simp [a],?_⟩
    intro x z b p
    cases p.swap with
    | cons i h u => exact Run.cons i h (q _ _ _ u)

theorem Run.fixed (a : Run s x z b) (d : Run s y w c) (no : ∀ f∈s, ¬Active f) : b=c := by
  induction a generalizing y w c with
  | nil => cases d;rfl
  | @cons f s x z b i hi a ih =>
    cases d with
    | cons j hj m =>
      have u (k) (v : k≤255) : f.bit k=f.bit 0 :=
        Classical.byContradiction (fun e => no f (by simp) ⟨k,v,e⟩)
      rw [u _ hi,u _ hj,ih m (fun f h => no f (by simp [h]))]

variable {V : Bool → Int} {D : Nat}
def Neutral (t : List Row) (V : Bool → Int) (a d : Bool) :=
    ∀ x y z w b c, Run t x z b → Run t y w c →
    V (xor a b)+V (xor d b)=V (xor a c)+V (xor d c)

theorem anchor (h : s.length=256) (V : Bool → Int) :
    ∃ f t j, t.length=255 ∧ j≤255 ∧
      (∀ x z b, Run (f::t) x z b → Run s x z b) ∧ Neutral t V (f.bit 0) (f.bit j) ∧
      (Active f ∨ ∀ g∈s,¬Active g) := by
  by_cases u : ∃ g∈s,Active g
  · obtain ⟨f,m,i,hi,a⟩ := u
    obtain ⟨t,l,r⟩ := reroute m
    refine ⟨f,t,i,by omega,hi,r,?_,.inl ⟨i,hi,a⟩⟩
    intro x y z w b c p q
    cases e : f.bit 0 <;> cases d : f.bit i <;> rw [e,d] at a <;> try contradiction
    all_goals cases b <;> cases c <;> simp <;> omega
  have no (g) (m : g∈s) : ¬Active g := fun a => u ⟨g,m,a⟩
  cases s with
  | nil => simp at h
  | cons g t =>
    refine ⟨g,t,0,by simp at h;omega,by decide,fun _ _ _ p => p,?_,.inr no⟩
    intro x y z w b c p q
    rw [p.fixed q (fun f h => no f (by simp [h]))]

end RegisterLimit.Readout
