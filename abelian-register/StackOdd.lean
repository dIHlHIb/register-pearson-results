import StackLift
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat}


def SpecialStack (s : List Row) (b : Bool) :=
  ∃ f t a c, (f::t).Perm s ∧ Stock f a ∧ Bid [f] 1 a 102 ∧ Stack t c ∧ b=xor a c

def Reversible (s : List Row) (b : Bool) :=
  ∀ d : Int, 0≤d → d≤4*(s.length:Int) → Bid s (-d) b (51*(s.length:Int)-51*d-d%2)

theorem Stack.dichotomy (p : Stack s b) : SpecialStack s b ∨ Reversible s b := by
  induction p with
  | nil =>
    right;intro d l u
    simp at u;rw [show d=0 by omega];exact Bid.nil
  | @cons f b s c a q ih =>
    rcases ih with ⟨g,t,r,k,w,v,h,j,rfl⟩|ih
    · exact .inl ⟨g,f::t,r,xor b k,
        (List.Perm.swap _ _ _).trans (w.cons _),v,h,Stack.cons a j,
        by rw [Bool.xor_left_comm]⟩
    rcases a.bonus with y|y
    · exact .inl ⟨f,s,b,c,List.Perm.refl _,a,y,q,rfl⟩
    right;intro d l u
    rw [List.length_cons] at u
    by_cases m : d=0
    · rw [m];exact ((Stack.cons a q).base).down (by omega)
    let i := (min d 4).toNat
    have e : 1≤i ∧ i≤4 ∧ (i:Int)≤d ∧ d-i≤4*(s.length:Int) := by unfold i;omega
    have t := (y i e.1 e.2.1).add (ih (d-i) (by omega) (by omega))
    rw [show -(i:Int)+ -(d-i)= -d by omega] at t
    exact t.down (by rw [List.length_cons];unfold i;omega)

theorem SpecialStack.up (h : SpecialStack s b) (l : 0≤d) (u : d≤s.length) :
    Bid s d b (51*(s.length:Int)+51*d) := by
  obtain ⟨f,t,a,c,p,y,v,w,rfl⟩ := h
  have L := p.length_eq
  rw [List.length_cons] at L
  by_cases r : d%2=0
  · have e := (Stack.cons y w).positive (d:=d) l (by rw [List.length_cons,L];exact u)
    exact (e.perm p).down (by rw [List.length_cons,L];omega)
  have e := v.add (w.positive (d:=d-1) (by omega) (by omega))
  rw [show 1+(d-1)=d by omega] at e
  exact (e.perm p).down (by omega)

namespace Exact

def penalty (mode : Nat) (d : Int) : Int :=
  if mode=1 then max d 0 else if mode=2 then d%2 else (if d≥0 then d else d%2)

def pay (mode : Nat) (v d : Int) := v-51*d-penalty mode d

def Priced (s : List Row) (mode : Nat) :=
  ∀ x y z w b, Run s x z b → Run s y w b → z-w≤511 ∧
    (pay mode (x-y) (z-w)≤6525 ∨ x-y-33*(z-w)≤6525-480)

theorem pureLift (h : Better (s++t)) (n : s.length=128) (p : Stack s false) :
    ∃ mode : Nat, (mode=1 ∨ mode=2) ∧ Priced (t.map halve) mode := by
  have alt : ∃ mode : Nat, (mode=1 ∨ mode=2) ∧ ∀ d : Int, -128≤d → d≤511 →
      Bid s (-d) false (51*(s.length:Int)-51*d-penalty mode d) := by
    rcases p.dichotomy with u|u
    · refine ⟨1,.inl rfl,?_⟩
      intro d l r
      by_cases a : 0≤d
      · exact (p.negative (d:=d) a (by omega)).down (by simp [penalty];omega)
      exact (u.up (d:=-d) (by omega) (by omega)).down (by simp [penalty];omega)
    · refine ⟨2,.inr rfl,?_⟩
      intro d l r
      by_cases a : 0≤d
      · exact u d a (by omega)
      exact (p.positive (d:=-d) (by omega) (by omega)).down (by simp [penalty];omega)
  obtain ⟨mode,l,c⟩ := alt
  refine ⟨mode,l,?_⟩
  intro x y z w b u v
  obtain ⟨m,a,g,k,_⟩ := StackLift.carry _ (Nat.le_refl _) (p.rule h n) u v rfl
  refine ⟨g,?_⟩
  by_cases j : -128≤z-w
  · have := clash h (c (z-w) j g) m.bid (by omega)
    left;unfold pay;omega
  right;unfold credit at k
  split at k <;> first | omega | (split at k <;> first | omega | (split at k <;> omega))
end Exact


#print axioms Exact.pureLift
end RegisterLimit.Readout
