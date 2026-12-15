import TwinGap
import MixedFree
namespace RegisterLimit
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add cancelR delta delta_spec delta_eq)
variable {G : Type} [Group G] {S : G → Prop} {u j k : Nat} {g x y : G}
variable {r l w : List (Nat → G)} {N E n D : Nat} {f : Nat → G}

open WordSum (Free ray)
open WordSum.Mixed (total sums valid bottom)
variable {p a : List G} {t M : Nat}

theorem rayTwo (h : ray x 1 y) : y=0 ∨ y=x := by
  obtain ⟨i,le,rfl⟩ := h
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · exact .inl rfl
  exact .inr (rightZero x)

theorem peel (h : sums p y) : ∃ a, a.Sublist p ∧ total p=y+total a := by
  induction p generalizing y with
  | nil =>
    change y=0 at h;exact ⟨[],.slnil,by rw [h,zero_add]⟩
  | cons x p ih =>
    obtain ⟨v,z,hv,hz,rfl⟩ := h
    obtain ⟨a,sub,eq⟩ := ih hz
    rcases rayTwo hv with rfl|rfl
    · exact ⟨_,sub.cons₂ x,by rw [total,total,eq,zero_add,←add_assoc,add_comm x z,add_assoc]⟩
    exact ⟨_,sub.cons v,by rw [total,eq,add_assoc]⟩

theorem minimalFree (sm : ∀ a : List G, a.Sublist p → total a=total p → p.length≤a.length) :
    valid p := by
  induction p with
  | nil => exact trivial
  | cons x p ih =>
    have clean (y) (h : sums p y) (e : x+y=0) : False := by
      obtain ⟨a,sub,eq⟩ := peel h
      have t := sm _ (sub.cons x) (by rw [total,eq,←add_assoc,e,zero_add])
      have := sub.length_le
      rw [List.length_cons] at t;omega
    rw [valid]
    refine ⟨?_,ih ?_,?_⟩
    · intro i hi hj
      rw [show i=1 by omega,mul,mul,rightZero]
      exact fun e => clean _ (bottom p) (by rw [e,zero_add])
    · intro a j e
      have := sm _ (j.cons₂ x) (by rw [total,total,e])
      simp only [List.length_cons] at this;omega
    intro u v h g e
    rcases rayTwo h with rfl|rfl
    · exact ⟨rfl,by rwa [zero_add] at e⟩
    exact (clean _ g e).elim

theorem trimFree (p : List G) : ∃ a, a.Sublist p ∧ total a=total p ∧ valid a := by
  obtain ⟨n,⟨a,s,t,rfl⟩,best⟩ := RegisterLower.least
    (fun i => ∃ a, a.Sublist p ∧ total a=total p ∧ a.length=i)
    p.length ⟨p,.refl _,rfl,rfl⟩
  exact ⟨a,s,t,minimalFree fun w u e => best _ ⟨w,u.trans s,e.trans t,rfl⟩⟩
#print axioms trimFree

theorem freeBudget (h : valid p) : p.length+1≤card (sums p) := by
  induction p with
  | nil => exact positive (bottom _)
  | cons x p ih =>
    have := ih h.2.1
    have u := inc (A:=sums p) (B:=sums (x::p)) (fun y hy =>
      ⟨0,y,WordSum.origin _ _,hy,zero_add y⟩) (WordSum.Mixed.missing h) (WordSum.Mixed.allTaken _)
    rw [List.length_cons];omega

def DavenportLE (G : Type) [Group G] (d : Nat) :=
  ∀ p : List G, valid p → p.length<d

theorem davenportSize (G : Type) [Group G] : DavenportLE G (sizeOfGroup G) :=
  fun _ h => Nat.le_trans (freeBudget h) (bound _)

theorem davenportHalf (e : Exponent G E) :
    DavenportLE G (max E (sizeOfGroup G/2+1)) := by
  intro p h
  by_cases small : card (sums p)<2*p.length
  · obtain ⟨x,L,w,f,_⟩ := WordSum.Mixed.lev h small
    have := w.size
    have u : L<E := Nat.lt_of_not_ge (fun j => f E e.1 j (e.2.1 x))
    omega
  have : card (sums p)≤sizeOfGroup G := bound _
  omega
#print axioms davenportHalf
end RegisterLimit
