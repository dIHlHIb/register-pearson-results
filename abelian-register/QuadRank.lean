import QuadAxes
namespace RegisterLimit.Weighted
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add delta delta_eq delta_spec)
variable {G : Type} [Group G] {g h x : G} {F Q : G → Bool} {j k m n w b r : Nat}

variable {p : List G}
def LinearRow (F : V G) := ∀ x y, dr x (dr y F)=nilV
def QuadRow (F : V G) := ∀ x y z, dr x (dr y (dr z F))=nilV

theorem shaveAxes (test : Tests p) {q : List G}
    (chain : Chain (fun F => LinearRow F ∧ ∀ x∈q, dr x F=nilV) n)
    (l : List G) (all : ∀ x∈p, x∈l ∨ x∈q) : n≤l.length+1 := by
  have close (a : List G) : Closed (fun F => LinearRow F ∧ ∀ x∈a, dr x F=nilV) := by
    rintro A B ⟨u,h⟩ ⟨v,j⟩
    constructor
    · intro x y;rw [(drLin _).add,(drLin _).add,u,v,cancelV]
    intro x m;rw [(drLin _).add,h _ m,j _ m,cancelV]
  induction l generalizing q n with
  | nil =>
    by_cases u : n≤1
    · exact u
    obtain ⟨A,y,c,t,s⟩ := chain
    have f := test (A 0) (fun x z => (c 0 (by omega)).2 _ ((all x z).resolve_left (by simp)))
    have a := t 0 (by omega)
    have b := s 0 1 (by omega) (by omega)
    rw [f] at a
    rw [f,a] at b
    contradiction
  | cons d l ih =>
    cases n with
    | zero => omega
    | succ n =>
      have p : Chain (fun F => LinearRow F ∧ ∀ x∈d::q, dr x F=nilV) n := by
        apply lowerBit chain (fun A => dr d A 0) (close q)
        · rintro A ⟨h,z⟩ off
          refine ⟨h,?_⟩
          intro x m
          rcases List.mem_cons.mp m with rfl|m
          · funext y
            exact (constant (fun u => h u x) y).trans off
          exact z _ m
        intro A B;rw [(drLin _).add];rfl
      have s := ih p (by
        intro x h
        rcases all _ h with r|r
        · rcases List.mem_cons.mp r with rfl|m
          · exact .inr (by simp)
          exact .inl m
        exact .inr (by simp [r]))
      rw [List.length_cons];omega

theorem quadSpacing (test : Few G m) (f : QuadRow F) (one : F 0=true) (e : Nat → G)
    (fit : (m+2)*r≤n) : ∃ x y, x≤n ∧ y+r≤x ∧ F (delta (e x) (e y))=true := by
  apply Classical.byContradiction
  intro no
  let y (i : Nat) := e ((i+1)*r)
  let A (i : Nat) := plusV (tr (-(e 0)) F) (tr (-(y i)) F)
  have zero (i j) (lt : i<j) (le : j≤m+2) : tr (-(e (i*r))) F (e (j*r))=false := by
    apply Bool.eq_false_iff.mpr
    intro z
    have h := Nat.mul_le_mul_right r lt
    rw [Nat.succ_mul] at h
    exact no ⟨j*r,i*r,Nat.le_trans (Nat.mul_le_mul_right r le) fit,h,z⟩
  have first (j) (le : j<m+2) : tr (-(e 0)) F (y j)=false := by
    simpa only [Nat.zero_mul,y] using zero 0 (j+1) (by omega) (by omega)
  have c : Chain (fun F : V G => LinearRow F ∧ ∀ x∈([] : List G), dr x F=nilV) (m+2) := by
    refine ⟨A,y,fun i _ => ⟨?_,by simp⟩,?_,?_⟩
    · intro a b
      unfold A
      rw [(drLin _).add,(drLin _).add,(drLin _).move,(drLin _).move,(drLin _).move,(drLin _).move]
      have const := constant (fun x => f x a b)
      funext z
      simp only [plusV,tr,const,nilV,Bool.xor_self]
    · intro i l
      rw [show A i (y i)=xor (tr (-(e 0)) F (y i)) (F (y i+ -y i)) by rfl,first i l,opposite,one]
      rfl
    intro i j lt le
    have s : tr (-(y i)) F (y j)=false := zero (i+1) (j+1) (by omega) (by omega)
    simp [A,plusV,first j le,s]
  obtain ⟨p,l,t⟩ := test
  have := shaveAxes t c p (fun _ h => Or.inl h)
  omega
#print axioms quadSpacing

end RegisterLimit.Weighted
