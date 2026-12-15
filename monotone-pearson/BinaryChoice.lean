import AlphabetUpper
namespace BinaryPearson
open Coherent CorrelationKernel MarginRaw BlockError Carrier PieceSigns PatternBound PatternBound.Bounded
variable {r s W g J a m q i j n k P L d T b : Nat} {U A B : Int} {x y : Seq}

theorem selectCap (P : Nat → Prop) (S : Nat) (s : 0<S) (base : P 1) :
    ∃ m, 0<m ∧ m≤S ∧ P m ∧ (m=S ∨ ¬P (m+1)) := by
  induction S with
  | zero => omega
  | succ t ih =>
    by_cases h : P (t+1)
    · exact ⟨t+1,by omega,by omega,h,.inl rfl⟩
    have pos : 0<t := by
      by_cases q : t=0
      · subst t; contradiction
      omega
    obtain ⟨m,u,v,p,e⟩ := ih pos
    exact ⟨m,u,by omega,p,.inr (by rcases e with rfl|w <;> assumption)⟩


def Target (r s W g J k : Nat) :=
  W≤k ∨ r*s≤k ∨ r*(g*g)≤k ∨ s*(g*g)≤k ∨ r*(J*g)≤k ∨
    r*s*(g*g)≤k*k ∨ r*r*s*(g*g)*(J*J)≤k*k*k

def Feasible (s W g J a m : Nat) :=
  m≤g*g ∧ m≤J*g ∧ a*m≤W ∧ a*(m*m)≤s*(g*g) ∧ a*(m*m*m)≤s*(g*g)*(J*J)

theorem selected (rp : 0<r) (sp : 0<s) (wp : 0<W) (gp : 0<g) (jp : 0<J) :
    ∃ a m, a=min r (min W (s*(g*g))) ∧ 0<a ∧ 0<m ∧ a≤r ∧ m≤s ∧ Feasible s W g J a m ∧ Target r s W g J (2*(a*m)) := by
  let a := min r (min W (s*(g*g)))
  have gg := Nat.mul_pos gp gp
  have jj := Nat.mul_pos jp jp
  have jg := Nat.mul_pos jp gp
  have := Nat.mul_pos sp gg
  have ap : 0<a := by unfold a; omega
  have pay : s*(g*g)≤s*(g*g)*(J*J) := Nat.le_mul_of_pos_right _ jj
  have f : Feasible s W g J a 1 := by unfold Feasible a; simp; omega
  obtain ⟨m,mp,ms,b,last⟩ := selectCap _ _ sp f
  refine ⟨a,m,rfl,ap,mp,by unfold a; omega,ms,b,?_⟩
  have ca : a≤a*m := Nat.le_mul_of_pos_right _ mp
  unfold Target
  by_cases l : a=r
  · rw [l] at b last ca ⊢
    have lim := Nat.mul_le_mul_left r (show m+1≤2*m by omega)
    rw [Nat.mul_left_comm r 2] at lim
    rcases last with z|z
    · subst m; omega
    unfold Feasible at z
    have small (t) (h : t<m+1) : r*t≤2*(r*m) :=
      Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) lim
    by_cases p : m+1≤g*g
    · by_cases q : m+1≤J*g
      · by_cases w : r*(m+1)≤W
        · by_cases u : r*((m+1)*(m+1))≤s*(g*g)
          · have t : s*(g*g)*(J*J)≤r*((m+1)*(m+1)*(m+1)) := by omega
            have h := Nat.mul_le_mul_left (r*r) t
            have e := Nat.mul_le_mul (Nat.mul_le_mul lim lim) lim
            right; right; right; right; right; right
            exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
              (Nat.le_trans h (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) e))
          have t : s*(g*g)≤r*((m+1)*(m+1)) := by omega
          have h := Nat.mul_le_mul_left r t
          have e := Nat.mul_le_mul lim lim
          right; right; right; right; right; left
          exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
            (Nat.le_trans h (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) e))
        omega
      have := small (J*g) (by omega); omega
    have := small (g*g) (by omega); omega
  unfold a at *
  omega


theorem quota {h : Nat} (hp : 0<h) (ms : m≤s)
    (hp₁ : i≤a*h) (hp₂ : i*m≤s*h) (pos : 0<i) :
    ∃ q, 0<q ∧ q≤a ∧ q*m≤2*s ∧ i≤q*h := by
  let q := (i-1)/h+1
  have l : (q-1)*h≤i := Nat.le_trans (Nat.div_mul_le_self (i-1) h) (by omega)
  have b : q≤a := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
  have e := Nat.div_add_mod (i-1) h
  rw [Nat.mul_comm h] at e
  have t := Nat.mod_lt (i-1) hp
  have y := Nat.le_trans (Nat.mul_le_mul_right m l) hp₂
  rw [Nat.mul_right_comm] at y
  have w := Nat.le_of_mul_le_mul_right y hp
  rw [Nat.sub_mul,Nat.one_mul] at w
  exact ⟨q,Nat.succ_pos _,b,by omega,by unfold q; rw [Nat.succ_mul]; omega⟩

theorem allocating (rp : 0<r) (sp : 0<s) (wp : 0<W) (gp : 0<g) (jp : 0<J) :
    ∃ a m q, a=min r (min W (s*(g*g))) ∧ m≤s ∧ 0<a ∧ 0<m ∧ 0<q ∧ q≤a ∧ a≤r ∧ q*m≤2*s ∧ a*m≤W ∧
    a*m≤q*(g*g) ∧ a*(m*m)≤q*(g*g*(J*J)) ∧ Target r s W g J (2*(a*m)) := by
  obtain ⟨a,m,same,ap,mp,l,h,⟨x,y,w,u,v⟩,z⟩ := selected rp sp wp gp jp
  have gg := Nat.mul_pos gp gp
  have jj := Nat.mul_pos jp jp
  have am := Nat.mul_pos ap mp
  obtain ⟨p,pp,b,t,c⟩ := quota gg h (Nat.mul_le_mul_left a x) (by rw [Nat.mul_assoc]; exact u) am
  have d : a*(m*m)≤a*(g*g*(J*J)) :=
    Nat.mul_le_mul_left _ (Nat.le_trans (Nat.mul_le_mul y y) (Nat.le_of_eq (by ac_rfl)))
  obtain ⟨q,qp,f,gq,e⟩ := quota (Nat.mul_pos gg jj) h d
    (by rw [Nat.mul_assoc a,←Nat.mul_assoc s]; exact v) (Nat.mul_pos ap (Nat.mul_pos mp mp))
  refine ⟨a,m,max p q,same,h,ap,mp,by omega,by omega,l,?_,w,?_,?_,z⟩
  · rcases Nat.le_total p q with r|r
    · rwa [Nat.max_eq_right r]
    rwa [Nat.max_eq_left r]
  · exact Nat.le_trans c (Nat.mul_le_mul_right _ (Nat.le_max_left _ _))
  exact Nat.le_trans e (Nat.mul_le_mul_right _ (Nat.le_max_right _ _))
theorem parameters (rp : 0<r) (sp : 0<s) (wp : 0<W) (gp : 0<g) (jp : 0<J) :
    ∃ a m q, 0<a ∧ 0<m ∧ 0<q ∧ q≤a ∧ a≤r ∧ q*m≤2*s ∧ a*m≤W ∧
    a*m≤q*(g*g) ∧ a*(m*m)≤q*(g*g*(J*J)) ∧ Target r s W g J (2*(a*m)) := by
  obtain ⟨a,m,q,_,_,t⟩ := allocating rp sp wp gp jp
  exact ⟨a,m,q,t⟩
#print axioms parameters

end BinaryPearson
