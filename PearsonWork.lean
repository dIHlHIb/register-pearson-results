/- dIHlHIb. AI-generated mathematics and code. No human review.
   BOX §§1,4. Integer costs after separating the linear input terms
   and the logarithmic factors. -/
import Std
namespace PearsonWork

-- A complete segment is charged again only above the omission threshold.
-- Q0 is the first scale. Q is j doublings later. Z = floor(Q√Y/(16G)).
structure Retained (Q0 Q F Y r G Z j : Nat) : Prop where
  pos : 0<Q0
  template : 0<Y
  count : 0<r
  energy : F ≤ 8*Q0^2
  time : 2^j*Q0 ≤ Q
  floorUpper : Q^2*Y < (16*G*(Z+1))^2
  keep : Z^2/(r*Y) < F

-- Every complete piece disappears after O(log(rG)) doublings.
def RetentionBound :=
  ∀ Q0 Q F Y r G Z j, Retained Q0 Q F Y r G Z j → 2*j ≤ (8192*r*G^2).log2

-- Per block pay the smaller of pG² and s+floor(√(ps) G).
-- One extra unit per block absorbs rounding. No term H*s is needed.
def root (n : Nat) := (List.range (n+1)).foldl (fun a b => if b*b ≤ n then b else a) 0

def work (s G p : Nat) := min (p*G^2) (s+root (p*s*G^2))
def SearchBound :=
  ∀ (s G : Nat) (blocks : List Nat),
    let P := blocks.sum
    let W := (blocks.map (work s G)).sum
    W ≤ P*G^2 ∧ W^2 ≤ 4*P*s*blocks.length*G^2

theorem retention : RetentionBound := by
  intro Q0 Q F Y r G Z j h
  have hm : Z^2 < F*(r*Y) := (Nat.div_lt_iff_lt_mul (Nat.mul_pos h.count h.template)).mp h.keep
  have z : (Z+1)^2 ≤ 4*(F*(r*Y)) := by
    by_cases p : Z=0
    · simp [p]; omega
    have t := Nat.pow_le_pow_left (show Z+1≤2*Z by omega) 2
    rw [Nat.mul_pow] at t
    exact Nat.le_trans t (Nat.mul_le_mul_left 4 (Nat.le_of_lt hm))
  have lo : 2^(2*j)*(Q0^2*Y) ≤ Q^2*Y := by
    rw [← Nat.mul_assoc,Nat.mul_comm 2 j,Nat.pow_mul,← Nat.mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h.time _)
  have hi : (16*G*(Z+1))^2 ≤ 8192*r*G^2*(Q0^2*Y) := by
    rw [Nat.mul_pow,Nat.mul_pow]
    refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans z
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h.energy)))) ?_
    rw [show 8192=16^2*4*8 by decide]
    exact Nat.le_of_eq (by ac_rfl)
  have pow : 2^(2*j) < 8192*r*G^2 := Nat.lt_of_mul_lt_mul_right
    (Nat.lt_of_le_of_lt lo (Nat.lt_of_lt_of_le h.floorUpper hi))
  apply Nat.le_of_not_lt
  intro bad
  have b := Nat.pow_le_pow_right (by decide : 0<2) (show (8192*r*G^2).log2+1 ≤ 2*j by omega)
  have a := Nat.lt_log2_self (n:=8192*r*G^2)
  exact Nat.not_lt_of_le b (Nat.lt_trans pow a)

theorem rootSq (n : Nat) : root n * root n ≤ n := by
  have bound (l : List Nat) (a : Nat) (h : a*a ≤ n) :
      let r := l.foldl (fun x y => if y*y ≤ n then y else x) a
      r*r ≤ n := by
    induction l generalizing a with
    | nil => exact h
    | cons b l ih =>
      simp only [List.foldl_cons]
      by_cases e : b*b ≤ n
      · rw [if_pos e]; exact ih _ e
      · rw [if_neg e]; exact ih _ h
  exact bound _ 0 (by simp)

theorem rootMax (n k : Nat) (hk : k*k ≤ n) : k ≤ root n := by
  have h (m : Nat) (le : k<m) :
      k ≤ (List.range m).foldl (fun a b => if b*b ≤ n then b else a) 0 := by
    induction m with
    | zero => omega
    | succ m ih =>
      rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
      by_cases e : m*m ≤ n
      · rw [if_pos e]; omega
      · rw [if_neg e]
        apply ih
        have : k ≠ m := by intro p;subst m;exact e hk
        omega
  apply h
  by_cases p : 0<k
  · have := Nat.le_mul_of_pos_left k p;omega
  omega

theorem squareBound (s G p : Nat) : work s G p * work s G p ≤ 4*(p*s*G^2) := by
  let a := p*G^2
  let b := root (p*s*G^2)
  have eq : p*s*G^2 = a*s := by unfold a; ac_rfl
  have e : b*b ≤ a*s := by rw [← eq];exact rootSq _
  have left : work s G p ≤ a := Nat.min_le_left _ _
  have right : work s G p ≤ s+b := Nat.min_le_right _ _
  rw [eq]
  by_cases h : a≤s
  · have := Nat.mul_le_mul left (Nat.le_trans left h)
    omega
  have h1 : s*s ≤ a*s := Nat.mul_le_mul_right _ (by omega)
  by_cases t : s≤b
  · have le : work s G p ≤ 2*b := by omega
    have u := Nat.mul_le_mul le le
    rw [show 2*b*(2*b)=4*(b*b) by rw [show 4=2*2 by rfl];ac_rfl] at u
    omega
  · have le : work s G p ≤ 2*s := by omega
    have u := Nat.mul_le_mul le le
    rw [show 2*s*(2*s)=4*(s*s) by rw [show 4=2*2 by rfl];ac_rfl] at u
    omega

private theorem cross (a b : Nat) : 2*(a*b) ≤ a*a+b*b := by
  have aux (a b : Nat) (le : a≤b) : 2*(a*b) ≤ a*a+b*b := by
    have t := Nat.mul_le_mul_right (b-a) le
    rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm b a] at t
    have h1 := Nat.mul_le_mul_left a le
    have h2 := Nat.mul_le_mul_right b le
    omega
  rcases Nat.le_total a b with ab|ba
  · exact aux _ _ ab
  · rw [Nat.mul_comm a b,Nat.add_comm];exact aux _ _ ba

theorem cauchy (l : List Nat) : l.sum*l.sum ≤ l.length*(l.map (fun a => a*a)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    let n := l.length
    let x := l.sum
    let y := (l.map (fun a => a*a)).sum
    change (a+x)*(a+x) ≤ (n+1)*(a*a+y)
    by_cases h : n=0
    · have e : l=[] := List.eq_nil_of_length_eq_zero h
      simp [n,x,y,e]
    have c := cross (n*a) x
    have e : (n*a)*(n*a) = n*(n*(a*a)) := by ac_rfl
    rw [e, Nat.mul_assoc n a x] at c
    change x*x ≤ n*y at ih
    have i := Nat.mul_le_mul_left n ih
    apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero h)
    simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_comm x a]
    omega

theorem search : SearchBound := by
  intro s G blocks
  have b : (blocks.map (work s G)).sum ≤ blocks.sum*G^2 ∧
      ((blocks.map (work s G)).map (fun a => a*a)).sum ≤ 4*(blocks.sum*s*G^2) := by
    induction blocks with
    | nil => simp
    | cons p l ih =>
      simp only [List.map_cons,List.sum_cons,Nat.add_mul,Nat.mul_add]
      exact ⟨Nat.add_le_add (Nat.min_le_left _ _) ih.1,
        Nat.add_le_add (squareBound s G p) ih.2⟩
  refine ⟨b.1,?_⟩
  dsimp only
  rw [Nat.pow_two]
  have c := cauchy (blocks.map (work s G))
  rw [List.length_map] at c
  exact Nat.le_trans c (Nat.le_trans (Nat.mul_le_mul_left _ b.2) (Nat.le_of_eq (by ac_rfl)))

end PearsonWork
#print axioms PearsonWork.retention
#print axioms PearsonWork.search
