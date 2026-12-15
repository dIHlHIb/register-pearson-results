import FlagLift
namespace RegisterLimit
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add cancelR delta delta_spec delta_eq)
variable {G : Type} [Group G] {S : G → Prop} {u j k : Nat} {g x y : G}
variable {r l w : List (Nat → G)} {N E n D : Nat} {f : Nat → G}

open RegisterLower (Code msg accum Fits extend extend_msg)
open Counting (count)
variable {t m : Nat}

variable {L : List Nat} {a b c d : Nat}

variable {q v : Nat}

theorem costShift (u : b≤c) (d : Nat) :
    (2^b-1)+(2^(c+d)-1)≥(2^(b+d)-1)+(2^c-1) := by
  have f := Nat.pow_le_pow_right (show 0<2 by decide) u
  have h := Nat.mul_le_mul_right (2^d-1) f
  rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_one,Nat.mul_one] at h
  have g := powSlots b
  have j := powSlots c
  have s := Nat.mul_le_mul_left (2^c) (show 1≤2^d by have := powSlots d;omega)
  rw [Nat.mul_one] at s
  rw [Nat.pow_add,Nat.pow_add]
  omega

theorem slotRange (ap : 0<a) (u : ∀ b∈L,b≤a) :
    L.sum≤slots L ∧ ∃ q v, L.sum=q*a+v ∧ v<a ∧ slots L≤q*(2^a-1)+(2^v-1) := by
  induction L with
  | nil => exact ⟨Nat.le_refl _,0,0,by simp,ap,by simp [slots]⟩
  | cons b l ih =>
    have le := u b (by simp)
    obtain ⟨f,q,v,e,w,h⟩ := ih (fun b g => u b (by simp [g]))
    rw [List.sum_cons,show slots (b::l)=2^b-1+slots l by rfl]
    refine ⟨by have := powSlots b;omega,?_⟩
    by_cases small : b+v<a
    · have := costShift (Nat.zero_le b) v
      rw [Nat.zero_add v] at this
      exact ⟨q,b+v,by omega,small,by omega⟩
    let r := b+v-a
    have t := costShift (show r≤b by unfold r;omega) (a-b)
    rw [show b+(a-b)=a by omega,show r+(a-b)=v by unfold r;omega] at t
    refine ⟨q+1,r,by rw [Nat.succ_mul];unfold r;omega,by unfold r;omega,?_⟩
    rw [Nat.succ_mul q];omega

def packed (a q v : Nat) := List.replicate q a++[v]

theorem packInfo (a q v : Nat) :
    (packed a q v).sum=q*a+v ∧ slots (packed a q v)=q*(2^a-1)+(2^v-1) := by
  induction q with
  | zero => simp [packed,slots]
  | succ q ih =>
    rw [show packed a (q+1) v=a::packed a q v by simp [packed,List.replicate_succ],
      List.sum_cons,show slots (a::packed a q v)=2^a-1+slots (packed a q v) by rfl,ih.1,ih.2,
      Nat.succ_mul q,Nat.succ_mul q];omega
#print axioms slotRange


theorem rankSlots (ap : 0<a) (u : ∀ b∈L,b≤a) (e : L.sum=q*a+v) (lt : v<a) :
    slots (a::List.replicate L.sum 1)≤slots (a::L) ∧
    slots (a::L)≤slots (a::packed a q v) := by
  obtain ⟨h,Q,V,t,j,k⟩ := slotRange ap u
  have eq : Q=q := by
    rcases Nat.lt_trichotomy Q q with z|z|z
    · have := Nat.mul_le_mul_right a z
      rw [Nat.succ_mul] at this;omega
    · exact z
    have := Nat.mul_le_mul_right a z
    rw [Nat.succ_mul] at this;omega
  subst Q
  rw [show V=v by omega] at k
  change 2^a-1+slots (List.replicate L.sum 1)≤2^a-1+slots L ∧
    2^a-1+slots L≤2^a-1+slots (packed a q v)
  rw [(slotsOne _).1,(packInfo _ _ _).2];omega

theorem layoutExtrema (ap : 0<a) (u : ∀ b∈L,b≤a) (e : L.sum=q*a+v) (lt : v<a)
    (many : slots (a::packed a q v)≤t) (N : Nat) :
    let P := a::packed a q v
    let U := a::List.replicate L.sum 1
    let M := 2^(a+L.sum)
    Shape P M (2^a) ∧ Shape U M (2^a) ∧ Shape (a::L) M (2^a) ∧
    ∃ x y z, LeastError P t N x ∧ LeastError (a::L) t N y ∧ LeastError U t N z ∧ x≤y ∧ y≤z := by
  dsimp only
  obtain ⟨lo,hi⟩ := rankSlots ap u e lt
  have ok : slots (a::L)≤t := by omega
  have ok' := Nat.le_trans lo ok
  have p := firstLane (a:=a) (L:=packed a q v) (by
    intro b hb
    rcases List.mem_append.mp hb with h|h
    · simp at h;omega
    simp at h;omega)
  rw [(packInfo a q v).1,←e] at p
  have r := firstLane (a:=a) (L:=List.replicate L.sum 1) (by intro b hb;simp at hb;omega)
  rw [(slotsOne _).2] at r
  refine ⟨p,r,firstLane u,_,_,_,priceOptimal many,priceOptimal ok,priceOptimal ok',?_⟩
  have := Nat.mul_le_mul_left (slack N) hi
  have := Nat.mul_le_mul_left (slack N) lo
  unfold lanePrice;omega

#print axioms layoutExtrema

end RegisterLimit
