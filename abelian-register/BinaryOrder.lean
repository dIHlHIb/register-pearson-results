import LayerSplit
import LayoutOrder
import MidIndex
namespace RegisterLimit.Binary
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add cancelR)
variable {G : Type} [Group G] {S P : G → Prop} {g x y z : G} {a b n m i j : Nat}


/- Elementary group facts for the reduction from arbitrary finite abelian
   groups of order 2^n to a product of binary lanes. -/
def total : List G → G
  | [] => 0
  | x::l => x+total l

theorem totalPerm {l t : List G} (e : l.Perm t) : total l=total t := by
  induction e with
  | nil => rfl
  | cons x _ ih => rw [total,total,ih]
  | swap a b l => simp only [total];rw [←add_assoc,add_comm b a,add_assoc]
  | trans _ _ ih j => exact ih.trans j

theorem totalShift (x : G) (l : List G) :
    total (l.map (fun y => x+y))=mul x l.length+total l := by
  induction l with
  | nil => rw [total,List.length_nil,mul,zero_add];rfl
  | cons y l ih =>
    rw [List.map_cons,List.length_cons,total,total,ih,mul,shuffle]

theorem countIn {α : Type} [DecidableEq α] (x : α) (l : List α) (nd : l.Nodup) :
    l.count x = (if x∈l then 1 else 0) := by
  induction l with
  | nil => simp
  | cons y s ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp nd
    by_cases hy : y=x
    · subst y;simp [List.count_cons,ih ht,hn]
    simp [List.count_cons,ih ht,hy,Ne.symm hy]

theorem permFull {l : List G} (nd : l.Nodup) (all : ∀ x, x∈l) : l.Perm elems := by
  classical
  exact List.perm_iff_count.mpr (fun x => by rw [countIn x l nd,countIn x elems nodup];simp [all,complete])

theorem killSize (G : Type) [Group G] : Kills G (sizeOfGroup G) := by
  intro x
  let l := elems.map (fun y : G => x+y)
  have nd : l.Nodup := List.pairwise_map.mpr
    (List.Pairwise.imp (fun h e => h (cancel _ _ _ e)) nodup)
  have all (z : G) : z∈l := List.mem_map.mpr
    ⟨-x+z,complete _,by rw [←add_assoc,opposite,zero_add]⟩
  have u := totalPerm (permFull nd all)
  unfold l at u;rw [totalShift] at u
  exact cancelR _ _ _ (u.trans (zero_add _).symm)

theorem divisor (h : m∣2^n) : ∃ i, i≤n ∧ m=2^i := by
  induction n generalizing m with
  | zero => exact ⟨0,Nat.le_refl _,Nat.eq_one_of_dvd_one h⟩
  | succ n ih =>
    rw [Nat.pow_succ] at h
    obtain ⟨v,e⟩ := h
    have even : 2∣m ∨ 2∣v := by
      have q : (m*v)%2=0 := by rw [←e];omega
      rw [Nat.mul_mod] at q
      by_cases b : 2∣m
      · exact .inl b
      rw [show m%2=1 by omega,Nat.one_mul] at q;omega
    rcases even with ⟨k,rfl⟩|⟨k,rfl⟩
    · rw [Nat.mul_assoc,Nat.mul_comm (2^n)] at e
      obtain ⟨i,l,p⟩ := ih (m:=k) ⟨v,Nat.eq_of_mul_eq_mul_left (by decide) e⟩
      exact ⟨i+1,by omega,by rw [p,Nat.pow_succ,Nat.mul_comm]⟩
    rw [Nat.mul_left_comm,Nat.mul_comm (2^n)] at e
    obtain ⟨i,l,p⟩ := ih (m:=m) ⟨k,Nat.eq_of_mul_eq_mul_left (by decide) e⟩
    exact ⟨i,by omega,p⟩

theorem fullPeriod (u : mul g (2^(b+1))=0) (v : mul g (2^b)≠0) :
    Period g (2^(b+1)) := by
  obtain ⟨a,p⟩ := periodExists g
  obtain ⟨j,l,e⟩ := divisor ((p.2 _).mp u)
  have r : b<j := Nat.lt_of_not_ge (fun q => v ((p.2 _).mpr (e.symm ▸ Nat.pow_dvd_pow 2 q)))
  rw [e,show j=b+1 by omega] at p
  exact p


#print axioms fullPeriod
end RegisterLimit.Binary
