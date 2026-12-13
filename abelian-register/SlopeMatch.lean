import Slope

/-! Packing the row sumsets. Two rows that fail the pair cardinality test
contribute an extra unit of sumset growth. With weight three this covers
both deleted rows. A single non-tight row pays for itself from its slack. -/
namespace Slope
open UniqueSum UniqueSum.Group
variable {N : Nat} {G : Type} [Group G]

private theorem rightZ (x : G) : x+0=x := by rw [Group.add_comm,Group.zero_add]
private theorem commute (a b c : G) : a+(b+c)=b+(a+c) := by
  rw [← Group.add_assoc,Group.add_comm a b,Group.add_assoc]

private theorem swapped {a b : RowN N G} {l : List (RowN N G)} {g : G} {k : Nat}
    (h : Trail (a::b::l) g k) : Trail (b::a::l) g k := by
  cases h with
  | skip t =>
    cases t with
    | skip r => exact .skip (.skip r)
    | take hb nb r => exact .take hb nb (.skip r)
  | take ha na t =>
    cases t with
    | skip r => exact .skip (.take ha na r)
    | take hb nb r => rw [commute]; exact .take hb nb (.take ha na r)

private theorem trailPerm {l l' : List (RowN N G)} (p : l.Perm l') {g : G} {k : Nat}
    (h : Trail l g k) : Trail l' g k := by
  induction p generalizing g k with
  | nil => exact h
  | cons a p ih =>
    cases h with
    | skip t => exact .skip (ih t)
    | take b n t => exact .take b n (ih t)
  | swap => exact swapped h
  | trans p q ip iq => exact iq (ip h)

theorem safe_perm {l l' : List (RowN N G)} (perm : l.Perm l') (h : Safe l) : Safe l' :=
  fun k t => h k (trailPerm perm.symm t)

private theorem concat {l r : List (RowN N G)} {x y : G} {u v : Nat}
    (a : Trail l x u) (b : Trail r y v) : Trail (l++r) (x+y) (u+v) := by
  induction a with
  | nil => simpa only [List.nil_append,Group.zero_add,Nat.zero_add] using b
  | skip _ ih => exact .skip ih
  | take ha ne t ih =>
    rw [Group.add_assoc,Nat.succ_add]
    exact .take ha ne ih

private theorem emptyChoice (l : List (RowN N G)) : Trail l 0 0 := by
  induction l with
  | nil => exact .nil
  | cons _ _ ih => exact .skip ih

theorem safe_head {l r : List (RowN N G)} (h : Safe (l++r)) : Safe l := by
  intro k t
  apply h k
  simpa only [Group.zero_add,Nat.add_zero] using concat t (emptyChoice r)

theorem safe_tail {l r : List (RowN N G)} (h : Safe (l++r)) : Safe r := by
  intro k t
  apply h k
  simpa only [Group.zero_add,Nat.zero_add] using concat (emptyChoice l) t

private theorem zeroWeight {l : List (RowN N G)} {x : G} {n : Nat}
    (t : Trail l x n) (hn : n=0) : x=0 := by
  induction t with
  | nil => rfl
  | skip _ ih => exact ih hn
  | take => omega

private theorem joinReach (l r : List (RowN N G)) (x : G)
    (hit : plus (Reach l) (Reach r) x) : Reach (l++r) x := by
  obtain ⟨a,b,⟨i,left⟩,⟨j,right⟩,rfl⟩ := hit
  exact ⟨i+j,concat left right⟩

private theorem grow {l r : List (RowN N G)} (h : Safe (l++r)) :
    card (Reach l)+card (Reach r) ≤ card (Reach (l++r))+1 := by
  have zeroUnique (a b : G) (left : Reach l a) (right : Reach r b) (eqn : a+b=0) :
      a=0 ∧ b=0 := by
    obtain ⟨i,ti⟩ := left
    obtain ⟨j,tj⟩ := right
    have t := concat ti tj
    rw [eqn] at t
    have := h (i+j) t
    exact ⟨zeroWeight ti (by omega),zeroWeight tj (by omega)⟩
  have := scherk (Reach l) (Reach r) ⟨0,emptyChoice _⟩ ⟨0,emptyChoice _⟩ zeroUnique
  have := mono (joinReach l r)
  omega

private theorem oneReach (a : RowN N G) (x : G) (hx : B a x) : Reach [a] x := by
  by_cases z : x=0
  · subst x; exact ⟨0,emptyChoice _⟩
  · exact ⟨1, by simpa only [rightZ] using Trail.take hx z Trail.nil⟩

theorem oneGrow {a : RowN N G} {l : List (RowN N G)} (h : Safe (a::l)) :
    q a + card (Reach l) ≤ card (Reach (a::l)) := by
  have g := grow (l:=[a]) (r:=l) h
  change card (Reach [a])+card (Reach l)≤card (Reach (a::l))+1 at g
  have := mono (oneReach a)
  have := positive (A:=B a) (Or.inl rfl)
  unfold q
  omega

theorem twoGrow {a b : RowN N G} {l : List (RowN N G)}
    (h : Safe (a::b::l)) (bad : ¬Pair a b) :
    q a+q b+1+card (Reach l) ≤ card (Reach (a::b::l)) := by
  have g := grow (l:=[a,b]) (r:=l) h
  change card (Reach [a,b])+card (Reach l)≤card (Reach (a::b::l))+1 at g
  have sub : card (plus (B a) (B b))≤card (Reach [a,b]) := by
    apply mono
    rintro x ⟨u,v,hu,hv,e⟩
    exact joinReach [a] [b] _ ⟨u,v,oneReach _ _ hu,oneReach _ _ hv,e⟩
  unfold Pair at bad
  omega

theorem baseGrow {l : List (RowN N G)} (h : Safe l) :
    1+total q l≤card (Reach l) := by
  induction l with
  | nil =>
    exact positive (A:=Reach []) ⟨0,Trail.nil⟩
  | cons a l ih =>
    have := ih (safe_tail (l:=[a]) h)
    have := oneGrow h
    change 1+(q a+total q l)≤_
    omega

theorem totalPerm (f : RowN N G → Nat) {l r : List (RowN N G)} (p : l.Perm r) :
    total f l=total f r := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [total] at ih ⊢; omega
  | swap => simp [total]; omega
  | trans p q ip iq => exact ip.trans iq

theorem cardPerm {l r : List (RowN N G)} (p : l.Perm r) : card (Reach l)=card (Reach r) := by
  have sub {a b : List (RowN N G)} (s : a.Perm b) (x : G) : Reach a x → Reach b x := by
    rintro ⟨k,t⟩
    exact ⟨k,trailPerm s t⟩
  exact Nat.le_antisymm (mono (sub p)) (mono (sub p.symm))

theorem expose {α : Type} {x : α} {l : List α} (mem : x∈l) : ∃ t, l.Perm (x::t) := by
  induction l with
  | nil => simp at mem
  | cons a l ih =>
    rcases List.mem_cons.mp mem with rfl|hit
    · exact ⟨l,.refl _⟩
    · obtain ⟨t,p⟩ := ih hit
      exact ⟨a::t,(p.cons a).trans (.swap x a t)⟩

private noncomputable def slack (a : Row G) := a.r+3*q a-52

theorem peel (keep : RowN N G → Prop) (fee : RowN N G → Nat)
    (C E : Nat) (pay : 2*E≤C) (price : ∀ a, ¬keep a → E≤fee a) (n : Nat)
    (l : List (RowN N G)) (len : l.length=n) (h : Safe l) :
    ∃ good bad : List (RowN N G), l.Perm (good++bad) ∧ (∀ a∈good, keep a) ∧
      (∀ a b rest, good.Perm (a::b::rest) → Pair a b) ∧
      E*bad.length+C*total q l+C≤total fee l+C*card (Reach l) := by
  classical
  induction n using Nat.strongRecOn generalizing l with
  | ind n ih =>
    by_cases single : ∃ a t, l.Perm (a::t) ∧ ¬keep a
    · obtain ⟨a,t,p,out⟩ := single
      have plen := p.length_eq
      have safe := safe_perm p h
      have rec := ih t.length (by simp at plen; omega) t rfl (safe_tail (l:=[a]) safe)
      obtain ⟨g,b,arr,tight,ok,bill⟩ := rec
      refine ⟨g,a::b,p.trans (List.perm_cons_append_cons a arr),tight,ok,?_⟩
      rw [totalPerm q p,totalPerm fee p,cardPerm p]
      have rise := Nat.mul_le_mul_left C (oneGrow safe)
      have cost := price a out
      change E*(b.length+1)+C*(q a+total q t)+C ≤ fee a+total fee t+C*card (Reach (a::t))
      simp only [Nat.mul_add,Nat.mul_one] at rise ⊢
      omega
    · by_cases duo : ∃ a b t, l.Perm (a::b::t) ∧ ¬Pair a b
      · obtain ⟨a,b,t,p,out⟩ := duo
        have plen := p.length_eq
        have safe := safe_perm p h
        obtain ⟨g,s,arr,tight,ok,bill⟩ := ih t.length (by simp at plen; omega) t rfl
          (safe_tail (l:=[a,b]) safe)
        have appendB := List.perm_cons_append_cons b arr
        have appendA := List.perm_cons_append_cons a appendB
        refine ⟨g,a::b::s,p.trans appendA,tight,ok,?_⟩
        rw [totalPerm q p,totalPerm fee p,cardPerm p]
        have rise := Nat.mul_le_mul_left C (twoGrow safe out)
        change E*(s.length+1+1)+C*(q a+(q b+total q t))+C ≤
          fee a+(fee b+total fee t)+C*card (Reach (a::b::t))
        simp only [Nat.mul_add,Nat.mul_one] at rise ⊢
        omega
      · refine ⟨l,[],by simp,?_,?_,?_⟩
        · intro a ha
          obtain ⟨t,p⟩ := expose ha
          exact Classical.byContradiction (fun out => single ⟨a,t,p,out⟩)
        · intro a b t p
          exact Classical.byContradiction (fun out => duo ⟨a,b,t,p,out⟩)
        · have rise := Nat.mul_le_mul_left C (baseGrow h)
          change E*0+C*total q l+C≤_
          simp only [Nat.mul_add,Nat.mul_one,Nat.mul_zero] at rise ⊢
          omega

theorem matching (price : ∀ a : Row G, 52≤a.r+3*q a) {l : List (Row G)} (h : Safe l) :
    ∃ good bad : List (Row G), l.Perm (good++bad) ∧ (∀ a∈good, Tight a) ∧
      (∀ a b rest, good.Perm (a::b::rest) → Pair a b) ∧
      bad.length+3*total q l ≤ total (fun a => a.r+3*q a-52) l+
        3*((Group.elems (G:=G)).length-1) := by
  obtain ⟨g,b,arr,tight,ok,bill⟩ := peel Tight slack 3 1 (by decide)
    (fun a out => by have := price a; unfold Tight at out; unfold slack; omega) l.length l rfl h
  rw [Nat.one_mul] at bill
  refine ⟨g,b,arr,tight,ok,?_⟩
  have := bound (Reach l)
  change b.length+3*total q l ≤ total slack l+_
  omega

#print axioms safe_perm
#print axioms safe_head
#print axioms safe_tail
#print axioms peel
#print axioms matching
end Slope
