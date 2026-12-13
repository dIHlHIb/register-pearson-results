import SlopeMatch
import SlopePeak
import SlopePair

/-! A single partition pays for every linear inequality in the certificate.
    This is important: the progression length and number of reverse steps
    must belong to the same set of positions. -/
namespace Slope.Dual
open UniqueSum UniqueSum.Group
variable {N : Nat} {G : Type} [Group G]

def Clean (a : RowN N G) := 2*a.r+2≤N ∧ q a=N/(a.r+1)

theorem regular {a : RowN N G} (h : Clean a) : Regular a := by
  suffices big : 2≤q a from ⟨peakAll big h.2,h.2,big⟩
  rw [h.2]
  have := h.1
  exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)

def Charge (N A C P : Nat) (f : Nat → Nat) :=
  ∀ r : Fin (N+1), let j := N/(r.val+1)
                 let y := A*r.val+C*j
                 2*P ≤ 2*y+C ∧ (2*r.val+2≤N → P ≤ y+f j) ∧ (N<2*r.val+2 → P ≤ y)

private theorem single {A C P : Nat} {f : Nat → Nat} (h : Charge N A C P f)
    (a : RowN N G) (out : ¬Clean a) : P ≤ A*a.r+C*q a := by
  have fit : a.r≤N := by have := a.len; have := a.fit; omega
  have c := h ⟨a.r,Nat.lt_succ_of_le fit⟩
  dsimp only at c
  have price := Nat.mul_le_mul_left C (basicLevels a)
  by_cases small : 2*a.r+2≤N
  · have shift : N/(a.r+1)+1 ≤ q a := by
      have := basicLevels a
      unfold Clean at out
      omega
    have up := Nat.mul_le_mul_left C shift
    rw [Nat.mul_succ] at up
    omega
  · have := c.2.2 (by omega)
    omega

private theorem paired {A C P : Nat} {f : Nat → Nat} (h : Charge N A C P f)
    (a : RowN N G) : 2*P ≤ 2*(A*a.r+C*q a)+C := by
  have fit : a.r≤N := by have := a.len; have := a.fit; omega
  have c := h ⟨a.r,Nat.lt_succ_of_le fit⟩
  dsimp only at c
  have price := Nat.mul_le_mul_left C (basicLevels a)
  omega

private theorem intact {A C P : Nat} {f : Nat → Nat} (h : Charge N A C P f)
    (l : List (RowN N G)) (all : ∀ a ∈ l, Clean a) :
    P*l.length ≤ A*total RowN.r l + C*total q l + total (fun a => f (q a)) l := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    have z := all a (by simp)
    have c := h ⟨a.r,by have := z.1; omega⟩
    dsimp only at c
    have one := c.2.1 z.1
    rw [←z.2] at one
    have prev := ih (fun b hb => all b (by simp [hb]))
    change P*(l.length+1) ≤ A*(a.r+total RowN.r l) + C*(q a+total q l) +
      (f (q a)+total (fun a => f (q a)) l)
    rw [Nat.mul_succ,Nat.mul_add,Nat.mul_add]
    omega

private theorem pack (n : Nat) (l : List (RowN N G)) (len : l.length=n) (h : Safe l) :
    ∃ good bad : List (RowN N G), l.Perm (good++bad) ∧ (∀ a ∈ good, Clean a) ∧
      (∀ a b rest, good.Perm (a::b::rest) → Pair a b) ∧
      ∀ A C P f, Charge N A C P f →
        P*l.length+C ≤ A*total RowN.r l + C*card (Reach l) + total (fun a => f (q a)) good := by
  classical
  induction n using Nat.strongRecOn generalizing l with
  | ind n ih =>
    by_cases solo : ∃ a t, l.Perm (a::t) ∧ ¬Clean a
    · obtain ⟨a,t,p,out⟩ := solo
      have plen := p.length_eq
      have safe := safe_perm p h
      obtain ⟨g,b,arr,clean,ok,bill⟩ := ih t.length (by simp at plen; omega) t rfl
        (safe_tail (l:=[a]) safe)
      refine ⟨g,a::b,p.trans (List.perm_cons_append_cons a arr),clean,ok,?_⟩
      intro A C P f ht
      rw [plen,totalPerm RowN.r p,cardPerm p]
      have rise := Nat.mul_le_mul_left C (oneGrow safe)
      rw [Nat.mul_add] at rise
      have cost := single ht a out
      have prev := bill A C P f ht
      change P*(t.length+1)+C ≤ A*(a.r+total RowN.r t) + C*card (Reach (a::t)) + _
      rw [Nat.mul_succ,Nat.mul_add]
      omega
    · by_cases duo : ∃ a b t, l.Perm (a::b::t) ∧ ¬Pair a b
      · obtain ⟨a,b,t,p,out⟩ := duo
        have plen := p.length_eq
        have safe := safe_perm p h
        obtain ⟨g,s,arr,clean,ok,bill⟩ := ih t.length (by simp at plen; omega) t rfl
          (safe_tail (l:=[a,b]) safe)
        refine ⟨g,a::b::s,p.trans (List.perm_cons_append_cons a
          (List.perm_cons_append_cons b arr)),clean,ok,?_⟩
        intro A C P f ht
        rw [plen,totalPerm RowN.r p,cardPerm p]
        have rise := Nat.mul_le_mul_left C (twoGrow safe out)
        simp only [Nat.mul_add,Nat.mul_one] at rise
        have ua := paired ht a
        have ub := paired ht b
        have prev := bill A C P f ht
        change P*(t.length+1+1)+C ≤ A*(a.r+(b.r+total RowN.r t)) + C*card (Reach (a::b::t)) + _
        simp only [Nat.mul_add,Nat.mul_one]
        omega
      · have all (a : RowN N G) (ha : a ∈ l) : Clean a := by
          obtain ⟨t,p⟩ := expose ha
          exact Classical.byContradiction (fun out => solo ⟨a,t,p,out⟩)
        refine ⟨l,[],by simp,all,fun a b t p =>
          Classical.byContradiction (fun out => duo ⟨a,b,t,p,out⟩),?_⟩
        intro A C P f ht
        have u := intact ht l all
        have v := Nat.mul_le_mul_left C (baseGrow h)
        rw [Nat.mul_add,Nat.mul_one] at v
        omega

theorem partition {l : List (RowN N G)} (h : Safe l) :
    ∃ good bad : List (RowN N G), l.Perm (bad++good) ∧ (∀ a ∈ good, Regular a) ∧
      (∀ a b rest, good.Perm (a::b::rest) → Pair a b) ∧
      ∀ A C P f, Charge N A C P f →
        P*l.length+C ≤ A*total RowN.r l + C*(Group.elems (G:=G)).length +
          total (fun a => f (q a)) good := by
  obtain ⟨g,b,p,z,pairs,c⟩ := pack l.length l rfl h
  refine ⟨g,b,p.trans List.perm_append_comm,fun a ha => regular (z a ha),pairs,?_⟩
  intro A C P f ht
  have := c A C P f ht
  have := Nat.mul_le_mul_left C (bound (Reach l))
  omega

theorem common {l : List (RowN N G)} (safe : Safe l) (size : 2 ≤ l.length)
    (tight : ∀ a ∈ l, Regular a)
    (pairs : ∀ a b rest, l.Perm (a::b::rest) → Pair a b) :
    ∃ d, ∀ a ∈ l, Straight a d := by
  classical
  match l with
  | [] => simp at size
  | [_] => simp at size
  | a::b::r =>
    have get (c : RowN N G) (hc : c ∈ b::r) : ∃ d, Straight a d ∧ Straight c d := by
      have p := (List.perm_cons_erase hc).cons a
      exact regularPair (tight a (by simp)) (tight c (by simp [hc]))
        (safe_head (l:=[a,c]) (r:=(b::r).erase c) (safe_perm p safe))
        (pairs _ _ _ p)
    obtain ⟨d,sa,_⟩ := get b (by simp)
    refine ⟨d,?_⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hm
    · exact sa
    · obtain ⟨e,left,right⟩ := get c hm
      have de : d=e := cancelR _ _ _ (sa.2.2.symm.trans left.2.2)
      rwa [de]

#print axioms partition
#print axioms common
end Slope.Dual
