import Gap
import Fee
namespace RegisterLimit.Binary
open UniqueSum UniqueSum.Group
open RegisterLower (Code msg Inputs)
open Counting (count)
open Weighted
attribute [local instance] small laneGroup dualGroup
variable {B N D t k J i j : Nat} {e : Code (Dual J)} {x : Inputs}

open Slope.Grid Readout Readout.Cut
open RegisterLower (Fits least)
variable {w : Nat → Mask} {dec : Dual J → Nat} {a b : Nat}

def Pile (s : List Row) (a b c : Nat) :=
  ∃ u v w r : List Row, (u++(v++(w++r))).Perm s ∧
    u.length=c ∧ v.length=b ∧ w.length=a ∧
    (∀ f∈u,Few f 7) ∧ (∀ f∈v,Few f 6) ∧ (∀ f∈w,Few f 4) ∧ (∀ f∈r,Few f 5)

theorem pileRows {n : Nat → Nat} (reg : ∀ i, i<t → 4≤n i ∧ n i≤7)
    (h : ∀ i, i<t → Few (asRow (e i)) (n i)) :
    Pile (asList e t) (freq n t 4) (freq n t 6) (freq n t 7) := by
  have move {s l : List Row} {f : Row} : (s++(f::l)).Perm (f::(s++l)) :=
    List.perm_middle
  have mem {m : Nat} {l : List Row} {f : Row} (hf : Few f m) (hl : ∀ g∈l, Few g m) :
      ∀ g∈f::l, Few g m := by
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact hf
    · exact hl g hg
  induction t with
  | zero =>
    unfold Pile
    exact ⟨[],[],[],[],List.Perm.refl _,rfl,rfl,rfl,by simp,by simp,by simp,by simp⟩
  | succ t ih =>
    obtain ⟨u,v,w,r,p,lu,lv,lw,fu,fv,fw,fr⟩ :=
      ih (fun i hi => reg i (by omega)) (fun i hi => h i (by omega))
    have F : ∀ k, freq n (t+1) k = freq n t k + (if n t = k then 1 else 0) :=
      fun k => by first | rfl | simp [freq, count]
    have hf := h t (by omega)
    have hr := reg t (by omega)
    rcases (show n t=4 ∨ n t=5 ∨ n t=6 ∨ n t=7 by omega) with hn|hn|hn|hn
    · have a4 : freq n (t+1) 4 = freq n t 4 + 1 := by
        have := F 4; split at this <;> omega
      have a6 : freq n (t+1) 6 = freq n t 6 := by
        have := F 6; split at this <;> omega
      have a7 : freq n (t+1) 7 = freq n t 7 := by
        have := F 7; split at this <;> omega
      have hf4 : Few (asRow (e t)) 4 := by rw [hn] at hf; exact hf
      rw [a4,a6,a7]
      unfold Pile
      rw [asList]
      refine ⟨u,v,asRow (e t)::w,r,?_,lu,lv,?_,fu,fv,mem hf4 fw,fr⟩
      · have q1 : (u++(v++(asRow (e t)::(w++r)))).Perm
            (u++(asRow (e t)::(v++(w++r)))) := List.Perm.append_left u move
        have q2 : (u++(asRow (e t)::(v++(w++r)))).Perm
            (asRow (e t)::(u++(v++(w++r)))) := move
        exact q1.trans (q2.trans (List.Perm.cons _ p))
      · rw [List.length_cons, lw]
    · have a4 : freq n (t+1) 4 = freq n t 4 := by
        have := F 4; split at this <;> omega
      have a6 : freq n (t+1) 6 = freq n t 6 := by
        have := F 6; split at this <;> omega
      have a7 : freq n (t+1) 7 = freq n t 7 := by
        have := F 7; split at this <;> omega
      have hf5 : Few (asRow (e t)) 5 := by rw [hn] at hf; exact hf
      rw [a4,a6,a7]
      unfold Pile
      rw [asList]
      refine ⟨u,v,w,asRow (e t)::r,?_,lu,lv,lw,fu,fv,fw,mem hf5 fr⟩
      have q1 : (u++(v++(w++(asRow (e t)::r)))).Perm
          (u++(v++(asRow (e t)::(w++r)))) :=
        List.Perm.append_left u (List.Perm.append_left v move)
      have q2 : (u++(v++(asRow (e t)::(w++r)))).Perm
          (u++(asRow (e t)::(v++(w++r)))) := List.Perm.append_left u move
      have q3 : (u++(asRow (e t)::(v++(w++r)))).Perm
          (asRow (e t)::(u++(v++(w++r)))) := move
      exact q1.trans (q2.trans (q3.trans (List.Perm.cons _ p)))
    · have a4 : freq n (t+1) 4 = freq n t 4 := by
        have := F 4; split at this <;> omega
      have a6 : freq n (t+1) 6 = freq n t 6 + 1 := by
        have := F 6; split at this <;> omega
      have a7 : freq n (t+1) 7 = freq n t 7 := by
        have := F 7; split at this <;> omega
      have hf6 : Few (asRow (e t)) 6 := by rw [hn] at hf; exact hf
      rw [a4,a6,a7]
      unfold Pile
      rw [asList]
      refine ⟨u,asRow (e t)::v,w,r,?_,lu,?_,lw,fu,mem hf6 fv,fw,fr⟩
      · have q2 : (u++(asRow (e t)::(v++(w++r)))).Perm
            (asRow (e t)::(u++(v++(w++r)))) := move
        exact q2.trans (List.Perm.cons _ p)
      · rw [List.length_cons, lv]
    · have a4 : freq n (t+1) 4 = freq n t 4 := by
        have := F 4; split at this <;> omega
      have a6 : freq n (t+1) 6 = freq n t 6 := by
        have := F 6; split at this <;> omega
      have a7 : freq n (t+1) 7 = freq n t 7 + 1 := by
        have := F 7; split at this <;> omega
      have hf7 : Few (asRow (e t)) 7 := by rw [hn] at hf; exact hf
      rw [a4,a6,a7]
      unfold Pile
      rw [asList]
      refine ⟨asRow (e t)::u,v,w,r,?_,?_,lv,lw,mem hf7 fu,fv,fw,fr⟩
      · exact List.Perm.cons _ p
      · rw [List.length_cons, lu]

#print axioms pileRows
end RegisterLimit.Binary
