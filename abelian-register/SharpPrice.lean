import StackOdd
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat}


namespace Exact
variable {v₁ v₂ M R K : Int}

variable (mode : Nat)

theorem payAdd (v d x z : Int) :
    pay mode v d+pay mode x z≤pay mode (v+x) (d+z) := by
  unfold pay penalty
  by_cases a : mode=1
  · simp only [a,if_true];omega
  by_cases b : mode=2
  · simp only [if_neg a,if_pos b];omega
  simp only [if_neg a,if_neg b]
  split <;> split <;> split <;> omega

theorem wins (h : K < pay 0 x d) (u : K-480<x-33*d) : K<x+credit (-d) := by
  simp [pay,penalty] at h
  unfold credit
  split <;> first | omega | (split <;> first | omega | (split <;> omega))

def Favor (v d M : Int) :=
  55≤pay mode v d+M ∧ 243≤pay mode v d+48*M ∧ 199≤v-33*d+37*M

theorem cheap (h : 5≤M) (f : Row) :
    ∃ i j : Nat, i≤255 ∧ j≤255 ∧ Favor mode ((i:Int)-j) (f.m i-f.m j) M := by
  have easy {i j : Nat} (u : i≤255) (l : j≤255) (v : j+50≤i) (e : f.m i≤f.m j) :
      ∃ a b : Nat, a≤255 ∧ b≤255 ∧ Favor mode ((a:Int)-b) (f.m a-f.m b) M := by
    exact ⟨i,j,u,l,by unfold Favor pay penalty;split <;> first | omega | (split <;> first | omega | (split <;> omega))⟩
  by_cases k : ∃ i, i<50 ∧ f.m i<f.m (i+1)
  · obtain ⟨i,l,u⟩ := k
    by_cases a : f.m (i+51)≤f.m (i+1)
    · exact easy (by omega) (by omega) (by omega) a
    exact ⟨i,i+51,by omega,by omega,by unfold Favor pay penalty;split <;> first | omega | (split <;> first | omega | (split <;> omega))⟩
  have down (i : Nat) (l : i≤50) : f.m i≤f.m 0 := by
    induction i with
    | zero => omega
    | succ i ih =>
      have := ih (by omega)
      have := Int.le_of_not_gt (fun b => k ⟨i,by omega,b⟩)
      omega
  exact easy (i:=50) (j:=0) (by decide) (by decide) (by decide) (down 50 (by decide))

theorem favor (h : Range f M) :
    ∃ i j : Nat, i≤255 ∧ j≤255 ∧ Favor mode ((i:Int)-j) (f.m i-f.m j) M := by
  have := h 255 0 (by decide) (by decide)
  by_cases l : M≤3
  · have := h 0 0 (by decide) (by decide)
    exact ⟨255,0,by decide,by decide,by unfold Favor pay penalty;split <;> first | omega | (split <;> first | omega | (split <;> omega))⟩
  by_cases b : M=4
  · by_cases k : ∃ i, i≤204 ∧ f.m (i+51)≤f.m i
    · obtain ⟨i,u,v⟩ := k
      exact ⟨i+51,i,by omega,by omega,by unfold Favor pay penalty;split <;> first | omega | (split <;> first | omega | (split <;> omega))⟩
    have step (i : Nat) (u : i≤204) : f.m i<f.m (i+51) :=
      Int.lt_of_not_ge (fun h => k ⟨i,u,h⟩)
    have := step 0 (by decide);have := step 51 (by decide)
    have := step 102 (by decide);have := step 153 (by decide);have := step 204 (by decide)
    simp only [Nat.reduceAdd] at *
    omega
  exact cheap mode (by omega) f

theorem bill (p : Cap s M) :
    ∃ x y z w b c, Run s x z b ∧ Run s y w c ∧
      55*(s.length:Int)≤pay mode (x-y) (z-w)+M ∧ 243*(s.length:Int)≤pay mode (x-y) (z-w)+48*M ∧
      199*(s.length:Int)≤x-y-33*(z-w)+37*M := by
  induction s generalizing M with
  | nil =>
    have := p _ _ _ _ _ _ .nil .nil
    exact ⟨_,_,_,_,_,_,.nil,.nil,by simp [pay,penalty];omega⟩
  | cons f s ih =>
    obtain ⟨a,k,ha,hk,h⟩ := whole f.m
    have m : Cap s (M-(f.m a-f.m k)) := by
      intro x y z w b c l r
      have := p _ _ _ _ _ _ (.cons a ha l) (.cons k hk r);omega
    obtain ⟨x,y,z,w,b,c,l,r,o,t,q⟩ := ih m
    obtain ⟨i,j,hi,hj,u,v,d⟩ := favor mode (f:=f) h
    refine ⟨_,_,_,_,_,_,.cons i hi l,.cons j hj r,?_⟩
    have := payAdd mode ((i:Int)-j) (f.m i-f.m j) (x-y) (z-w)
    rw [List.length_cons,Int.natCast_add,Int.natCast_one,
      show (i:Int)+x-(j+y)=(i:Int)-j+(x-y) by omega,
      show f.m i+z-(f.m j+w)=(f.m i-f.m j)+(z-w) by omega];omega
end Exact


#print axioms Exact.bill
end RegisterLimit.Readout
