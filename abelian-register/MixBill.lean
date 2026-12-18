import MixRoom
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat}

namespace Exact
variable {M : Int}

def OffsetFee (v d M : Int) :=
  51≤v-52*d ∧ 59≤v-50*d+2*M ∧ 199≤v-33*d+37*M

theorem shiftedFee (h : Range f M) :
    ∃ i j : Nat, i≤255 ∧ j≤255 ∧ OffsetFee ((i:Int)-j) (f.m i-f.m j) M := by
  have := h 255 0 (by decide) (by decide)
  by_cases l : M≤3
  · have := h 0 0 (by decide) (by decide)
    exact ⟨255,0,by decide,by decide,by unfold OffsetFee;omega⟩
  by_cases b : M=4
  · by_cases k : ∃ i, i≤204 ∧ f.m (i+51)≤f.m i
    · obtain ⟨i,u,v⟩ := k
      exact ⟨i+51,i,by omega,by omega,by unfold OffsetFee;omega⟩
    have step (i : Nat) (u : i≤204) : f.m i<f.m (i+51) :=
      Int.lt_of_not_ge (fun h => k ⟨i,u,h⟩)
    have := step 0 (by decide);have := step 51 (by decide)
    have := step 102 (by decide);have := step 153 (by decide);have := step 204 (by decide)
    simp only [Nat.reduceAdd] at *
    omega
  by_cases k : ∃ i, i<255 ∧ f.m i<f.m (i+1)
  · obtain ⟨i,u,v⟩ := k
    exact ⟨i,i+1,by omega,by omega,by unfold OffsetFee;omega⟩
  have down (i : Nat) (l : i≤255) : f.m i≤f.m 0 := by
    induction i with
    | zero => omega
    | succ i ih =>
      have := ih (by omega)
      have := Int.le_of_not_gt (fun b => k ⟨i,by omega,b⟩)
      omega
  have := down 255 (by decide)
  exact ⟨255,0,by decide,by decide,by unfold OffsetFee;omega⟩

theorem shiftedBill (p : Cap s M) :
    ∃ x y z w b c, Run s x z b ∧ Run s y w c ∧
      51*(s.length:Int)≤x-y-52*(z-w) ∧ 59*(s.length:Int)≤x-y-50*(z-w)+2*M ∧
      199*(s.length:Int)≤x-y-33*(z-w)+37*M := by
  induction s generalizing M with
  | nil =>
    have := p _ _ _ _ _ _ .nil .nil
    exact ⟨_,_,_,_,_,_,.nil,.nil,by simp;omega⟩
  | cons f s ih =>
    obtain ⟨a,k,ha,hk,h⟩ := whole f.m
    have m : Cap s (M-(f.m a-f.m k)) := by
      intro x y z w b c l r
      have := p _ _ _ _ _ _ (.cons a ha l) (.cons k hk r);omega
    obtain ⟨x,y,z,w,b,c,l,r,o,t,q⟩ := ih m
    obtain ⟨i,j,hi,hj,u,v,d⟩ := shiftedFee (f:=f) h
    refine ⟨_,_,_,_,_,_,.cons i hi l,.cons j hj r,?_⟩
    rw [List.length_cons,Int.natCast_add,Int.natCast_one,
      show (i:Int)+x-(j+y)=(i:Int)-j+(x-y) by omega,
      show f.m i+z-(f.m j+w)=(f.m i-f.m j)+(z-w) by omega];omega

theorem noRaised (a : Raised s) (h : Better (s++t)) (w : Mixed s) (n : t.length=120) :
    False := by
  have L : (stripped t).length=120 := by simp [stripped,n]
  obtain ⟨j,J,p⟩ := a.cover w
  have m := mixedCap h w
  rcases J with rfl|rfl
  · obtain ⟨x,y,z,d,b,c,l,r,o,_,k⟩ := bill 0 m
    have u := m _ _ _ _ _ _ l r
    have v := m _ _ _ _ _ _ r l
    have q := observe h w l r (p (z-d) (by omega) (by omega))
    rw [L] at o k
    have := wins (K:=6118) (x:=x-y) (d:=z-d) (by omega) (by omega)
    rw [Int.sub_zero] at q;omega
  obtain ⟨x,y,z,d,b,c,l,r,o,f,k⟩ := shiftedBill m
  have u := m _ _ _ _ _ _ l r
  have v := m _ _ _ _ _ _ r l
  have q := observe h w l r (p (z-d) (by omega) (by omega))
  rw [L] at o f k
  unfold credit at q
  split at q <;> first | omega | (split at q <;> first | omega | (split at q <;> omega))

theorem noMix (h : Better (s++t)) (w : Mixed s) (n : t.length=120) : False := by
  rcases sharpen w with a|a
  · exact noUpper a h w n
  exact noRaised a h w n
end Exact

#print axioms Exact.noMix
end RegisterLimit.Readout
