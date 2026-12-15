import GainSlopes
namespace RegisterLimit
variable {N E h k n x y : Nat} {l r : List (Nat → Int)} {q : Nat → Int}
variable {z v w t b a c A D : Int}
variable {d m : Int}

def flipRows (l : List (Nat → Int)) := l.map (fun q x => -q x)
theorem Pick.flip (e : Pick N l z v) : Pick N (flipRows l) (-z) v := by
  induction e with
  | nil => simp only [Int.neg_zero];exact .nil
  | @cons q _ _ _ x y hx hy _ ih =>
    exact (Pick.cons (q:=fun x => -q x) hx hy ih).move (by omega) rfl

theorem flipTwice (l : List (Nat → Int)) : flipRows (flipRows l) = l := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    unfold flipRows at *
    simp only [List.map_cons,Int.neg_neg,ih]

theorem Limited.flip (e : Limited N l b) : Limited N (flipRows l) b := by
  refine ⟨e.1,?_⟩
  intro f hf
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hf
  obtain ⟨j,h⟩ := e.2 q hq
  exact ⟨by simp [j],fun x hx => by have := h _ hx;dsimp;omega⟩

theorem flipDirection (N : Nat) (l : List (Nat → Int)) :
    direction N (flipRows l) = -direction N l := by
  induction l with
  | nil => simp [direction,flipRows]
  | cons q l ih =>
    unfold direction flipRows at *
    simp only [List.map_cons,List.sum_cons];omega

def saving (N : Nat) : Int := ((N+1)/2:Nat)
def spend (N : Nat) (l : List (Nat → Int)) := (caps N l).sum

inductive Moves (N : Nat) (b c : Int) : List (Nat → Int) → Int → Int → Prop
  | nil : Moves N b c [] 0 0
  | skip {q : Nat → Int} {l : List (Nat → Int)} {d m : Int} :
      Moves N b c l d m → Moves N b c (q::l) d m
  | take {q : Nat → Int} {l : List (Nat → Int)} {d m r : Int} {x y : Nat} :
      x≤N → y≤N → r=q N-q 0-(q x-q y) → 1≤r → r≤2*b →
      (N:Int)-c≤(x:Int)-y → Moves N b c l d m →
      Moves N b c (q::l) (r+d) (1+m)

theorem Moves.nonneg (p : Moves N b c l d m) : 0≤d ∧ 0≤m ∧ m≤l.length := by
  induction p with
  | nil => simp
  | skip _ ih => rw [List.length_cons];omega
  | take _ _ _ _ _ _ _ ih => rw [List.length_cons];omega

theorem Moves.part (p : Moves N b c l d m) (hb : 0≤b)
    (lo : 0≤a) (hi : a≤d) :
    ∃ i j r, Pick N l i j ∧ 0≤r ∧ r≤a ∧ r≤m ∧
      direction N l-a-2*b≤i ∧ i≤direction N l-a ∧ (N:Int)*l.length-c*r≤j := by
  induction p generalizing a with
  | nil =>
    exact ⟨0,0,0,.nil,by omega,by omega,by omega,by simp [direction];omega,
      by simp [direction];omega,by simp⟩
  | @skip q l d m _ ih =>
    obtain ⟨i,j,r,u,h,k,e,z,w,p⟩ := ih lo hi
    refine ⟨_,_,r,.cons (Nat.le_refl N) (Nat.zero_le N) u,h,k,e,?_,?_,?_⟩
    all_goals simp only [direction,List.map_cons,List.sum_cons,List.length_cons,Int.natCast_succ,
      Int.mul_add,Int.mul_one] at *;omega
  | @take q l d m r x y hx hy f h₁ h₂ h₃ p ih =>
    obtain ⟨d',m',_⟩ := p.nonneg
    by_cases empty : a=0
    · refine ⟨_,_,0,topPair N (q::l),by omega,by omega,by omega,by omega,by omega,?_⟩
      rw [Int.mul_zero];omega
    obtain ⟨i,j,s,u,h,k,e,z,w,v⟩ := ih (a:=max 0 (a-r)) (by omega) (by omega)
    by_cases small : a≤r
    · refine ⟨_,_,1,.cons hx hy (topPair N l),by omega,by omega,by omega,?_,?_,?_⟩
      all_goals simp only [direction,List.map_cons,List.sum_cons,List.length_cons,Int.natCast_succ,
        Int.mul_add,Int.mul_one] at *;omega
    refine ⟨_,_,1+s,.cons hx hy u,by omega,by omega,by omega,?_,?_,?_⟩
    all_goals simp only [direction,List.map_cons,List.sum_cons,List.length_cons,Int.natCast_succ,
      Int.mul_add,Int.mul_one] at *;omega
#print axioms Moves.part
end RegisterLimit
