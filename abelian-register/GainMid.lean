import GainMoves
namespace RegisterLimit
variable {N E h k n x y : Nat} {l r : List (Nat → Int)} {q : Nat → Int}
variable {z v w t b a c A D : Int}
variable {d m : Int}

theorem halfMoves (e : Limited N l b) :
    ∃ d m, Moves N b (saving N) l d m ∧ direction N l≤2*d := by
  induction l with
  | nil => exact ⟨_,_,.nil,by simp [direction]⟩
  | cons q l ih =>
    obtain ⟨d,m,p,t⟩ := ih e.tail
    have a : direction N (q::l)=q N-q 0+direction N l := rfl
    by_cases j : q N≤q 0
    · exact ⟨_,_,.skip p,by omega⟩
    obtain ⟨z,h⟩ := e.2 q (by simp)
    have w := h (N/2) (by omega)
    have u := h N (Nat.le_refl N)
    by_cases g : q (N/2)-q 0≤q N-q (N/2)
    · exact ⟨_,_,.take (show N/2≤N by omega) (Nat.zero_le N) rfl (by omega)
        (by omega) (by unfold saving; omega) p,by omega⟩
    exact ⟨_,_,.take (Nat.le_refl N) (show N/2≤N by omega) rfl (by omega)
      (by omega) (by unfold saving;omega) p,by omega⟩

theorem bothMoves (e : Limited N l b) :
    ∃ m d r, Moves N b N l (spend N l) m ∧ Moves N b N (flipRows l) d r ∧
      m+r≤l.length ∧ spend N l=direction N l+d := by
  induction l with
  | nil => exact ⟨_,_,_,.nil,.nil,by simp,by simp [spend,direction,caps]⟩
  | cons q l ih =>
    obtain ⟨m,d,r,p,w,s,t⟩ := ih e.tail
    have a : direction N (q::l)=q N-q 0+direction N l := rfl
    have j : spend N (q::l)=max 0 (q N-q 0)+spend N l := rfl
    obtain ⟨z,h⟩ := e.2 q (by simp)
    have u := h N (Nat.le_refl N)
    rw [j,List.length_cons]
    by_cases g : q 0<q N
    · rw [Int.max_eq_right (by omega)]
      refine ⟨1+m,_,_,?_,.skip w,by omega,by omega⟩
      exact Moves.take (q:=q) (r:=q N-q 0) (Nat.zero_le N) (Nat.zero_le N) (by omega) (by omega) (by omega) (by omega) p
    rw [Int.max_eq_left (by omega),Int.zero_add]
    by_cases f : q 0=q N
    · exact ⟨_,_,_,.skip p,.skip w,by omega,by omega⟩
    exact ⟨_,_,_,.skip p,
      Moves.take (q:=fun x => -q x) (Nat.zero_le N) (Nat.zero_le N) (r:=q 0-q N)
        (by dsimp;omega) (by omega) (by omega) (by omega) w,by omega,by omega⟩

def NearHit (N E : Nat) (l : List (Nat → Int)) (b v : Int) :=
  ∃ i j k : Int, Pick N l i j ∧ -(2*b)≤i-k*E ∧ i-k*E≤2*b ∧ v≤j
def binaryCost (N E n : Nat) : Int := (N:Int)*n - saving N * (min E n : Nat)

theorem highWrap (e : Limited N l b) (he : 0<E) (h : (E:Int)≤direction N l) :
    NearHit N E l b (binaryCost N E l.length) := by
  obtain ⟨d,m,p,s⟩ := halfMoves e
  let z := direction N l
  let r := z%E
  let k := z/E
  have u : 0<(E:Int) := by omega
  have w : r<(E:Int) := by
    have a := Int.emod_lt z (show (E:Int)≠0 by omega)
    rw [Int.natAbs_ofNat] at a; exact a
  have v : 1≤k := (Int.le_ediv_iff_mul_le u).mpr (by rw [Int.one_mul];exact h)
  have z' : k*E+r=direction N l := by
    rw [Int.mul_comm];exact Int.ediv_add_emod _ _
  have t := Int.mul_le_mul_of_nonneg_right v (Int.le_of_lt u)
  rw [Int.one_mul] at t
  obtain ⟨i,j,f,a,_,g,o,x,y,n⟩ := p.part e.1 (a:=r)
    (Int.emod_nonneg _ (by omega)) (by omega)
  have := p.nonneg
  have := e.1
  have l' := Int.mul_le_mul_of_nonneg_left (show f≤((min E l.length:Nat):Int) by omega)
    (show 0≤saving N by unfold saving;omega)
  exact ⟨i,j,k,a,by omega,by omega,by unfold binaryCost;omega⟩

#print axioms highWrap
theorem costHalf (N E n : Nat) (r : Int) (e : 2*r≤E) (t : 2*r≤n) :
    binaryCost N E n ≤ (N:Int)*n-(N:Int)*r := by
  have a := Int.mul_le_mul_of_nonneg_left (show r+r ≤ ((min E n:Nat):Int) by omega)
    (show 0≤(N:Int) by omega)
  have b' := Int.mul_le_mul_of_nonneg_right (show (N:Int)≤saving N+saving N by unfold saving;omega)
    (show 0≤((min E n:Nat):Int) by omega)
  rw [Int.mul_add] at a
  rw [Int.add_mul] at b'
  unfold binaryCost;omega

theorem lowWrap (e : Limited N l b) (hi : 0≤direction N l)
    (h : direction N l<(E:Int)) (g : (E:Int)≤spend N l) :
    NearHit N E l b (binaryCost N E l.length) := by
  obtain ⟨m,d,r,p,t,s,w⟩ := bothMoves e
  obtain ⟨i,j,v,f,_,v₁,v₂,a,b',c⟩ := p.part e.1 hi (by omega)
  obtain ⟨x,y,z,q,_,z₁,z₂,h₁,h₂,h₃⟩ := t.part e.1
    (a:=(E:Int)-direction N l) (by omega) (by omega)
  have := e.1
  by_cases le : v≤z
  · refine ⟨i,j,0,f,?_,?_,Int.le_trans (costHalf N E l.length v (by omega) (by omega)) c⟩
    all_goals rw [Int.zero_mul];omega
  rw [flipDirection] at h₁ h₂
  rw [show (flipRows l).length=l.length by simp [flipRows]] at h₃
  have k := q.flip
  rw [flipTwice] at k
  refine ⟨_,_,1,k,?_,?_,Int.le_trans (costHalf N E l.length z (by omega) (by omega)) h₃⟩
  all_goals rw [Int.one_mul];omega
#print axioms lowWrap
end RegisterLimit
