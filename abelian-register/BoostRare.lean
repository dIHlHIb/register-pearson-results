import BoostHit
namespace RegisterLimit
variable {N E h k n x y : Nat} {l r : List (Nat → Int)} {q : Nat → Int}
variable {z v w t b a c A D : Int}
variable {d m : Int}
variable {U Z : Int} {L K J : Nat}

def Clip (N : Nat) (l : List (Nat → Int)) (b U Z : Int) :=
  ∀ k : Int, LimitAt N l b (k*Z) U

theorem Clip.flip (p : Clip N l b U Z) : Clip N (flipRows l) b U Z := by
  intro k i j t a d
  have e := t.flip
  rw [flipTwice] at e
  exact p (-k) _ _ e (by rw [Int.neg_mul k];omega) (by rw [Int.neg_mul k];omega)

theorem mustPay (e : Limited N l b) (p : Clip N l b U Z)
    (small : U<(N:Int)*l.length-(N:Int)*L)
    (act : Moves N b N l d m) (lo : 0≤a) (hi : a≤d)
    (k : Int) (hk : direction N l-a=k*Z) : (L:Int)<a ∧ (L:Int)<m := by
  obtain ⟨i,j,r,h,_,x,y,g,u,t⟩ := act.part e.1 lo hi
  have j' := p k i j h (by omega) (by omega)
  have v : (L:Int)<r := by
    by_cases f : r≤L
    · have := Int.mul_le_mul_of_nonneg_left f (show (0:Int)≤N by omega)
      omega
    omega
  exact ⟨by omega,by omega⟩

theorem mustSpend (e : Limited N l b) (p : Clip N l b U Z)
    (small : U<(N:Int)*l.length-(N:Int)*L) (hi : 0≤direction N l) :
    (L:Int)<direction N l := by
  obtain ⟨m,_,_,a,_⟩ := bothMoves e
  exact (mustPay e p small a hi (firstDirection _ _) 0
    (by rw [Int.zero_mul];omega)).1

theorem notShort (e : Limited N l b) (p : Clip N l b U Z)
    (small : U<(N:Int)*l.length-(N:Int)*L) (hi : 0≤direction N l) (pos : 0<Z) :
    (L:Int)<Z := by
  obtain ⟨m,_,_,a,_⟩ := bothMoves e
  have y := mustSpend e p small hi
  have z := Int.ediv_add_emod (direction N l) Z
  have j := Int.ediv_nonneg hi (Int.le_of_lt pos)
  have w := Int.mul_nonneg (Int.le_of_lt pos) j
  have x := firstDirection N l
  have f := (mustPay e p small a (Int.emod_nonneg (direction N l) (by omega : Z≠0))
    (by omega) (direction N l/Z) (by rw [Int.mul_comm];omega)).1
  have := Int.emod_lt (direction N l) (by omega : Z≠0)
  omega

def heavy (N K : Nat) (l : List (Nat → Int)) :=
  (l.filter (fun q => decide ((K:Int)≤q N))).length

theorem heavyMoves (e : Limited N l b) (p : 0<K) (en : J≤heavy N K l) :
    ∃ d, Moves N b N l d J ∧ ((J*K:Nat):Int)≤d := by
  induction l generalizing J with
  | nil =>
    simp [heavy] at en
    subst J
    exact ⟨_,.nil,by simp⟩
  | cons q l ih =>
    have step : heavy N K (q::l) = if (K:Int)≤q N then heavy N K l+1 else heavy N K l := by
      by_cases g : (K:Int)≤q N <;> simp [heavy,List.filter_cons,g]
    rw [step] at en
    by_cases j : J≤heavy N K l
    · obtain ⟨d,r,w⟩ := ih e.tail j
      exact ⟨d,.skip r,w⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show J≠0 by omega)
    split at en
    · obtain ⟨d,r,w⟩ := ih e.tail (show k≤heavy N K l by omega)
      have a := (e.2 q (by simp)).1
      have b' := (e.2 q (by simp)).2 N (Nat.le_refl _)
      rw [Int.natCast_succ,Nat.succ_mul,Int.add_comm (k:Int) 1]
      exact ⟨_,Moves.take (q:=q) (Nat.zero_le N) (Nat.zero_le N) (r:=q N)
        (by omega) (by omega) (by omega) (by omega) r,by omega⟩
    omega

theorem rare (e : Limited N l b) (p : Clip N l b U E)
    (small : U<(N:Int)*l.length-(N:Int)*L)
    (he : 0<E) (jp : 0<K) (hd : E≤J*K) (lj : J≤L) :
    heavy N K l<J := by
  by_cases h : J≤heavy N K l
  · obtain ⟨d,r,w⟩ := heavyMoves e jp h
    have a := Int.emod_lt (direction N l) (by omega : (E:Int)≠0)
    rw [Int.natAbs_ofNat] at a
    have z := Int.ediv_add_emod (direction N l) E
    have := (mustPay e p small r (Int.emod_nonneg (direction N l) (by omega : (E:Int)≠0))
      (by omega) (direction N l/E) (by rw [Int.mul_comm];omega)).2
    omega
  omega
#print axioms notShort
#print axioms rare
theorem manyPositive (e : Limited N l b) (p : Clip N l b U Z)
    (small : U<(N:Int)*l.length-(N:Int)*L) (hi : 0≤direction N l) :
    L<heavy N 1 l := by
  have s : Moves N b N l (spend N l) (heavy N 1 l) := by
    clear p small hi
    induction l with
    | nil => exact .nil
    | cons q l ih =>
      obtain ⟨a,w⟩ := e.2 q (by simp)
      have f := w N (Nat.le_refl _)
      have y := ih e.tail
      have g : spend N (q::l)=max 0 (q N-q 0)+spend N l := rfl
      rw [g]
      by_cases j : 1≤q N
      · have k : heavy N 1 (q::l)=heavy N 1 l+1 := by simp [heavy,List.filter_cons,j]
        rw [k,Int.max_eq_right (by omega),Int.natCast_succ,Int.add_comm _ 1]
        exact Moves.take (q:=q) (Nat.zero_le N) (Nat.zero_le N) (by omega)
          (by omega) (by omega) (by omega) y
      have k : heavy N 1 (q::l)=heavy N 1 l := by simp [heavy,List.filter_cons,j]
      rw [k,Int.max_eq_left (by omega),Int.zero_add]
      exact .skip y
  have := (mustPay e p small s hi (firstDirection _ _) 0 (by rw [Int.zero_mul];omega)).2
  omega
#print axioms manyPositive
end RegisterLimit
