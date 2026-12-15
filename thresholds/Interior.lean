import Family
namespace GridCost
variable {n k i j w : Nat} {H F : Nat → Nat}
variable [NeZero w] {s : List (Gate w)} {g : Gate w}

theorem decreases (s : List (Gate w)) (l : i≤j) : floorZ s j ≤ floorZ s i := by
  obtain ⟨q,_,_,_,p,r,e⟩ := attain s i
  exact minimum (q:=q) ⟨_,_,_,p,r,by omega⟩

noncomputable def inside (s : List (Gate w)) (k : Nat) := floorZ s (k+1)-1
noncomputable def volume (s : List (Gate w)) := total (inside s) s.length
def deep (s : List (Gate w)) (k : Nat) := Drop s k ∧ 0 < floorZ s (k+1)

theorem innerStep (g : Gate w) (s : List (Gate w)) :
    volume (g::s) ≤ volume s + cnt s.length (deep s) := by
  have aux (n : Nat) : total (inside (g::s)) n ≤ total (inside s) n + cnt n (deep s) := by
    induction n with
    | zero => simp [total,cnt]
    | succ n ih =>
      rw [total,total,cnt]
      have := child g s n
      have := child g s (n+1)
      have := decreases s (Nat.le_succ n)
      unfold inside deep Drop at *
      split <;> omega
  have z : inside (g::s) s.length=0 := by
    unfold inside
    have := lastZero (g::s)
    rw [List.length_cons] at this
    omega
  unfold volume
  rw [List.length_cons,total,z,Nat.add_zero]
  exact aux _

theorem dropsBound (s : List (Gate w)) (n : Nat) :
    cnt n (deep s) + min 1 (floorZ s 0) ≤ cnt n (Drop s) + min 1 (floorZ s n) := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [cnt,cnt]
    have := decreases s (Nat.le_succ n)
    unfold deep Drop at *
    split <;> split <;> omega

theorem basic (s : List (Gate w)) : used s ≥ min 1 (floorZ s 0)+1+cnt s.length (deep s) := by
  have := dropsBound s s.length
  have := lastZero s
  have := stops s
  omega

theorem shallow (s : List (Gate w)) (l : floorZ s 0<2) : cnt s.length (deep s)=0 := by
  have z (k) : ¬deep s k := by
    have := decreases s (Nat.zero_le k)
    unfold deep Drop;omega
  have m (n) : cnt n (deep s)=0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [cnt,ih,if_neg (z _)]
  exact m _

theorem capUsed (s : List (Gate w)) : used s≤w := by
  apply embed id
  · exact fun _ a _ => a
  exact fun _ _ _ _ _ _ e => e

theorem innerArea (h : Solves s (i+2) (j+2)) : i*j ≤ volume s := by
  have sum (n : Nat) : min n i*j≤total (inside s) n := by
    induction n with
    | zero => simp [total]
    | succ n ih =>
      rw [total]
      by_cases e : n<i
      · have := atMost h (k:=n+1) e
        rw [Nat.min_eq_left e,Nat.succ_mul]
        rw [Nat.min_eq_left (by omega : n≤i)] at ih
        unfold inside at *;omega
      rw [Nat.min_eq_right (by omega : i≤n+1)]
      rw [Nat.min_eq_right (by omega : i≤n)] at ih;omega
  have b := sum s.length
  have := lastZero s;have := atMost h (k:=s.length)
  rw [Nat.min_eq_right (by omega : i≤s.length)] at b
  exact b

end GridCost
