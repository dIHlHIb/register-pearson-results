import Census
namespace GridCost
variable {n a b w : Nat}

def band (a b k : Nat) := min k a - (k-b)

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | t+1 => total f t + f t

theorem bandTotal (a b n : Nat) :
    total (band (a+1) b) n = total (band a b) n + min b (n-(a+1)) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,total,ih]
    unfold band;omega

theorem bandFull (l : a+b≤n) : total (band a b) n = a*b := by
  induction a with
  | zero =>
    clear l
    induction n with
    | zero => simp [total,band]
    | succ n ih => rw [total,ih];simp [band]
  | succ a ih =>
    rw [bandTotal,ih (by omega),Nat.succ_mul];omega

def rangeSize (A B k : Nat) := min k A + 1 - (k-B)

theorem shiftTotal (a b n : Nat) :
    total (band (a+1) (b+1)) (n+1) = total (rangeSize a b) n := by
  induction n with
  | zero => simp [total,band]
  | succ n ih =>
    rw [total,ih,total]
    unfold band rangeSize;omega

theorem area (h : n+2=a+b) (u : 2≤a) (v : 2≤b) :
    total (rangeSize a b) (n+1) = a*b+n := by
  have e := bandFull (a:=a+1) (b:=b+1) (n:=n+4) (by omega)
  rw [shiftTotal, total,total] at e
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul] at e
  unfold rangeSize at *
  omega

def seed (a b : Nat) := a*b+a+1

def save (w a b k : Nat) := (if seed a b ≤ k then 1 else 0) + band a b (k-w)

theorem savings (n w a b : Nat) : total (save w a b) n =
    n-seed a b + total (band a b) (n-w) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,ih]
    unfold save
    by_cases h : w≤n
    · rw [show n+1-w=n-w+1 by omega,total.eq_2 (band a b) (n-w)]
      split <;> omega
    rw [Nat.sub_eq_zero_of_le (by omega : n≤w),Nat.sub_eq_zero_of_le (by omega : n+1≤w)]
    simp only [band,Nat.zero_min,Nat.zero_sub]
    split <;> omega

#print axioms area

end GridCost
