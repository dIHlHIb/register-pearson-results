import PlanBalance
namespace RegisterLimit
variable {N t E h k c j r n : Nat} {x y z : Int} {s : List Int}

theorem lineDown (e : h*(c+1)≤N+1) : price N h c=(N:Int)-c*h := by
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm] at e
  unfold price
  have t : ((c*h:Nat):Int)+h≤(N:Int)+1 := by omega
  rw [Int.natCast_mul] at t;omega

theorem lineUp (e : N+1≤h*(c+1)) : price N h c=(h:Int)-1 := by
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm] at e
  unfold price
  have t : (N:Int)+1≤((c*h:Nat):Int)+h := by omega
  rw [Int.natCast_mul] at t;omega

theorem mixLe {a b : Nat} (u : price N a c≤price N b c)
    (v : price N a (c+1:Nat)≤price N b (c+1:Nat)) (t r : Nat) :
    mix N t c r a≤mix N t c r b := by
  unfold mix
  have := Int.mul_le_mul_of_nonneg_left u (show 0≤((t-r:Nat):Int) by omega)
  have := Int.mul_le_mul_of_nonneg_left v (show 0≤(r:Int) by omega)
  omega

theorem mixLeft (e : h≤k) (d : k*(c+2)≤N+1) (t r : Nat) :
    mix N t c r k≤mix N t c r h := by
  have b := Nat.le_trans (Nat.mul_le_mul_left k (show c+1≤c+2 by omega)) d
  apply mixLe
  · rw [lineDown b,lineDown (Nat.le_trans (Nat.mul_le_mul_right _ e) b)]
    have := Int.mul_le_mul_of_nonneg_left (show (h:Int)≤k by omega) (show 0≤(c:Int) by omega)
    omega
  rw [lineDown (c:=c+1) d,lineDown (c:=c+1) (Nat.le_trans (Nat.mul_le_mul_right _ e) d)]
  have := Int.mul_le_mul_of_nonneg_left (show (h:Int)≤k by omega) (show 0≤((c+1:Nat):Int) by omega)
  omega

theorem mixRight (e : h≤k) (d : N+1≤h*(c+1)) (t r : Nat) :
    mix N t c r h≤mix N t c r k := by
  have b := Nat.le_trans d (Nat.mul_le_mul_left h (show c+1≤c+2 by omega))
  apply mixLe
  · rw [lineUp d,lineUp (Nat.le_trans d (Nat.mul_le_mul_right _ e))];omega
  rw [lineUp (c:=c+1) b,lineUp (c:=c+1) (Nat.le_trans b (Nat.mul_le_mul_right _ e))];omega

theorem mixCenter (e : h*(c+1)≤N+1) (d : N+1≤h*(c+2)) (t r : Nat) :
    mix N t c r h=((t-r:Nat):Int)*N-r+((r:Int)-((t-r:Nat):Int)*c)*h := by
  rw [mix,lineDown e,lineUp (c:=c+1) d,Int.mul_sub,Int.mul_sub,Int.mul_one,Int.sub_mul,
      Int.mul_assoc];omega

theorem middleMin {a b : Nat} (e : a≤h) (f : h≤b) (d : b*(c+1)≤N+1)
    (p : N+1≤a*(c+2)) (t r : Nat) :
    min (mix N t c r a) (mix N t c r b) ≤ mix N t c r h := by
  have lo := Nat.le_trans (Nat.mul_le_mul_right _ f) d
  have hi := Nat.le_trans p (Nat.mul_le_mul_right _ e)
  rw [mixCenter lo hi,mixCenter (Nat.le_trans (Nat.mul_le_mul_right _ e) lo) p,
      mixCenter d (Nat.le_trans hi (Nat.mul_le_mul_right _ f))]
  let z := (r:Int)-((t-r:Nat):Int)*c
  by_cases po : 0≤z
  · have := Int.mul_le_mul_of_nonneg_left (show (a:Int)≤h by omega) po
    unfold z at *;omega
  have u := Int.mul_le_mul_of_nonneg_left (show (h:Int)≤b by omega) (show 0≤ -z by omega)
  rw [Int.neg_mul,Int.neg_mul] at u
  unfold z at *;omega

#print axioms middleMin
end RegisterLimit
