import RampEnergy
/-! Local identities for the affine box convolution. All positions are zero based,
    q is one plus the actual convolution coordinate. -/
namespace BoxPackets

/-- Exactly two B-diagonals can cover q. The second inequality is closed. -/
theorem diagonals {q i j c B x z : Int} (bp : 0<B)
    (hx : 0≤x) (tx : x<B) (hz : 0≤z) (tz : z<B)
    (query : q=c+x) (aligned : i+j=c+z ∨ i+j=c-B+z ∨
      i+j≤c-2*B+z ∨ c+B+z≤i+j) :
    (i+j<q ∧ q≤i+j+B) ↔ (i+j=c+z ∧ z<x) ∨ (i+j=c-B+z ∧ x≤z) := by
  omega

theorem alignedCases {i j t B z : Int} (bp : 0<B) :
    i*B+(j*B+z)=t*B+z ∨ i*B+(j*B+z)=t*B-B+z ∨
    i*B+(j*B+z)≤t*B-2*B+z ∨ t*B+B+z≤i*B+(j*B+z) := by
  rw [← Int.add_assoc,← Int.add_mul]
  by_cases a : i+j=t
  · left; rw [a]
  by_cases b : i+j=t-1
  · right; left; rw [b,Int.sub_mul,Int.one_mul]
  by_cases d : i+j≤t-2
  · have h := Int.mul_le_mul_of_nonneg_right d (Int.le_of_lt bp)
    rw [Int.sub_mul] at h
    omega
  have h := Int.mul_le_mul_of_nonneg_right (show t+1≤i+j by omega) (Int.le_of_lt bp)
  rw [Int.add_mul,Int.one_mul] at h
  omega

def state (enter exit : Int) (z u : Nat) : Int :=
  if z<u then enter else exit

theorem refineRight (enter exit : Int) (z u h : Nat) :
    state enter exit z (u+h) = state enter exit z u +
      (if u≤z ∧ z<u+h then enter-exit else 0) := by
  unfold state
  split <;> split <;> split <;> omega

theorem resolved (enter exit : Int) (z u x h : Nat) (l : u≤x) (r : x<u+h)
    (off : ¬(u≤z ∧ z<u+h)) : state enter exit z u=state enter exit z x := by
  unfold state
  split <;> split <;> omega

theorem finished (enter exit : Int) (z u x : Nat) (l : u≤x) (r : x<u+1) :
    state enter exit z u=state enter exit z x := by
  rw [show u=x by omega]

abbrev Sample := Int × Int

theorem moments (a d x : Int) (ys : List Sample) :
    (ys.map (fun p => (a+d*(x-p.1))*p.2)).sum =
    a*(ys.map Prod.snd).sum + d*(ys.map Prod.snd).sum*x -
      d*(ys.map (fun p => p.1*p.2)).sum := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    simp only [Int.mul_add,Int.add_mul,
      Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_comm x y.2]
    omega

theorem extension {a d B x : Int} {U : Nat}
    (bp : 1≤B) (single : B=1 → d=0)
    (left : a.natAbs≤U) (right : (a+(B-1)*d).natAbs≤U)
    (lo : -B≤x) (hi : x≤2*B-2) : (a+d*x).natAbs≤5*U := by
  by_cases one : B=1
  · rw [single one,Int.zero_mul]; omega
  have bound : x.natAbs≤2*(B-1).natAbs := by omega
  have cost := Nat.mul_le_mul_left d.natAbs bound
  rw [←Int.natAbs_mul,show d.natAbs*(2*(B-1).natAbs)=
      2*((B-1)*d).natAbs by rw [Int.natAbs_mul]; ac_rfl] at cost
  omega

theorem packet (a d x : Int) (U : Nat) (ys : List Sample)
    (ok : ∀ p∈ys, (a+d*(x-p.1)).natAbs≤5*U) :
    ((ys.map (fun p => (a+d*(x-p.1))*p.2)).sum).natAbs ≤
      5*U*(ys.map (fun p => p.2.natAbs)).sum := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    refine Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add ?_ (ih ?_))
    · rw [Int.natAbs_mul]
      exact Nat.mul_le_mul_right _ (ok y (by simp))
    · exact fun p hp => ok p (by simp [hp])

/-- Only two boundary packets and two suppressed bins may be charged. -/
theorem edges {U T : Nat} {a b c d : Int}
    (p : a.natAbs≤5*U*T) (q : b.natAbs≤5*U*T)
    (r : c.natAbs≤U*T) (s : d.natAbs≤U*T) :
    (a+b+c+d).natAbs≤12*U*T := by
  simp only [Nat.mul_assoc] at *
  omega

#print axioms diagonals
#print axioms alignedCases
#print axioms refineRight
#print axioms resolved
#print axioms finished
#print axioms moments
#print axioms extension
#print axioms packet
#print axioms edges
end BoxPackets
