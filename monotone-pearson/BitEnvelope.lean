import BitMass
namespace PatternBound.Bounded
open Coherent CorrelationKernel MarginRaw BlockError Carrier PieceSigns
variable {V F L a b c d p q G : Int} {W n i j k : Nat} {x y : Seq}


/-- Compare two different local text slices against the same template.
The first slice has a controlled norm at each endpoint. The second has
a controlled sum of absolute text increments. R and S include amplitude. -/
theorem pairMass {m : Nat} {R S : Int}
    (x z y : Seq) (wp : 0<W) (short : n+n≤W) (lp : 0≤L)
    (lo : varAt W x 0≤4*L) (hi : varAt W x n≤4*L)
    (yp : 0<cov W y y) (temp : tv W y≤(W:Int)*S)
    (text : mass (m+W-1) (forward z)≤R) :
    mass n (forward (prodAt W x y))*mass m (forward (prodAt W z y))≤
      176*L*cov W y y*R*S := by
  have low : mass n (forward (prodAt W x y))≤S*(88*L) := by
    apply Int.le_of_mul_le_mul_left _ (show 0<(W:Int) by omega)
    rw [←Int.mul_assoc]
    exact Int.le_trans (lowScale x y wp short lp lo hi)
      (Int.mul_le_mul_of_nonneg_right temp (by omega))
  have high := Int.le_trans (byText W m z y wp)
    (Int.mul_le_mul_of_nonneg_left text (by omega))
  have nnm (i) (a : Seq) : 0≤mass i a := nonneg _ _ (fun _ _ => nn _)
  refine Int.le_trans (Int.mul_le_mul low high (nnm _ _) (Int.le_trans (nnm _ _) low)) ?_
  rw [show (176:Int)=88*2 by decide,show S*(88*L)*(2*cov W y y*R)=
    88*2*L*cov W y y*R*S by ac_rfl]
  exact Int.le_refl _

/-- Combine the two L1 bounds and an integer margin charge. The product of
the two level counts decays by a factor two per level of separation. -/
theorem crossScale {i j m : Nat} {R S K J : Int} (x z y : Seq)
    (wp : 0<W) (short : n+n≤W)
    (lo : varAt W x 0≤4*(W*(2:Int)^i*2^i)) (hi : varAt W x n≤4*(W*(2:Int)^i*2^i))
    (yp : 0<cov W y y) (temp : tv W y≤(W:Int)*S) (text : mass (m+W-1) (forward z)≤R)
    (charge : (W:Int)*cov W y y*(2^i*2^j)*(K*J)≤4*(G*G)*
       (mass n (forward (prodAt W x y))*mass m (forward (prodAt W z y)))) :
    2^j*(K*J)≤2^i*(704*R*S*(G*G)) := by
  have pos : 0<(2:Int)^i := Int.pow_pos (by decide)
  have v := pairMass x z y wp short
    (Int.le_of_lt (Int.mul_pos (Int.mul_pos (show 0<(W:Int) by omega) pos) pos)) lo hi yp temp text
  have t := Int.le_trans charge (Int.mul_le_mul_of_nonneg_left v
    (Int.mul_nonneg (by decide) (RampEnergy.sqn G)))
  apply Int.le_of_mul_le_mul_left _ (Int.mul_pos (Int.mul_pos (show 0<(W:Int) by omega) yp) pos)
  rw [show (704:Int)=4*176 by decide]
  rw [show (W:Int)*cov W y y*(2^i*2^j)*(K*J)=
    (W:Int)*cov W y y*2^i*(2^j*(K*J)) by ac_rfl] at t
  have le (u v : Int) (e : u=v) : u≤v := by omega
  exact Int.le_trans t (le _ _ (by ac_rfl))
#print axioms pairMass
#print axioms crossScale

end PatternBound.Bounded
